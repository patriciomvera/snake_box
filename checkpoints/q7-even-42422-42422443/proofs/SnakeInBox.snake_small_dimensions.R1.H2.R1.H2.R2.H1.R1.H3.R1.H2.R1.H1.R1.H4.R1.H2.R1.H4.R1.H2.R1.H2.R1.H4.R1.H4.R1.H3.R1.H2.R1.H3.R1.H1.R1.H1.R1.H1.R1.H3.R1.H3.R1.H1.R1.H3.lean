import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 8707610881700160389140) (lf 57349)) (node (lf 303139) (lf 13422952464) (lf 1062964968028782660) (lf 303139)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028456) (lf 1062954526426628132) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 79174032212100) (lf 3195235) (lf 8117333094534983532580) (lf 79174032212100)) (node (lf 1053944578863022218) (lf 13422460952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755205) (lf 117659958689846) (lf 6241755205) (lf 6241755205)) (node (lf 1990771) (lf 105015708975160) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 89620667007004) (lf 801732000116785190) (lf 10134659219)) (node (lf 11363464596172608667668) (lf 113260167282716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804250415255) (lf 131955220676686) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599019) (lf 1062958376529264710) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 12215148598) (lf 8117459203021131530290) (lf 85232590957988797898440714)) (node (lf 136352328261814) (lf 136347495596072) (lf 136352328261814) (lf 136352328261814)) (node (lf 138553297944780) (lf 860278798225293332) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195139) (lf 7969741112153366380552) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3506491) (lf 7305739396888977145876) (lf 1204363)) (node (lf 125355399856260) (lf 1080949679992307736) (lf 125355399856260) (lf 125355399856260)) (node (lf 113812943986823) (lf 837768492375031860) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 1004413778718703654) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3457393) (lf 7453313358275015016484) (lf 11476885643)) (node (lf 11745452175) (lf 138546787287064) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 1135009369000935482) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582629) (lf 1062954527768805432) (lf 16980582629) (lf 16980582629))) (node (node (lf 83418980732527781374738436) (lf 102265520603176) (lf 909818391173873702) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 112155286667304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 131956025983066) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672121417788) (lf 115461539561554) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164982626875818004) (lf 1116999922857476160) (lf 101162049568824) (lf 10478164982626875818004)) (node (lf 35738222026805) (lf 981883680853491756) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 891817739512496148) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 801715507442368520) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3293509) (lf 972858889278619668) (lf 1220741)) (node (lf 819750800901554310) (lf 105557411594264) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118760746303624) (lf 927840484922605620) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104396091597) (lf 105014769516586) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3506557) (lf 972867685371641892) (lf 1171471)) (node (lf 32439284441139) (lf 837755296490553372) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 117660629778496) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 14966128700) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 105564055535660) (lf 93463052255274) (lf 5838921751)) (node (lf 1515577) (lf 12080021544) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 860277697908342792) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 129755190755432) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 13691805772) (lf 972878681561825336) (lf 221199)) (node (lf 33538661785629) (lf 918839882200645676) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 860278799299035172) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 1062924286098374664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 747687702123823140) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 1135006070465789976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314784459) (lf 9297996782744185028662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 122607492431922) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 109964250185744) (lf 8117540260117842952228) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 7084387479601361141788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076869) (lf 16644636792) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070709319761976) (lf 12818645060) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 48930482233353) (lf 837768497676632116) (lf 972870984980430890) (lf 48930482233353)) (node (lf 66524279119897) (lf 1135012667535654952) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398294557) (lf 909832137216704520) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 6567779555349635563528) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 1135039058432458864) (lf 990902974870536252) (lf 1237135)) (node (lf 1564855) (lf 117653516222508) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 891817740586237988) (lf 7986815079) (lf 7986815079)) (node (lf 3522857) (lf 6125057704176870785044) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 765693307493105684) (lf 155655)) (node (lf 1351843) (lf 1134986279256752144) (lf 129749620686916) (lf 1351843)) (node (lf 11953940561512599404548) (lf 113261375242286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 1004396186532397094) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960827576454) (lf 3211625) (lf 801730897652367396) (lf 109960827576454)) (node (lf 59927477723179) (lf 136352864600088) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629963) (lf 7527136375461634375738) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023667) (lf 891817741928415288) (lf 2023667) (lf 2023667))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 8117396146029278461990) (lf 12013723795)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1117010363385823316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 972888583004946506) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 8117540267814424346674) (lf 14698127515)) (node (lf 33539064487963) (lf 16643981352) (lf 33539064487963) (lf 33539064487963)) (node (lf 138553297830044) (lf 860285395295158292) (lf 138553297830044) (lf 138553297830044)) (node (lf 3293443) (lf 6789167505832317108232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8117396136133673811988) (lf 1597587)) (node (lf 30239724216359) (lf 98959536488472) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 864790090139303988) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792233005) (lf 1004421475300212774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758505099) (lf 3252619) (lf 828752498369429540) (lf 13758505099)) (node (lf 8781505959233624260750) (lf 16107044888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 138550948364346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110080740) (lf 14965833788) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 83418980840616371656237060) (lf 13423370280) (lf 8117540261217354580006) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 131948911886376) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354006221000) (lf 138554572243056) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599005) (lf 1062972121699680338) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164998020239958036) (lf 13423108180) (lf 972878680487919672) (lf 10478164998020239958036)) (node (lf 33539064504365) (lf 864791188308672556) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 945860935041040404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 7453313342881852227592) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 8117459186528457113620) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 136347495268376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 1080962874132299828) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080994218402152652) (lf 1004413778987139114) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301723147) (lf 3408255) (lf 7748524313849688014884) (lf 5301723147)) (node (lf 63225610002451) (lf 10469343260) (lf 63225610002451) (lf 63225610002451)) (node (lf 120410953375891) (lf 138551351017536) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 108858027065412) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 119857706909740) (lf 93465468174378) (lf 14429642887)) (node (lf 66524279136309) (lf 100061195714600) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 1004396184519131144) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 6124985639985762959368) (lf 2105591) (lf 2105591))) (node (node (lf 516111) (lf 688163) (lf 1062950674377801784) (lf 516111)) (node (lf 95507501207548606221221916) (lf 1116998268757737516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876069) (lf 1004396186398179364) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 74773770567688) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 7748380198661611896868) (lf 13745036271623)) (node (lf 58827831894059) (lf 100061195714584) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478226456770) (lf 105565330604086) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 1004413779524010034) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 89620666875928) (lf 8707854084876131860516) (lf 1224996691971784712)) (node (lf 1482805) (lf 9150422815860589019164) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 13690896460) (lf 1761367) (lf 1761367)) (node (lf 17249018073) (lf 129749620613188) (lf 17249018073) (lf 17249018073))) (node (node (lf 84628054252200188107210772) (lf 12080021539) (lf 828760191998033970) (lf 84628054252200188107210772)) (node (lf 66524279021593) (lf 117661166649384) (lf 66524279021593) (lf 66524279021593)) (node (lf 51132995575837) (lf 972882532000006152) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067521) (lf 7305649318299359805448) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 109960826781712) (lf 1062964968028782652) (lf 1826959)) (node (lf 11806492703664705601592) (lf 138546787287084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 909817291058266148) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 738671706776043540) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 801722102096216084) (lf 1138821)) (node (lf 1351717) (lf 136349106503696) (lf 972892975212986450) (lf 1351717)) (node (lf 56630687948871) (lf 6863008549512073887796) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3195245) (lf 7748434241857140441124) (lf 5033517067)) (node (lf 1351139265865949220) (lf 1080976068271767576) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 129757137707210) (lf 9298023806540972556346) (lf 129757137707210) (lf 129757137707210)) (node (lf 16577880275) (lf 945860937456959544) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 10940022812) (lf 990883183661121574) (lf 14161436819)) (node (lf 12416622741) (lf 138548935098396) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 16643981396) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 111063493050442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 8707854092572713254962) (lf 14698111115)) (node (lf 138001260109995) (lf 837765192095219756) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1004403881905946644) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 7969759126551875895304) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 891794094777925652) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 112155286634520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486430125394151096454) (lf 927851486481334324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630434348) (lf 91266445205542) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13758603409) (lf 3506553) (lf 909817289648865316) (lf 13758603409)) (node (lf 16174817425) (lf 810733698323644444) (lf 16174817425) (lf 16174817425)) (node (lf 7583932433) (lf 1135017070146060352) (lf 7583932433) (lf 7583932433)) (node (lf 138554707312820) (lf 115461539381308) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 85771907383428) (lf 1597480) (lf 1062940778773151782) (lf 85771907383428)) (node (lf 135801968418983) (lf 11677319208) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 105015306608690) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 1062968272133914712) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832378013) (lf 119860190797914) (lf 8707755016679445807160) (lf 14832378013)) (node (lf 68723570860077) (lf 864793387331960876) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 828737105206640648) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 8117540251321749930004) (lf 4765048839)) (node (lf 31338833174537) (lf 837768490630152216) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081278475) (lf 136351522422836) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3539327) (lf 7969903257133114802212) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 7084360458003596869660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 13826064462) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 122609103093828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759301653) (lf 136350381572140) (lf 990885382684442666) (lf 31337759301653)) (node (lf 31339772715033) (lf 109963645501480) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 1004403881100640264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 666607515668217864) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 14362894422) (lf 118753161936956) (lf 1319063)) (node (lf 95509714830349899516968988) (lf 1638444) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315693637) (lf 1004403882979688484) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 7969939270536971042824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 8707610890496253411364) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 109963645501464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 13423263798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 972875382422962226) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187977) (lf 98966985670680) (lf 765703200681836582) (lf 1187977)) (node (lf 33538661834789) (lf 9150449837458353291292) (lf 33538661834789) (lf 33538661834789)) (node (lf 103366625961301253300994070) (lf 119860458373196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315055288) (lf 945864786217418822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 1080962877555081268) (lf 828760194950823986) (lf 1269787)) (node (lf 94300641436780481642561560) (lf 138551887888424) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12839352759550854397980) (lf 105012488110088) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249050873) (lf 8117306057544056471560) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 79170474704912) (lf 120953259130940) (lf 4362346525)) (node (lf 12953526433) (lf 16643981356) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 972882533879054372) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 8117306064141126238228) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 801722104512135188) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 837755296490422296) (lf 990910672257384536) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 100067638165556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 91265841004582) (lf 16846250187) (lf 16846250187))) (node (node (lf 1400971) (lf 3285391) (lf 8707664933691781955620) (lf 1400971)) (node (lf 11142328850567594852390) (lf 1135020364117164056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 112162668904506) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 990896933730746424) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 1134996726765027356) (lf 91266444984358) (lf 46731190542357)) (node (lf 31339772796967) (lf 100059182366760) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426865689) (lf 9150566962934502342742) (lf 66526426865689) (lf 66526426865689)) (node (lf 68726792364093) (lf 1062972121162809418) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 105558753960000) (lf 909828284765143096) (lf 33537051025429)) (node (lf 1126004372998078634) (lf 837768490630152236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 122605479100436) (lf 843877) (lf 843877)) (node (lf 3457291) (lf 801715505026449416) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 990873288056471572) (lf 4630814725)) (node (lf 100617059360903) (lf 136347495235608) (lf 100617059360903) (lf 100617059360903)) (node (lf 14497161414) (lf 1080973873812209716) (lf 14497161414) (lf 14497161414)) (node (lf 132507057873101) (lf 860285396771553322) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112159850840196) (lf 3375485) (lf 90166933291044) (lf 112159850840196)) (node (lf 131954281660560) (lf 10469310492) (lf 131954281660560) (lf 131954281660560)) (node (lf 184725470281744) (lf 113262583201856) (lf 184725470281744) (lf 184725470281744)) (node (lf 8121147447) (lf 120959097602108) (lf 8121147447) (lf 8121147447))) (node (node (lf 98966516703364) (lf 98966985670700) (lf 7453313361573549899818) (lf 98966516703364)) (node (lf 9076653869361651925158) (lf 109963242799144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 120959097626716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 120953259155548) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 131954818703472) (lf 8117513249515194957880) (lf 270359)) (node (lf 68723839311925) (lf 981886979388424236) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 122605479460884) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 909801896486076424) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 1062930883168501780) (lf 13355786375)) (node (lf 57728185999397) (lf 98961684070424) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233316286277107722) (lf 837769591886659638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 1004403883919212594) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 810737552788455440) (lf 7969939285930133831716) (lf 11745222795)) (node (lf 102816485367955) (lf 9297969746852769595420) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972369429) (lf 1080981571735781462) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259417176) (lf 122610042732612) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 31337759285257) (lf 109964250431534) (lf 8707773023381373927466) (lf 31337759285257)) (node (lf 35737953542169) (lf 918839882200645672) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 74773166587912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 666607518621007880) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 16107724912) (lf 972886377069330492) (lf 1269911)) (node (lf 516151) (lf 112155823800364) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 122606552842276) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 972852293282758664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098951421958) (lf 3277149) (lf 7305676355290286866468) (lf 9740061028098951421958)) (node (lf 129205167055019) (lf 918839882200645656) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315497035) (lf 113261912113206) (lf 7315497035) (lf 7315497035)) (node (lf 13577380161132323242088) (lf 105015306682418) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 1335320) (lf 801731997163995174) (lf 3422724115)) (node (lf 33538930286613) (lf 1080973872201596956) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415315) (lf 981897974504915022) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 990900782491205702) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 109964250497078) (lf 97863514685490) (lf 6107144219)) (node (lf 136902151184565) (lf 1135019264605519912) (lf 136902151184565) (lf 136902151184565)) (node (lf 139103053766861) (lf 1062972116733624328) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018049) (lf 6567788562548890320904) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813393) (lf 900819990696345616) (lf 990902974870536260) (lf 10805813393)) (node (lf 581699) (lf 6862999539014284247086) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 1004423674189283364) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 747678906030800916) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 6789167512429386874900) (lf 90117)) (node (lf 319523) (lf 112159850332176) (lf 990910671452045380) (lf 319523)) (node (lf 1728707) (lf 837765193840148526) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1062939679261450276) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 3309923) (lf 765702103586127908) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 117661166649368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315497029) (lf 119858981978166) (lf 7315497029) (lf 7315497029)) (node (lf 7986896947) (lf 122607895019576) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 810737553593761820) (lf 828753594928267302) (lf 10403094675)) (node (lf 101716973740197) (lf 981870486714220572) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 136353267253326) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 1062958370959122502) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 13087719478) (lf 7969939293626715226162) (lf 10537361555)) (node (lf 136352328261812) (lf 14362001448) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510666272924) (lf 1004393986301149204) (lf 121510666272924) (lf 121510666272924)) (node (lf 3219847) (lf 8117315064743311228936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3178813) (lf 7453313349478921994260) (lf 1335435)) (node (lf 1026919682161262724) (lf 1116978477548142616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 102266661453876) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930637) (lf 945860936248999974) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3482023) (lf 7748461263454904713252) (lf 13624369291)) (node (lf 16040452267) (lf 14362001432) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 117660227125306) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582581) (lf 1062972119954849848) (lf 16980582581) (lf 16980582581))) (node (node (lf 83418980840616371656237074) (lf 107215269134376) (lf 8707773021182350671910) (lf 83418980840616371656237074)) (node (lf 93696104730989123407757334) (lf 5637505064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 136354072559706) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020088513050138345532) (lf 122609640210514) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663781805736280084) (lf 1135012670153392192) (lf 1062950674377441336) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 12080021548) (lf 35738222026797) (lf 35738222026797)) (node (lf 843843) (lf 1004411578487455764) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 828737102253850632) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3342661) (lf 990873288056537108) (lf 1351813)) (node (lf 1035927981531652258) (lf 13422133272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14497161352) (lf 8043708256622689763380) (lf 14497161352) (lf 14497161352)) (node (lf 139104127590605) (lf 122606955561002) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154255887) (lf 3539325) (lf 990882084149559332) (lf 3154255887)) (node (lf 63225610018867) (lf 864776894657429532) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438002440724053245970) (lf 119859653066816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 129755190755388) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 13423108140) (lf 891806189405831210) (lf 12282159251)) (node (lf 35737953558581) (lf 1135006070465789992) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439131) (lf 1004392885984198664) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 129749620686943) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 13825761358) (lf 8707836081472738623544) (lf 778267)) (node (lf 68723570810925) (lf 105558753935404) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 909801896486141960) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 747687702660694052) (lf 13356032135)) (node (lf 1400875) (lf 837769590141796376) (lf 1400875) (lf 1400875)) (node (lf 120410282221707) (lf 900825490804703286) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943791) (lf 891817741525762098) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 972867686445547556) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 900822190524940316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076821) (lf 16913072252) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130777) (lf 6980100164) (lf 16712130777) (lf 16712130777))) (node (node (lf 48932092846089) (lf 963869287243235380) (lf 8707836073776157229098) (lf 48932092846089)) (node (lf 35737953443865) (lf 112163608428584) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398229021) (lf 1004413776705437704) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 6789140484234552836104) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 9663873040) (lf 111057654333500) (lf 1564823)) (node (lf 1564847) (lf 688172) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 891802892548751396) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 6272631656766815633428) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 8707628896098669903892) (lf 155659)) (node (lf 1368227) (lf 117657408552976) (lf 1062958370959196230) (lf 1368227)) (node (lf 11953940565910645915652) (lf 11677630510) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 109412288176133265261412394) (lf 860285396503117862) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 109960827576452) (lf 3309929) (lf 801730898189238308) (lf 109960827576452)) (node (lf 59927477723173) (lf 112155823800344) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738507) (lf 864793388674187322) (lf 14832738507) (lf 14832738507)) (node (lf 2056435) (lf 1004411580903374904) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 828753597881057318) (lf 14161207443)) (node (lf 12148170917) (lf 119857237147676) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571222) (lf 14630469716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 1004421477716131914) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 972875383026942002) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 16912449576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 765686707470549000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 828743702276407316) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 100059182333976) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393151111) (lf 105565196386356) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630988) (lf 990896932522786854) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758603403) (lf 3375481) (lf 8707691955289546227748) (lf 13758603403)) (node (lf 12953444497) (lf 16643981336) (lf 12953444497) (lf 12953444497)) (node (lf 7583948877) (lf 9298276008120105762874) (lf 7583948877) (lf 7583948877)) (node (lf 1135043461781422260) (lf 108864469516348) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 99516339626131) (lf 112161125400616) (lf 972868785957175334) (lf 99516339626131)) (node (lf 101717107859607) (lf 136347495268392) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 105013293342740) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180253) (lf 1004423677678944344) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 13423370324) (lf 990893079265837112) (lf 10537361557)) (node (lf 33539064504349) (lf 109963377033260) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 1004418175557320724) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 7748461248061741924360) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 7969939277134040809492) (lf 1543577607)) (node (lf 31338833174565) (lf 138546786959384) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 117659824472116) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135039063399416012) (lf 945860936517435434) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 3154239495) (lf 3441023) (lf 8117459195324550135844) (lf 3154239495)) (node (lf 63225878437907) (lf 1134992876326191132) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089990970954113218) (lf 927853686846767180) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 122608834625604) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1335340) (lf 1062942977796046890) (lf 14429905047)) (node (lf 35737953558569) (lf 12214255656) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 860285394489851912) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 6272559592575707807752) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 1335380) (lf 108856349327420) (lf 778255)) (node (lf 95509714830349899919687724) (lf 1135012667535654956) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7315726437) (lf 860285396368900132) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1062924286098440200) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666164743) (lf 3277145) (lf 7969741127546529169444) (lf 22541666164743)) (node (lf 58827831861259) (lf 12214255640) (lf 58827831861259) (lf 58827831861259)) (node (lf 8043708269824413548682) (lf 9150449851752004452406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 945860937054306354) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 13086556184) (lf 1062939679261524004) (lf 9731956873)) (node (lf 33538930286643) (lf 9297996768450533867548) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1080976068271833164) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018041) (lf 129757338239044) (lf 17249018041) (lf 17249018041))) (node (node (lf 84628054252196339615170568) (lf 12080930868) (lf 7748461271151486107698) (lf 84628054252196339615170568)) (node (lf 94298575369917379513745432) (lf 1638440) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 68725718556701) (lf 1004421473286946824) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 7453223270889304653832) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 79170474672144) (lf 990910671452045372) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 14362001452) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1004413778584485924) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 738671707312914452) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 7748434233061047418900) (lf 1204357)) (node (lf 29140078370853) (lf 138548129792016) (lf 8707836095766389784658) (lf 29140078370853)) (node (lf 47834057990151) (lf 7084369478396991160372) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 105014501015590) (lf 15906726059) (lf 15906726059))) (node (node (lf 9814001136677396004875) (lf 3244397) (lf 7969795170742057713700) (lf 9814001136677396004875)) (node (lf 1433647) (lf 1117004865827602456) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 109963645714490) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 1004418177973239864) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 91266444918822) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 9298239962830412316700) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882133) (lf 16912449620) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 111057654505546) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 1062947375842918450) (lf 14698373275)) (node (lf 138001260109979) (lf 109962840096812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 81368088805396) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 765686710423339016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 909808493555843092) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 5637472280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 109963243061300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824868412175078228012) (lf 122606687420454) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13758603397) (lf 3539321) (lf 945846087204700196) (lf 13758603397)) (node (lf 12886327440) (lf 837755296490520604) (lf 12886327440) (lf 12886327440)) (node (lf 184725470298188) (lf 112163071557696) (lf 184725470298188) (lf 184725470298188)) (node (lf 138555109966004) (lf 122609640030268) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 98966516703378) (lf 131952334995496) (lf 801734196187250730) (lf 98966516703378)) (node (lf 135801968418967) (lf 819754091852234792) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 12818571324) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980484317) (lf 1062968266563772504) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832345237) (lf 1638563) (lf 7969903268128231079992) (lf 14832345237)) (node (lf 68723570860061) (lf 109963645501484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131)) (node (lf 3277083) (lf 8707691939896383438856) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 972858890352525332) (lf 9597689991)) (node (lf 57728185999399) (lf 864790088797028376) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829174300683) (lf 138550545711156) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584210991) (lf 105014769811498) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 8117477209723059650596) (lf 9731956871)) (node (lf 102816619602099) (lf 900818891990007836) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 117661166649428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 115461539381316) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 138549404860460) (lf 93465468239914) (lf 48929945346057)) (node (lf 66524279136297) (lf 102260219002920) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 105012487749640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 666607516205088776) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 14631067738) (lf 120952453627964) (lf 1319055)) (node (lf 1564735) (lf 131954818023468) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 90164181827620) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 8117513223126915891208) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 6789167521225479897124) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 102260219002904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679437) (lf 1117002670965456950) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 1004421476105519154) (lf 7584194665) (lf 7584194665))) (node (node (lf 1319057) (lf 100066497314840) (lf 765703203097755686) (lf 1319057)) (node (lf 33538661834773) (lf 9298023790048298139676) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151126) (lf 131955086458956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 1135006073083625524) (lf 8707691962986127622194) (lf 1946378259)) (node (lf 106115288719541) (lf 13690830888) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839492372788972978204) (lf 122604674154504) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17249050865) (lf 738665112659066888) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214797329) (lf 9664036880) (lf 1062970465587003452) (lf 2214797329)) (node (lf 17248559289) (lf 16912449580) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720617126) (lf 1004421475165995044) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408175) (lf 738671709728833556) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8707664924895688933396) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 864776894657298456) (lf 8707854113463434182744) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 9150404814656219037748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 122606687125542) (lf 16846250155) (lf 16846250155))) (node (node (lf 1663115) (lf 3375473) (lf 828752495416639524) (lf 1663115)) (node (lf 11142328850567594852366) (lf 688152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 9298077849736501100602) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582643) (lf 1004423675531460664) (lf 16980582643) (lf 16980582643))) (node (node (lf 46732801155093) (lf 10939105320) (lf 1062940778772856870) (lf 46732801155093)) (node (lf 30239992635415) (lf 102258474057768) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854937112) (lf 131955757547606) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 14020102025499227553884) (lf 972892974609006674) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 33537319477269) (lf 12886237248) (lf 945857082320977976) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 864790088797028396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 105013293121556) (lf 876645) (lf 876645)) (node (lf 3522827) (lf 7748434226463977652232) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1122437) (lf 3195205) (lf 81370840268820) (lf 1122437)) (node (lf 127005875364007) (lf 138546786926616) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760746303624) (lf 1135017069340753972) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127639757) (lf 860288695306485802) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112160656195722) (lf 3391869) (lf 1062939679261163556) (lf 112160656195722)) (node (lf 131954281660560) (lf 1116978477548240924) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 12885590080) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 120952655151164) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 100066497314860) (lf 7969822195638356869162) (lf 1237015)) (node (lf 9076653869361651925142) (lf 918833285130780712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 129755190755423) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 122610311299164) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 136352864952440) (lf 945857083797553208) (lf 270351)) (node (lf 35738221912093) (lf 12482723884) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 1062954525352886292) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 972852292208787464) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 6272640672762163413028) (lf 11208351879)) (node (lf 57727112224777) (lf 12080021528) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 102266795671606) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 105015306321970) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 8117513238520078680100) (lf 13892706443)) (node (lf 133603213615283) (lf 7084369465202851627036) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995625029) (lf 14631370842) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259286072) (lf 120959097602116) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 48929945329673) (lf 11678277678) (lf 8117513241818613563434) (lf 48929945329673)) (node (lf 66524816023605) (lf 105558753935400) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 122604673859592) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 8707529810309797806088) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 16644595832) (lf 108858631045180) (lf 1269903)) (node (lf 516143) (lf 13690830892) (lf 516143) (lf 516143)) (node (lf 1876133) (lf 105014366863396) (lf 1876133) (lf 1876133)) (node (lf 3326247) (lf 8707836055084459556872) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 7453250307880231714852) (lf 9740061028098951421956)) (node (lf 837765199679471754) (lf 12885426200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688581) (lf 12214501430) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194349) (lf 122607492726834) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570207763) (lf 1597464) (lf 801731997700866086) (lf 5570207763)) (node (lf 31339638464533) (lf 1117002669220626460) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 13825114190) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255266875) (lf 1004423676470984774) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107127827) (lf 107214598209590) (lf 1062947375842558002) (lf 6107127827)) (node (lf 105565532897460) (lf 981897974504865832) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733389981) (lf 860277698713649172) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 6789149491433807593480) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 100065222246416) (lf 111057654333508) (lf 12953329821)) (node (lf 614467) (lf 900818893197967406) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 105014367158308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195187) (lf 747678906567671828) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 765693304540315668) (lf 155653)) (node (lf 352291) (lf 113259361976336) (lf 118754235842628) (lf 352291)) (node (lf 11953940565911115702338) (lf 864786791604420654) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315742795) (lf 1062972118612672548) (lf 7315742795) (lf 7315742795))) (node (node (lf 900799099506311300) (lf 3342691) (lf 8707628904894762926116) (lf 900799099506311300)) (node (lf 33538124898341) (lf 1638424) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315628109) (lf 131953610063926) (lf 7315628109) (lf 7315628109)) (node (lf 8255332403) (lf 105015709040696) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 828753595465138214) (lf 12013707411)) (node (lf 101716973740181) (lf 10469670940) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 138552290541646) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1062972120894373958) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1080963977066709046) (lf 8117513246216660074546) (lf 10537361547)) (node (lf 1531963) (lf 14630469672) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 860280997248581652) (lf 138553297944732) (lf 138553297944732)) (node (lf 3252619) (lf 747672311913824264) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3277117) (lf 7748461254658811691028) (lf 1597579)) (node (lf 1026919682161262724) (lf 1134992876326060056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 900825490670485556) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 1004418176765280294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3506545) (lf 7969822192339821985828) (lf 13624500363)) (node (lf 11745419407) (lf 14630469656) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 131953878499386) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16711983285) (lf 12818350140) (lf 16711983285) (lf 16711983285))) (node (node (lf 83418980840614172431630340) (lf 13423108136) (lf 7969939287029645459494) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 117653515894824) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564376776) (lf 138553095848026) (lf 14564376776) (lf 14564376776)) (node (lf 14020102025498287898684) (lf 1062964973599031378) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10478164998020239958042) (lf 112163609141324) (lf 909828284765208632) (lf 10478164998020239958042)) (node (lf 35738222026781) (lf 1135006070465789996) (lf 35738222026781) (lf 35738222026781)) (node (lf 843811) (lf 909832138022010900) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 828737102790721544) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 81370840334356) (lf 11074183301)) (node (lf 1035923583015338118) (lf 5637505048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 113261777895476) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 891817740988891178) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301739535) (lf 3359103) (lf 90166933356580) (lf 5301739535)) (node (lf 63225878454323) (lf 109961632120860) (lf 63225878454323) (lf 63225878454323)) (node (lf 102158438020455122562727954) (lf 131954281152576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 129749620613180) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 13423370284) (lf 972870983906459690) (lf 14429642899)) (node (lf 31339772813353) (lf 864791188308672552) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 1004393985495842824) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 129757338239080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 13826023502) (lf 990893080071340088) (lf 188431)) (node (lf 68723570810909) (lf 963875879145439276) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 860280998322323492) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 945830694041976840) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658340891777351716) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 864791188308672536) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 7527136373262611120182) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1004411580500721714) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 13087408144) (lf 8707836070477622345764) (lf 1187857)) (node (lf 8929061900174174208146) (lf 837755298235498524) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972254741) (lf 113263388508236) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 14966128708) (lf 16712130745) (lf 16712130745))) (node (node (lf 84626873552489231146975240) (lf 963877534721294388) (lf 8707854088174666743850) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 113263120072744) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 945860934235734024) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 738665109706276872) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 85771570872336) (lf 972892974139195452) (lf 1826967)) (node (lf 1581121) (lf 131948912214060) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1004411579561197604) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 6567779561946705330196) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 6789203541226405904404) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 119856431841296) (lf 1062960569982451786) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 119858445107246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3342697) (lf 7305712384087305895972) (lf 1138699)) (node (lf 1351112876580225060) (lf 981896874993221656) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 15906480331) (lf 105565599039546) (lf 15906480331) (lf 15906480331)) (node (lf 1990867) (lf 909832140437930040) (lf 1990867) (lf 1990867))) (node (node (lf 12013756563) (lf 109964250284060) (lf 8707691956389057855526) (lf 12013756563)) (node (lf 12148170901) (lf 131951865233436) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061472918) (lf 1117012562409111636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 990902975072010314) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 12483584058) (lf 8707836078174203740210) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 1135039055815114792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 860288693830090772) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 765686708007419912) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3408193) (lf 8707691946493453205524) (lf 1089541)) (node (lf 56628540203047) (lf 105557411561496) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093634) (lf 9150449850652492824628) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824881924623630630956) (lf 1004423674323501094) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537279621) (lf 3424633) (lf 90164517371940) (lf 10537279621)) (node (lf 16174817455) (lf 16912449560) (lf 16174817455) (lf 16174817455)) (node (lf 5302231057) (lf 13423345728) (lf 5302231057) (lf 5302231057)) (node (lf 138555110080692) (lf 122608834625596) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 99516339626117) (lf 119857706909736) (lf 8707836071577133973542) (lf 99516339626117)) (node (lf 135802102669479) (lf 138546786959400) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644776136) (lf 105014501302310) (lf 16644776136) (lf 16644776136)) (node (lf 17249050861) (lf 118760074444888) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832345243) (lf 117661167280214) (lf 101162049634360) (lf 14832345243)) (node (lf 68723570860085) (lf 12214255660) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 972858889748545556) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 7969822176946659196936) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 8117513229723985657876) (lf 2617319431)) (node (lf 22542605918217) (lf 864786790262095896) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829040082955) (lf 119858847760436) (lf 58829040082955) (lf 58829040082955)) (node (lf 1135037413930598604) (lf 972882534281707562) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301723143) (lf 3473791) (lf 891802893152731172) (lf 5301723143)) (node (lf 92484965266054652776169490) (lf 95667980976156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 981902380672499858) (lf 13691846732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 111063492804676) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1597484) (lf 909820588183814186) (lf 963870385950048390)) (node (lf 35737953558553) (lf 1116992771199516712) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 1004400582565707784) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 6567707497755597504520) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 1597524) (lf 111055641018428) (lf 86441664369572614215221262)) (node (lf 95509714830349899919687708) (lf 113263120072748) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7047258181) (lf 1004400584444756004) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707754990291166740488) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 8117315080136474017828) (lf 13745036271621)) (node (lf 90067113590792198824411146) (lf 1116992771199516696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 9298023804341949300790) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 1004418177570586674) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 10939105304) (lf 6789167522324991524902) (lf 1187983)) (node (lf 31339638579237) (lf 900825489059872796) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1135019264605585484) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 909835989198389318) (lf 16711884985) (lf 16711884985))) (node (node (lf 84628054252200188107210760) (lf 12080144436) (lf 7969822200036403380274) (lf 84628054252200188107210760)) (node (lf 94300641436780481776877592) (lf 131954818023464) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 68725718491165) (lf 990896930509520904) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 7748371176069194350600) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 9664004112) (lf 118754235842620) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 14630469676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 945860936114782244) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 7748371182666264117268) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 7969795161945964691476) (lf 1335429)) (node (lf 24741763391493) (lf 85764591550488) (lf 990907373722501202) (lf 24741763391493)) (node (lf 12027736550504854511682) (lf 900819993112264756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 122606687060006) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171595) (lf 3309933) (lf 8117369123332002562084) (lf 1171595)) (node (lf 25841409253391) (lf 1135019264605519896) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214727) (lf 13423296570) (lf 5302214727) (lf 5302214727)) (node (lf 16846315731) (lf 972882535221231672) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 1062940778772791334) (lf 1220629)) (node (lf 828761849185206420) (lf 9298275991627431346204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603545) (lf 1135039055815114836) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727732019261) (lf 122609103339594) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 109964250579008) (lf 101159633649720) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 11677319212) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 105013293056020) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 8707628889501600137224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 945837291111677972) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 327704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 963880283500363828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623227781164) (lf 1062954526560845862) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 85771571773572) (lf 3187075) (lf 972867685371576356) (lf 85771571773572)) (node (lf 16107700398) (lf 864776894657396764) (lf 16107700398) (lf 16107700398)) (node (lf 184723188580368) (lf 9150503900445091135552) (lf 184723188580368) (lf 184723188580368)) (node (lf 2023543) (lf 118760074313788) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 136352529055784) (lf 828755793951522858) (lf 98966046916740)) (node (lf 135801968320663) (lf 837768490630152232) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 12818571332) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910172) (lf 1062972122102333528) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489084564) (lf 1638595) (lf 8707773031077955321912) (lf 990879889489084564)) (node (lf 35738221977645) (lf 918836583665713196) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925351) (lf 105013293416468) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 74771354583048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 8707836061681529323540) (lf 10134560903)) (node (lf 57727112241161) (lf 109963242799128) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385855918146) (lf 7084387493895012302902) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960527) (lf 1062954526829281322) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745239183) (lf 89619861667856) (lf 909817291662245924) (lf 11745239183)) (node (lf 100617462112403) (lf 98966515908636) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076883) (lf 1638484) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621024345) (lf 122609640030276) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 18143619751945) (lf 878301994572759086) (lf 1062942977796112426) (lf 18143619751945)) (node (lf 66524279136281) (lf 12482723880) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 122604673794056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 7748299118475156291592) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 14631329882) (lf 6979878972) (lf 1564833)) (node (lf 532543) (lf 136352864600108) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 105014366797860) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 945830695518486536) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 765702100633337892) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 1116994970222805016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996997) (lf 8043699250522946633782) (lf 5167996997) (lf 5167996997)) (node (lf 8657969261) (lf 990896933328093234) (lf 8657969261) (lf 8657969261))) (node (node (lf 10805715081) (lf 107215269134360) (lf 8707628905994274553894) (lf 10805715081)) (node (lf 29140480991253) (lf 109961632448540) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 136353133035596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 972886383981690950) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378251) (lf 837769597188259894) (lf 972875381952970802) (lf 1946378251)) (node (lf 136901614297269) (lf 1080976068271767592) (lf 136901614297269) (lf 136901614297269)) (node (lf 105181121517887267174711324) (lf 1062954524547579912) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249050817) (lf 8707601867903835865096) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346521) (lf 810727103401459728) (lf 129749620686908) (lf 4362346521)) (node (lf 1153027620231119008) (lf 1135043453861691436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 990896932388569124) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 8707601874500905631764) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 828743699323617300) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 109961631989784) (lf 1062968266563846232) (lf 88255274414894044026257412)) (node (lf 118211393167559) (lf 7084387492795500675124) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1004411579695415334) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3408241) (lf 828752495953510436) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 131948912214040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 113262180548666) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712097973) (lf 105015709335608) (lf 16712097973) (lf 16712097973))) (node (node (lf 46732801187861) (lf 100066497314856) (lf 891803992664358950) (lf 46732801187861)) (node (lf 65424633258023) (lf 105557411594280) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900403601495457816) (lf 136353804124246) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 14020102025499227553852) (lf 1004421478253002834) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 51131384569877) (lf 13087801408) (lf 972878680487854136) (lf 51131384569877)) (node (lf 1126004372998013082) (lf 98961684070444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 81370236354580) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 7969795155348894924808) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 1062930883168141332) (lf 10000343173)) (node (lf 127005338427527) (lf 98959536521240) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490503816) (lf 8043699249423435006004) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091621) (lf 105014769451050) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112160656146564) (lf 3416479) (lf 909817289648930852) (lf 112160656146564)) (node (lf 16107700368) (lf 1134992876326158364) (lf 16107700368) (lf 16107700368)) (node (lf 50033618231379) (lf 1116998268757901376) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 122610311200828) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 102265520603180) (lf 828755796904312874) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 927840484519739432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 860268901815189512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056863) (lf 1062970465587028060) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 136352865214584) (lf 8707809059874974351416) (lf 778273)) (node (lf 68723839311917) (lf 1080966172666970156) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 1062930883168428052) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 990866690986704904) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 6567788577942053109796) (lf 13355835527)) (node (lf 57728185999369) (lf 1080962874132037656) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509478091) (lf 8855274924974350483510) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 122607492366386) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 945846088681275428) (lf 11745222791)) (node (lf 102816619585683) (lf 7527091322972686172188) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1080983770759037018) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543862660726840) (lf 120952655151172) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48932092846101) (lf 13087653934) (lf 8707809052178392956970) (lf 48932092846101)) (node (lf 31339638497305) (lf 12885426216) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398294605) (lf 891817738707189768) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 6125057697579801018376) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 16912769148) (lf 1062958370958917692) (lf 1564827)) (node (lf 1581247) (lf 1135019264605519916) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 90166329376804) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 990866691792273416) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 7748398213060121411620) (lf 110510650499207)) (node (lf 1053944579064422562) (lf 1116998268757737496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710789) (lf 1116992771199762486) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 1062954527366152242) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422773267) (lf 136352529055768) (lf 7969795171841569341478) (lf 3422773267)) (node (lf 33538661720085) (lf 1135017067730141212) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 117661569302606) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 108864469794886) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 963877534855512118) (lf 972875381953036338) (lf 6107127819)) (node (lf 1116998273120780468) (lf 13825065000) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103053766813) (lf 738671709124853780) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 747672308961034248) (lf 3162371) (lf 3162371))) (node (node (lf 12953329809) (lf 105562780467216) (lf 972892974139195460) (lf 12953329809)) (node (lf 680003) (lf 810743596075876398) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 90166933577764) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 8117315071340380995604) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 7969759133148945661972) (lf 90119)) (node (lf 417827) (lf 9664364560) (lf 1062968266563715140) (lf 417827)) (node (lf 11953868503918561476612) (lf 13423198254) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742763) (lf 860280998456541222) (lf 7315742763) (lf 7315742763))) (node (node (lf 109960357789828) (lf 3178857) (lf 6789203550022498926628) (lf 109960357789828)) (node (lf 59926403964965) (lf 131954818023448) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 900825491073138746) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 122607895085112) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 7969822193439333613606) (lf 14161191059)) (node (lf 12416622771) (lf 1080949679992766492) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571270) (lf 14362001492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 1004418179181199434) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 945853785262669874) (lf 12550643867)) (node (lf 33539064487979) (lf 16107044904) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763637916) (lf 1004396185324437524) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3285391) (lf 8707610875103090622472) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3326269) (lf 7969822183543728963604) (lf 1335443)) (node (lf 1368103) (lf 2953117720) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 7527136372163099492404) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722466349) (lf 972882534013272102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537279627) (lf 3539313) (lf 8117396144929766834212) (lf 10537279627)) (node (lf 16040452263) (lf 1135026961187029016) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 136351925076026) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980418741) (lf 6375899196) (lf 16980418741) (lf 16980418741))) (node (node (lf 83418980840616371454885892) (lf 13422321704) (lf 945847188192903206) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 360488) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776150) (lf 136355548954736) (lf 16644776150) (lf 16644776150)) (node (lf 16980599021) (lf 1062964968028889170) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164998020038606868) (lf 113263121031246) (lf 945857082321043512) (lf 10478164998020038606868)) (node (lf 68723839311931) (lf 837769590141796396) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 1004413777510744084) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 7305739390291907379208) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1062930883168206868) (lf 1105927)) (node (lf 1035927981061849222) (lf 360472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 12080283700) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 909832139498405930) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239499) (lf 3383707) (lf 1062939679261229092) (lf 3154239499)) (node (lf 63225878470707) (lf 85767544471580) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 136352327729216) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 108864469516356) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 117658683621420) (lf 990885382684377130) (lf 12282159239)) (node (lf 31339772813337) (lf 109963377033256) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 860280996443275272) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 6051198663690790535176) (lf 2105595) (lf 2105595))) (node (node (lf 778263) (lf 117660831105108) (lf 8707854095871248138296) (lf 778263)) (node (lf 68723570745373) (lf 12885426220) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 765702102982148132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 972852292208853000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3539287) (lf 7453232293481722200100) (lf 1122313)) (node (lf 25841543503883) (lf 109963377033240) (lf 25841543503883) (lf 25841543503883)) (node (lf 120410416439435) (lf 864791189650931766) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 909832140035276850) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 1134996725959720976) (lf 990882084955062308) (lf 2214731785)) (node (lf 8929061901273685835922) (lf 102265050841116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 981896874993287244) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775325369) (lf 129755190755396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054144109948558278664) (lf 981883685752750132) (lf 1062942977796407338) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 13422460968) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556749) (lf 1004418174752014344) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 738665110243147784) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 9297861653864642740240) (lf 115455700910140) (lf 1564815)) (node (lf 11806208975238779568160) (lf 136347495596076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 909832139095752740) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 6789140490831622602772) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 801722101559345172) (lf 1106053)) (node (lf 1466531) (lf 131951059927056) (lf 8117540285406610391122) (lf 1466531)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 3539307) (lf 7453286336677250744356) (lf 2885902347)) (node (lf 1351139265865949226) (lf 13690830872) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 15906611405) (lf 9150449853951027707962) (lf 15906611405) (lf 15906611405)) (node (lf 1990835) (lf 1004413779926663224) (lf 1990835) (lf 1990835))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 91264028999718) (lf 14161240211)) (node (lf 12416622757) (lf 136349911810076) (lf 12416622757) (lf 12416622757)) (node (lf 9076798001593970114710) (lf 16107044948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 1004423676739420234) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 13087752250) (lf 990889781536456754) (lf 12550627467)) (node (lf 102816351084699) (lf 1135043453861691432) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 828743701672427540) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 7453250292487068925960) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 81368424349716) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 13422100504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 9298023803242437673012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016382146554406048989228) (lf 105014501376038) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758505093) (lf 3449251) (lf 891802890870947876) (lf 13758505093)) (node (lf 16174669969) (lf 85764860084252) (lf 16174669969) (lf 16174669969)) (node (lf 7583948817) (lf 1117002671636545600) (lf 7583948817) (lf 7583948817)) (node (lf 136355684057268) (lf 122609103093820) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 810733704834072708) (lf 1335336) (lf 990883184466690086) (lf 810733704834072708)) (node (lf 100617327796375) (lf 109962840096808) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 105014769737770) (lf 1794139) (lf 1794139)) (node (lf 17249050845) (lf 122610042863704) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813397) (lf 117661167542358) (lf 1062950674377506872) (lf 10805813397)) (node (lf 33539064438813) (lf 1116992771199516716) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 8117396129536604045320) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 8707809040083765051412) (lf 4764803079)) (node (lf 57727112241189) (lf 819754091852234776) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 131953475846196) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399366860) (lf 990896932791222314) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5301985295) (lf 3506559) (lf 8707755005684329529380) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 6862999529118679597084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 1080976074177642572) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 111057050353732) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 131952334995500) (lf 972870983906525226) (lf 13745439023113)) (node (lf 66524816023607) (lf 864793387331960872) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 860288693024784392) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 6789068426640514777096) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 14362632278) (lf 115454224400444) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 13422460972) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258149) (lf 860288694903832612) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 8707773004689676255240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 747687705076613156) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 864793387331960856) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058123378647646346) (lf 963880283634581558) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211049) (lf 972882534818578482) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956873) (lf 13086588952) (lf 765703200144965670) (lf 9731956873)) (node (lf 31339638579221) (lf 105563585773596) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 117661435084876) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956054201) (lf 1004413780866187334) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107194376) (lf 13087703092) (lf 8117396152626348228658) (lf 84628054252200188107194376)) (node (lf 94300641405253634983526424) (lf 136352864600104) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12839492372788973043788) (lf 1004423672310235144) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8657969217) (lf 7969732104954111623176) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 109960826814480) (lf 1062968266563715132) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 16107044908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1004418176631062564) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 7969732111551181389844) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 8117369114535909539860) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 85764859985944) (lf 1062964968028962898) (lf 88255274414894044227608610)) (node (lf 12027664488512300269574) (lf 819754093865517108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 105014501081126) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269899) (lf 3342701) (lf 801730900605157412) (lf 1269899)) (node (lf 61026049810471) (lf 13825064984) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449731143) (lf 1135017069743407162) (lf 7449731143) (lf 7449731143)) (node (lf 16846315699) (lf 1004421476508172344) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 1116982328255512604) (lf 909818389160558630) (lf 29139004497941)) (node (lf 1499191) (lf 98959536521256) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 119861129461846) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889492541) (lf 1062960569982378058) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1286173) (lf 927847087293972544) (lf 891813885987225656) (lf 1286173)) (node (lf 855786745484361882) (lf 819754091852234796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 81370236289044) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 801715504489578504) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 972858889278554132) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 131948911853592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 13423247412) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 1062972118746890278) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918820095555354756) (lf 3219847) (lf 990882084149493796) (lf 918820095555354756)) (node (lf 16107552912) (lf 109961632088092) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052682756112) (lf 9298077853035035983936) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8121147479) (lf 122610042732604) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733704834072708) (lf 138549404860456) (lf 828755794488393770) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 864790088797028392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 122608834625599) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 120959097700444) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 131954818441328) (lf 7969939296925250109496) (lf 270363)) (node (lf 35738221977629) (lf 102260219002924) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 81370840555540) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 891787497708158984) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 990873288862040084) (lf 11208302727)) (node (lf 31338833158153) (lf 918833285130780696) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291179273090748661770) (lf 7527109351664846848054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 860288695843356722) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 89619861700624) (lf 8707773020082839044132) (lf 13892722831)) (node (lf 133602945179827) (lf 8855247889082935050268) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 14362935382) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 118753631862852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31338296188949) (lf 878304193596047406) (lf 8707755008982864412714) (lf 31338296188949)) (node (lf 35737953542185) (lf 109964048203816) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029609626) (lf 105012487815176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 7969660047360073564168) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 16107462768) (lf 129749620391996) (lf 1826977)) (node (lf 516155) (lf 138551887888428) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 90166329311268) (lf 1941733) (lf 1941733)) (node (lf 3211559) (lf 8117540244724680163336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 765702101170208804) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 109964048203800) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755211) (lf 112162400469046) (lf 6241755211) (lf 6241755211)) (node (lf 8657969257) (lf 1004423675128807474) (lf 8657969257) (lf 8657969257))) (node (node (lf 1204243) (lf 13423370264) (lf 6789203551122010554406) (lf 1204243)) (node (lf 33538930286629) (lf 13423050780) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 138552156323916) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 1004421477447696454) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 990889780730888242) (lf 3959660571)) (node (lf 136902151184567) (lf 1117004865827602472) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492372788570325020) (lf 1062924286098661384) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 17249018097) (lf 6272640657369000624136) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 98965710602256) (lf 972888576092618820) (lf 4362346513)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 990882084351082532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 6789149498030877360148) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 828743699860488212) (lf 1597575)) (node (lf 98967120789636) (lf 10469212184) (lf 98967120789636) (lf 98967120789636)) (node (lf 127007486189767) (lf 900822192135553076) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 909832139229970470) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3441009) (lf 7305739405685070168100) (lf 13624270987)) (node (lf 11745452199) (lf 136347495596056) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 12482936890) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980533429) (lf 122607895380024) (lf 16980533429) (lf 16980533429))) (node (node (lf 83417800140907063963435012) (lf 107214597963816) (lf 8707755006783841157158) (lf 83417800140907063963435012)) (node (lf 93694038668630720082395158) (lf 13422133288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248486494232) (lf 138552827412566) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 14020102025499227422780) (lf 1004423677276291154) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10478020867438799962132) (lf 1080969474624847936) (lf 990893079265771576) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 963869282075574316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 122605479165972) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 8117369107938839773192) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 945837291111743508) (lf 11074084997)) (node (lf 127005875298439) (lf 100059182366744) (lf 127005875298439) (lf 127005875298439)) (node (lf 118760746303624) (lf 112162266251316) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057823949) (lf 93464864194602) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112160656195716) (lf 3441021) (lf 945846087204765732) (lf 112160656195716)) (node (lf 1466419) (lf 810733698323677212) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 1135012667535818816) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 12818645052) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 102259078152236) (lf 8707691958588081111082) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 98961684070440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1004384089891045384) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 1062972122370768988) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 13691543628) (lf 8117540271112959230008) (lf 221207)) (node (lf 68723839311901) (lf 109964048203820) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1062972117538930708) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 74773770502152) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 6789149506826970382372) (lf 11208417415)) (node (lf 10920940896786378440740) (lf 1116991671687872536) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 113813212455051) (lf 9150422830154240180278) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194287) (lf 105015306387506) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 8707809048879858073636) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 9150404801462079504412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 16107765872) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 122610311200836) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31338296188937) (lf 819754099167117364) (lf 8117540263416377835562) (lf 31338296188937)) (node (lf 66524279119913) (lf 1116998268757737512) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 1004411577682149384) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 6272631650169745866760) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 16913031292) (lf 972888576092618812) (lf 1826971)) (node (lf 1564859) (lf 13825065004) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 122606552907812) (lf 7449944167) (lf 7449944167)) (node (lf 3457321) (lf 1062924286098735112) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110510650499205) (lf 3162467) (lf 7969759141945038684196) (lf 110510650499205)) (node (lf 1053937981793255562) (lf 1135012667535654936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 1135007169977679926) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663541484) (lf 1062972119552196658) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 89620666974236) (lf 8117369124431514189862) (lf 5570453523)) (node (lf 11363464596172608782356) (lf 112160655638556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441649815) (lf 119860592590926) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 122608834904134) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 990889780730953778) (lf 6107389979)) (node (lf 136351858475188) (lf 688168) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053652125) (lf 1004392886789505044) (lf 139103053652125) (lf 139103053652125)) (node (lf 3187075) (lf 747672309497905160) (lf 3187075) (lf 3187075))) (node (node (lf 105563922071696) (lf 109960827142160) (lf 990907372917112900) (lf 105563922071696)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044840) (lf 122606553202724) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 747678908983590932) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p36533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f72432c87d10c9202e457880aa63b0a8404e827ea63718dc31e85c6a633064409c531780c617c421a5315841e1c1437f82e6a627037406c802a88170fdc2055311802e16c4110530f8b72007c94b52dfa61e4b7c517834d168d4b7e1b192dea61f29dc631835116ad133e20184ce8f7b20dc3de530d82fe1bf425e8538a6171c141cc530984f20e62983d2e5217e3fac26e90c2a60b144c5c15007a40a046480a9037070e401a97fc209053e4a5c00c827aa40b14642898aa2a0a7481482984e72431248e32d86590b8d22b645788ac91eb23d44918a2d069e28aa491c36706aa2d1247ac36906a60d9453248eb91ea23ac1b3892291eb0da41b288f4a5fb015c01e808093430fdc01b8125257a102a267c699099d24d697f92fc899f044426748fd926a26841b188fca6070104045439b87be0e6a980c03f00ae020297fd2ff06c60d345a652ff96be0d4463552fd94da28e41a58a7ca447488c25e8d1ca5f7041c26852f9802e007c04052f78036020297ac5950a4d4bce02b8246a5e3164c2ca84caa5df17bc2f58762859f081c16752ed89b2137c7e352eb8806041c26752e98e0a0e6a973d2e71fa613647eb52e789c613747e852e5a5ca3fb426d8ff0a5cb139c26f90daa50b1dcc94252e38eea0fd2970c403099d4b7e533834b14ed4b762ec8220a5b7178c02785fd00ee4b66445879590f61e5296bc03d010d4b56061829c873b0f7c1ce52d387be1c141ce52d18c3a029414042258412176c1858224a59f080c0268236a59b17342fe52cb8cce198c2e3451d89d61472203c3f7080d48d628b8ce0985b17342054c1b9f12400c0ad913a94bf48d452f8c2d18260d9c60d4c2d869a0d546164a5fa46a297c527834f14a54b263a887470de14b1e3b3871ea58b0f7c345868f07314b0e102809104e54afe10492bea5831744206484190f621023d2c87b0f494afe0218224a57b210c3d3c8290f4d48de2f89236a5771d5c3a9823d05514ae63ba8734a56f194c1ed80c30535227645d88bd11394ad63b483ea8627102431185fa844708241898222a5670fdc24185d108114ac694c87710ec54abe1ff85970b2a10d2956c09104e11fe645a87f8a5574aac312862719ed4aae5ed862317e5088e0228222a553171c34d8644a54f0444269432187b20c82039c033081201cc3c9c79310754a960198408a5470ffc02e80e1086909161058063054e0912950c325246d11ae04d846aa53f06240c2846aa53b1654327802b030607aa94dc82b0fe3231c3f847b5917a1ed294cc7010dfe171a05fc6150cd502ee05d8011017d4a5e1058244a52b026c2365237841648da949c7030afa1cd2948c65304520a72252c59701c21292947c09b08dd4a360218220a5170f641148653053a0714191528980824924015528787be1c34942c6590ec54a0e2c983df0e1e1d8a940c69902220b8a93fc6890b8e1b04357527d8b9e086a93dc5e700a2106a93cc24d043249de03a92758f961e4e45b87928eff1dfc8e0527381e2020210fc043043d49c63828762a4df49843e6489384b608623c2c83d0ce61e14449862ea4db211441c526b807603c405c5269816a06ac0d781eaa4cf10243199265907a4986454889290bf19b415b47e38b6616b413f478b8ce617ea3bfc5d7238649943bf85db214a46a401c82010b9216cc2d885ab1d2a3a5c3c5821d0432093c12d91071f5a015c1238245054a217c81382f522da0cbc01d802b021a1f8c0f5485f8b6616c401e802b24921f8e07a80808f17176c85285d723860a2c8ce477f8bb642948d4803907ee175c8e185c924ce10242ed90a50bae470c930808d003246a401c82010b9216cc2d5883910821dfc3c587e30fa208641279107048a0a7c149885f2275499e23e809b236549963e8878b1082176c85291a900720fdc2e484830811498e367814b0675213642688b51071498614380992275497e367814b0a1549763e787a391321e8a92dc13f0d6e05b436f92578f6221f4458463587b204f435c83230dbe202446388aa82731c0c2aa41338272004c099408b813202d2044c08b001e0222318c40124ad166e31a859b0c614966924812ea4af1874052846ca4ab1c341cc525381320a7c13f5249820604040f547d5a4921f52252c669094949462cb8669095142061449080a0f741ec14490b0a45b083c186922c8fb7165c252478f8f1e1f6a927c29f056d493645a884c908b1dfc422524b908a492645a8886a48f22d43f15245908e213a42fc60704e1205e3c788168f0f1e1c42f48898bc610623c1c78311111ffe3c387fe908f1e0c42347d7916e1f5a921c209043d49060828136a47f1dac36d4221841208823fec8b50fa91f963fe88a90fc948f610482248f3b228c3ce464f828a0524015464b8c9e16b4325523b828e050c01552398e0606242aa523780c6091a359c59308b612920e4c1c903821be41c687211032231c45c43ed87aa0fb2356c6b30b5e1ab291ad235246e0d841a48a64a46f48d4635834714f948d61ad834306b229b2919d233076a0e845dd5233991a0ea45e352318752322a917d22f09aa13848d3522fa352136c8db522d820a1a3c171522b830a0624237421984020862914c74f0e8e061c1cd5227a34219cc8d1522589563342911cd230a26345a910c041026d413626b84e12099487e1fb84e5080d) (ReplayFast.packedGroup 6 0x155c40dc1db0fb51ef63de81a48fe7206c3f953ad8f5a1e6a9d5c7bd0e3d4ea602080b48a7305e429c53a783b6155a9d2c7890fd14e8e2fe93a18f0620ea9cfc0d70cba1074253539da6a60fba9cdd24902694db61ef936ca73300f4934802aa72f49a404053958c3a1f6a999c70326654e4e21084a2a7233f0488a824d21754e3e320867ea71b16b42de86aea68f09fc13d861d268d4e2e21084a6a713107421c53878e6a1d4c33f5385897a14da9c1c3ed034a4e063dd8832857719b415d537fa6ae102a9bec0ad25394dee0c1818500554de609e816ca6ef06d49bac68d25d54dce0c392d2a6e31d243a88734a6df1b1c3b1536d8e120e6c349c6930ec54dae32b829a808b011491e53698bfa4d9e3c187caa6cb05dc1d281a4a67b0efc99e536382ee1be41c653618c2609f29afc76907da1c849aec88f10594d6e0c4933291231e0c448535984364d5e3e988428a771bf4223853aa6ab0fac9a9d2a502d94d4691d833ca69f1c3c2ac534d823205a29a5c5890aad4d2602080b6a68f064c2ab47bd8f7a230a9a2c17f0dfa0e329a1c41f0b8d4d0602b9296a67f04fc0b6533d8ed20fb299dc5d9257d4ce60c48556a66f17c4219533582f2159437b853aa667116c2ab533188b612920e4c6f90e42072445c87f105354cbe22d932d83261c3c2ab532b883a128a994c11903454c9e3b783eca63b197c33f530d8fde20c2984c4a5056d4b5601f923ca583035c35952b582ee0692956c09b0179229e41a88a6a5531df441c52a58f6220ca942c65705391e1e3c3883ea4fb1bdc29c5279827e05a2934c05300aa07aa933c1cd1101496e32e84a6a4a700ec05a92238032020290fc65d0cfd30b620e850c926b00fc92148fd82221a6417243138b960c4a475c04124d123462eb92a8919f0fdc93348cda40a488a039c3f700e5232e01892789193145c92d463586aa18d2463c58d261923161f19308917b00cc61648bb8e024a1245bc8eb11f922d61ed92d4915f23d449a48a987aa4ad2451c3f7258122861fb92a491131824956487d87f2222243dc20124f921ce1069252859b081c16643ef87aa0fba14dc3db053509be102826e84e708141394275840a09d2138c20504e110561fc841488370fe420d432387b20c8a11ac203046908c610182308467080c119422f840608ba11bc203046d0a761ed829c88af0fec22b431f87b20c7a14cc3db0531086e100821a842f080410b426d840a09b210ec20104390b4610382d087d70f541f543e987aa0fa21f3c3d507cd10261fb8408906f00dc90f440587ee1012206c3f70819130e1fe84c2882f0fe420b441987f2106229dc58d0a7514de2c685368f6720dc3d94093906e024a41ac8371069204641b8810900f20dc40347e1906e1f820e6c87d03991eee43e87ba905321f4439479f90fa1e7a3d8c87d0f610036414800c904f20a441347d390521f4a3cbc8290f2d200e41488028f1321ec3c4478d91461e3244cc8a311411fde45187f68fdf228c3f747df91461f7a402c8af1009218e4578862911f22f445d486d917a21b240dc8bd10351fb645e87ec8f8f231c3e34799918e1e62430c8c710c1206646388189013231c40441819132060243cc89910f121ae44c886a904b226441248159132205243bc8a910ed215e454885690a322a44284869916e21a242ac8b710a9204e45b88128f8b22d43e2477d916a1df242dc8b510b51d164668744910b23443a2488391921d12440c8cf0e8921fe46587448f8f23143a2460b911e182a2d4c8810b511f1643f85a88f8722142d447c1910616a20e6c7c503991efe3e181cc8f671f1c0e6479b8f8207323ccc7bf039906063d9818081271e6c049478d8f32024a006c78d00191e263c4800c8f031e04006477d8efa00321c5c3d707150e361eb838c8a7b163429e45398b1a14e2279c58f09e513c62c784f089eb163c27a445987f6116222ac3fb08a913161fe84c4a09b13948265319841a4c72985c59326314bee1ef930a8273164c09c52e387ba4b8a979c20b25e54ba61ef92e8a587100c97d52a18be24a8210fc209043d4aee30492c281bb037495d529f88024a7a235c40108d54a9e34c92a6a51f1004947529588024a5293dc3f924f549561ef9254a47315f491c42a987c60aa2254c597095109ee106827a84ff083413f427d841a09f22a8c5930aa111c6200847088d3100423444a38b2e128a250c5970941129e2cb84a686730f8419c433d87c20cf219fc3e1067d132e20184ca873f0f7c1cf439987be0e621cbc3df072d091e10582468487082c121424984160922140c20d05010b7e10782de85c7083c17144d38806134a266c40309990906105824088670ffc219450f8b2a143a286c5950a19142e2ca850a866f0f8419b433b87c20cea173c20f05cd0b8610782e085cb083c1724283841a0a0a21ac3ff086910c61ff8430885b0ffc216442f87fe10ba236c40108d911be200846e89a3100c26845078b2a141a284c5950a110fd61ee83f48d67197435945598b2615622aac5930aa9154e2c985528aaf164c2ab522b880248aa98bc3ff262d4c962ec928ca5e3100c97852d1841a4b42111c5db0445497e2ca925ea503083c940526387c2498a3d6c8af0f5907060f780e90382067a991d237087d09162f88244a643049c95e840aa63f16dc35547dd915e)) (q (ReplayFast.packedGroup 6 0xa0c6e286070592379c236849310fa211442388390b52228434394511bd90b2630383f7040e0f7c1f0847d0122102441c87c50efa0b2c1648c56999f385c6678ec71bc23c0401c943d1dda11f420488430fa621ec1788eaaa87b00e470b94291c8a0a1ca238218999f019c70b87610e9e50f46ed8e010cfe10f43398483199d51461f083e3090e37d429f809b09a211bc00d944f8b6a0922a26c033288f1f4442092b2a87b178c0278031287a511ca25c7c90fa21f2c42287950f06512643e8075095e17eaa23c87b288b0bc4752543da88650f445054438062178c02783e307ba210c41d87970f060aee03a82bb0bf550f62418031009e50f4422887d28821f443ca84ad00e9510643d82f11d8550f601885e3009e0f841ee87910f92221c03b887b0bfa0ba41b086d306fa3a82a14c3df07c618740528282a84f16ac121540d88f218baa05d3670bf54da630387c49c5f38bc677525d8f4a049a71ac60908ad38be67a8517151d38ae2e7936910f5389e93a82188f03211c3c04e238d0e1f1270fccd1095a280270bc3e107c617c403182489c2700d417d815924b937062da801904913606308928e8197032c70b4cbf8106006405b4bf787c60f7415940cb819638ac2408e128197509c6e08bf705d232fc70b85d5007208743e888410812385c71180cb1b0211d470f804103664ab2711ce1708e6384e65f94271b822fdc1748e0f8baa382e01c821d1c0f1f44696c841081132f62f18414994314fc9474c018122182422c40cb8196300471384e51c2d300660083e107ba1bb41c04c0181960454a138bf71c2e137c711943b0629032ea1e8cbd17ee0ba4a138dc1006a1f443d281272816300471a8e070f9a498465f80cb1c260efc31984831c2d3006a138dc1006a50f45fb82e9180238ac65e87d10f4a049c06583df0e66384c1d283bf19413006a1e94271b8200d45fb82e9197a30043e84cbda84e370401a8cbd0b9e38ba65ed4271b822fdc1748cbf043930063d28c008197032c7094c01997a049a065c0cb281a382a065d43b1c4634b4a138dc11c5e173c5fb82e9197e300401a821d0fa21e94a1e80cb1c1e049a065d4271b8238bc2e78bf705d232fc6008035043a1f441d980cb1c1f137c70b4d2d87be509c6e08e2f17ee0c1c7078259285130066c08bf71a5a0c14705940d1c2529361f083e307ba30041aa8a4ca8530f745a74d2d9c1e509c6e08e2f04b232fc1ee8b1c997f50a47094cbd833a384a4ccc4830c65032e3d2943d284e370401a820117ee0ba469683df07a60f841f183dd024a049c0f68cbf1916301463389990d4605dc09e8cbd27c2203c0e680cb018e1e22a1fc68d0d5150f607d80f91c46382ca1dc3df07c250e6088869905cd508e30886449c0f181ca118e06a81b50a4a0654378006001413987e505a150a6a138dc105160a14a14540d87be0f745d89431281950d62ed8220a86703c4159543187be0f8ca07542f84fa09ec2d68011044150b65e48ba906a62c72a15cbc9069a2ebaa14ce35284a381aa13c7610e9e0f8c1ee82b5264a19faa12c3df07c64d82a11c3df07c6180c3028283014a387aa10c3e107ba507e376837ca83b06cc910541b8e661ab2a0cc68d0e661ac292ec12524ba21eaa0bc5e3009e106aa0ac035024a497410d54138bc64b32a08c68701fe130aa02c1070269500e1f083dd182a29541a68c2497ef2fdca008e0a97ef087c6e083e107ba500c1f083e3280a2fdc1ef8c11172e0994703940f813209eaa06c3871c0d48f6009923ca81738bc2e68e16a80b0f841ee837b28090aee07282baa80b50141ee94091c1d2cfe59f834b18515026a04834b06a2294aa04ca29069a2cdaa03c3e107ba0deaa02d4011c160f841ee94051b82500e1769402a80b500470583e107ba088c6c082ef28070dec707540187be0f849ffc68f05c14ff61f083e300ae09029f5c51727d54fee1eb86f90f8d4fe666f8cd1095e28029fbd35704311a4e34b86928e431be439053f583b215629a1c7db094e11949a153f380ee49d410d53f183261c3c2aa40d181a2034c015438b82ee1be41c553ef8d9a0cfa9f6c6bd02820c8a9b1c3c704ca4d8a9f5c13f0d6e13ca9f4c5d508154f9e085802aa7cb48ec01582d506754a2604c820d25114f7e7d9815b20594aae9ef92ab17dd4f8e2b285611a254f861aa813d0d720c8a9efd2ab1a5218a467953dd8a2e146468346358bea18d29edca85246b48d466b53d98c4a1c929ebc14b0a1d4f5635b86da8217043c08581eaa7a717d482953d187be061c0f5538b81be19749c553cf830e0e729e6c18908c2155a9cac27f0cc24e529dbcd27142212bc68153a38cd20384253534582824eda993c3a304ca4d12986c09905351fbe9d184088fd74c34147429b8c2609fa0ddc6530746099414787eb0fde1fc4418829b03764c9a39dc26507460a3c3f587ef0fe220c414d873b07d94f269e48a10a797061c97453c99a4e12c467a53c78d1e1aba9e2c82b07dd4ed69da8193268e0e729e1c1db26320e729e0c03b01692216442818d05bd4efe2eb86aaa77b013411a4885a502221417053bb8dee1c82442c6970aa9201e40388c29023052c28647f3902222120e4c26503910e3613292b70fe60e329dcc18703694ede35e8320a76b118c0c88556a767116c9d753b1a75a05b29d7c7470e96) (q (ReplayFast.packedGroup 6 0x3682755c21b1d331f2c3c192cc9b43032c70b8ec70bc636843e587830bf6398e336864a9b430f841f1821b0062355c3268057289d0e260658093058a3ad46d08389111a1f4c10d821700725094711ce41050a3a926d0c3e107ba096412d93fd0702353a1c4c0cb1c2e0e2476385e31b4217ea6f0d3fd019536860658093058a3ad42eb866d0c3e333c34f87331d4a192470b8ec707f208043ab83df03ba0f841f185b50c22184c1248ecd0aae3904023801b00ae024414284d105ce355c10b8ed31cbe00c43e480ff0ef9333e2eb86a90b7a1912305c0310b510e2606580930c3e0b1475a8e170072086c3e887cf108220942058409199e509472283891b420c343058e631d563be41c382850ad2159c1e743898bae137c2738ef11df21a341c44ccf8bc6333c2fd4d6d8b5616d43244ccf81960b1475a80930bc600e410d87d1108210243ca87c9108a333c9fe860b090235b2667c04f00ea12bc20c46fba4ae05a2049c2c50c3e376c75a809304d514a621e85288cab184494a460b8bae0f841f1873328a21aa2229c5d707131ccc354426b87c20f7445783811b9d024e70b8de11bf60f841f1809327fa350412082430592006400d85b50b6e372c1ef83e305063714103804f0bc60fdc1358839108a106420d849309d211b49708de71bda1824711426b87ee22f418886ed1af613946f840938da6385c6f08dfb0c42373c34e8ccf0bc60fdc019804f04ba4b6ca098159110e222c6bd88450ff21e541868419083601d46e58dd5018a13a410392eb1bda1a1c07f87c505a21df432a826b08a61bec1c480930c15187e162861f1d6a376c74c8e171e424ff4a2f86ed1a8235ec6f8843f02b62952790c2c50c3e3ad470b93fd1b9e10f4a014ef5a8122cca74cc3e107ba297c1be8dce9d1300e4a26821a94a3013c03b461f858a3ad470b946114a200d41628eb51c2e0fdc30f8e991dfa3c8412d821b0fa2210445e942509ca139c7228ef51df24fcc7444f219c2e511a74cc61f1d3250f4a324e9981f2013c74c8c1f1d3a3c844d084e509ce3cb479b93f38dda506a790c3e107ba056c1be86ed1e59307e01a815904ae4fca528c2c51d6a385ca31861f28a6019c60f8e991b6a3c84a108e9d14a250947294f2183c61d74286843f1e5a30d427593751e4129465288ebe9d3300e41fb85d707c20f7412d94450436510c39987cb117a1e0ca0986d306fa1abc52f868d1d32136c7484c1f80ce187c2eb8eb51c2e0f7c77e825b284a391474483412842516ca2b843f183d3a2670b8e891d5629461ef83e107ba0e1c60e8c11069a2942a29ce1728ca514ca235465a7fa35c2a29d463287b187c70b83df07c20f8ca1e825928a6090412193fd1a9e00642da9421050610fc6a38c1f870e307aa1ed43d00720fdc2eb82010eae07741f083e304361f243e887cb108a21043c1840928261b4c35686af0e6616dc34085bd0d1a09243e28555008e006402b841908de11246b054639c2e51867638ee10b52178c1f083dd04b600c410d87cb0f0617f43698a5f06fa3a12a22c5e30bae096c10d87cb0f0617ec2fe866d0da61914776c5bd0d553ad61748eed1d6a376ca228e5e9d6b3ad41748eed1b9651746e7945f1af60bcc6ea545f8bae385c6f093fd1a82013c0198dfb0bc6078c3ae94210a1a37c4a2d87331bea13842058839108a106c27593751bd951761758dd49d6b0ba430f82f105da514c2eb94571d69516e1f083e328a21ac2a2cc00f003604d275ac0391c2e3afc7558e8128423ad49fe8d532886102c26b86b10d1a3ac2a2bc0391c2e1ccc75f8eab1d023ae4a108eb509c2102ca219455a7fa354aa29d3fd1d7e096c6a9461f9dda385c30f8e7928a6096c9fe8d4aa8a7515401c945304315156a128e39050a396aa29c5d70fa21f2c42087830816504c36986af0d5a1a343998e6b09b639d2a26c7cb0f06504a780d37f04350b261ef83e107c6514c12042c587be0f841f182c505923c04a26945380360b9ca28c5b7048551361f083e304813c061f083e31cbe372c73e82411e0216d401c83df07c6006402b82831a9638e412d944d050e0862780c3e107c6090a776c3df07c20f8c17082df0b6e006c1244e0b87be0f849ff8e5e8c3f0f7c1f093ff1cc50b261ef83e11dc237ec7a08e79007250ec34782e1061a3c841748db51d7e137c145937f04390b161628ee11bf63d049fe8d711c2e3bf4027803907c20f8c30f8f1104860f7c1f185b50bba0b2413e8e528c3f385c3b081e707c20f8c12185b5094e4a52165c5b50bba4a542498418858b0b2c77682c50b534ff46ab42c5858a4ff46ba42c5858a382ca1485a90c0e3c022d4c2c51c1616a4343861e9c174ff46b048478f0617ea30fc03907c20f8c120824327fa187c00c85b51aca211423788390a7e10242438d6c8b530b141fb943d040e16a4423861f9c2e0f841f1824104864ff402380190b6a35746b0846d092621f2162c03907ee50f4103844508fa181430f8e0b058a34b43e0543d9c2e0f841f185dd0bc6092402b8d5c8c3f1d5c1ef876107c20f8ca1e85b50c3e092400c827a9c1711f47055447a7fa3572162c3df07c20b141618c56a87b0f7c1f1828704fa3c069fe8d469ddb0b2c667d3fd1a810b2e1038e1707be0f841f18ccf04b609041218ddb1bc2380402380190b6a16dc2ee83f70066) (ReplayFast.packedGroup 6 0x375456e84e715be37d260fc6db116620d41f74ae58eda0fba56fc09307be0f841f194311b8a0e1c56f8ba7172208a458d4adf85122b7c3998e0095bb37541ef83dd286237141c38add15ca0eec6454adf87be0f7456f8aeb077a2b8256fc3df07ba0eec1e38c9095bb0f7c5db4a4d983e29346e5809306320f7c1f083dd1baa50c46e2838718aa31841de8ba6949b29346e5809306320d041ef83e107ba375463f831515ba1a8c6f68c5f18d6136c1d28df503662b7a63fc2eb01260c641ef83e107ba2e5e6088c1307462e5a56ecdd51b960f7c1f083150d46317c56e8387284a3712531c041020e04c2526cdcb01260c645318367149a0f841ee83df18aa50c45d482651b89298e6e580930632298a632cdc504d631762d68c578b7a1aa2531c3df07c23754a188a631b892b7670087570e9e0774083868d09a22b746fa85572852371439a83df07c2375438c838718c12b76346810709a238041ef87610e9e0f840d9853f1bce11f46ea8add0af21aa42d6826b1bf619fc6e28673070e317256ec3df07c20f7456e8c65074a315a63ec26b1b89298e1c38a62983f372c049831907be0f841ee945d183e305c6338c5906ce31f43518dd5074e31fa60fc09306320f845344bf78f1e210a038c3df07c250ec0388bf71aca376c6f6940105d20c343478c1f1af60b9c6e78d5709be004c0108d81016a024c07280f11a8201341288d689b0336042eb8d7b006e07540ee8197036a049c399848f0f4620fc206864d0c2211d46f34d819af63754a188dc51c02181c1448483006e0f7c1ee840d108620f43d39261024e18cc1df83b3191535c60ac89a09acb0f7c1f0868f06160b825fbc07117ee17341ef83e10d1e0b841858dfa97ef0afc6ed830b1c1501c610882c500e22fda6b0c013004202e26a5c6070c5d32fe00c80b8969f00ec65f461f8026008405b460b881a499431742bb877e2d3a065c787098501c630580cb1b6a352c15d80cb012600e4072824b05f6086c3e8879500e2187a6abc0f71b41352e0658e9d183f0f7c1f0868f060e0b8247ac093049a187e0788d708577182c6cd8bf701ca0afc15d80350126382c1838e850496086c3e8879500e203c46ab4071809a05640384269845a09a43e2460b87c248b22d4c5af0b7a1932135c3df07c609f2065c3e1245a032c01c8093049e0f7c1f0826b0d1e0b84174830710f636343e58783012617941f083dd11ea4b32135c0cb0b5200e4049824f10f650ec1ef83e10c161a3c17083071d2209ac6b2804d183d09ae3e587830126179413585fa8c171f4442084df081516a61ef83e105d24ffa065c2bf01960aee1748e0a842f12346c040cb8126093c06582172862388a065c0cb1aae0f8c1ee943284d719b41f183dd01e20ae2065c7cb0f061f443ca80930bca093c1f183dd009a00c415d40938126187c6f0826b0196096c9fe82c91a95024e13580cb0c16358430f80cb1dc209ac6f085cf0422024c23980cb1d6a21ec3e487d10f9621143ca88410f06385c20485a89c2f09ac6f085cf0196385c7228ef91d8d3b861648e7c9c8b178c02794489ac318846b04e07a4de18ba6bac04f1ca535863b0874f0cfe3bc26aec5e30f15351e03a92d90bf5187e77080cb0c3e351c2d48de10196385c76385e304d6173c12d804f289608626a3c61f1dc209ac6f085cf1a8e096c9fb8ef89a8f187c770826b1bc2173c0658d47043a0bc4a2a4d4784d637842e7809308e6381a30fc0cb27fa3b8477e80cb0c3e09ac6f085cf012611cc70b8409107249347228d5d1a8e0a1c6ba848d1ac20244304849508ad391642187d30196187c770826b1bc2173c1088e1704b6510c43d8e451d6a0a1ca204efd8196187c1358de10b9e084404984731c2e3b1c720828727fa3b9c6ab848d1d6a096c766887b0122182424a8f210f913b8613580cb0c1700e43054e53892a10626f0c0cb27fa032c70b8efd01261d840f38de11e8212342548f11087a12546684de184d6032c6f082871ca537866b88f371dc23be441e92611bc2024c23983e307ba18bc33682b49e6f09ac10882c49ca7187c7294ef984d600c404984730811378630386051ca650a47884dc1870e50da135cef91bc209ac6e08dda9e5b178c2fd4f21a49a115a135c26b1df2376a649d24508ad09ae065826b192637ea135c26b1df3324c065426b87c6032c1f082430bba17340498473081220ec3c18ef10cda17dc369826a9de30f8c1ee82b49da71a349704eab81f60492731ce070435370601c80331a8136861ef83e10d1e0b9a6b4c03308161e4c03a40938196324c0494d4f84ba00cc421883b0f2e1e0c03b8355259934f61aa83671751324e1f083e3284e324a665c5b50c99324e1f083e304821e6e00782208c3f0f7c1f083e304fa370413d409381260b1616285cf0b9a376a162cee10baa37ea049c0cb01264ff4162438990161e6a162ce171dfa3b840f383e107c60f741208243003216d415a925b08da10f4788849508ea332a049c0cb0126187c1628eb507121b4c64985d70d4634f46d08d3d0072086c3e587831cc6180269ec25904b64ff46a74c9381961b4c70b83df07c20f8c9fe824104860b2400c85b50bba0a0c7698eab04b6352c6a386ed062235a421f8d3d1aa613941c38c929d5700e47554ed387c6032c1f082430b564ff46ab86a304b6)))) (q (q (ReplayFast.packedGroup 6 0x11b6308846c8d0716d494b462d8c3a11ba2fcc52d07a61ddc3b1459d8b0206242c4444d831215621e9c52d0d8614921e7c6050ce6503218dc5e3009e1062189c5e31ae90b361928246858f17949de42bb8bc617f214bc32505c504963d3812484e71b3c9eb426f885a10d402c844284db00e410e419981fe0bc41688199043909ae01a838701f209cc3f392470ffe1f24168859d043909a618693c68407008405e41998ff21f220c0c1f12705031e07f8687098901c609b8071018e3a940c094311c7906066ca81811d8600e42ea8e5b05ea06643e587830f9a49843e8884107ee024c143860713323afc12785e50625060601c85d51cb6365417a81990f920fdca128e3d0302080c26f84e71d622cd475c422d8e6608ae2eb86b08407024c10183df07c20f8c60b8c2117fa0b1c13441819b2a396c17a83e107ba0c541c0803901261b4c75f824f0bca3a6443d40fd88fa181431940c7826e01c406380fd00e2397c178809307be0f841f194310fd2390207ecd9b006a397c1788d35062a09ac1158ee70ba60a2c0cc87c90fa21f3c3e692470ff21e94930822d104a0d0407c809307a60e1c303818105a20b3413782730e2e1c54341831b04520a5c14a808f11021efc0e681ed01f908ae07c80350126080c1ef83e107c650947208285070e14f449f8ba717223b341158091274a4aea135cd9b07be07540ee871304d63b9ca1287331c823b6c0da8285070e0674560426b806a0bc469a85d3051606643e487cf0f9a491c3fc882524c20604116d4311c81066e0ad8076830303e404983d3070e181c137827305a20f2c1e782cd0c5a0a5c14a808f0d061a143b7819b0636499a063c0390baa17e4174831503321f443e6884124c2031c6c48181045a102c26f84e709ca39ac73a8e6f0d1a1bb41358add0d5109ae2d685d718aa39f42268e66845b00e42ea82e903321f444208e3904d650a4a12840d1cce11f473e4181850a2932063c0390baa0ba40cc87cd24c21f3c41287c90ff2491c3e980c70f1a060414288028303200c1c3818104de09b42d3800b05a106061c392bb1b4a0fdc1168dbb0c0e0604139800b059908b61ef848d0a7a2ed439984811b5d0606049822d063a0c6c14a8297070e34ac10183d30c0e09cc3e1808f0d0a060431683cb079e1dbc0f892668303024c114838703020aec1e4453d8bae1234308864c85771da4049822d063a0a5c1c392bb1b4a34ac10183df07a6181c38c871504e61f0c6d78881011e1a1c4148da90a7a14fc5dc418187be0f7415d40fd870e20941e481f50ed20fbc419882b039a1f1c07e808f0dee06023c6c0390baa0ba40cc87c90ff2491c07c826b050a0e1c16682d10b4e1e3413747bf85d20f7c1ee82bb023d1e36049822907be2c6a135c4e509ce137c01c85d505d206643e692610fa22104135943109ca139c26f85d51c96393c726868d0dda1e3435487130e6639544cc86030c0a3154723478d8baa00e42d685d718aa3954723844d88fa1022135c28b286239547258e4f1c9a175c34687330dda1aa20ccc09307c60f740cc40c785d2175401c809307c60f745cb8b53018e066610d824f11ea0aca063c0f905d20fdc049820307a60f841f183dd0f921f443d28841024e10340cd819910020e946338c0506360b1c116822b0f8a1df4301844d018e09ac3c68d2f0f7d200604983df07c20f8c4004b5381260f7c1f083e316a52e5e04983df07c20f8ca188d8516a70e1c400cc59180608a45a945f987be17e44008d8905e230841c3880290030f7c1ee82fd184230a41d18b9c8bf30f841ee88011b12139473785f9283e395a2fccd8909be39ac34684e71cea0bf42ea80390126092c10d87cd0f9649843c18a4d050a17e456ec7130e6639f430389988bf3024c35686b10da6175c73c8e7d0bca19cc2fc4a4da86238e2400c09307be0f841ee82f11002200c26f84e709ca293418c8b96949b2fe42ea803907be0f7456e8a4d0516181423e821d0f9a49843198b99074e2e6a5fcd4251c96393c59ac5d7283129367508f251e62395434686ed149a09aa56ecadd285209ac7848e8d0b5a16f456fc6ed0d5d2b767258e3b1c9e3934723868d18aa1bb4526c5ad0d5d208e37686ac900750c46c2480185e2024c1ef83e107c61fa23d1c835116504de0388dcb1bb629343d181371af63754179809307be0f841f194311b8a1fa61c38bf90fd2304209bc0711bb629343d18dd51b9e372c1f083dd100250846f8813710060b041d08c669007376ca108df1026e37541ef83dd19160ed45db41378082135c2708ded1bea041c0d9813690030f7c6ea80711b96376c52687a3286237141c383e11822024c1f18bf90fd308a459a47a38f4635ec1888dce8f470ba46ea8dcf1b9607540ee811515ba065c0da803701f21fa46f884e5024e1e843d187f9107e50c46e2838705a2167420547e98dda1fa4a188dc5051238043998ade8fd3208c3898c6515be38042e8803701f20fdc0498203070e181c40086a90b5a37ec2f288030d0e37b462a8de708fa4aec69687e898ab122c650480385a2200c3e14801806e03e44004adf806e03e4a1285d71b8a1aa41c388018d021a341688ded1002137c92e482381f22b7c70094250bae1ccc6e286a9070e1a041e782d10ff2208a56fc48315be180c3038c7c95bf174401b88ce95bb) (ReplayFast.packedGroup 6 0x164c36b84eb1a3130c638a80cd0b9e031c5fe85930072086c10b87d11082102420584731b6a2cf426d84d725ea3caa59ecf1f08f63c1a224c715019a173c0638bfd0bae164c1888217167a0fdc01c821b0f921f444208409081611cc6da86af0d02112423d84db1e0d11262e7820118d63c3c22487c4967b164c10b83111da2165c2ca93171d96125459e4715818e033412c824f04b61c546a28e1101e20c446e547158e2a14d46a847158b26085c225c311089514d607892fc8897165c2ca9317089603c46af843d1ac61254618444b8b2e165498b8c3725fa10f2063cdff019a35fc2e785351b7e367c01c844b10861f4c38a80c70436093c12d8d831a7e361e02b8c43807649ca38ac0cd1b4237fc6bf85351b7e173c6cf8039089620ec3c185950b2e1b4c2fb8d890bfa19b469f8259049e03c46c88d8327f21bb498b8438818f164c10b8da71b3e173c01c844b1072216c38a848f1b66310c346868f1b56031c6c54c4385d2175c35747158b9e367c01c844b10761e0c42187d3107249342eb8593042e369c2ca85971be2169c38a8d87012211d422b84951b464c5c6c18da504320a146cc444b8b26085c6d3840908f631fc6d944498b26165c2258449188537c62c982171b4e0fec2e782011b4220e441d87c50f0618246c387158b9e36843098e230e2914d66f885349c47093c4398d829aeb164c2cb8d749be318143038da7151a361a29acdf11bfe35fc0668d9f0b9e164c2cb80390a6a369c546846b1b0e11cc14387858f0a102229ac2010b9e36841fe803908fa102441c87c50d0e362c41e926110761e0c33983cf0bf60a1c6c38259049e096c6c88d830a6a34fa70bc25d11424e843c54e0b840a172c9b44e019e3214c47944dff808650d2063c53109b6031a6fac021002204c26f8cc031b5537b62b28d0a9bcf4e849664db98b2a165c2f285e31b71378625e8cfa919701344654ddb85d204d26eac49508252d6e5ad883a9b9700f497b81349b8b179402682550465224e2e788929b7717342044db99e0a4c5c71b4db58b261ccc2c04daf8bca178c6d4cdc3262e37926d2c24f04aa35fc5d38d3e9b4316542cb85e50bc6360c98b8da29b3716542924d958b2a165c2f285e31c424c5c77747cd8b4e167c3e64d8da75a059a5a9c5950b2e2d4a6c4c5cd04b617f26c2c5950b2e17942f18d819c364c5c765453580ae0c9414f82408a6714d429992669af716542cb8e29262e3bda6b9c25b14a1332e01e8057010d31ae2ca85970bca178c71693171df5319e2c9856119e1317e3098646972f14c40634b5b8f0617da5a4c68f020a0c341724a99a45a39fa54aceaf05e238847478e69064a48b2136c5d504d927262448b968b0f165466b44c18b26123c3998586882334442ca93dc819b3b9476084111bfe175401c8c031e46033426b8f2f0b2a149c3768e9f05ee13047a2828b043a1f44420840908e62a52260cc031e46033426d8c7f1e7510460668c5f199503360668411006e00e46358db8819b17242e885d51e8a37fc066844f861e4afa066c0cd03ca1d340eb875b1d3e113c19d83f509820d441b18c66898303345ad834d1691113e185933a8823113c66a840b082220e2228c48b08d5104e02885e7083110462ca85270dda3a7c6018f2307fa164c2cb8d0b1a0e33ec4e484c1097e104477f9317086e38cc6b9825116fd10462c98597082610443be87c5011a114430184711e29113e205883918063c8c1fe85950b26165c6858d0719f6272425f8a990b6a17743e2844f1e2a35d604d84709acb12345cb48c986d22322665c2231b71328602c92ae991716ac6654c7f8b261ccc247858098b30a4c07282b298ab10349ab826c954f16f42694aa180421332092c12510852a662ca85971e5e09bc63f4a8d8b26165c052861d08e12a2e34782e4888f006405a40cd819a3c8c2c98c8b088e1c4c2c281b315363b9426f8db8819b2ff406648cd869208c2223c8cd088e31542c98a95151a2a2c25e8c58952b3d147728c6508fa3c52466c8cd019b36e454d8c5f1dc9032606480cd0ef9233662a859317fa3c8c4668aa7097a2a82466cbfd1e462334645857f0d4604ca466c5950b26149c79788cd1535111e2c9859719422e5c78a8d65154e2a642238a949acb1ccc6454ca1891e322e6508f3b0b26322c5524d57a6ba1c72650cca1155935062ca85931771339e01c93f70819328665087550e9a3b0439a8a5b19ce010499d8dff05e239ec696c1050269339e7608f3b03ae077c6dc81b5033a287a650cf3b0b2a1a8c34f92f10a4e3c8c79784d51535322e2af8a9a98ff13ac77f4c7d819e4daa635c2231bfd2d4e21b8b5290d321a441d4c658b26165c2354c618b2a282c2ca859719fa12b46774c5f89be31666018f2287d31dbc1f44c558b2a2a8a608c6d30b2a48d2602c51718952ff62ca859317f9300e34692f097fb041c2664bf98dda149a5dcc403254d2e9e01f92dc808b17640224b978b26165c5c8c61108d12d4e02c842e966b1c3c0c9839c8c1718142e8860a95bb018c99b4a4d8eee1bc24ccc77324e124fe9d085fa91eb1b5c12985fc9007042c970480180a208ca3f4c5bd05011e8642d87a08fcf1d6433f47cd8986002420d47c38e0615423dfc53119cd1e96309864c8f1b184c3244717853e0a6a38ac5fb0cda1922342c6d30a4d)) (q (ReplayFast.packedGroup 6 0xc3c96a4c41980603c430580c702a2165c2ca93171c362d4c6bd84e50b9a00dc205883d24c2210c3d38839153e16d406380fb0402493401b85cd07ee000c6ba8e2108ea3104704860901221f1422c84bf0a623184716848f1c6e0a1c1e74c4181324f040cb812705fa3852305c5970b2a4c5c70d8b531af62a7c2da811517fa37fc11b81511b8638dc26b8d750072120c3398e210c160a2c70a4b81807e088254fcca1019124d61878934889700ec0788084819300ec5c040038bba17942f180030192357c6508dff0896310454f8156988317742f285e30192357c6508c4118d63542620cca1188103262f285e31a6e38740648157000637fc22582f11b1134de2f285e30192055c00185950b2e4c5c6ff844b153f0bc475640c99a6e032428885e30bca1d343ad8d451aa21bc40b186d7153d35166a2800305d21a3c6b882fd043e112a6b8c5e50bc6000c17485dd0b2a165c6c18e1d064a0b8c00d82cc9a8b031c08280411bb6000a0abc5950b2e055a69bc5e30bca35ec3ff85e30bca000c0f285950eb6165c6a88d371bfe031c22582ed18d64c5c19e8d41a45a383269bc5e30bca35440ac85e30bca3614601815109be2a6a635c0030bc637fc22582f71d59104612d821a8007178c2f284111af61ffc0014c419c3a015c16644118bc617942088c0302a12e0670e805724e528ce3af874d0cfd10466c280c9000616645198c6b0822031c1888c468b4320f4930862a882316642d080fb006e268420584111072210c42d87a7098a049c62386a327c528ce2c98a3301f600dc4d0840b0822210c3d38127032e311c35185849467031c433c3110b4b06cc09940c98bc61794601886702a1000e2f185e5000635ec06481510b4a219e26b8d848b4b17942f18d511bfe112c12c80031af61b5c3ad874d0de22e022d1c1b30b0503260648bfd018d055e73293171c19032600185e30bca35ec6a8815d0eb61d3437886d71555000e2f285e31aa216645198d410192357c00181511b0a03ec26f8d7082a316542cb8e25262e3bca001c003018d03265198d410bc62d4c77980031b42362c6a285e51aa216646c2937f1a82178c5a98ef31b16351407d8d370a2217842cc85a10b4616942c5840b134220e4421815702a2216c3d384c50986049c27a817910ce1ecc0648c410616112c6d1c259043531062cb8c409b2b176c18592d49a8b00dc6c24a338bca178c6a880031b42351470e81e50eb60cec2ee92f30bca178c6a880031b42357c0ac825d1a8a28cc2f18c031de6362e26f8d849a8b17942cc85dd0b2a164c2cb9317255e2d4c7068d45003603e40ac8d851342137c2668e249abf16542cb8d5f262e3512001c5e50bc6354408a8dff0896096497a86d3000636e46c580391b09362e2cc821b0f961e0c33986009b1316542cb8d83a62e38526a8c5950b2e3a2c98b8e109a332ff47124cf9860a34b263ac24f04b6351261ec305020a30c60208134967b00e4780444b8b2a165c6d74237818e37fc066859317fa112c6f7821718fe37ac6ef8df90b9a11ec26d840510721ff442d8b971b9a2d249168b3d064a370c2f282370eaa077c986839c980b026413f4237a45a0c946e18317041e0a4c96782371a86011c07892f90e292cf6063922d16921d540f281df0eb60cf41ce8a958c2621ca225c0c7019a000c2258c7f152a3a6c17b8ebc952b31fc76f803917fa3c7c2e787ff1e56135c20588390ffa31fc635875503be3af41788e77169248b41ce8317064a184c04c827f187a38b2225c003019a173c0638593042e2cf42258d951da200e426d840b1072210c3fe87d3180a2a54757824f05e208647348285245a392418b8613013230c413f4c0585ee3aba59ec593042e156c06685cf17fa3b5459e8039081220e43fe8c05019a2ff43aa81df1d660bc47368b49245a0e7418b83250c260264712827f0bca30f61278c31852608c2602ce9305ee3aca3ffc6ed25e9112e29880c70b26112c66d80410872110c3fdc05924e51c56020875503be04145a4802b01320e72225c003018e010417492f50dda04d4082844988920bb417b8e5c88933a0c1788e588007031c066844908961b4c5fe8593042e31fc7688ed51dbe14c438a800317fa3b5429881e50b2a1d6c2c9859708ee125461e8ecb061a0c4498b8e61067e3a1c70d831918e9000e2c982171da214c46c285cf0b2a165c23984951d964c5c70d824f0bfa221c446924d10b61f4c10d8003000a00c422c8d5b0b4e2d4c26284d51db11c562c9859719fd112e22486d3018e2ff406685950b26165c10b871504b2093c12d8c7f0ff61ffc98b844b1d163a4c747849509b614c467c47ff97fa164c7128e111c420c442988c4c8f7f136c23d87be8ff7164c10b8e2d08963a6a38ac0390b9e086c3e887cb10821e0c20485fd08e636546da847b18d5112606685cf018e2ff42c98715089200e410d82170fa22104204840b08e636d459e84db0faf11d4787444988921c5406380cd0b9e2ff40f2875b1b0a3b5470d8c05067a3a1c9168e610d0e03fc18c82cf0ff61ffc3eb87cf046a000410d4c0586224bd46288ed90b2a2dee6028a5a8893031c5fe8c311daa165c2ca93171862112438a85930b2e085c7688e871d9634642478edf0a6212545bd4d199d96164c10b8ed1019a36d476f85311a324bd476c4d198b2a) (q (ReplayFast.packedGroup 6 0x1b3c4084d378d1e0c1c35743218d720c8268ec1890aa9346630a84709a1b15ec2684d098bd210c266cc05d03d5332e665901505e23fba665c2fd05e6424a635c1f901a607aa119c5e504650c1618281b498c3024c127824b1d392e5e2cb80d703d5217610583ff0be24a622bac47b0a622e5c2ba887710b931562c78d1c98232aac28a8d1c85ff0b0417f4b3f8c3a02942bf857d08dd272633085c6917b1a3c354488b8072315238ac09905011a160fd83f48b4713642728c6a8a2707c49b24121869e0d3455540cb8e2a03241fc80030b26165c59f85cd0d0a37fc063823717fa04840658df31e6a3c74739820100721a1c28987c510721024239847d08d63c2a289c6030c0a35d478540cb82421a140638bfd0e2a032411b8b3f081e10e46ff80c71116032407e83f91996144c6e68def117a13ac34380ff09ae032a289c0c71bfe173401c85a31072210c41d885b0f2e1e0c4e485131ae6359c6a6858789d65042289c5130b0d168e2c98409081611cc2d18cd89117173406480fd07f216546308c11199627244458841117a00e4205851519ad22f66a18def09ae22f24e4c5cd0006504c2fb86731391336626b84e11e3d0486064840f0e2a2cfc3428dff046e031c07e922d064a2ff421c875b0e9a1bc42e68cd91be63cd474b803904b204849594cd999b21b5c6704cd98ebe1d3433f85951d263a8c275867319b1334e18382e28d0b1a146c380fc8d0b1a1438a80c9081e10fc66a4b3f967e31ae6018ed4967f2cfc06487151db213ac342859519a63186064840f08712cfe38a8ed90192031c5fe8ed509d6032407e840f0b2a361c21f8cd68d571a3c35549c99c0a096c6bc49afa7aa26b643088aa8f9b0bec10d4715819203f42078d9b0b4f361c21e44c59bf206746ec44bf897e373417e8e5c897f0bd41798dd887fb026414f827a824320ec3c18d5c81fb03241fc800303ca1d6c38a8e2901fa37fc0638dc317fa08042e78e2502421ffc708833d04b248b470686871c3631ac11b821b1c6e1f241fe87c4824307943ad87ff1c220cf41768d4081fb1c5471486851a6e386c2e680fd0d0204844d082e9097e1b4c35785db1b860bec3ff8e10897f34dc70d85cd0d0a032409089a101fa31ac205883b0f06300c71287151c5216542c99413098a342425f8d0c898b07943ad86ed1c220cf41a28a688243300c71280fd0d0e383434280c91c3631ac2e6840b10761e0c38a8e2903ca1d6c3e692f50da61bb4a098e11067a09641a88dc30616305a07ec6851c3631ac2e6840b10861e9c41c885b1806389469b87151c5207943a681d70eb6164c26280fd024e065c2d392f51c5a1bb42c28e11067a1a8c1fa8b3f182d03f63428e1b18d61734205883910b634dc6018e25098a210c3d385930f9a04840cb85a701fa161471647cd8d0a032470d8c6b0b9a102c41d87830e2a38a497a86d30dda504c1ae8e1081fb1c4c3428e1b18d61734205883910b634dc6018e25098a20f493085a71c5a1f343998e211c2a38dc1e080fc8b4f1a142d3856319d11f3606483f900062a344e48e091c1638da2d3c6850192386c63585cd081620e442d924d1806389469b84730f9a388429884c50b4e125422a47cd8d0a386c63585cd081611cc41e9261091a35d471b86030ce618ac38c8e148e2b386c63080c9000617346358d451bfe031c6e182011a320fe42ca84eb09ae26b44d7840b1072211442d87cd08361f1402386870e2a38326a2cc61019216543428c031c4a13ac6694d378b2a164c07d80f91c4a2ee47064c6b807237fc6e14c618192103c28884388d0b34dc601868505fa0bec6308ed51d0e13643ff8ed898c3300c26f8eb28d0b300c69b80c90d0a318476a84d918d63b62630cc03006a173c2ca84e509be3c745fc8c608d0b300c69b85cf019216546a284e509be3c743ff8e9304b21a147444d5189562df26a2cc031a6e00d42e7800303ca1d6c70d8ed509ba136476f8ed90ffe3a1c12c821b0f961e0c6b886d31aa20cec2fd868f0ce635126b8c7cb0f06173c00185fc9aa3015c00185fb048e19cc2db8d4588a63baa69bcd370192300c76a8def0b9a00dc27285db1e3a113c5c08c619d2631846b3444f8bb6113a69bc0c909be13646ef8ed9188231ae2078595087a149256fc5db061e2b7a630d2f504ba056436992da9883176c5c04a9f951a1d543a681df0b26165c39a839d0c220b9401084708c174b7433f40c9819237fc0a841578b564a320a8c5950b2e36a2064c157018e03245fe815087fb180c3028d751c4103261fe8a9f02ae182c0648d5f04b6173c00185950b2e22f411b883b0f06310498b878b1e0931060648d5f04b6173c001878b1c6d2a7e2ca85971b01182e06385cf0192357c00185950b26165c5fe8151153e4c5c76584d709b608dc6bd8efb0c163c1254fc0c717fa05440648d5f0006164c70d84d709b608dc6bd8e2d1c6e182e3ff81b31aa2160c2398e1682af16542cb81571806054426f8d8082af055c3058d7b0192357c12d8e131881055e07d80f9153e054434c815698831ffc6a8460b8192357c0ad825b1469032630580c8953f16542c980f701f6134c0a8460b8b2a165c98b8c411b8600fc305867325ba38da305c5970b2a4c5c6208dc31c362d4c6bd860b018e13942e68037081620ec3c18a9f0b56000c2fb86d71aa2) (ReplayFast.packedGroup 6 0x4c9e64a8cdb264e301a8f0c43d267a110a8e6d1e1090211dc8e651e1a3c211d48e9540787fe10ea0f8c1f503e2287aa01d403074e0efc573540399520e9458854018d3e4b2a9fec5d70d553a162f48e84a7e7201417f47a38f461b729f3c8fd04e54ca62b59328a7b346548d1847d23311d963b68764901b1fdc40641a9822e06a279bc55d1e6d4f5e25e904aa7ab12b468053cd8c1a19129e3d01d22d20bd484d417582ea1f629dac11109a14976169925d07354eb601d8082a74b037c327842b00c9389e7138076a707338428c8cd4a703181c467536b83a20cf2770c7530eb23b823b2c76519914da62dd85c10cd53c961ff8f24a6cb2bbc64683b319914d761d38ae2a6b7145c68d535589ee10f29a6c5e908694cf620e8526a66f1a3c1714f2588023c94999c0d709454bf60198031005e3faa979c4ab1601034e06980649197439490385d5119549c602f927091973f6c87288cb22594bc640893daa5d7008417252db8bd210b296bc0d3028e019296ac5ab25a931be09f813d18dd3bbe7798eee87d729ec0f68aee83530edc1f59381035133166628cb9095632ca96ac5ad0cd54b3e2e88e08a56b1d843af875900ca143c20193e69e4b16e479252718ec21d4c3af874b24e14abe04b809503d54a9e30b827ea52302840f55271a5de0922937ca1f023a296a92ec1d90675495e00780190179491602080bd004204c291cc519197548d61b392349e833d043d452358a323cd28c9c519232509f630b827c83470eec08c85610345464e08c91929dfb04fc35b851906c23bf28c9c1ed21a70d54798504f8a323bf26edc1ed26992516021808a85b70b6c6ed426f84de10e24a1c9451286171a7a2c10528390fae0f883b707d53d060bc87989e7716dc2de866a9e6f164429d86fd10d9068e0f681a307d53cd608c81f5077e15ac45481a3905e20cc3d687bb03453cc609e86b90df53cbe1ac8c50898f131c6b94ac195822afc1d28b9895830edc1d08ac09e570cec19c8147252d36961cc8da507353ca60c7827e8dc32fc43708be29e4b16fc3354f238c1a191a790c5e908793c7e0c382d307353c56105820f0671220e30b8c048347068c0b4486d90da220a788c60d0c91272633289c89e131d9436d4f07a09e135c8234f05802e009405e4f018ec21d7c92481309dff0f145614bcf97aa290c28c8bce9dfb046c37d4ef9808204c277bc50b0a0e05242184ef388060ffc2834d3d9a7a50aa477c8ed11de171a4a6c94b129a171a778c43500c20cfa563c15b1fc129165638a3d148a047450b4eef8c9e1432370c519148d1b7637087390db93b9e0c484d09d63143475885069dcb027413f4ee18ab207642874e65827e399276dcedb06ce0d6c51e4edb94820d845cd4ecd877e2b22763c57f0e693b0e2be93388df71bec36d4ec18042006c0714ebf85a6498a624c14b067d2c1e9a08e5b087905060a084f295af31245838ad69893045c08c8c48960f046c5834ac79d7e2b1c55f4ebf822e04645ce4eb983e627b275ac48f0c9539ee25e84f2972f07e45cb4e0b827a0d5473d8e0a9d6305142684ead85a64ba2752c1d9067d3a8e09e83209d430ebc95a4e9f8aae15440c692e09d3b1adc27a4e9b827a05a274cc55d19853a4e4058322881b00e42064e91809e38547964e8da4920532745c7610ebe1d6419f8e89871e07aa742c41d0cd539fe9d681689cfb04340f54e7ba4ae05b273cc4e90a5539de0c9818b09a139d60b692570db539be0a5833c9cdb00e410d4e6b915a1b62734c01b010506de01c81b69003179c4004e3d9c7a2fc23c4c86d105906e608584d0836f4fdc6b841a782f21ef49dd416f834e06dc0d4416b82de06e40b541a3837e068a0bac1750f11399e96693a10809388e23a8e229ccb07d49aa4e5f91fa0cfa676ca2f022e2ada675cceb0c4a33b272ec193073d11fe23f90d7218e11ec8744e5b80c64a5a72bc6ed07051e4e3c9807a9c6f017c71b4e558c4a189c5bc4e4f809a3822726c5e51b8a1f563ea85fa9c97015c02a833e888f003c2234e49905e20141804e4786b22c72720c361162d38f628b8bea9c7349944514e378656091a719c47d1ed538a64178e2590164fb2711d29521ad38861a78a3e9c3b00bc7b34e1b86aa0da458c4e1796322cac1aa8a269c2b4b6403a4e13804202d2708c10b09a52b1e08d8ac69c1b1bb42964e0b8d721b7a23fce0b218611fc85e4e0b88fa121c8694e09806601d46f8c7931141376e0c3839a9b87122c94a4dbf870e464a6dcc09901712f065ee8bb5074e2f026dac3271b6704241714b8d807602e25bacb2916ea18a45c6493f927e1022118c317046136be5b083c7156936a65968aaf077e2c726d3c01904fd3696050827e83331a1c0cc48039806200a135c2f304d5233e2e888ce8aeb136c2ba478b8b961e2a6d1c5cd1d1136863b393d89b371c3c9da4c11a40a3042445c5d5111510462e784109b1703c49e047cd806a1f324ccc3df133136261889406879f172c1e7453b82fe14ea6c2c3db252135c62ea8d70912700c44494c678ad2319a163c255058d0e2e1d9838a9b0715ec9e64d8183e24cf26bdc579266523162bd935a8e1b1c344624889840a22226bcc0d724b535ce2c9923881fb03f47194d71807210226b3c5cd1141357629f846e9a8b016421b92d69a83173401c8da29023))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc22181a2837306e41e58f731eba094c7b143cb879609641258f84879738ac7d841b99c420974128825720dd02fe0d180bf015e02c44de84730d4e4a3438982e901ca3c842bc848b0d3e1a8c21e83ff0bd2448477788831e4a171c30182b507ca07f497180ed1e0206e418392fb07960fec7b28f671e8e3dd4a318f5e87f7517c4ca43cb87962ef401983fa879700c41e5890d104a096c1269451050a233c88c43cb80620f2c6b885d526b10f2e1e585cf0ba648221e5c0311362443c87883cb21f53bbe21e83ff0d461a7c33482ab28020074013820f269a04c42688eeea243091421e4e2184d6417c12a90a884d7096c126910a817f3c8405f81ad03f21a9c351869f03461d8421e826b1c423c962e094089c43149c1ff80a7015a07e421280ed253909ae1ff87610ebe19a406a92cb03d6007427f934c817f1a9c4de8f2128763c14a0088830d3e272492b928d1e4a068c38982e901ca1d4c21e85e9269a171c05f84f71c42160c30192450ab214bc0e78097056a02f41f292e3005a0c1c13589951eca3d9c7ba8f5f1f9e51824cad1210baa3f3c6b888430fa6086c136899512193f3e23a84831f9d44867da8fcb1f923dfc7c68f990ba6093c1e5c387079509ae1358bbd07f70fec88dc5d10b9a43aa1fdd11b121a2094890825507f6448e7f984df21b9446e88d9121009a382423a848321ad4486833907120b611d4a30511b9fd242cc26f8b7e977b42b484590c5218e41dc1c3867305122ef2135c26b200f173c2e985d5241109ae4d89007121a096c4128fff22424404142826aa00f26c493b821b000e1f243e8924d1082401c6b892b308ea448a803d117223611e422c4f258bd63c940fc946e9e4b082c782925728023bda790c9bd28953bde2f59296937b068c22186a701e6068c3068f11251a26f433482b525c60de4a0449bd834610f42f483ff01da02bc058860d137a0aac34f86a30b8e0074107934d1e0213dc777d3d3062938ae1278f7a9c1b093c71549bd8c1a3c8433549bba21a0a1c87649b1849a51b24d5c483259d26a628785268407004c10149a5a18a418c12a8f66932b0a144a1cf93049e3dda486c90d1f7e3d941278f7c921b243485c825520c12436126825b2225115e426845687f7081412a804d21aa43147f990dd07f6024420580fb255122de126946a8f4717d43d143eb84b649da0d1c9a907d602c44d282b10cb619643a9874b0e6a1a9c34f857912861a8ca1089b3119622dc4de899511ee26ac48681a3136126de66b8515150926964d283eb015e02a405889a901e603b4353869f200e1d2c3a987350af21a8c34f875911060ad49b492e31c1a3c041838ef725f63bbc4dd49a58cd23c944d9944887d70fac4da89b311971a9c34f89228c6b0e94a2143eb8d460fac33482ab135203cc07687610ea61d7c3a5942128e602b405387350d4e1a7c0d681eb195a26dca1b9225136a269491d43eba8ea26a407980ed01ca1d843a9875f11060ad435392e325724a341bc837328420fac0d681eb24e2232c31a8b6316da189c58f43eba84218d41f554739e0a50eca0041a38eda068aa38c661251e4cca9e9c7591a6e0e04139814b048a0cfa1f5cb6f16da2d9c55b8a2f07d62d1a95ad107238209547d649b7936e26e49654635950a301c6388ce119be08a43b5863493531a8c4d45007936a51ca4d4c67b28e2190c95a80f3016251d4153848f015e4c940768f01284226a434f8b6b2596100c80389aaa56b51d4a38848f015e02a405886430cf6183407980ed0ec21d4c3af874b11063c9415a92e30d3e3c041bc8d3728423ca44d485c725de4ad44dd5007a0a64c1c12d824f1f0126ee66a8a8519c232548038af6935324944dd89b727a626a2a3ac6a30a5951ce4d992ca9c1b383497154718cf618343538648a8df0a9c15a824306e64b8aa19d43319992096412825504b6416a412d083049a43ca1e5c21b0f9e209414283caa8db013493b546b809a174c93b54699fde05648525277806249dc10d5467a18e455414291d68f2722840198792919743948b188cb28cb0a148f74ef79a123bdc00d84d0a8c700dca30c289119d4ed634c93b4a8bf00e4a2ec0351ea5516e2e9821aa8af12548905455a0de0a1c87954539f8247d485d91d70066359c9ab8410a88f511c5775451a0b2459c90b920921d6137c142888aa89f3e241438f62a89b44dc143909ca88b0e944c754018d4e50028c9d44515da2efc1d78c8687d71dac8c9426b812209aa0f8c1f107d551263539448a8971d4c3a58734a8931a7c4e45447991a0ebc5e35445a88a0eec1d28bb2a88b2b141d18ae2a88705dc0c04e218ea61d2c59a85830e6934f669e8e2114915106a208cf4a473331c91c8a7aa8832a3c28c8ce88f471db43d183eea87b1d843af810b099950ee00a802301793bde3ac85e91dee4b6aa1bc12103ea2a12090cc7102423382a19d22519bd50ae57b85131929509e0fa88f883731d843af81b8a02f0c6480b5421a7062a12a0fc76f07dd06de2ea81b6a83714349ed541983ea059a191c323101a0a6260fcc1f15ce0e8c56454138ede19e2a06c2652269307e1dd83a5177504863b686d30d72048460f5409887a110c7428526a40b4f749028a9aa74b02a4057923a9e534bec79492e8a56b1d843af87590c9e4ad40f5850b0bd2043c33593a50055) (ReplayFast.packedGroup 6 0x1384793853f1e79298e32e93f51bd2175c531845b0a7e126421c8cdf199a3b3ca578ee89d9f120ca5c4de9a7ea1a343ac8ef30cc21994a7d85c694c7176ca7e8a6308aa3b3ca628ee288ab52b422a8f131bd219cca4654ada49a20e44278855295a35c46fe4a638bae3ba479984e509c236f45318f3ca9fb175ca7c8f179e2e11d477453f58eb24fd4a7454fba71226caa7cc47909063b3a6c4c74b0e923622a7bc5b70b7610a4a7754f5831a00aaa79c62517bd53c61e38bdea9df272425084a708ca0784a4885c6a7eb1d4c24c93f50a1553b64d985c6a9d7076c24d8558a9d3142428381e10eb2129a03dc07b0b8d539e25084a30eb24e9e0f0850e903712842518753274d15462a885530ea6206a9a7c193269d53962c78d069e1b3b3c2408f0ca9c711d423b8edca9c312843ed84f70852076c38385589dc33b8425047078e0e1c2c2e354df8cba1f6aa6ec6231e79536e1b48b7ca9b3035c25354d78eb212642874d3186820d549318c829a5f34bc6988c9f070e34caa6ac015004e04c2a69c25b16d553462c6858f1a2d357627b853f1aba16f426554c58ce65312a67c29f1cb5533602180b4a99718442e3485790ae2122a64c67b0ec5531e0788088a98b164423c84550966530e42a884ea98316442c78cfd18aa52fe32e94bd8eee19faa5dc09b24d552e63398ee2a96f004404054b58136010405c54b3891a52c604d80b8a95f120479e54ad8b22120c33984b2a95706cc9d454a98b1a342aa53c293056d529602c844aa947026c01554a1813200aa302c09501361f6a22ac5910b1a181422a4cbd8b22163c65e549f84b21f32a4ec1070055526e2c88d71291612d2a46c59129190b3e34382ce88b3181422c4d4f8bca013441c8d4f0ffa4ef270fc4af188922ce70f8ccc8fc31f8445954998d361a844e4549787c21b143b148c983e601bc464462d814a18b2a49c0632925525600a80230171524e2f88430a9231b2c286548f8d260b82348c6950d221d8aa46cd710966522e42b883ca9131a2c3448762a90f07bc1e381a4a90b176c35854838dee157c38d548183ee51fe1de83eca8fb04ac0969312a8f707dc1d183eca50b347c1d38ca29d2f033c9424e959d2e3a540f55479845222d2a3bc6c10d7e171aa39c6130e2951be3bc83790d094a9634d931aa4631adc28b86de9d3b1b0c6c4c41d185a07842534c21827e145c74e4aa181c219a461084a4924b4a94a0f460b8e061bfc3a885210d423ac42119298898f10749d1407b804611ba038c0f11542035c32e87db1af2165c3b981f9016202b41578e5b00f6182c2cb865d24621dcc33f82170cba1dcc33f80710c7a0ffca3784c7124a10a498d49259b1206e4492407b8eba17b4a39922b251e07ac03d8d72a8e71dcc308867e954319743b98aa10cfd48c63b988bb0ec61c0c9474aa18c6e197432080d70fb62a846b9928e954335e41ff841f0c7a51cc94c86370b8e1dcc32e8641083a035c3ed85970d221d8c9188aa108dd51ce32e8d790c82035c3ed8637083a008c2378d730b8a009c97052319af21074918863d28df35cc946937500e148c632e85058ee619fa03dc50500c210ca03cc3bf0301000603d800100f1315e2f687629853082c1544c21a5a20aa25e1c05d085d2ede2eb8c570c8d2e7634684ca87432f0c6108b9d07422eda610c3b5074630825e1cbc3246230a261dd46f184a0ef461d546f876a0f0c658546d8b5616d43234085810a014c02c84a6a8d7084c2fa9463a1d651868418289217110b6216843300ba1f6aa2fc05901091e8e1b287a2a8a307bc1e381a6a88f183c3234e5f8ea61d1c33f41298296204492f8e5b1cbd048e1c192628197032c0664005825200140915443816223aaa01c363069629aa9b2d40326c950de6908d290aca2c329eecb851716159455c522599c632b41df8af6a237175488d4a638366298a751c3551d451046018841085b71c2416d4ec38e063b0a737c6cf1cdd396e2f88e5a9b071c2c6c145338b1a14ca639c6690cba0ad2631d22518e60d4c1b28c6298e731cc1a58cae9c7b38f45234b07960e50dc9ee8cb4a86f0d941b48a78a813499420251a588f24692836c25304b241b2a00d109238a093c85353dd86c62a4a9e9cc111a224f7454d52ad89164ab29bfc4ab13854da688a90bb049e47d2684c0591a111f7e3ef87aea6b31074408530b80ae3bda43bc56f10ee20f2822c5631a15398e2ea80391cc53fee7f58ffb049e41126a8cb871aa22dca967c0f1017d4aa61b28aaa9c570c0c19f4bbd9c562ef412d824d225d17ae2f58242a48b31a41a88a7aa44b2d5c5b7834f168d44e65ab8b6f06ce28ba890c2d325f543c628a8b82a1ab30445bf506f8c0a181c89c50678b9e013c93b4f879f26094c7bb4f85963a289c1b38b2a9f073e0c7ef82531f0d3e0e12e825122613c967ec8f81049e3dba790c4ab1a0513c609f84f0932b265489890eb049a3f7a4cac9951eea093c7c3499584b6265260fcc1f288d3c065ae8ab907762c9a71ac0911c693bbe985846c9c573e0c7b8824f1fb938860fe92e2977b439c12a906c87f70ffc21e41a384da175401c937e817f068c05f82b107f52c1e5188b7706ce2d624ded0d504aa419a4cad07104aa43aa1fdc65f0cba196c2218b07087a0ffc35386a311964a3400e934d09ee4f4c0dc892e817f)) (q (ReplayFast.packedGroup 6 0x51242a885c6982316342c7842b1a2e298c36981390afa320c58445518b1a163c68b94c50bda19fc2538d1b01ae12c450541d59b7a120c6ce41398b1a163c68b8703139e27442c5855108b6119467781d5161215a475d8d3302724fc40e78ca307560e946258cc107ea2a8c6088527062204646d64d338b1e4dd46d88c8382322a8a0eac7030e6a175c0c48d730d1a4dd42e389c9036a074c0ea8c57094d154674f868d0aa131560c98bc58e1e0e6a531c42b0b1e298c5514b839af6230e461883507d9298e2158c550b1a163c68b8a6316122e0c625811b1906347c6b993751a562f12641c58f085631545c18c4b19060f0c5f54c838e26163c2158c551706298c584858d1a2e34cc358868b1906231432e93cd19de346c3118ec49a67163c2eb94c11a363b142c7862517d5320e2c58d3329112e0e2c78a631612163468b873f037a1cf4351946f1a3e33046418d7b118620d44548363170535ee38f871d0ab6159c3108c8599de116c2484c838b1e347c1de8bea94c7163c39f81c3037a1cf45318c4b0d46347c94583c717d5298e2c78a6319820f7408c81970e7e070c0de873d05d204cc5e28d1f19030f149454bc58b1e273c4e8858d1a2e162c3819499292e1d8c64086e5068e363a531c119032e163c4e789d10b1a345c39f858b038606f439e83e514c6347c38194990d46312c09983591a56363c372876283530d640d44a63a5160efc1e38bc48a1b0efc945442b885607842868a630b1a348c66d8c2d8d8614846164a638a1a163453185191549298e2c6842b0a1a336c20e80d7141a1d0c2c681bd038e1cf45528c8519060d545314c8584e64ed4931834114c739d40378b8493f710e421e851100ce2a9473a8369170915262eb867e8a1b298c21581e70b161434a44849b0a92128420089fb09f232144d98f1329dd3216215850d14c6126c4fd84f90a9210e24fdc50d0856298c24d85490d861b3c3a881e70b16522406b81db29d2155428884531af61d0c0de81c70e7a19fc21e93c900ce32144fd84b118ee52e454749fb93f652e44f14c85990a52e45544d7b8cfe35666668a010962337a2a4c7510a0653aa24dc1e703c2162c3b1854907fe10a424d841d13661c1ca7e8ccc8a93143c2a484a088ab176c33984551dc5298e286845b0942107421581db1af611cc0f3858b2912298ca1086a90a5a176c2eb8ed708aa3cca531c50d08b61284214841d07fe10ac0ed8d7b03ce162ca4481e10e7e070c0de873d0d864a0c3b1870b14c6142c2a084910bae53b2531c41d08b613dc2a8857b2755143621580d703c2076c39f81c3037a1cf43ac87530cca198424f849d0a1a143c201868d1ab214845318ccd13662a144628d7b0b8e2bdc67186a525160f1461b4d598eb210ac0f0849f0a1e1324201850d01be036c0ed8d591af63b74015803b1e2f10f42964d598eb210ac0f0849f0a1e1a34201850d093a035c288865d0e8606f40e3873d2792298c455c8ab1999298e32e94fd1392275c25888e291573c5c547442b8e8606f40e3873d14c614444558d590856148420e84a308b62a3c67a8f17887a019c73a836916e510ae6ac88ab08563c5c3ed442b94c614b4455875314c6356492d84f7093215640c68191039e4d3c2a8844d0cd2197421583ff0e7e070c0de873d24e215e499489dd11f22444961898ca6530ffc994802aa757338c5428af725863252994c6ed015e0fd415c5271937e52642c4525b89463c5e22d8ccc9ab322ac66e8a631ab2148492d84a32756129a6accf171156298c6ac852ca4b726cc4558f170e06298c1ff84f709fa10ac92d849929f215642a88191031a1ccc994802aa4b71c0c2c587db298a1d8c39981dd0aa9356666e841d0946496c2538d590b6617144eb86af09624b3c4714d599ab2535c346853f1c3352bc6984d5988ce100420e93a30e06163c0ec84fb029649c432785551ae600b4399944902664ca42418ec91d4e38646ce927b0076010c4258d591bba1f4c12682fd28b53c5e23988ab14c63c5c290841d0946496c2538ccf1dba119c20084731a6214fca6b864f25564ca276ec5b30b8a1aa2698cd311db953fe4f684b1170d53ee23384010c9e00ac26494d6a9730d5473a4f1788e622ac66e8a631e2e1194a5c86e3275653142eb864ca98b162c6988d3b0ec6151476ecedd09063cf29d5c46708ca1004239865d1366234466f8d311d9e4eaaa5cc52d14c534ee69a84831a754eae79e853f29ae193c994cf271dd2137c0208dbc9e2f1f6ca7c94fd0cba4f3478b528b8ad64a2a961c56b07664a2e9d593289a6312042428ee8981b162ca4486a90ec6176c2a28f391dba3cf46fb867309065232455ca630a221d0c2c681bd038e1cf46068521083a22ac6918aa5276a10f40338d311ce933763328429094d30362c68cda91571444290841d154a348c9d1925b04e630346908c8306aa1b6c45587f110124a2c5c24a638b1a298ca7d8cdd0d1a532ca744cdd8eb23bcc758841d093219742c694c51392176c2eb94fd25861154a5c8cdca9f7298c2c684a72997107466d54c58b1a274a961cee91e66139426b8dbd25863c9aa57c4010bae532a531c58b14c61f6c253840108b6119420e84291e2653b4a56d4890d1a1a240f1850a9e27175c33f8de91e263b8c3398cde9e27175c6f48483199937a67748f3309ae) (q (ReplayFast.packedGroup 6 0x33fc2eb81391a62339423180bf0bb627144e1858f19fa3404259885310aa211441d81a10166115468e84c90056011c21284171d9252346f144558e8e1d4c2a441a18b2234042e48b01034232e415880b5275200b42048a971b3a046467d41a18b222c042eb8d010b1a33fc0d08d050ee61c0c39a41a18b22070c39e83bf030215ac67d4139824216b403c8dc28243175c03c85910b1a33fc39f81c3037a1cf4a7e8ce5092215ec2ad857916023414a7887bd0e3d02fe03c859119a101e60e1873d017e1d1c233849b00f2362409c81a10ee61dec6568121275e53f42ad8ccd118a2bdc9128180824304e42eb81a1093602fc03c8d890ef632b43bb8467037a116c6668d310a7e497ca1081208343126c09c85d7017e01e46c4846719be068422d8ccd1d9e37a466a41a1893604e405f80791b12337c2eb84670e8e1cfc0e181bd0e7a4ebca7e855b0e5e333466a845519c62314799871b1dd22bdc46084e50f76068209cc49b017e1d2403c8ef31b12119c09c874b29ee130c28689b30b8e11943ed80d71ab1143605f81390939130e24d80bf00f2362423381390e8e4ecc462872f0d521de466a8ce3093602fc03c8d8915ee2a1424d80bf00f2362439f81c3037a1cf4912928a80f3119c09c80bf0e8e1cfc0e181bd0e7a163c03c84c3276623143978b090d52347c68387791982143455144c380f2163c4e789d108ce04e405f874b19de127468d84b11416335c06b9342893b1ddc3b986a880f3163c05f85d70e7a06f40e1873f08ce126c03c8cef1a621cbc68f94fd1a0e15446f440798e8e4ecc462855b0e5e2c2468f8bc51a361dec03c8cc08937119c05f874b0e8e1ba424d845b0942127427b8526893702fc2c7849b19de130c27b86e919ea14443a181bd038e1cf445544c3817e1d243a586e903cd126e05f86e908ce04e43a5874909361dcc35485d729fa130c69845518c522faa24dc0bf0dd2119c09c874b0e92126c39786a929fa130e29f81e78a5a149c20e81e68937119c05f93af1a62175c396942288cf119c3a1858d037a071c39e858f1a2e336c20e89fa88cf02fca68874b0b1a348c3748e9d19b504e609c868d017e1d2c3a4858d0b1e345ca6581e6827304e405f87470e961a3424e845b08ce16f4698872d0cfa10aa09cc0bf0e8e1d2c346849d08b6119c2aa81d903b6129c3a4858f19de04e42854467817e1cbc3a3874b0d1a127422d873f037a1cf42c784670b12130c24d86e90a4d130e68f8d070eee1dec3568cc105b64a145c1449d894253ac3ed449b8b1e346c68f8d070d1a16bc2de8cef0b3a19143118de90ab1119e05f868d0b8a170c3a587470e92079c20e94eb0fb6119c22d81390a16193c39785c50b8616f42db858909361ddc4688cd519be338c66686231bd1126e0cb802d0d1a1a3c340858f0d5a5084174812d1ce23c6c76b8dad01f2137c26187a1024d04e6374813883cf4e9c2534139883a14b205fc13914c6126c34680bf1822539a05fc1390b1a342c22d846709361a342e285c303ce298c09c81bd0e7a33a42a887610cba126424e94d727ea343c13981d10292193c28884b118f62a6c5038cd50a4201fc688835526fa3cc42c48b05017e206e08b8c468aa31a24347858b29124a0ca148d2e8937298c09c881b190632144e5855113925384232845b0b8e1b2c24d8cdc8aa304e40f389cb1036298c2eb921f1a1e154422d8ce90962281c66a80d7083a10f4253807d00fe53ea2a8c55b0e7e070c0de94fd19d215ec2bc8b051a2615441e38be2990b298c09c938919a9320e201840107fe3b8240dc1392951079e09c858d1a16298c09c81e71036304620e8cd483cf298c09c858b08b630440f3849d2912126c36589cb1c3233a2608c45b08ca298c09c8cdd18221d443a9868b0e06320c2d989bf0c9a5312641d4af298a33a2608c45b027230446988ce89823162c5318c1119ba04e44e594ae98231a342aa81d903ba535ca444a6382725392215c5d70c8907561bb8684831b1074a74413994c61b4c215858d0b1e345c09c818d03aa2c2460686a90bae34c46424c0d8d161a3468e41d58b1e347c2c5856b1a72075432e94890a921aa20eac58f1a3e163468b873f038606f468d81d519de333ca6e41d59a3e4cbc65183b30aa10636215813914c61b4c0c6845303aa123c2c441d58d1616f42eb858d0b1e345c462864c831b10ac2c781391a3e163468b8a630da61cfc0e181bd03aa487c68d8bc519de0634a7e4bc58ab6116c2bd8b090aa20ecc651861f83264d3c2678bc48aa31ef496341d594c61b4c09c842b0b1e347c2c68d170e7e070c0de873d0d521a340ea8cef08b615ec9a78b0919460ecc9458aa283ab04e453186d30d52156c23985890b1a163c2158d170d1a1a2c22686890272347c53186d31a76303432e8d1b031b188c2938de8827316342c7842b1a2e298c369858b0e0604e42be85790aa206343ed84a103ce035ca7594890c3e4b820c6c58f0b1a345c2bc8cef29fa15f458487330e06273c4e889c928921a346258559023a0634a0e81d48aa3163c215858d1a2e298c36981390af233bc2be8b090e6615443538c4b023a04cc0ea45518b1a163c2158d1714c61b4c09c85470af233bc2be8b090e661c0c60881d504d20e6c651855118960eac75384831d8915462c6858f1a2e11944e789d10d3e) (ReplayFast.packedGroup 6 0x32f6803911b218e172c8624cb98d361a842e34ca380724fdc20545918ef2164264ec6c30d9e0dfa64dc27f04f6321630d839a9907083402c83ff00765282640c48308f247ea63cc6c30a151956246865498933fcc1799096988b12b465c4c29895a2df2608c037081130262e685e5127d2f7634694ae978b175c45e4bb58912508a59ec5d516792e0e32e934c96ef035ca6f489d913a19e259dcb1f13de01bc5214aa38d9e3122549cde71acd2a3620e94d891eb179447a4a63a5b217f252bc6d30bed282e30c854508dd0296052861d04fd27ee34884d0939f1a3429f84d0871304f41c48ea2834f15940d349cba7ce498a468c7751d8d23162d685bd0d61230e2ca936e91571a4c1734853854a4a5a40ec1f903691f5e01e949c8d070a7c34188728f7b07641cd47a18ed205e42b2818085af1b2419e833f05ae0e0a36fc25104aa1b7a3a1c70525711cfe3bc873d83fa0fd239dc41d26651c7e02685cd1ad11c6e2d585b70d611c2e12182410b6a369a37dc7790d0907563bc81d48d030624761857d252606d4322c48d296918ce13d809d252116761b98e6e8b230ddc36286f08b1740b426f91ae8ae715cc6288369167515ce1ae836116ed15c69da827284c317d413045558aaa3cbc549455586b60d9c52b42cf81fe0b3a2a8c61108dd14e674681ea8a1b17042d9864c899313245ee83a7176913261de83a31935115622a942c898717542e791ac893b46a48db84df204d126e31386291a29119e1068c2888cb0f840a18e7d08c71b1419d44578bca17ea22ac3e51a7911362269055240e137c909444d9e0e139426c9200843307d40fb89e2838f181c31941c3838637fc6fc41c39dbe175401c81c70b26165c0e182190fa22104204847308d61f5a20ac4af17bd0e2e00c94b6838f0e2c0e3930d0526113478784151ade3b7c2ea829f1c5a11d445088390ffa3714066444d951a071a20ac4151df632842da844d1aea3c3a226c4151df6032c066824f1942177476f85d5007211d40e58dbb10761e0c2fd86731e7e08dc17e8ebc882b071c0658051019a3b7c01c8a8d1e1e11d424a8dbb24da21f21c5cf3f05163af20e3c1c71ca109a623a84571ae1072e23a8e62838f0a1475e41c3819a06f612780ca82cb1dec33f413985820e2c08e93f3103904862b0853881d73d040b440bf87c6199c3b140798b2201e409c80eb16021cfc0e181bd0e7a33ec05f869b0d3a34146228c81152d02fe2c8807919f602fc2c78cfd0272148436181cb084603ac5808121138a270c39f858b038606f439e85c7152e04640b28d2b1b6e071c68292b11176183468086731b79071ea78928a82cb2a5c67d8b0102661a8c1888d050de24a2c3bc83bf197104e62c88079017e03ac580812102ca2a5c2c88cfb1a06163c67e8743037a071c39e8119082a14641a081391b5a31e4134926283230644a7a44178076528a0e5c0790b22072c66844158232146437d41658b1e164467e8743037a071c39e8164839701e42c880eb1602163c67e8743037a071c39e843902cb14442908cfb1a062a5c08c94db0df504e61a88b7c81d7163c2c8807919fa3344075842302c903ae075859100f2163467f81390af604844e289c30e0e072c2e340eb80f2164420a8cd102ca03ac22141658b2201e420a843919a103ae033859100f2163467f81390afa04842de86a90d6251bc65c8cd10af633946828cfb0ab6163c67e873f037a071c39e842501d6120c38d88bf0f5a2a5c5be836302da13940b240eb8b2201e42c68cff027215f409085bd0d52163c67e86c30e1615ec672858b1a6a03ac50284b11a02196424e876281d734d42c889c51386163c67e81f9014e03ac9be44158b2201e4668859100f2163467f81390af615f4090858f19fa148435485bd0d16072e346929508990686461871c827301e42c8858d19fe30340c4812103422f7c09c86210922072c143828b082a4b4471f44158b1e164467e89c5138602ac059864f0b1a33fc6c1858b0e1e4fc42648cfb082a3aec75384e71b2d072e2c7859119fa270c2c68cff138a360c05580b30c9e06242c581cb0e1e4fc42648cfb082a105c10f830b0735105e6fb8ddd09ce35f220ac3df016602aca2193131dca4f3a0e5c59117be4b449468dc70512375a09cc59100f2270c2c68cff181a04844e281890342360c2e38139251a16445ef80b30156163467f8d83031227144e1858f19fa380c24693390aa64cb42648c9d050200ac6e380dd04ca30220d0c1210b2201e44e289c30b1a33fc6728d3129c606842da92951e19068638394af0aad04e603c85910b1a33fc6068189024227144e1858f19fa06f40e584731b0602ac05985c717be04e42468ec32672154c99684c9193a0a0435486b1005651bc06e8cb90e76302209cc0791dd217742c7859119fa33446b8842310723c0c42284148243164403c89c51386163c67e858d19fe176c2eb80bf024204e46988ce508c606847a18f3d1dd2380ca4d8d7101ca20e4421883f108a1f4c43c8cbd1e06109420b8197016615c401584db09923c9a20bcf430b222c049e093a91aee36f42088117152d068609080790b22163467f85d7027234c467284630bb606843398f391bfa3b8ca4d8d7101ca20fc43c858d0b22105c5ef93a90c4a36dc273856e882f065ca7985728343048403c85910b1a)))) (q (q (ReplayFast.packedGroup 6 0xfea00fc5c3003e021c2dc824707fe26e449488f712f20abc03589590452234c88e825b26224192469c08712f226e4157895904520ffc6bc89a708022374a2b85cd11a523762008495222d234e114802501d61b4c2f185f7110e3a5c42287f51c4a106a2e1c5c311ed021e04389b48b8723840378928810f03ac0438377133a0dd41ff840304e623ec1ff843d03ea009477d80670b8620bc3d6816b02da04fc4e3811b12c9170e01285c30b6216fc2dc83e7129a0ed44b7408793b2021c07588dd02424c3c25492f911a5237697c81e11b8e234e41a892911ee234c03788e091a700941ff84011f4e3b3c7d440879be2005c00f808726220abc98781b9125121b6a278fb282831af40a0483587fe4be421e47998e661932012c8fb106a1e640128ec907fe100c1398524906b260c1a889308f330fec012c0f125f2009236dcde701d500967648341004a1b6c3cc899c8db703ac1f287791bf21b6a041c1d107e900961a080eb010637e44ce86fb0049020e1a68363123d00960128957010603ac2908efb11a624c41a8897712fa23744bd8955120e163c09f806f018605dc08c8d8c810724a441a9311261e007c00b8083068206e241acdf906c624a2409c8130f950096012879986c624c236dc3f503a24c3c090402592620d046fc899d01d61de4342802507ea07441a8930f12f60486362833c804b0d0401280eb133a1de46fc840308024d3c3698029003e16e400b83ff0262048417483f51bb616140e889130232410c8248dd70b9a178c6cb82491ffa014412985fd1b46221c7f887fd0616405c11a4121868200942e185b10d610096075899d0ef237e401285bf0e0a0fd40e7827f073903ae47d86db10da04844ed8efb139a27044c78f0f1ce237dc4ea883511ca07cc7818799133a1dd470c80eb06820d541b083f5130625bc0e78eac9c331e646fc8121131e1b6c01285bf1d7a244a3ccc83511ca3c0c47d81f30db621b44e08df713aa04844c787051ce2276c7288f0f139a3bec3b68367209e25bc07589131e3e260c3cc93c481d716340754df187fe37a6078843c9bb7244c2b089d4910300cc6f840eb823203aa0dfc4bd09e606fc93e46db8b8616c4354434f8d720d3c36d486d9d1a20d60788ec907fe3c5a2b1c1790ac60eec0c041218b8616c435481211bee100c6b98f048e8b1adc43688c68a7707d4a0f412193aa1d1409089c11102276c3b689cd0aba170c2d885bf0b723a9c4e2853b1e6e21d432b883512ba2534a3d8ef2910327044ce8de91e611d1609089db0c8211cc0bf8385080212442ad8eed0afe1d143b68f1303011d162008641092215fc0128017133a0ac405a412193b23cf44ea8e1907ae276c1ff84030b1a1bf472889cd1e0e22043a288290fee3aec6ed898304e6274425e81209bb7163470c8f0713b639443e387a9139a3bec79f88fb06aa04f46ed412182423cfe48989c5016212bc4724141897a050275dc5c30b6216fc2dc84a91d76257447292b704ca253279ecf3d1382276425888e49e7b270475d89c51c323cf44ea8f3787ae276c7288f3713993cf632889d8860b07ec0c383048f332394781858d1e1e20243cc8f3d064205fc15f93cb131d3cf64898f0f11ca05e4781879892af0f5c1ed895691a707b40f988d29e1b100420187c727f61bdc7864f3986ba0da46284de99d4e37a2799c77b0d0939461ff84030d6e1ae47284f03818a030c7814f3185622392793c4d923fd3c6e26a903e9e27511448948698d0e03fa28fc51f10d2101a787c3d507b637e44ae4f0d93aa4d3c4c74f078ca2194c781c9c50952257277dc5111dae26d2779c2af11c93bb6489857f13813ba62e185b10b7e16e44a64ee389b213948e74ee183be1d8a736c5d51cd91f9607882bc85a31b1419c40ff81fe0e1c16887e525753b7e0c3839699cf17546734e8d802e11cc7464ed787fe10e219bc2d306720cdc3a887bc9d9f12544d34ec9a80e26d2763d26d0815213642684069be337c403b4ebf8a62300275ec27f26e537de2bc8df69d770ffc200933283930ec40e44ea787fe10046d64df99bf20aac4ce4e8d804a02e2744c625132939f619682469ce30ffc201813d027e39464c1827313a11c8631287209c7f073c1fa4e2d842642ea6fccdf9133938664ed876b13b1380e4ca8bbd0e3224326fec1fb25c537e615684a907fe4be421e93f891931dac2fa88c89bef100420187c29bd312b44e24de78a421b0c7794de38c9a19fa254c66907fe100407084a89bbb07640e881b49baf485426f90569b8f0ffc200865d095136f66db91f3228e0a1c85b4db79b6e42048744db7850a0a2c8b24db18ee64e1a6d6c65d0941369e18692e8938f0ffc201813d027e271a6cec0e124a10c161ce83970e8e0c143424d9785a6118a4e3c97b04e6271a6c7d033207214c481a4d89830604ac0da4d838d2a132a6bec1fb036935ee1ba8ebe9aef175c32447318e621cac3b14d75a91612da6b7c2d3070534f605184709a1319746844b4586b20d1c5a24d3b8c1a183c3b14d39966a2e1269ac361166d328e2ea8ca2865f0cbc7444d3395ae288408e8a5c9a630c441c14d2f8ee21bc2695cd2b218e11d486b4d2b890611e485e4d238b5a3bb268bcaa30222497a68ad0c121b2137c7f74d0385f6139459e4c79828a31e2680c68d09a133763ac874b0de1) (q (ReplayFast.packedGroup 6 0x3c4498894d11fd060603587f30f56252c09780c1041a22744c4826502ee4d8c8a38821103e20643dd87f71172521c39088df133e1e840c0489d929603043d58d81105620649b1885180d626323d0c015255a2dda0c0cc7d132d01ae3f987ab041e0834035839712de061c428818112fe1e844824181841e08341cb818700d61eac0c0885f90be24420c0c20f041a0e5c0c3894b018221443d5876902e20e6437987f30412082c0c0889d11fe08a4496489da6be07d4474485f8aca274a428c12f13351fce3d5894b025e083c10683bd078e241c76f890a8f57252c097820f041a268c3d583a30776264c76f89188f5724dc3f987ab11cd1fce060812f18b11e7e4288e348b1f04bc06083ed85260aca18ed42707d906663438dc1033104be060820f004e082c1068015129e163c18e891b12a608a43b3879f1dbe0e6448086f30fe623bc49c83c5022e04bc7fc479f929e0c744a987670182163c48d8229041e082c49e86f90fe61e7c49c82c121f11fce060891b0452194c1ed820b11f2254447685f50d724f8471887f2863b163c4a785b30b82217c158864701820824105820d063a24743128921124a08a444e491d863a163c2d985c110be0ac432380c10412082c1068937132608a413290ef21ea0a2c82d431d8b1e253c2d985c110be0ac432380c10412082c106831d126e08a448e8964925b43bc1439060923b03042c7885f0b6617041588647129e0c7449b8229041a082410580f112ae26541448824863b083c10683990de63b7c03583170182194c104820b0ece189418e8955113b41c414290f4863b03041ed820f04163b1488a917b04520c7449688ff0f8e159445c93ba8b1f03044a786530b66170442f82b10c8e083c104820b041a163c0358edf12de25fc482891d130e24ec2b283c70ece189488a90bb049e22722c7c94f0b66170442f82b10c8e163c4c3893b12b21894490458f8182253c32983db041e082c55189611236254c476893d128e1d9c37c858f12b6254435b887f115a17d41b4923092b7083c105895a92e70824105820d21de23dc83a496190be25cc49b89610f5525ce2d985c110be0ac4323894f0c4a24844b0c79f11f23b72490c0c10412082c10691152176452c07882651f820934490494f8b66170442f82b10c8e030449989e1129e2584114898512de26441d887aa92df083c105820d07320e5c3a88ea492c3083c104820b041a25844c88edf122a0f1c4b2d0ef20c20a1c88a49618182082c1068265076243ba4aec3b104ca452a44ec89d2775256e1bb82d092b3261c1d8897492af0824105820d1eba0a147bb4955818224941e3822912092536104820b041a43bc126907492830824105820d050a2092477c5c50b6617042dd88ee9263030410683b104ca3e2a492c20f041a246c1e383b112423b7c47f47af841e08343d7485f93ba217c4a5820f041a0f1c1d8898d1dbe244242fc94b125e008c00a885f13ae1dec05a80c1041e0824105820d1dbe263413290ef20ea08a4109898111ca25aa42fc0c10526217a47cd46f11f1240e551852691f3083c104837929aa0c52471c8e311f224f41e0890891f30ea41d5890091c724e44b083af12051e7e3cf893912c20ec44b9479f8f3e0eb41e1893c8f3f254c1d4899288cf3fd41779098818324bc4ad8467055e238c4ad84670cbe0ab447d89c31296266c25689bf018224c449489dc8183256c233820b0cbe083415682a90182266c0fb88330f3e249447c49318ed25202494c773271d249603780e888cf119c4df89d712b623ec9bf446788ce275c471895b11f612bc4e1446792b60aac3d580b108cd229e88691c9049e42aa1f4d413114e0fa2233c467123e250448583af1311247e48f8901074a24f248fc3a307762422489c1f7283d241e4a089a307622622233c20f041a0e5c1cc81db0ea6119a47dc0e10cd2119a47bc24f22911ed608b816b80de05aa3d7cf93070e3e823d5c209041603c448641c18f561ebc3da879d03811cde011801501691c863b3872080d7064c03547258cc60aa2391c7250e6e1c8a472c3730d0923863a887491c7e0e6a46ec017015a4dea469c39b072e20d630d8c048db7095412d906a8b8748c44d68c208b7f0a7c15a45b994ba189453045b18dc61ba43b145a18366026c9a4459f8b3e1682277d26d081112a69828b7e8807338c57b856519b5100627384df23710ffe2f285cf049e17f21fdc6c10be504ee01988ce81d715842b58d2480d7083c106870f073d00962968810803f0ac41c040179dd223ec00b801f004a03ac4b7806b02760de41ba899d130607d449285b8827701ac07589b50db627442c789cd003e3c1c00b896f1e1e23ec33680251df616c42df83ff08061a8c32389df0ece18948de91b1235e13bc26f8f0d0f5205aa035c06b1369021e84f8495214100a607882b6802f26d476b8029003e19b447d8017138a12a415b40298052005c47d402987fe100499989c4802f0ba401280eb0052005c1ff8135139a046c04384950dda4082043c02501d610043769022803f0fec498801f010e27644da813b1e62267209dc3ff106a35e4157898312ba08a409d45b9804a3bec9bc413b804a03ac77d83ff0806271474b87f50f5a202c9f689d10d86143c47d813b03ea05b21fdc0e525f20fec4da401f80ce0fec00f406b80ce) (ReplayFast.packedGroup 6 0x156c0eb81df036a2ff408a812f01621d342358eb3127a1e945f189491a2524f63a6859317da34941e183bd189a251c66147a58b2e157c6828a13095e24f4694446b8b2a164c2cb846b19fe378467e446b873e077c2ad812f016211ac0eb80ab036a164c4a18d0b140e14c449887a503be156c0eb8be3036a1d34757894987860ef46238cbb128f0c44342494388d604542c9855f141a12bc690893d846e28ca3d2c75f0b26165c32a8471297a3172235c5950b26347c69284bd1a250e7e0ef855b03ae06d43aa874d12961cd207fc28501fd06762578cfa825f24f40ce8c3f128e2524097419d8b2616545ce82e9043e06742c9893d19e22f6c2cb846b1c0225341458eaf0a623aca0cec2e9127a175c0ce812f26760e7c4a7894318ed0e7e3aa81df27961e941cf494f83ca1d6c19f82270195250e5ed8c990582250c6e6419d8b26165c5c882e9127a33c45ed8595177206740228943129906762c985951772156c0eb81df036a164c2cb8b91127a2f6c57f83c11b320674757494d9bd614c46f745558aaa32d453c8361184d25262ad81d703be25240da494b822a08da4a3c93d0b26251c6784949927a156c3aa874d0b2a164c2cb873517fa2e443518e2f25ea3b6478e87bf1e15251e67b855f19d1250e1098b72928316f42d78648833b24f42c98cf115fe14c40ce8eb2927b319423b84811da12306026804f019122fe0078cbe825f164c0978b0515fe1574585412f8b26319c0978ce887d30d942fa83e88e433184390433ba6ba2bb20dfc8c1105222fc43181be81070dcc470925d06761d1c041493b8ef2020c23149398cfa532249bc6390c7e171a499c63b0c8623ca498c4af1a1d24b601d939692571a9434e85c6924b28d45c4851916fd248e15888ae9243396c408491f966a0b9a283c507028a142248ec6f3073d246e828904d208524665f18a470a2a2faa48bc06119b124562b294509223085c23786190e69243e8999089050e45ea485c1fb031235cc2be93769213037c01549078d1a39dc97449059cb61294a4946c7895e27b2283c50710221b1c1714601a7e2370c9a745ff8c0216642ff419b805e066a480c5e918ad005e00b8cb88faf005c3eb4417802e105a383c0170e0d064600b819091ff005c9be48f9802e4dea305c0170c1523de00b92a491e7005ca3b48f1802e51f2477c01726a123b600b94989197005c46548e9802e4e92473c0171391034600b80d091cb005c9f248e3802e4a2246fc0172595236e00b939891b3005c98d48d7802e248a46ac017256122e600b929c913b005c93f485f802e4a62428c0172475193e00b864e8057005c01545c7802e171a244cb7b18a1009e2448b90802b009c00a81349043116c18e481f99ba52f23f9c20f04160dd416847afa056093c7f347ab8ba201ca3d0c82512863d7a39bc9bb20bd1c860498dfb04a6373a315c6c30a4229322e2c1dd1dc117061288d4e8b671654a5643cb8a423a720bfc17f0795163e1ba8d9687db173ca4f4389802e0a4c060931284d751c4a6c41a983ea06a20c0c68d100505fe12b826a825f15a4822407b84b6419a035c5d10c55008e06080230e42252c13281808047083c106806b25f6252c01183a31319008e4cd801702fe04bc058894b00d6083c10692fb0182171410485b30046170410585bb05621dd4324898d24d64a4c13283a900f625ac967831d1aa20c8c412895700d61dd44a5812f041e083497d80c1132224cc1d4822912e223944c24323a6fe26fa18ec0d70fb505fe06083ed0e4201ac18e8773025e030400e82090416083400a817f11aa235c13283a911b2239404088db0452416c4a0895682ff24bc097806b063a1dcc0fd86811bfa1c84060820904160834191858f045205fc132905b292a0a2c32090f482ff25444a4858d02fe030406183db003a0054040838911d9163e06080c306820f6c107820b0e6e25444a4893b0b1a05fc55189470b1e23b239bc3a90182099400e82090416083400a80810e6e2394479806f1eee3d7c12787ae8e6f0304061834107b6083c105837f12ce31444788aa30b1a05fc0f9806f12c6145c09f93b0864704bc390801d002a23e40ea8081064624ec1d4895e86470304107820b04520c8c49c88ed058201bc7bc4323818209941d4832311e11c86107820d00d64bec4c6438983e60e241c383228b1f145c09f81f300de4ec2191c0c104160834114806f1eed04be097894a863b529c060412f825e083c106806b25f60304132898c825f252c107820d00d64bec4c6812f075e06064b9892e825f1cdc107820d00d64bec060812f122a194c0c083a311c6242c47c8e2106e623a448b834111fe2414114813d0d720c8a0c0c97311fd04be107820d00d64bec104820b0562242c48f90ef20ea23dc47f406b81820a4c09782b300d6252c09780c11336263413287210f56163c0c0885f0f4201ac3f9831d12951e862c7943a8e431fcc3d5894b0b6617041068647229618944eb431d81821da418e882b0fe2206463e92c113164d8c487458f8e4202c42c747218182252c42882650fe60834286914b0e4252520c0c06b131a06043f9894b0182083413291470f42452c247850c8f430304097829305661c864a587f3018209943d5862901e202c4498894d1255060603587f30f56252c0608023002a06044848265016a))) (q (ReplayFast.packedGroup 6 0x32600189170861031e001820b0e4e1cb431d92ef0b8d009e24088770809000e0018151007603fc0e180f103be49ca001c0c703ca032c066800307d60544129824f1d1e24d46f540038ebe1d34093867f03ae00dc06680271b7620ec3c188430f4e173400183eb022a05440cd85951bfe06f42fb80fd0192093c6f28b531be6168c9ad8c03106d06f60eb8037019a009c6dd883b0f060fac33985f51c0a0ffc06540fd83ae00dc06680271b7620e442281511baa03f2093c15108a22e9c0de81d7006e03340138dbb107221140a8819b01fe070c0658dd51bca2d4c6f985a3095203ec0938197098106f606681bd07d5114606683eb08a206f46f54027819a0fac0a8802701fb361c07e402783ae11d424181e51e3205441278ba7004d0fae0eb803701fe070c2c983eb256603346dd847308ea16040f287331e31009e0eb8475090603fc0e185930b2e38140138dea87d71694369883b0f0620e442283eb03ae054407f81c30b2a164c2cb80cd000617342fd86730d0e381406580271bd637546f28b53097d1a1e62081508b4b20ec3c181d7019a000c96644bfa1aa37ca1f5c19b03ae39b43e88841006e4acc73183eb08ea079478c44a9819a300c0658def03ae066c1278b3c88a32e9c0a843eb81fe31fc0e1429b807603c411bd2230171075e2ca815103ae1ffc76c89351bbe03fc0e188671b3e00d42d18c031daa03ec0cd80cd0196000c2e7824f127a086ca0a8b7b0f92145c183885b282239820ebc1e51da2054407f81c31d0e075c76c8c7f25ea2d4c77586d31d96033406585cb0006094c2fe924b1ba905460f28dff033605446b18ed11bd6175406680031182096c2088e6324ee1f2c258884683cb03fc0e185930b2e11420a8c0cd000637fc11b8d431bbe00cc0f284750b9a102441c883b108a1ff49268783053612bc24a85fb0d0e054214dcdff1a86000c18d8e3502a237243438dc501321e2c149829b1c0908de0018dff0336173c11b847500721024731883904b61a1c63a8845249a357c24a84191c6a011c3418d48846f173c001819b01fe070c2cb8d5b046e096c20887cb0f061e2c2fd8eeb095e12c42478ce4846f37fc0cd8d5b1bbe23041f541e58b9a000c23a8dff1ace230441c8e09108a096c3438e5302a1077e00c94aa83af1d342ca875b0a221bc49e9419b85d203fc0e1819b03ae0bf40ef41d7819603340cd824f0b9e07943ff8c030b2a3acc4a88eb7006a1364754840b10761e0c25483fe833716940f2819b03ae373434782e9097e300c06580cd01fe070c1168e050b9637bc3ff8df309b2000c6ef8237006e102c650883b0b561e0c69b86d30ce617da11bcdef1bca38146ef833b0ba200dc763419b8b4a075c17480ff0386066c6aa8d431a9a0bf47a28d3e8337066c0f281d705d203fc0e182370eaa031c3ff8f451ce51d560f2859505fa2fe475b42378b4a07942ca8bf91be5066e06680cb04aa16940eb82e901fe070c11b8dcd097e1a3c08a822d0336172c7024237819a032c12a800303ae0ba42e7819b022a253c11b87550bfa221c44687fd0fa60b1c449831705162a623aac2550b2a12a20cdc0cd1182000c2ca80c70336481453145a585d2087a224c0210501079622481d71cb207943ad80cb044e0cf4916894b0892075c72c868f05d21d6c0f280cb044e0cf417180132485075e17481d705e612fe07f81c303bf169406341d7857e11243aa81df12a23a0c25f839b180624d47598d55005e0334065800304aa01343ff8eb703ae136403b87910ffa4ef41608a7292a30ba44a7cd9901fe16940e144499bfe11224a6d23d05c5112606584490682252a224c3410eb60794113833d068248b42248dcd05d637620e3c287038d252e4a5894d1b220bdc6cc494d85f60bf4741494b9ba235fc17c8dd8906f37bc7558d7e824b057401b8125106d250e0ae89a083d3175417d81e8898b13141ae835714ed1316517835916ad06661c38198873f2a9c2384127806e049c95e8406867713ac93d41e9881a4d5c73641d79aaa056c75b412f86762bf207fc12f01fe250c1cf85950a4e253c3518c470266031c08b8b04825f165409793d3098a032c0f280cd03d2075c0ef8e9504a6252a262c4c5025e032c4a580cd0b2a09549e98d6a898b04bc06580cd0b2a24d44a5824f27a637ca097c94b0e9a1d6c3788951126a03fc4a186a3188e1a6c36980cb019a000c601839f025e11cc2ad8593049e377c2e6840510761e0c2fb8953046e12fc2628a9f129a2c0a4a9c6731c0925463a689430d46032c066855b0eaa252c343933b0e69253e07f8a9a929703fc5bf4931926233ea343c22718ea09546a140ff8eaa250c3a6855b01fe1cd22e0c5c11acd03fe60180ff1daa250c60180ff1d660e7c3a681d703be139c2708dab1e3a1ffc1fa894b0e9a075c60180ff09ce36ac2708f1d0ffe0fd4759839f0eaa077c082839b183d03fe09789430c761d540ef84dd09aa136c6b2894f0042031c111810507360a047548ed11db2377c7308e430ffe112434380fe929f137426d84d512860e7c3a681d703be3aa46cf8ed90ffe0fd44a5d2211b4e307a4a1c39f1296250c689494b8b2603ac4a5855f1621252e2c9894981d62c2a4a3c55f0ac22c443208b0c92870e7c58285931bd924f601a8e0c8f4b0044010813488d70d5c593439f873e) (q (ReplayFast.packedGroup 6 0x3162583c8e9160d34fe14385d31302013c6b5913d04ae49dc17486ac93030a2c1438f8a842b03cc07680e5041a0264602940f139a16d46d38215130243347b485cb1a7e12fc857843d12fd34fe71b8d5b20ca00b44bd498185163edc8ed825b1b45085610a89cd281e0294072843d07060e0478f897f130108560728d3f042935ae0188d7e9a7f0a2c052843d16d6096c8ea8d3f23c50856072828b014a10f45b582151f7235ac7da4da7980a16d44e6940f065e06e46d1c43d16d5367e2e98d99806225ea197c243065e3caa4bdc25512f5215e23c8856937b26f47b54d9799b24f3c4bf49b985a60c2466c89b89b2309744dd4d8d8b5616dc3544d7f84b63a426b5c4951ad535d61428fc09ad7120c6ba92b29acb17541268e4e9ac751948b14d5fa39a0a146db848122a912de24a84b7298638d2578c36906c62bc24c0cf65215a26044c84d5b90a20e026aac4250055353e7048073195f0da41b18cae9a9b11cc7114c938c12324a6a4d05b05124182649c091092a324c6ea4d47a27e0a148d14d43a1ea0a1488a4c9181e23e52579c04d049a26aa575cc9115d62b841d88af29a7f12544c84d3b8c36049a699d2a914f531fe1ef838f18fd10be001842f01fd3496367814b067a0c0c551479b8b561e6a690d1151f8209548fa4d17a7b62bb4a498aa299ff28a4516835b147133f6871825d1edd33c60dc872103ae090a65bc14b0d9e0b4c19f4c89847200aa575c3a3077a2baa264c4c919120ec465b4c3b99b230ec1cd4c9187760f1c1d78c9099b3336465883b1190d33661de83a3192d30ee61d897f05b207e405680d1097d330e1da83c107862bca660c6370c7a217c6134cbf941a0cfa65cc35506c2306265acb550df22e2a286c0b1014e143447f4ca18e9a191a64cc0a711fd31fe07f810912bd31f63878e5c98ef1d343884c758bae348c3234c6b8c8618ec5064c678b4a4efa0a6c0190299319627e852a95af117c3ed4a9d95ae34cc54e4c6189fa149a62cd28d0b563caa62bc88d0481309e5068126980702b44cb4b7b96f610f25feccdd12560dea4edd0ab13b640b25bdc4430a424d325a9c7710b45268692192bf001e2682581c65f052603041f1877711e6049a576c51125e12b6e0eb8246954f049c0eb8a0d048d2a7e1968126953307fc1c0832b01fd141e94085068e13183c38485c694ff230c36585c694e729cc65d4a79884617ca539ca7b0a2a3302531c3e30ebe4a8a4cec99d1eb605747ed4a618bee200a52ed2d1092128ce3af8430941b1b3436485c693f73e4c1438f728e0f1c1c4f0c1910aad277e27e931693bb0a042de82e68c33186409349db85ea45ca4ecc6e50dd6049a4ebc92b0c1e16c24eac6130b8d0536010814c93a743047f784e721c1274684e90a709ce3f9a280c50102991bbe37386ef024d273660285ad2519272627e86d0938f0f1c53f49c5a59e3c8a4e1c75f11b1270682691eb09ce40da4dfc3c715b526ee01985cd1d211bfe32686ff0b8d26e643e91a2936b465423a9198935b10f427f8442934f026464d49a3812e02d24d0c5ab048d267e2f78e7c933b058c0ac905493371d342e3487d90fa47d24ccc93f2926178c8574997848e23e442880fe932723e440e49918ba2120c6ba88a0931f076c4c6c1d3036925fe4c6897f15d926361de83bb15f9262e0d881ad01fd180604c861d25a2180423849899b5e0eec1de8abc90af125418dc31b10ae12da4c3c2fb28291e662eb8798930b48dc21e49838e5a16924c0d0b1092a42ba4bfc3c7196110be27f842e927f173449f497d9c6e4a5c25f925692f701342f28d4692f317e405c4977949a175c479497591f203fa4b9c105005525c607980ed01fd25be0ed81e1022525ae327850e92cf006c2694963821205324b0c7570aad257e26082e292b7153c4acc61908e115362a685c492af0e5414049558e0606524a9c0a90055254617a82fb22d9063e0c7894f831600aa4a5c59724ad24f659a93b4922701bc0f9836326a6244a49cd4d90109020e1698082925b108c21c451b89c2146a206c5d50819245e1c482a892030a7c052488d80be016c07f429783b64a7c9158661094d04460888699052d21f681e8fc104ba477402788eb0f221e5c4228843111a21f48eb8fc11ace17342558f2c91d7013c12e8159005e01da0f2c05500fa014c0f248e381ea03fa46dc38f01fd235673784ce918312ac5ef48bb835603fa455c47b1d7d224e05080fe8dbb17d41b486dc90ef175c11588c50d121a2c3ad864690b71b0c29086f0908f1b3c0a581291a2e00ac068818f01fd20de41b884702c6056c7f348479ec605747a34837a8d23dba001c003122d1ffe00193968ec7000c496475f800624023adc003127116c600185b08eab000ca47474d800634ea398c00313f51a4e0018730865f000c1974539800614e2348c003273518ce00186328d0f000c45540bf800602fa232c00308c917e600192ae8bef000c34845a5800652222d1c003292d165e0018c6a8b2b000c4cc4593800617e2260c0030d2512fe00193d08953000c471410b8006042a228c00311b50fae001936c83d7000c93441e5800623aa0efc0031175075e00192ee8387000c46a41bd80064a1a0cdc00324b105460019248824f000c3b140ff800607aa07ec0030d223842066ca3521e22dfa065c4a52729) (ReplayFast.packedGroup 6 0x26b429349bb8846149a4dcc5cd16b6101218dcf3906360d5c1af8a7c86370c6c628497d8d9617ca42bc6cb14f11cde882909d049e46b2314c25304b2418a18dc36906ca294a064c3df01fd017e6ff82af06361ddc33f88830cb6196490f862901e603c402f8e5b056219b4043875301ca32f4064885701624f3c94f81ab035a25f439b8b07099125f645b89810f924bf44bd4857997a215c4ca89890e6d215e45b89810f9209544bd8989006600c485640c980062dec06447c9a8c20a2ca30828722911cde4dc87d5217636647e046298e9e1d8433f431b8fc60abc02f8e5b056218a41c08383063608249468043003e34942d580611ab610d45c1860486370ac4314838305d20e0418b831b01e20abc02f8e5b01ca1cdc4ca852b13721f5402682c70fb21ff43ca87c900ea10440178d311fe91f566a190708a5714ac7ba4737856218a41c0831706360abc02f8e5b0cda1cdc42b85cb116e09542f287d5058d22de6a48287051643ba42bc737056218a41c182e906360abc02f8e5b01ca515445b94608e6f0c6c07889808c530c6c07887e3055e017c72d866d01ca18a4104928d008616ac2e48737124626ec4fd47379cde0cf4477806101362ddc21a4629863603c4157805f1cb60ac433680e5037218a439b88af1cde43544be89b90a4e215a583cd5f08fd215e8728857225925f62938fda8e6f21b4855897d0e6d28ee2e7897a8c5303c4157805f1cb606e43f182b118b2008c4578e6f067a2c1c0308629170619fc3b98b61171e0d9c51d4c5981e20abc02f8e5b03720c6c072886d0e6e01344d5944c93f744348e48fb31b4e46ba00fce2b003d26ee4dd89fb14ae0a248768da7226d295e8818da7232927ee89e8289234126ee7c482891f4525f642b91c890fb24345b548578b9e3662423d13521360a1c8d1431b81e603b407887e3055e017c72d82b10cda0394a188c05281e27340ef884700c20c6c25f8381124606e44c4909b2342440c8d18d9f1f45211e42382af180a16d40768099272a50c407980f10fc6017c72d82b1086a26b442b831b0701215e157940f286203c41068099108e30142da80ed272a017c21a89ad12e20e3c07988ff09521f8c0ef89cd1cb60ac40728e6f0372248c4c493c72136440c8d188b71f45211e1578c050fc650c42da80ed01324e544e680f301e2017c72d82b10862018418d838103722daa07ac65b0cb20abc72d82b101ea0164684934d00fe10dc01187611256211c5fe47e78412176c49592be8fc71d243f3435b801e00643f18220865f16d421a431b8c660b2e19e8d6f067d017e15882af00be19fc3a980f111060c6c19782cb219e087c21e92cf1b2e4772165c88305950cbe6ff80f10636017c33f82af0cb235e433680e510fa0d6c10a90c71a9a0cba1adc883197a215c1ad90ea90fb220c65e897d10af03948428c911ad6459a18dcdff06350cbe6b3883b10aa12e218dc05f0cfe0abc4418d7f01ca19b4078805f0cfe0abc441831b056235e432c832f1dee00643b080f3111a172c2f18981042a10f442b92951a3211cc0588193232642b44dd8d6704ba20ec84d878314ae370242bc857042a41ea18dc66d055e017c33f80f1110603944fd831b28c10cbe197888301ca21f410a8c5904aa26ec631d077051242b262cc0e5042a352243ec88313010cbe441945513f60394197828728c10cbe8418af322a50c2601c85e5049e24fa043c023002d017e6bc82b1055e19b43a487470e9e1dcc3bb80f100be021c184832f219e087c4e6843d060621f48ee432f9f9a482c07980ed01ca00c42e7825b12f6447c6d782cb281e12fc4c491dc8613021c7e6920b236209746d142cba2ae0a148ee4087865e0c24072843d010e113c07289b9042a431c4dd89951b5e25c416590ba937343ac8b3835b850a47d2043c43d009e0d6c10f928d0b5617242d68d4f010e26e462c408798c6090c8d780872219353e90491c91a9e11cc23a929524190d6e65e835b21d642ac6c890c686b7013c6b591c904ae49dc5b7835b16ad25f66ba8f7486130cbc21e83090a563dd410f83031f8221f61cc8cd88a5735d47ca43099fbe3ecc631852b1eea087c62c82d30612336443e452b84b22daa197c0f301da0cbc60285b5139a503c21e8b6b132a36bc4be84bf08e625fc7169452865f30142da89cd281e0cbc4ca8da2842b173c6b5405f81e21ddc3b9874f0e8e1d2415882af0cda017c6ff8214804b00942954da7806625ea10ac2151aff35fc143828b228535fe83c8289215d0c6e14385d31b4d017e33682af05621d243a3874f0ee61ddc078805f089e19b415782b10e8e1dcc3bb80f10e921d3c10a805f1afe10f40728cbd1b560c6c83d809b1b7651841658dc1a15a120c4508839108a0e0457694171cf242d26ddc02301ca25c41ce8daf1ab63364830802d12f642e26d7c32b070136ae1438da7851635ac8a44d7f889e26064c08f5f05123d9218dc479096e125418d90829a7f054477c405f842a039469f8d7f1bfe017a043c2551375017e21e8023009e03940798d3f197a017c4b88087059725fc0c38cd8810f426c85684831a9d017e072843d009e07646d3944d2152120c4c889bb1142021c0dc883900be315c94b884511d20b2a6d3cc6302962c1c576852b090643026bfcd7f087a365a6bfc43d1f463d94631821f0616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc02f8023055e03d4038815707c21b1447b81df0cfe06f632d801682af2e545f58bad17be08a440693ec81eb1ddc00f805f004603d43628bf307720e9c5d18bbb15a21a9462c81bd1bc503d603e862b055e017c5ca8a4717d62fcc5d681f50ed208a471483ee80fb0ac402f807d178d01fe7668bf280fb03d403e815705620e042d98383055e03c4296807e86070e9c5dd407f9022248472d83030db501f607a85b300fa0ac41c086cf0706007c03f92cf0b2a307a03fc0f50b6601f402f897e80fb0ac41c0814b07c2008c0fc807d01da029c47f8425087901f60fc80ef00fa01fc4ba46df825604b401545b381ea0d0409bc137055e017c5f88b95148e2fac2d9876d03ea1adc1f7882f1056218c45687f118421b7c2078e971af22f7a36dcf250db644ac12690e28b672fc45238beb0eda07d409f939c89e7292c1df8a1683bb07742e2818718ed05b61dc83b7159503d66a1805f055e23745ca85b302da1484221852101e905b61a086ed00be291c5f58443027e0ac402f8bc703ea007c01182af00ce01f403f816d17c61ea43d68861105e0fbc39c876909e62fcc25d84bd17da064438185591ae602949698c1e91bb017c1578511172a16cc221851100be03d448c45b387c2024c1148bac81eb1b0c3bb8023125a10e420e80f50cfe15242d9899a803f32bc078801f055e19b40728bcd11b92e4e5c9825704a241825c9cf6504963df246ec01f0562017c33680e5177e2374521836317252f366a988dc94af295c5bbcb772172095c7df4b7784b209747b24a57a342426c12d8fa291bb23744e1c9c31f7e094488949c384ba094c7be48dda34246547d185cd14ad0b5e16b909b20c2094c85c42d791ba0964125911282af017c5e7401f979a0ac41c1801f01e20d045c9830f1219007e078843d055e03c45e68e5b121a0abc72d82b107020e0c69282d7003e051c0ab8434803f0ac41c18303055e396c1c08d25003e4fbc3f18435001e4b7216bc2b107020abc72d80230cba107c9c582d70286010c302802a85af2ddc158838107c20e0c011801f05ae1d443f189c3126e18442ec864c979b1bb46a44b9385620abc02f82271cb635e45e68a43177e32445c94d539cb610f26a4c0f100be33c26a1c05f17a133c62218bd099831d6c3a685d70e4e1932657c05f164d32460fa8e9725360f9a61dc5d1281218ba5b7d0a52382096c7d64b2f965e2f241b18a48965f0d941b48a4095b32c74513834d163120364068e9695a3196432d892a959f089c12181d78126075a4e1c7731af2270c90f4a779546396c13949bd8cfe487c68c497f97e6291c5f88be312c348d4564492192422a8a09bce3d00bf04dc992805e924732bc53b836515111c1e7da919502b240ba25bd10504aa3e9209bc2b100be19b407282af026e11cc3208707091a02c498680f112fe21f472d892312c2534c83a90af096e42c24b0d1db229212dc8f149239f6e3ee425b8f8a91bb440c12791a08e0f017c09b8641055e0ac433680b1091e4c34078843d1cb61c1c4c48aeb177a2cd44a3470781ca04dc239805f091e03c4157843d1cb6237405886410cda251c02f81370c8218fc24680af091e03c407980ed087a110c31c80230e0e248c29347078846109438349239246148443b892b0302109c0c88552924707744b048dda222474c85b8d651f79209685b8fbd04b647c23abccc315a20ef456c469391f214e2286c9bd050a20947c74477804623740da41e3875e2b4209bc13707c203c402f867d0cf60abc158802303c618dc31e8cc1141a16543ad869326c21c0c10b850d16d633348e69193014e02b4428897111ba08fc23b8bbc8a1b078c09b83e100be18dc011863d141a1d6c381821701da03cc33d8693055e165433e8cc101e20ac421e8e5b084e143460f80a7015a352223bc48108ee42f4142914c8a1b47344868b72858b0b4c1cb41e380be008c33e8137191616a46a783e1192208aa09bc1e300be04dc31b850d01e219f415782b100464c3496f8acf11ee0b143938cf0858b4b7c5a38b57165e28bc5b781f50eda0fbc417880b1d460afc794892316a1078e1588381026e1a8c1bd413780be03c41578c8b048604dc0dc850d056219b40728b7116ae4b7c1de91951f46426c8d085d514ad04de28680f10562008c072837b05d2350c0ee875703c6024c09b82c5187626c46a94d4380be008c33e8c8b05620e04390837a96b72dc41de8b568e431b945ad450d8a1a017ca128d5f159e1c841588a7c959f3a0471d82851b9d275e1c9810d05cd26ee1d183bb159d23de31e863711e61c9c3ad450d8a1a03c402f8023088610f447b89bb1a85248e1d1940c91ef19f447b87270ebd143602f80f11abe0abc6458243037219ec1588443087a275c49180f301da149c54684250a1a19544c489b516e5275e078805f0886322c2d4867b0456008c4eb4d5f85620e0407886ed0885353e2eb86a8937317944dc4d4d8a4e10e26a4c3e110a200ac07f810d067d05360a680fe87f710dc1fd4d438c7a19f433d802310be236434481269a13175c53c446d804211b2648c6c516b531b65b0835118d93166474858e971f3ebc8e2825b214d2d6e3a6892a94fb28d45ae834d169525260a88130928f29f44a3894894fb344c53e8d0a960f2dcc5bf8569157129f62b28947160929e62d286a893f7) (ReplayFast.packedGroup 6 0x2dbc8e088f304022ce44938a2f168e173c2ff86031d72221c0b48caf0bca0a4c3e282b3058645b491690270d0a33b20a9ca4d0d6a4b2466e87770b46007c5b58c37037237ac1098227195a3d8c1608219076a0f9c0378153105e3a4c4fc41619b5e087c0b083ef96de2daa0b4d10716721d3c9648cdd0de2168c3618b4716d231bc9f68da3101e006c3d8933712a205a20b0cb6b02c2084c61b416182c22a12160ca550e9e4b2466e86f10b4a168c6d181d70d86299c121923700362a0c14f909f266e13ac84390a30582134c63e8a7082c3087c6d78f6300de05840ad8cdf186e28046f78cad076a1dbc72483ee9be31b0c52642b587ba0ad26f5c77703724b242c882ad159d36be6f583670b2230542c88dae9bdf06e49648dee99fb33f412b82591fb137be3bc859105562b3a6f5cb41146a0d1c6f58591169537ae1ac8b5c95eb1dfc95f8b6e86bf2bd479c8a4906be28f26ddca2f068e2d1a6d7c35d068a29aa53fca7f16d63ce41af8a88986704341ce4c15982a29541a88b3896eb042417244c58e7e1bec05d435798660d5c2624a6d9caa2dd24a7cf3906be29b248dc4b113ed0e6e47384a084ef0e641cd8277129d17ce2f982b587c60ace15a82b289c7413448d84e31e35246e8268f27123529e6820904b09b641424e0c9c123a11f9626e91fc8be717cca6345af8b7a16ba2f9cdbb0fca37ac1c08383060e17cc00f87e31c9636ba2f9cdbb0fca007c1598deb0702197c2eb867d0b4a29e432f80230c7224dc506823b0be537b68f7867323d937ae37684389bcf00ec6c389169bcb12c49ea4c45988a27f26f1c641057934166948a13095e341268fcd1f0a2a2ab26f0c4ab19f5377e56481771775376e313828e9bb32c2428a8a1e9baf0acc98e82bc9b9b373467442b5803e0ad26e8c0f11b91373e8be91fd23ee21a48a74dcd99de14545474dc980b236ba6e3c9c52171370e7f484e5215937063968727184d36ee6dd87e48c5b18b425247bd85a61ef4165432f894a0cba388c6390e221d6a6ddc059003e36be01d808094f319f42eb85a5198229e43668d429a6b129498b41918322156211bc03b046d2cce2d5931e9453314469a8c5116660d545144dab8ae2149a5d7ce1b06a22eba6d3c037264125d6327850b086e143a084c10912e936466ab864a90af215c42f4a318922129c69e474f8eba1d3c37845738ae628c2516ca2b068628b269ac3691b212f4e58f8bd50bea2f4a5a2c35d168933fe2eb874d0e4e191a672cce51a1d15362a6873098672e6c51e8363162d309699b868f0193043408480c905c12d7e6288b390bea30e25a6c53f08dd29b61a28a6c94833ce41a38b4c86af0d741ab8a4094cb0d741ab834514c92bd65958e41144d29fe6288b4106d2296a30cca811866045c57a405f8eea017a30acf3b0b4914fe30a8618899b14fc2664a3f989e387c4fb44c59c8e289a1b3ca3f098a29fc612431b863633fc5af83671e5d2d7e69a8b5e9b47168c56d4c2f878e0eec6174d9f8d42070a6ccc5151895365e30d861713b136461a98a4e9aff1ccc63a4d7987c21b143a64c2787c2309a56ccc550c5903d607a8ad89a3729cca0180cc81eb03d45d483511481339655485151a35280e5018ce5095e33ca643c3bf190d35d68e88e0f21690ac63b882b08e431bac39045af8b5e191a6b7d2031c1e43825e2cbc506291b1e5c386c716f935ae47384a69247248c89c4d5f8ea20b2a6abc5d70e5a1d343244cc3941a23ba560c01325ed27164e282fd05e240624e2d17905ea40ea0f2c01903c9031e32180c6837f157c0df49bb93762b020b6ccc302d926ee1da89ba8edb007c4e241c78ba6071a1a7c76d069d247e347891e99a71a3c669493b86ee24ea6a4c03927d124de01189368b43122c2d049d78d2e275a6a1c63d0c6e008c2e341d7844e075a699c01f056534960f6928a82730ecc09c41298d9e04a2657c2551c99239678a88e49923008c4654c77894a396a62cd1a908ea46ca610c8d70be515b62b68b04979b038c07f4bcb83621242597cb2f1f092f26241847523692afe565901f09b2469a4bfcabf12fd2e9659a8bb8972b481c24292029597135c272902494ff0d8c52a4a4b94fe292a3bec77d1072102a55fc481090a46ba55ac367156929fe699836306d2331a525cb5d17120d9c51a4a3f898a2ce234cc6991cee23f2477cf1511dd285e288941a9337468c241919492ff471c24191aa92eb043407f456d8ad215b4689492d85b20e5a47fcb8b146a2dfc5ae8f35157123766659037216a0bd48ba407ba3da42d47dd807b23b123663b48d5711510e961d28c9691870284141473182161cc2430c6c31a5d20361dc8b2c8f373b6c5248f2f17911ce631e877311b2217c461465791ae049a2d9ca7f024d01f65d2807d173505b60b68eff179513ce3b9873480ff01fc5e3447984861e6c12042b191e61c9c09342af911a4a5a14ec0a7015a00aa0efc4791f8507762798a4082af06240ee41378292326207ac363069628fa00fc01f195d01f61df8abe80bf1c0c093401f80be2f44158805f178e007c03e805f05622cbc1578bf1172a291c09b876d03ea4e7c1f78bdf1056195c06787f1053a089c1148e6f1759007e02f82b1003e2f1a038d3250371007e00f805f01ea01c403f86a317460edc56440f586c6291a038c07d0c56)) (q (ReplayFast.packedGroup 6 0x19049928c76924f007c5208473124d290606c8963a64a06e433e801f0cda311434280bb0c822c9c4a2cab9078e2e2a46dc8af066e0c6a448c96311b513262648bc08f17251452082890c0e30ec8d691050b96179431788910f15251689e9137128a43b2520d1c9235e44344a2c5bf18110cbe8d08fa3232a440c0198c0881b32acc21e877b05661d2c3a480d9115e0c6c73786a5066e0cf415492d1028e0cbc38a40d99bfe0362300d1a11f4632bc88140d995661d2c3b9877b0566036421e8153003e06e43008c29267a2902300c77b0566008c300852691730f0c1de8b368c030ad4263842509ee306c05580b3054218045e588b881b3007c33680bb08e631dc4a294cd01b20aa263bc1b9164e2624622d09b2342465418491029567054c5598526867319fc21e8003170509e613c8c27141a0e4419c4ab39cde311445782ad003e0d2434280bb0cfe220c72f8473056a040417483f51922073c1ce8dff037229243838ab31715167e204859f127d31be441867e988b007c6228dd6985335841548389008630a2622c2ad0cfe220c6ff8c298372306e4238b2695d307bc4f14ab3878e0ec45594a29875e32aa4a7c3c707622ba21a4c349129e28a2524ca491c2d2e4e86f84df1fe92da65b48b728e0f2e4c51a87071cc63d940ac8fe895630f1c558458b8b1646f260ac03300723d8a520cb730c622d12516d1ab1cc6429a423ca2d1482211a609cb45008652c25e4d1ad1f4a096c84e4baf9f66443412a91c8816f17e405b4b6f8ba6381c10e4349869228a24dbcc4519651ad64db8cd4868b0d1435a8ef496d330a44f64b4798a2146452d4b45979246948d74813a32a06dc84d437196522cb43118b2084370dc4409821a855f075c1574b2582120b8a57ac48f01752b2e651919495131dec90f4a8384720aca032c42500c90b067b58c931ebd092620e8b2482a7054c67840f582a60b04541877719ba4b242d18a89049203d2544c01f151109265418a4d0d821ddc66e92c90b460b040a982ad048609245934a899f5a110c59d4a838582007c0a9844316763eb45938a4306d22f52160c15315060b045264a63a62e298c3924a878a9a03fa4a9c0af12a52a0e0a986e094932ebc1a98a4894ff19cc2ff4a6b941a0cf24acc78d1e220aa21f7c4730c9505a6142919c82a705a40a98443264a25645b5424994d64ad20a9ca8707de05a4544928d0efe16ac0a98a6b049229fc541825d1f220a247dd4a83a2c20a248f64a6b950629ac7c04a8982d22564543c44316d51f16334891487df05a41f78dff02a6293436286c10d7e007c36982e908861f143f1893725be51bc05d47c592b219b43e24a8384a609447ec4a6b84ba094489543ef87de05a494685ab0efe29ac2218923003e1dec1568685088e4a5a53fd21d04ba3f6a535c3ef088605a4946877f264a1f8c491877b07ea07446708a85067a0d541b48b4692b333f45b743ef82d2110c4ac8a4b07dd25662218153003e05a4174877b0d0a02ec2398a8512b233841b48b6a92b342948d48b6f1cc50b0e1618d6305160a1c8a242c38586439248ac0e1055123865a5835517111a9673781e125461b3419e43cb85520aca0b4c1690795156614f870b0566020ca074461813625621a9c36906a508860208101025602ac015416982d2008c0a9877714fe1a8c3528a6b0442088c1858013149a4b2436186c511e63b4c68d946f07ea238415681cf285e245454d84e30b12161423085589347268c1ce4a7f82d21ddc0118153056a29ac34e86a5286a088c46b800f0026293496486c31b460334769844319aa2b2c25bc4b7235929ae0b487770046054c34e86a511ae293436186c5019a37ac0dc82b3246e19fc52686c10d3a007c49b8439274622ca533d46f05652456992816302ba24547a582891ea11c2e14f870a94cb049c3af86d094a71cfc1594a4f85660af406a82a894830a2414590728b7f00cc01b8f4e86b72a1c2fa8a8884934bfc2df829f01060d6c1244a39894212942f54103856a040677c8df5020604044b893a8945b351c855430d8082022c15a830c933b07ec15e48379c420ada391c10905cd05a60b483cb888650821a9c35314d50c3607980ed1a7d05a60b48443150905a639181690c4a110c66f41698e464b241e58153088605a448a822303720c3452b83bd07620f1c57b946f0b7e0e646464169a64a1a943518c5f0c8e28b441b899d106e1a8c3528c5f02d128b61868a5724aa28ae1d88c94933b058c0ae82591eb124564ce93de8e47054c351844319c51bc663b9316879724941e58153146a058c0ae86a3019a2e2c36186f10ef229f45ae8d7b24c60ef45a48f508acf18943b389148797054c66e86a3019a1b0c3788779170e033451a8b7f17162d7431281f5283e0ef45b5882d111e1c8c2b3856b07962dcc55c80b10d8d28061568e5a93f337f435649279e6602ea407cdfd05790d264078a39069228aa407c36114811f168e08fad214a17fc9b384108e9f16bc11546b5968a28b21f3c09906970a8c95341538886054a1a2ca65068a294c1a58a4e868b0d8c1a88c12858741fc14490b485831b0c48c420191ce0c720b4cc1b050a295a0b0cc151b760d141ae8a6682a7054c53f815328422bd45b5415397a236bc369821f19ba4b240b0866d003e1ddc52680230b46054c3bf8fad214a) (q (ReplayFast.packedGroup 6 0x15762ae8c4696cf01046b0813496c327cc2588bee968f2d1c6234b5ba0d2324c8644b59898e149a3aec7490eb92d0e6a981b8966f0a9c0dc4acb9596426a384c70907392c8698b8440947348dc51c44a3894a396c25140db81b6239c3ed49af8a2e1adc09f89af09e9004e0098e68963b17942e68e669637036c2534b198d7204f473a4b0b87be0b7a56bc02b01b62b5a4ffc2d31abe0e624c6c9ff06fd1a4e2538297131904b60968692960334d421e4aef9b820e02568c033006e3d1a562c6ef0a4d128e25184a101be3bda559c88d06562f32502c4f7262d280e5028a0295631e9409a8851020a0cfa1d2c32706520e4e1c985c501fd04be09783a5190e0e141d9812e834742e40d191d4952f093c7a44a8793c62a5c2578aa8940b379450284ab141d2426a7f8b728cd719ac09340db81b62422540c4a701b61542520cba511f91a1e08486869383138c4e048f79aea23dc7078dce92fb3bbc5c844cb885225f2236c4cb25c211b474f450b8eba142a511d09720ba09547b04a0d86ee14b24ffc5271546249c139466b83ae19aa4ebcf9921f6093484549c99efe093c7e449c7a46e0914613439381fe0e4c5ba496390a20cfa4abc7031b05255632781950056143c02e80fe90af1d4c42b4869a2fe45448ff886923f10e961d28cb08abb157461f494795022d9c03789fe8d2b2cd49da8399072e1a5473b493d9d3232ca481c9030701246e588855f16150b26164891a8adb15b4674454d9cb6090c62b85eb0bde07640ed854d0a1d15762ae8c4c924f4ed459a88fc9237090c62b89d703ad23de86c907f21a221a484948b986f217ca449cb0d13ca12bc580475d8ea21d643ae85b281930324171480da74648dc3e2478b86e617ca388c7c5246e3672383c93d28711a763af85c68c5718ac61f465b988e18be6cc8a5a8c57246c627460186ca288a2cdc14b0d9e2a1c1394595835e25e213cc2790c5d154e12181d70e0a089c04982430482315c0eb80190036255229ec25704ba439a267c3af078e325a262c0a112ad112630d839108921a1a213c293195d0e9e2b58ab880ff01fc1d38cc9078e2bba1d3c3bd07762c421b3c03700663d421a3ce390b350d1604e88928673004c709432f8bf24ea2168c2d112c6286a168c3bb138d088627e8a6482c333645df8bb3074e2f5a0a1cb5b163d04e61ee887682432d2c5a083471469036611080d902c20b4409086c502862a2c3478427045603640b08777044204840e883f503b239bc1f0813906720d9a0b0c139044203640b08023068a0f7447b887682c3088409c80d9068a1ddc342801f088e1ddc33f921f16f6058209cc22101b204e436282d10242050c54584270d1e521433686c505a21ddc09081431516109c0e883f5065d109e0de85948273109c110933b084e04e400f84731825109e06c8023084e10cc06c83cb084f04e411080d90cda0cbc23984c4865f06e415984270526180209cc13904424cec06c8777027219fc32c865b0fcd04e606c802302720cbc219c2b511ed0cbe06c83cb027106f60118659037904e611081390cda06e4197842791722c5c4068b1c8273036401183dd027223dc1e5c77700461a6c35088d70cfd04e633681b9065e03643bb86850a920f74099887701b21ddc1fa81cf0d0a0ab433681b9065e0f2c3a988830f16211c1ce8b1916362cb409c8aae879752f406c42218442036416887770d8a04840e882d300462b440f083f50d4a0f2a110c2b504410fae568867e8737107c214852485b31f6c1cd80df086508863838927044201c453e41a18ed20682110c9c916d60364493877708861b8c660802315a216c4307892b0d461c1c34e862b05b210f42138221264a0c521d1cbf319920e8c65442d993ae133c15982930cda14f424783eb0aa61c444a3839105b202cc48b49c980e2249a4b1c3bd1449245662a85808e0f249c06c81530eee175c3718cc112c6245459380d902a61ddc3718cc108e651bc35182e9264a04044a2870692c711cc4b1492781b2008c56894bc922b4a340dc48e1958a0ecc5d9452b930214aa46dc60716dd1a96a188d3b0e2915ce296815281eb2e5424084832435036606c852d01e909e6932840881b309e45258573003e036433e868508e602ea2b9c6a504f2036433e933b004606e42b9831b069218e431f83f5141a4daa128cf8704ba094487946a581b24c9406c807104f210f433d891511c20acc45788db0d4a51cc15448e18cfa19ec00f83f50d0a07440e980bb088e12343ed84350bda28d419e88e0922b0ad406c8071087a19ec0118425122a2f141108b72922b008c21187388a932c5c5588b4287d746ac8e28faf07d6442213cc92701b209e452042db93061c9c3af8d4284f3007c2398d61017610f4221867d0cf6008c15a82b3264a06e42a4863d05b609e448a8b6887d717346574279a8e609e49e5818707d60b8a16dc02305b60aa40ed81d311e21ccc0da42db8c7a008ca3982790b2a0b6c2f689c88a934c94239854918cd18068d091950b9a18022a4c01f0176008c2a482a911e22f122a4c6130a921932520c0d90cfa19ec15a932503722acc5208c66917322e45b083b516852ace3208b72948319b406c9325188a06e44938a4116422d641de8b78948303649928927056a290421e8023178a06bc0d580030441290600f866d0176) (ReplayFast.packedGroup 6 0xfb40ac9275000134d62eb94471e46276463a4d2f85ea0b3a3e6c24b0f99346e02b844a91ab173c12d804f11a934261bb82b291c7531c078813881df03bc471489d824e16c49c6889c88ff0e0c23f46938d264a5248bc3831d5a0e0223fc31b27a6149c3bf416d82da473223dc7050e6905b623f816d1b6e0a14145847b22b10f8e48b82b684f70a0413d85b50c2e0f8c0e14137804604da3b0c7590ec2355ca254b99850a2e6267fc6ed1a6d13661f880fe843350048368218874b0f74020819a81930e94064428389b2139414144d9a17e13647f54885a5024fc444247bfa332466c8cf87bf23292bf625f8afc99e307ec1ee80f10ec533ae11380930416367a673cc4102a5336600f808888771bdc9c241eb8c2235da098c0ed177607f41ee80410262008c1bc804103fa0f74095829d014e06ac0f580030b2e193c293843b16d504c609880ed02a104060d98100977701040fe83dd0d2118ce31983951776185c6d24cd186ee17ca659ccb303ea2a3a4b5c6c312d5333e91791ab2372135c8df43a7874e2dfa660c08902a523560188e268e0f235438344cb89961ce2563c32d048529b612a8ac6819f33440678c0686e329b41b84cb18a5a3f62657c449193532ae05881009943186c13f4c9781324e52643c3bb1989321665683bb15ed319ea368c5f0e110eae21283aa8937126c6754c65864a03224ddc32713753126551814b13771fa407f43ab8c9e034a0f1c9bb07520eac0f14afd96ea0cfa401c52726aa14b227dc4fb10052afe3778c6492cf259c21a42358bca08d22fece150bf924569e58914893b2afc24e4afb9dca321431946b19a5e1ac257ccafd167121a67908d268b8b46ac8e9917f05d621a22a7c25904ae3f22051c0a30a9e171255bcab715f617d457c4c459ffe449c26f91188ae315c49314c2f8e4e1cb45324bd781320d2c15583f3177720d42e24bb18e5e1ca42e24b8f8416018c0154b8397e615ac564470980461c225bcd1ab080240a229ec53d171d153e2a7846e93bb0284084838f13b92a7e1538a9e8fd302841c787e916e91b2608486c8964b4bcc58641a39b8e068a0b6c2850516455203ec16d00f92bf658f83c1156d2b8e2438ce691c338cc7ba46eb96f2317a03ec6eb00f9133e47084cf15fa0ec457148e191c22f5a364cb251e761b2258ac24b22312b0e4e28c491b8d2af655e854887572ec41d58ac296172b7415487c525b50e7e087839e8a971d443a38cfe87530ea40f1439f8146152c1cf421984325002574c60703312b8657b8cad0ac6336a4fec99f12b123065ed88c117dd0866873824b225d071610c81c503e627f2557c1ed15d1298e5708aae94532e0c21e498da5060ca462a497d8bda10d24a7c94f14522c520e2c21914f503a60e280e892f30a1c8a04811932a1e84144890c87672b245f983b31775077e0ef8fca8a0f2044283495f817606c44bc446d88da25f23abc04d045d1bae61787568d9b0ef49af4113804600ac08980b48d932c2c4af4595817601042ca414d856a328209cc14d0046175c37686eb0dca04e4393869b08720ad43a6869c8273053437685d7088622e435888c50d1616bc5818d33117204e22dec48d0949053664b82b7056a175c65587270e5a008c622837f0d9a263421c8a630b7a1694364868f0d1a271c334814c94c71b342eb88df295e171c4ea8127094a1b3c531498d98ce325c15e82b7004610dc4c68cae988b319c6438cab0e5a008c64b82b718ce10dc6228cafa746280a633ccab0e5a1c9c64b84430bae008c21e82b5057a0adc633837f1a6e1abc29385bd138e2a8a633c7270e5a1d7c2eb869f06e6171c46f8c6699572edc64bc67b192d2e0e3ac8aa3067e051c5c14c978cfa0ad42eb8023192e18dc39382db0b66353264bc2b50cfa3422649c2b50b6532460c181b4990f372421c4c7d8a4e110a55ecae107862af263bc3391df1319e30782210e992f063af8bc08d9b1b3405f498d87e631142eb837f18ea18ec6e082a3054e2632622c5d7176e1c9c31d869f0b8e149c36580be987f003c00d8b1a987713748d3466b8e9a19aa1d3c3a71715230e00b88f3017d0a0e26b8fec829b497c778409d8506230c04e814c9867281c2568cfa98533d4481d825b1fd13076a0192448a7b14f47ee82591ee125be154896f122d204e52b88129837107c6b5409f813e35aa609c43d1cb603625f6cbed2071300e43d85cf28152fb685b82f522ed10ae667842b0dd21b8c3a6455f988e314c2af8c4c822723e408947f38fe624aa4a5c94b117d0666142819889c714442714649803e1922332c0df2725132e33284ca80bf0f7402f4bcd8ed251fa4adc0a312b525ce107897293ab08344ea4bcb83f2300a4cbc20b132d11de0fc8476804f1384013412589ca04924a1c4e51285244604d891083330bc40cc493d927a32ea48dc91b160915965f98bed0aca2b22224c34b089124c64988a06978b19a456bcad71637108458d441597de10544f9416b86d205aa5e0c63b0b8d2b861e283c116590ea61e089bb07522b82170c2e318660b825dfc41d08792e6e0da81830312134a5cad2630a4d2dee5c48b4b06aa28d25bcc6131e524d825b7cd6101764dcc17344498892049a316c62d0f892d865b08bda8247048c1be43938cd203841c9410d85c60b8408692d283c726ec60e81e31735)))) (q (q (ReplayFast.packedGroup 6 0x35b42e68f51114220e49268529200a40cc6008e350a5e124c3998d911b1e140c4b34499827240bc24c865588ea40ca24cc2b5003e11cc32580f10886120481c86550e56107424c8ac488d30ad4234416785ee0bac17c8fe481d307bc0b787b70f721eb43ce80e902cd2f5e187933a88570ad4399842a8fdf17343f745fd809a00cc2e685e50bf92f0607c811e83af1ca439781d695b3175c4bb88d70b61290627b8ed292f735c420485cd21511ebe3d78ff68a0f141c520497992f20a2c142900a92f33fd41448fe292cb1ddc98e46158c2a519a4aac5f307e21ffa3bec3f7009e1df23fdc09b1ab91fd600f80ba8cd7095460443dd81e20e2a01fc439007e1fea1e9c0f91b4d0c7e30e8ad90e290b060268255006625ec3138e08819f2f44227822101a603c418f80cf06ee2834114d4210db5033e069844f17a20c7c078822107e60aac1ee80cf0db60f4c408809917ae32ba067c0d3089e2f4418f801f19aa2a1411082ab27060de40678c71180e337c61b8229027a0b04109811b03b62eec7f0431f87e60aac0fe83dd063e1c2c2a685250d6a0b0a18fc2ab0dfa396c1bb8a0d064a2bb4161809917ae326a160cbd1089e19ac11080d306820aac1148d850fea202c18f82bf134e0e5c4b280b10581215e1458ff28e63010c05e42218262034c00f8b2719ce02c41108b87146a1cc43b6c62517151cc65bf8ab9128a046481e461598c60a2c4bc4221803e35441f980d30eda1cd43a18b6b07ba1c0c0fe944b01da1cc40789371004602c405480af0c2a08844aa8bf88edb008c673857f01e202a40578b6b0c2a10f41108d5517f118565778b6a844307f407683dd021604241f9801f0556185406986ed0a4e29dc1bf8553259e1a9c3b6872904411db601188570e691a760588d508cd7007ca1940d38d3a02c406983f3264a03c401182ab003e0f74335876d087a185469a854b0bae2f023b6caf7186e2f445b583c1121919ae00f86fd0a9619aa069c30706e60de41f980f10556007c1ee80d30c2a152c2eb876d04422daa069c37306f20fcc34e80b1264a03c429482ab003e0f7430a854b0bae2b3c1cc876d121a08845e880d3099d1bae2018d9b099d1a7607886eb0d39339e00f8d508443049c5778221087903460118105008203445dd4c99a7a623721dbc0a7035621444b84301822e0edc1804bcb8b8e217c3a6873495d30c9466948c18ba62ba2256c8c1003e12b2112c04304492d6e2be93b4963731e492f82e2909b06c427d898a82030ad40804595856a165200ec01d10992bbe078844289530ad42544ab399424d1a558c44f19cd214e02d8852925b062c49646578c264c62294c01f0a51024e011822701261dcc32b4a79808202d445dc1af056a22ea518c1db146122461058bca87c30f8455943df87be22422cfc5cb0b3d0b6647382d8938f082c4e34015802a2ac213cc5d104f127860fc8c98909b003c58d47b586ba1ed2197c2b5065d0b6e3b982da85a3138c53c4277804609da0eec2d103b91f0e2eb8dc088d30d1413f409f88de027c234473d9bc2343a375c01f0c96195476192571ada03c4a198443087a10d427b87330f851a7615a801f0d3a50cc221843d003e192c6ab86e318c11a7600f8217056a192c07687db0eb2355a069c7a1121a0a144d280ed0eea0ad40118733177a1204666863b0c8602bc054848d0a1a1a7406942c195ee0ebc64a40d38eea06e41f887a10e4e034c160875f010e171c344869f0d1e134e4b1837e858312041608b5b006622ac26d884c81a71a3408585c70056134c3af814901a51a7638187c30aae278434681d90d3a034a2d9c31d286514a607885d70c26083462f8d090a5216cc15182ab15dd16ce29485d718be342469b86ea8a531cf42eb8c5f1a121cb439394250c2608344c181270b6627542f6852902a51cf62eb8c5f0e5a1cf415182b29a131a8c10685d70ee2184c39388c30dd609fc01093371a12358e71082b297071c9c46141c98ece072226ccb8317c5028615a9319053e1c5c38582b301420cac26c4d5f8d6a353636d8b6a9a8f00b405a4b15962a43126a1c03b01e252ca440c483036d19c602680330ba2359c12a85e510723024704888115261ff433881f321a60b1a69dc2ad0be51f6601d94b08f2b013412d85cf00621f643fe87951082221c03a88a10962115a3c0c04f0f02505a68ec65d0b25300e2f28c02969f4eb45a7805300aa262a265c02309952f0e34684fa96172b743e28bc31615308631f8c21126d34563a98d1d1a312aee12e825728c52ad655a8aba991f4dc4a2581c297bf00f407880890102079615a81e487c72e443428f330e960f8a5c8c2bd0566197c1544451856a1142516c21914590a0e1418d1496670a0c17d82ed2022135c80944ad97b627cc2568bde958f15fc6b046298c521cda160cf5d05823da24a4c32d0dfa0aac1c044c1a59e1692096c12d1291032626080c8950333741584a758ce642a2537c01f165116362da85ab1b822cca0e4c6530c4a07221b2c36506c60da4647436594ea0d9453743d787ae16321fdc75307f64b223a2c007008e09c414992968dfb1d443a481d7158d163637e858d0e89183e247860d8e661e642d48c8b0c1a183c22948c5853e21cc2ac870b106a220c4628b532719183e2eb860f0b611bfe5408b908c1f183c37f400184b6) (ReplayFast.packedGroup 6 0xfcc1f8803b1b0e1d8c05c925303b606240c381ad092226f496882b7101a346415440b781e217cc1f98089086e04e405b93a3243e0ada05bc5f307e200ec3b1808103b2076c1db80b70be60fc43b181db011210dc1f9823706ee166c29342378be60fc43b1808902720dfc377895b092208da05bc5f307e21d8c0ed81d900760204044813907162b040118759169e0b7c725837f0a421a64a1e839f031202da34cc03b01020e2c11b84911a2a111a16fc75903b200ec09c869912ea149c66882df110a061c68c80b7892202da5a7c5f307e21d8c0ed81d9007602041dbc98b088d0ad615a83b6969b0ad45e54ad9856a2b62426c2b51099255615a89548e470ad43914afd856a2f0a57dc2b5172d2b6e15a8d1c825b0ad40964a81856a2a02562c2b5191d130615a84c089970ad42654abf856a2d3a319c2b50c650d1615a8344913b0ad444e40ef856a03ba307c2b50c1d183615a860c954f0ad457e4a9f856a32aa09bc2b5026d26ee15a89ba81930ad40644a99856a3122549c2b51a7d2a4615a8afa93bb0ad44ee47e9856a1fa2364c2b50d9113ee15a84fa94df0ad455f4a65856a30ba530c2b5153d257e15a895e87270ad41c94449856a112204ec2b5013902de15a80b68a9b0ad42a6459b856a166a343c2b50d0d0b6e15a82da93170ad44c542af856a0aba528c2b514c928ee15a8b7494670ad45a64109856a04224f0c2b513c1152e15a854a93b30ad46cb453f856a14fa4cbc2b51b211ce615a873885630ad41584721856a1c82217c2b5085d260e15a8a9891230ad44484971856a28ca4b3c2b515b5252e15a89d88ddf0ad4377491b856a315a466c2b51305223615a888c91170ad44a54881856a265a43bc2b512e11ffe15a887681fb0ad407e40c7856a031a001c2b500051ee615a87fe8ec70ad43b1475f856a1d7a3adc2b50eb516c615a85b08eab0ad43aa474d856a1d3229cc2b50a711a4615a86908bf30ad42fc45a5856a16922cbc2b50b2d164e15a859282170ad408541c3856a070a0cdc2b50335054615a8150824f0ad409340ff856a03fa3dbc2a726151e7615a8a608f330ad4553479590ba271a3c9c2b503561b7c0d780028e130b4424e815925cd06462c2848b032103ae48d93e301d6342a2fbc2b51e7617da33bc6ed07e919c611d82b28cab0ad4a2c80e30d2117fea19801f116517860f68e9a8bbf04cc2e0c3c10b3f045c1b045338d3e1a9c2e344f7890e222a0c0c2b509ee0602281c2b51a69126629480ba884f135c59e43efa7460aca1b0d02f008f40ec023903d0ce6120c1b08f5107de015c2e884991fd235c441e926102be109a24cc3611ea20fbc0249300884f1a0c80243ef86c23d446208ff9008e40f47f4903b06cf120c213436186c237fc7f443618066019c023903d0ba2084481d8c2906c20a1c80283671ace20e4421883b108a1e5c3c183ef206e1e7481894cf1ff2109e339830887df40ec1b38d6710761e0c10880671852398c1748047207a0d8414390050066012428886711ff20a7c43982b70cda167c2ff87130da6348a1b3c047207a0d8414390052076174423e86272066240405284271ff10d8610880671852011c440903c842b019c0a9415f850e352a024cdff01e23d447f4803101ca011c81e903b185219cc51d82151ff240c4537828702bd011e02380491ea240bc6a1865482bf533c802404780923d44023848f0535011e0248f511a8640cc078803b20762e9c7f485cf205e00e420488390ffa49340af8047200a38d424a945f2061011e0248f5101e22e9c7f4903b152a4c347fc8293275a093c023823282bf40ec0248f51174e3fa42e7902f0072102441d878310861f4c41c924d0ffa350c01d8499203a09646a082e905da175c807868f02be2a5498689d51ff20a4c2ee88cd07fd057e8198023200a300471a852f1b1e125447e8bb920621094211818f0e110126817806720764c947f480491ff21e546e2829302be407406c855507de17020afd3251fd240bc81d80491ff21e546e28293261a40140338c290932140c58f847504ca40cc5a88b35042d01260339325185240ec81785cd009212640af8b6306ce12347048905009e40c20afc473090211d481c9033009718443cc4049856a019c0118153009211cc240860d2071012615a806702a6407454a9005264a30a47f48033207617346c980231142398c41c884310760d9c1768845249a1e5c3c18e090f26183c8078e45009601241b0815f20721a3c8188a930bfe17c42f085df0cee52bc819853318011e76a0b8a510a2e0aea2aacd63056d0d9e7f48f5106ce3fe42e0901d0932140a1b3cf511fd235c442187d30822096c072883b0f0620e492685d506ce2a54802879d0bfe24fc79685dd2062018c2aa848f091a40e481988ab1c6a40d42498a05088610c22aaca95200a008c05d8555092638d48198611042e52bc3cc8c0c8aab018c36982e9086204e480e83610aaa3ccc548479da00a19b43959033095e38d2395c48d03d5140e7a88d6706ce20e492687fd0cd637146b28293199a12bc246930d206638d48024499893237a409c4499893204e4078902f0e56140c81d472b8e562f5c7f4472ba05e04e40788f510a5240140728d651ae23fe441c924d091e123481c9033115638d481a8493140a110a281c01f03d60ad400f89410c96)) (q (ReplayFast.packedGroup 6 0x149c04080231d861a0423681d31ad5020600f809f1b5a10e445940458d4202043938023008a18dc479875a808b020401187270e661a6c35086a30ee21c4c0cb81291296049c44e85a31bfa218436088f312662754a57860326e60b847618b9d008a087c0cc404586860e8413e804506b10e866e6827d008a47341d08ccf09ae46148ad90db05d60e1c5cc4359a3a61714861828522a10d0e2ae893d24661efc1a18c7b09c213548e741998332157491991e523a2477c2ba9174833347ac90190e12432483c8c4915f0b9a066213eca7309c60e841ac87be8253020434d86a1010e0adc0588f10813b008c46b40878526030446f40818d361a843518771004602043829373010e227446f8882810f1dc4040847b0afe4dcc382809924d60d2c4a581528103020404381af008237f43518143057a03b434840878252361c0408dfd013a021c040801f00461a6c35087710aaa054c46f86e3024e070c39480dd08ed04a604380811bfa008c34d86a1013a007c2aa88df149d02760a182bc810f0204011869b0d421a8c3b8940f0e2a026446f85b50e02227456281530afe49aa040c6ed0dca1dc4011869b0d421a8c04392bf0286027446f812703861a9439480dd058609f40fd82ab025202ac059808111f200ac0da8151054a14e636d8b2684fb0dec11d8a4e82531dc4949891103aa0aac3888a02813b050c35186a1257e021c376940f05660adc16181d501da4ffc5dd88dd1745021e01186a10d46021c09487530e52217c04e827d0be60dec11d80cd0dca1a843518771257e2464352881084fb1dc40fd81d505564afc48c802310be1c0406692930e2a037413e80b311f202040da8539054a204213ecdcd122205b204ec1290e021ca43b89293010e1b9435086a3056607ec0ea809d257e24640a182b7014e02c4519816d1b9904a604380230d361a84351894b11be235c159877103aa2b3c06692bf056e09f448c80f11021021e37686e50ee24a4c011869b0d421a8c758812906f648dc326875311da237c46b85e911a2021c95f82b7044203c4333c81109591936376869b0ee24a4c3728eb10d461a84011812906f6049c0e1860b0852033c3268143056d193615693f882533ac40a5812924be237c9da812710ba0cfa03cc07924cd183e03c8e7e87f701e443f41cd80f207321e5c0790f650b6603c87c684df43a42738ff4847f1a7c35388e6810f2764043423d94c20e020a1c3cb01c7008c34a80e30d3618dc3938ad881c71a542eb802301c629344bb8cdd0d7e1b0436186110c72050c30282d924d6110a0a1c26f0bfd038e34a80230eee1b8c3a6873715b2175c32680e30076361c49b801f004630841fd945e81c7007c01186950e6e050c15693250eee1b8c3a685d70c9a24dc246860f01b2304c07182411e66111a071c4a3047e038c5b5853d0dd6295a071c023016602ac0fd802b01c611920a1c695003e008c3bb86e30e9a1cdc56c85d70c9a24dc699823d01b208ec0a1423d811208ae6c383fa8287175c3bb86e30e9a193400f80230e6e1a5456c86f3126e188406c85f1087a08ac0a18b7116ae27a40fb92df11b108ae3bb86e30e9a175c3268737126e1a5406c85f1087a008c699823d0456183c992802325be3354333853d1792139c4e8902b04b63d3a39bc6e30d161d6a34ac6950eee1b943a685d700461a6c46b82b08d2b1a541bc87fe8d2b4c943bb86ed0dca1d342eb864d091e123400f813906821884011875b0ffe1bcc39088b906221cdc54a890519aa1a5482989d329a63f1c7eb84e71ead1a560e286b509c6338ca4886951bba464c46c8cac8e6f2f445b58ce30ddf243434cc3bd1959055e2db8157088d199e08180ab0dbd037e00780df29661f6a324c61129661234324460d80461832331c5d70e5a18ec3af85c68ca3152c314cf230b622eda2b6c5cd081512ae02a8053117512763898c5e87d347d46df916684a327341448250876f12741418b3305da254480a43019536206c582429196fe2f8c1db80c119aa03c434c86ef18162a6c68983630a760ef4312882f105a20c43d6880510161fb444c856d19f61944255941307d233a468882911a0e1484221429181622c1454d83630c520f9414886670cc60c043f98c7b17fa4fb42888255267d0a4654d8d13077a0d8c31480f107ca007c2748291051e096c131933f149e1444590456d95360d8c29d882d0fda344c31283bd01aa4e8c2528669083e1084222856d160a029c448828f04c60aa22b6ca9b06c614ec416888f106620a468983bd032e4cd468588210ada3682377c7370dde0edc5f1869915362c141b1853b105e2014351830195360d8c623821306011cde377877119aa02c467480a7016207e400f80c10e7a302c06b8669274630fc263841f0f3a22446b9862c8ddf0edc66a8699003e1cdc0588d110dde33a439e84c718151cde1db83e517c61a640788d110bea1cdc54d8b05077614440a98d310092056c7df4737876e1a6431487a31a211bbe31492050f451a6600f8d0e8c5307d454d435986b229a41a18a5886b30d641a68c168b3722344b343b799760aac605439f876e1cda16fc0b705be0e7c1dbc62916290e7e16f80b70e6d0b7e05b82df0906229a16fc483046f08dc1258259226108de875825320e102e60ec87b8816f03c42f980b706e6022409c838b0be6) (q (ReplayFast.packedGroup 6 0x4292184c547042a3eb423987d918b105a62a382151f5a1dfc01d86492366157489d83090cda529c108803912f620e4923816911110c2610a8fad23820c246c391068abb08547d68547042e1dfc8e0847b220e0c2433680db18bd151e10a80f11f5910065bc84011875151601c8ad089ab00dc01a8e1c89a704cc1b044a181e21d8a087c10f1dcd12661de83a288ef2da46d68908879f396c5de4313850e236a106c9891b51012e80f83cf205a4c9418983cf205a19b4025847308ea07ac811404b879e40b48158fe7009635c441c87fd041a11dc801420d841a3d3c9868a95052637147fb43cf862619cc8154313879e0c4c81543cf8942400c1068a9501b20f3c2398475090212643259023167e40a21e7c20d0942400c54a8ff7079e40aa250c4a11fce11dc2508fe700721754025902d0906181c3c2902a80973f9c1068f4f009606dc12d902a809711cc23a84812046012c81444a189a63d3c106902d205603c498084a089a7134c992902d05124072269c04309a6120c23a902d2046176432444d3a05617346b3883d24c2352c992902c8943407c7fb836718823f9a189d02d1bfe0c4a1e7cf4f0b7e19aa189d01f090619cc2e58fe706ce35c47fb883d24c2057c801890120460c4c1e7420d974e361c106447f8e5a049a106c7af041911ee294838b0e2d08361069003203e2e9c7f3847b036e11de142901c841b407c5d38fe7041a14a4309847b203a398c17482f10bae403401d8099152a330c7fb9337002640ac7f380390bca11ec6b8893f1cc606dc3f78839107e19b4422887908fe409c21b90211baa11da23fc6d305d235fc63a9029203a1c4c27083c10aed11ee23a84779a86408a237c1fb27710c4e145901c85c30c4c24a879f10910b5616a82e1143911b62f88063110111a629381528893307453e4343808a0d0a1d0c13f1cf50206040937086b306b405680a710a221da1a1c3411bfa292a19ec7290e5e049a00cc00f00322a0c47743338c4a1b32194c9a11a410b8e87b824f22e10b8608c811d14a90b0616092ed1f8a13947e842d58232046c56942c19ea63d5c26b8f54855f128c2a28547055d09ee0eb871a849300c4a2e421781324f020ccc70507320a8c093413b8d421a6c46f8b52821b4ed448340d1860e26ec6124049964a2bfa010c02107e20c1c3ba868f0092085c06780f119fe110a024c13b033200841f882ab021a0c941938307043e17242d6846901a2249c0788811009104ee0cc802107e20aac0868325064e0ddc183821f003e1a3c389813b049216b42348b2301a22f945f385f504f6035c51d84bf148a41647fd90091fe6120c206827da4ca071a13dc307004209241f882ab0eea007c96a80ed0191092601083f1055604341bb8d36842f083c47380d70191066601083f10556043419487750d1e083c2eb872701a6239c093413b864a0ddc09d85d71a6d0436183868f1b6604341bf89d908d104ee18380d105560fc4347837706520c9c9c6846906ee0fc409d80ed154d04ee0788a451592087c0cc89950f423fec3038483119e04ec01c8f468333007c58f8b29144e2c5c1108b2b087a1dac0f68efd0491008618380210705012607286150a5606640248d69009a1f52024c0491725066645b82c10f9101260cc804909be47a20ccc979050a137c8ae4137916e1f52010c3070d1e1a843728771041e008419282b3010e03542d182a90e0a4bac13d402185c60434010844881fb1a3c02986a701fa23f41728137158e16b46b98021033212446b0419988de15fca258929057904de34782e503062d240fd8ac7036904a62889359284103f60c3870526e6014c35385ad008a1a3c07e891706fe4ae41939319131503f66fe847f057a0acc14f80d91cde2b04171405381fa1dcc022805326e213cc094847b169237744c7813727fe50e498a8307004211245608b9102a648dc4d4413780a603f43b9847b16923774347820f26e22d3409480450d5e0c1c338833c80a71a3c10780fd11ae1dcc0228729036234dc3578127026e0ccc16a8331131617e406c8053007600aa09bc1b1035a15fc3b9859b01b200ec6dc8b6e825301140fd87751a6e0fd207ec0451a6e203a06dc7270e5a0204093875b0bae3c4405880fd01b604e46fe8de281fb1a3c04382b681b71c9c3968081024e1d6c2eb8f110162008c06d823f27f1036e393872d0102049c3ad85d71e2202cc05580b10046011415e82b703f60fd415384d2810302043448023008a03f40d781ab0082036c076887701620ad409b8d6d0da1036e094821701021a243ac80230bae1c9c02280db0c76198c3ae84a10a4e10e49fc40db81fa0104094821701021a2401185d71ac2036c50140fd8252085c3ac872d033207e418e80fd01a60fd207ec7590bae020407e878d0e4e1cb4022827d047b293c11e82b284fb066439984770036175c04080fd0f1a4dcc3448759008a4a342aa8a4f04720b9c18a86ae8333020407e85d70e66263c39682bd117e07ec1fa89fd056d03f6399898f0252020434487590046175c396863b18d6031c05880b30eba03f40cc93b90e461c544b782b683330204058899c81fb267407e41298d121d6401187331d8635cca5786110bda1b2c9ba848d0d25027e07689e081031a243ac80230bae18dc16d875d004618dc320801f0bae1c9c3968733008a) (ReplayFast.packedGroup 6 0x1bb424f80230e661c9c39685d70a52007c2878761128207ac10080d30479143e376802300421c9c39685d70c76140c1bf88e9197d140e9678c930a4d127e2eb801f0046127ca3685af0e421aa224fc01f0a05126e2568c87009111469e9816887f7175c3e18646852f02c439d841d052e2bea1aac35516310f8620e84ac836b10e4328843c82cb126c5f2849b17d2188c5ec40e980de03a20aac1fb031200540da414587e617ca09acd810f124cd2096c8ad07f5041e457838102d102065b58c3704262f4200ac107035606bc0208cf901020054a37893b280a04d4a2c84a1044631e4022871b048e110c6af4015835e02040208311008a1c6c372869106f6214c00a408181020e0c040802303560104095812d0162029c14e8d5b111504b60a282bd010302040aa81af035612841878145020e008c096942102ca1b7c4468d4c82cb02ac6ac412d810205540d781ab09420dcc0a28041020e008c220879300060254055809b025a4cac5014155835e06ac25081070046029c0678793088102060d780410d2203b41bf81af00821a443d2814519f2008c0d986ad01021a244b14145803e0c445b381af00820c44348813502aa07843d281ab19f20514a5e81af0356010467c83110f4a1a440f08145026a05540b28382828b007c01180e30c7218fc246838306fe32fc25182ad07c1041e5fc8107028a0c446184107835606bc02080ff093e041ca02838908a2299c29644518356127c0d781070a42008c2fc84511005127e02081ab10ee06bc2fc80ff0046127c4b5850f0a5a04e429f88f10fc60ada29fc49f193a143a24fc1ab10ee16540d785f9004606cc27e87930e7a0fcc24f852d0272124420e853f08e21a04411449f8e7a01040d58877035e000c2f485f901fe1484395849f055a15d224fc0230f2606bc0208655056e127c39b473d808206ac67c81af0bf2008c3c980ff0e562a8c1bd473781c652f2395c2a51cb50fae011877701c60faa2bbc01911c9135e0c48a308743135c2bb41998eea06620afc515074102e60e880b88293174c0af4065829201922fec2550bf91c8e12c8d028cd700cc33540a18c260282051c53f014516de07892528b5716ac2db47118d2a17ca07ec0db01f9092601c82488d83076c36046bf83b61afa27dc1e109f5007600d801c82ab007c0aa4697a79e061c34b8396825b04b4348470b810627fa1fcc3f90f011bae2e687848757003c1d546d184b629b2366ca9101fd1a1e3ac8a6e8b7731fc343458d8b76163211bc237114d16de2db8c1a8d8b078457e46c1839e277235fc1cf0fd113ee0e884fa8d2723ec5e24689854a0ada328c5d70d26194447186888d2b033c04446898d2603c434446938536007c0118d870bae190431c80890cfa19ec21b85a5184224dc4798d8c8d130d2415e46798b4a52ba338c183091606d2331ca75215519362ff94d91ab119264a489968c331864651463381e202ea30cc16909ca012a023c2fb05ee011a255c03b042e12ac2f4456d8b9a15b22fbc0231ad51436071852c829b1b8c374814c89a33bdc33f43a58862148421a42af8d8a23ba14cc5f709a10a566198ce884bf35646d688b282ab197c32e8ec0819f113c067414f8dfa128c157848b1465033e5e8814f0556033c06b8c96829f03c415580cf01ae053c0aa849301ca097c5b588110f420a144d282950a1a11d471a884f10aa12d214ac01f0e55097e15580cf01ae053c43e81559cb617ac253414f819e035c155801f06e60ddc078861902aa053c5af825f156e18cc1e0859f06b5097e011801f0162029c1ac881d0312192c2a88761063905561b9802303fa010415a83a4829f18840a78ac300424ff20a7c01f068231445fd8a5518722ce4329876b0cf2227c452889b0fba22b43f89231186a052c43b8171029e0a647df836102b61b720a7c3db1ee6420c7f9825f029e055414a81cc85330a147c9824d053118ce59c8af919da0d8230cc2ab0c3220445b5461986ee0cac1968e5b142e283416143458e160a7c159853514ae0cac196832507e60fc41a28633193517b65d388e305ad17a60119303013206ac0d789730056269c15081508bb3493c16b45c99126046454345c5816e0b5a2dfc6e90e5e50fa177c361278e0bec17790888b6b0d8442b90588b3705744c3450b83ae36321a4d2e303a61dd40118349056e19a428585d70e4e23342cd87c3192629949d1459b8c26184425187248a170adc1a487750a16184c3088d790e21142e15b87750046175c5c1434981a60d243218a02869316d42cd92e303a2034c01181d3056e256431d8a6b0a161dd439388c30b7e1d64043868d0d3e4cec1a481690a4e143c21b8b370d8d16fe3ba92e303a60adc4ac863b0e4e008c4618dfd1926494c23445b581a64fe2285c0d30b361dd497181d103a60adc2eb85110046256431d8a810e4e142c64993d28a17144404393d30d1a142a2cdc0d314060adc15387750b4a031a069c0d31c4111fe393847e8b0f08445bb45778b0e1e1c6a4456d91ea4e842b645758f8a4fe2170d0b920ea42bc85882e11ec91576099804b0a8f0b5430c4309948a04cc0254215826629143cd804a82d346a48e082151f5a17341848169238619cc2a390a51ae20d9c41e910724c2015c0af86832275151e10a8fad0efe2e020b4c309042a3eb43bf81691702))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0c281890aa216ca0bfc02f019e008c00f817f0162192c3b092cf06b20dea0bfcbd7005e033c15982a70be605fc4868cad15ee0eec5e8417f805e2daa08fc2b30a520a4c06084a50c2231cc1fd880c822b0f142cf41118d76179c27a40ef814e02b432782968127131c159407796ca27a42578b6c80931294159400b869619fa004c3c31621001601b87a70fa600145e0811f07f2139426f80f700160024024918323121a34680854100ee024c6209092812709b43db809302d235048c540939296114c8c6828b22e901de3d38005006e2f0400584e5009200243e990fd1882424c736824f2315012600487a7000a00dc5e0800b023e03dc26f83f90fa6361c02486511da629042748077139e310401b8cbd012639b405b82e30f9a35048804093997a4174847908d213211f4277927a80ef00dc8c890ff230249ec42284dc8093461c0248c41212101266a080b722d500263d38005006e2f04005811f0012137c3e9879700923e6c24f918708220974848844f22d501263cb87d3006e1e9c5e083f9000a139426f811f001203dc00580770d1a012404980ef0222114c1168995121a288c145826c82231bb411940ef8f4e001401b811f01ee2f040058ed30fa613943cb83f909be01dc68085410092024c07786ed0dd216c493182a7159d03be0498a411e2d024e7ce90930822462a024cab10bb634042a08ed30b7e13e4093827b0d1a176c04e820911ce50fc2bc857d009101de8c48f9f230a1a34520918100ee425456f916f11d6463a03bc411231d002e01b87a7023e03dc004800509be0fe43e98797022a03bc049800b15d20444112817f00ed0446112811082ff086429e40779cda01dc7b8400b8126002c07780370f4e047c07b8009000a137c1fc87d30f2e08945de822c82233f4c9728b7904ae39b2049c2250f2e1f4c3d383f9000a137c01b811f001203dc077800b022205fc11a8d010a823b4c27c868f041e08b413788fd050a1a9c3978b5b03ae14cc2bc8093024e19840244285864a09bc52b868f050a289450c83b115910a16769827b1b1a214c426427b8a422a12137cd011da60b4c13786ad0a422952137c543118a4b4a11ac7970fa61e9c1fc800509be00dc08f800901ee03bc005811102fe3b4c737830710462d6c56a417f9a021504669891f04660a7c2f582430b62142a088c00b01de00dc3d3811f01ee002400284df07f21f4c3cb878f02fe334c1198111246e3db485190c911d64372119c1b9045b39b4215417f8d1e0c5c11982351cda09b40bf8307045a094e486828b132908d67b69069058e4372119c32502223db4851807704ba4372088ce6d02223eac6a08fd48223104412b91ba801703bc01b87a7023e03dc00284df09ca1f4c08a800b05822ac486c8e6d04ae09340b48ae92249002e07780370f4e047c07b800b000a0fe43e98d010a5e139408a82250466273c08890d1046a0c1c0a942359ede1a3c11690e50ba211f422c924d10722282088ce6d02a60c1c08886da84673f5c4e98e6d04ae09340b4912904330c1c08840ef806e1e9c08f80f7000a13941fc87d3022a36541198d0101de08644e9826d007603c48f5828b050a486c8af947329664cb210cc68f01e20a6c686925281df1e9c01b811f01ee08cc6ca868f07f21f4c27d80ef1cda02dc10c803b01e2257c6c387071a1a085a10cc0b71b0e0862077cd950ca232f401b87a7023e03dc1198a41000a3b4c274800907f2045407790cb21ce09bc2f1841b108a20e42418c1081df1e9c01b811f01ee08cc6808543139e1a3c27d8a410ca23654077838b046a094c5478d0d2781094e6c382de846b285468684768467365401b87a7023e03dc004800509be13941fc88270fa61e3c08a850321b2436c05b8d9521ba194486f868f2146094c13d9069046608d4149831705660b9c1f2838521660f241e68a150c4a3ccc51b42539b2a4374129906904f71edc6ca865121be0a2499b8a8b04f64d042628331053e1ab45d892d2898b19442d88729147a25942dc42899b2a437432890df098a1564859907d0512181c37545038a06143c32880b7237a350490b450f8d1e483c226822d060e48446a081688a0709b414591e504da0a2c05b919b1a82479a26ec8392565131624190de885700dc03b8f731ee23db42e689cf1da629042748f690bc6106c4228839110e30442fd847311c219b4215449f80ee3e6a1fcc4e700090ea694088fd1cde2e92162ca1b0c022852064c3f10191099e2a48abd14c508f609e860e840f005423741c180de0f043da81170381080630d84c483931c54161414d9c7a39bc52440d38dc205a2063d365058a01f205fcb8b166207245aa402f803e00bc5db802f018e03c400f81530bae0532017c02f0046034c3b882010c76007c49980170a9602fc15940d3818e1cfa017c207018e0804078802f01a6054c293848d0e75081e0588200805f031c0788153018e1ccc29382010c76190c011875d09d203c4294801f0a961cb423f850302661abc10a868d0d1e4b141d4926306c2297c8cf91a11f46466c8b49135005e137407d820705220a4c1338e8507f2465a100c01f01e2110c21e85d70a96265c78885b118c107ae1578526818f03c4221849f00460084393872d0bae1bb40f582010c76031c281868d07060dfc29382ab14ed080600f864883d7) (ReplayFast.packedGroup 6 0x3ccc66c843707de00f40de831b003e0714069801900a62f3441687ed077a361c560830305661d2c6f38263051e0a348ca91a106ce440a029c1bd007a079418d8053065233da0f2c1bd03ca00f435641e585b6397c0f2401985b6397c00f89b7003207946644019803e06f428880670e26331c3b2801906a906f63bb830281a73364288803d05b6019c069877710b652f40de8bf31e662f1c11683b9174508b63b4829717d6399452340d39e66034a0f2c57f09e5034e00f803d0f36071428881e500330b6c3f18019188500f601e83eb1e66034c2888f33003e071401e83eb1b0e149c737845503cb2f1c5f88ae5105e22b41a78bac807b00f47998d8705de39bc1f588ae807b014c6ff803c80a711cc116403d80a600f466c81e524e5014e1778d871cde0b6c02582e90cda014c3538315108e1b0425081b1145a0e7c5bf89d109ce00d41a591ac873f0e7c11b82d709ce1c64689405387d6014c18a4355838a29ec663835518d1014e16d801f00a622f2116c2db003e08b45c642ef85b60fac29393d30fc605a4799801f05dd034e59780d2873b0b6c3f1438d8b6a1f2426f9216871700eca5289388697300c88242ef80760bba194c7730607007c16d8dd68603005408142ef863622bc1c5857685c30b6c4b242c5858a2bc455a42db85b60b840da42db8a1a0b6a170c30106060b842d4800f05de0ca4645843701b2018c1d28d4e8607003c194949306060362171c2e319c50ca61778651065219741a585f10cfa008c33c89048697003c06c43298cfa003c06c841f0cba008c500867900910c06011800f0c7a1dcc31b83010cba0c0c06c806310ba1e62181c65105dd0c06177800f0602194406c430185de18f44ef885d0eb50bbe01182ef06020c0c219800f06861142181c2db003e0b8433d8303065218145c6432988860b6a181c2db05c2322c00782ef086a01640a9430185b60b843fa42ef85b6008c21182ef0cf61ce2177c2db05c216a40078df11a9d0b8e34c8bd085c319f433d85a50c720b8400780d9004606d421b89770c82353a170c1b50cfa18e431f80230be2271c34585c685bf24c49db8519150d0b6e00f800f1981059e177816700960bf417990868593075c09d42c784520c0214bc46b17450a263b68b2682a30e8c1de8302812b347c68940039a8a02540a882b301aa000a0a8c09501da0a2204ac023002a054404a8793052e0af4158cdfd0df61ab214bcd451e660acc15280d882a30a241598d4500070a4c06081af035601040a8800301fe00ac14e84a909fe026c5c88b0116150a260fd801503561bec07f84ff0a4d0a1607884aa84f703c46e5426f81320f9c1598ca107e6049a12fc32507e20fcc164400b8ef6002a12bc6fb0b6d093e2a585d70c51090623390aa846b0bec176901a843b092410e42338c3a1c92116c09b168908a6937811902362b52112c4831f1a275c7b388c11f89083e1878382841325e41b041e3947e224c6828115150d077e04d94cc83431004025419d89aa3faa0c2cfcf03bd055e15e8117822e302c0d08be2822f06145828117140e343c0f18d13096233a41bc877917c6159c685819d08b633540ab8c9f07ea187c0e88c2c82af2f8c1e381770df2055a0f1c293022e0de441b41a1830a2c1408b8a071a1e1a8c68985671a1602ec257933119f5045e0c2813315362c14623811706c20f045f14185834227ac0d08d0f28de27d44f882130df60754007804514120f0c31281852176019c19441a1808a51bc6238be31a1e2a6c5bf821300de344c31283c30df606160078fc1126a42ea0bfc65328f1055e503838d17c504e62928168823f02cc07086690d2619c43ed410782660452071c7032571036e22393ac814304641b040898c96036c05d4085a7f216f46ac407b831e0e72008c3f103fd003e007807b0271003e007848d0021020600a81328023004433e800f0c7e18e4320807b068218845e88ce3011202041598cad038a0ef40428a610de62362042cce3195a0ef40e2838116061bcc0d0408180f62f5c00784730022190433e867b010a338c04480a101020fc4156837312361bf41208157048502064828bd1186e02041e182e0811301ec0448b6b17ae14b40834089801e00443208ce316d62f440428bd701120de43774089801e00443208ce316d62f440428bd7186e0f0c486408580f60222008c07b27f24c24246800f80f635642ff8b6b001e16a46458011010a038a083c0890451038e5eb807b01121b6c0719420810b01ec2868d588023008ca5784a2801f01ec6ac85ff0cba008c31b863d001e0ac4a10400f80f635642ff865d0ee618f431b8b6b17ae003c0428011020e132c29286da820f128c3ca86fe802318f431b877300461c0c3ad8c271926164c47981070db6242c1f882ad0aa5003e03d8d590bfe19743b9863d0c6e2dac5eb8023001e0044381875b19261e64479852301121b6a008c0111ab217fc32e855105b6097a03dc02f019e05fc00f8529149e01ec08f949280f7007c294802f019e05fc527820907020acc07285f317ae06140f182e90472083c5768c1f0a5a01ea107c325004614a400f83972242063c057864a8413007c0bf854b1295078e00f8529005e033c0bf8a4f06f60cb423f874e83af078c382807c830b02c40fc802f019e0acc06a801f0a5205fc5278d6d1c6e)) (q (ReplayFast.packedGroup 6 0x42ec6c39061006219cc4dc403f809e01347b280f1216e42d485684e10902145c01f909b001e42ec56085d1080a20e44228ce9004612446c3841720c2016493d90ae809f42dc85a90ad09c22a6a026c067088642dc85a90ad09c2120467490b7215a42d427084810066101c41d8855009a058c84d800f217600c485680330ce619ac25984b920c2124c0378998809b42dc85690b509c212040198407107a498441d8855107e21ac42083f71ba6147c28d84e90d6e013485d84910ba200fc84d80310ce61b5433584b30972418406280e715ba2404857907509d6178c2768497040a181c85987c100d64dd410c86f506c2422403c80f9011e1df2026c00f213600fe36b80319bfe42e401891d5000e00ec027803f23ea350c8f1804d016a2bd4045808d23e24524042860904d2124c24a91db086e47b42708930809b00fc8fa80532342013c02683430c950136018803f23ea350c8f1804d2292182404891d508ea014c8d0803b1bfe42e401c85d5000e008c24780ab23e2021420482691072125492691db1156016421b91e7005647b43eb80f706c2011c092404d807e47d4029804f23aa37fc85c809900c21c5c16b804c807f014c01f8031007647546ff90b9000e120c3e48db901160a141b080d309be139c27291e723e247b4346857b036206b442684fb276a0a843664053809e00fc6ff90b9006247542ea8007001e494c2f991f5056e2f7c0cb81fb0f92016c1508361016e47b406884e507a645e2027c03f006200ec6ff800705b647d43e480990116002c00c8d3b056500fe0188dff2172475401c804f007e19b416d87e323ea120c13c8e0f0c0e011c8a491a11a7609ba027cbdf006100fe0188dff217247541b0803f2342003c05b91f523da120c2728e0f03460ba4027822d01a20fc42f9404f806247546ff90b9007200fc8d0800f23ea4acc41c88450906383c1748361016e47b427281a3009e476c21c85071a36479c19d9112809f3744018403f9bfe42e48ea8007008e383c2398483011247d2018c007006200fc8fa91d51bfe003c52b91a121720134020864523c6072c17482ed22f21ffc07e9240809b003c8d08007008e398c2398088807f37fc85c85d30c423efc8ea8483114201d441c8843107a295c0f2890d248e21143e9926104da00fc03991490c0e0524027804d095e01da026cdff121a295c02691db083217740298ac3064a0b3400d8cd280a737fc02990b8809b37fc4868a5721724a84026404f809e1d142f891da80ef001c03b92a1087a27ba03bcdff01022b0a039cdff23aa120c03a890d0062001c92740319bfe42e47df80310cda0b6c8fa85d323aa120c4508075107a0794486926104f2352c3018873229101360298ac2800f01cc026800723aa007c325873323e2120406f404da3aa019c07291f50906013485c8af3222601d452b81e5007e383c03b923706f610f4067407781da03cc192832b158621dc02081ab033501d685c81b700ee398a026c00723aa120c547844f028e46848f8815902020d82003c073020e42e400391d500ce013411791f4809b444c026803300ce11cc072800f005e46844e18e4f00ea16643c887970ffa210c11193bd080e0d84058831905aa0c2c8bc4107800e444c23991d501ca03c46b28fbe800f001c039c0f11f7d001e08391e300e606d48ea800723ea14a48a48609012209a499290b8836b124c24a949323b5041e083807381e201cc7df410781e212347df81b523e901ce01791f5000f019c31080070922128c0398905038d01ce8ea8aef087a28140808e5b23ce0d8414984df0521001e8ea85d10906228441e926110861f4c41c924700ce03940da843d1cb60a4c057848b23e2041ca6780732292001c3038271286a1f220dac067036a071e8ea8fbf01ca476c02789ab038e085c48641c7a3aa120c0728fbf009e1eac01992b3107a498441d885510861f4c05780b1020e47c495691e3092a12d2083c0b123aa120c310855b092224048a48dff21721f240e3803f1592041c13641b5836a524a117c5d109063efc072911315e6393c85c82179386113c8d041b5a3aa3efc01992b31076215424180e5092612d20a3c485151e113c8d0815904460d82042c2db010a0ada06fcccd05b600bc044407780b61f22030c14705b614a432b809907ce085c53c80df00c206d403b4147868a0b5a02dc09921720ba4117804101024684176917912e61afc916814710ee4c0c53c80fd2632016c1578d22845f0ba485c836115860bec35f91a10d1e08bc6da8876845f0bec8d0821305d208bc98c89d9271908be1f380990c4203441f8822f106a09fc15c894b0a0a348a117c0d107e202041b083e70132174c149829f222609f40d891d506724f04241933715163efc1178bf7114109f631091f1090a47548f8809909ce103441c87fd04fa1244968839112960df4117c80123b60c5c16e822f190601347df427d9ac22e3499b8fbf062e1d5a116c68f263216b44ec86ae842f01042f441e9911a1a0a0f2ca57121a003c8fa87c9038b0a7c37e826e81a7085c10891a1003217640f4407b84fa228a029c90d14ae47d48ea8483010200fe1748e0f0ab21f2201ec0230076022c03d4019803200f4029803f1e660c6a01fcf33003205a401e8cd9007e014c3709239168e0ed449282132135014e16d881e8033) (q (ReplayFast.packedGroup 6 0x974030408580e2082c02d801f010a1cfc224808f00fa075c09d8554811f1a8c575858f03b207440f480c6810b01c402d8a4b0556396c04284791bd2037a042c05b00e2292c07882ab1cb6021479c808e810b016c0388085149603c41558e5b0106253c1b4808f887a2a12042c0f102a6388418d88af058a0ebc5ca82d306c901c602d80f1138602140388e21165e0c6c45782c5066e0ebc1b24071810a016c07889c3149607f41fa87490e8e01c4524835f24ba0eca038c05b01e206e44e1808514960aac12880711f05021602d80f10372270c03b873f00fa07749b2836306a20cdc63689bf1751016e042802f0aba03c402d8085005e054c39f9475010a03c4992802f244a295a042c05b01e20314042808f00ee1cfc913807d244a4d9421e92371cb617c4169870d0fcd023e042808f01e2198c12d91c901ee2f242418e0f05d20c2207bc08f0cc6096c8e4828b00610216062805b01e2054c6ff80f1003e2fbc0728bc919be14845a1843d262e0a7c249886d010a264485540c580b603c40dc80770e7e12dc03f80c480b703c402d80d19bfe06e2062c0f100c2266c8818031244e19aa02dcdff00b502462fa8bf0811f03c4083408584b644f414391c880b7021402d8e5b1bd1016e0788085005e082c14f88471592068c02d80f700950216078857280e721a467a40078d6a04e2000c0e5000e0d8400090ba80d702b41ac899280af00bc07880e52412411c7e58001218d00e65a2897f0c4e0404266858a806f00bc07880e5011e19cc7d8910b1c9e46b201ac0f101ca0312014c9db046a0902009c03100c20d840098039006a426c85d8dc3215a1b5c0ae80370ada41841b090ad006e17342058843102e20e492385d705b6426c34680f1004611ec01490750526015c18b823b17ba171c8588603012209d41c282bd07ca0db456082e905ca059a02bc7b700ae0b6c12385ef08fe51b201ac361007200c42e7806b006a465436b815d04b20bec1f687cf0f9620543c1836f05760c5c8e5923711ea443a01ac36100621c8c2728d87006900a616d8028806b0d8401a80310b9e102c41d87830bae1a342f69103167a0ffc17481670da60ea494089d5261a0a8c2c6406ba3ae1c8c8d14039806203c4007814923ae42ec01c84e5081620e441d87fd0f0601ac88a93690bca115c59e866d05d20bd415b917b052608c4940406b801e42ec8eb821922f60bd407c8da7004f065c2db401386c200c40308ee300d6009c007814923ae42ec01c840b107220ec3fc87830062003c8eb90bb029203c4009911526d2115c213866d05ea17cc15b917b07e21b1c07080d10f89004e00791d701e201cc8ee84390742004c574917a80e7003c950923700e645ea013c361006201ac07d8ee3004e021485d85d705b600c41b08ee301f6021485680370ada41842e6815d0dae102c4a1803f107e0ba40b3873310d61aac3478bb50a3a2c6c37890ae810b173c12c859a804f0184018836100d63b8c84d91a30986465416d85d71a9220e4926808519d2350c8cc848f233e22ac2989135093a009a042cd43136901ae8f491cf2166003c391919a80c301846ff8f6480c3018410880231f6a01ac7e0800f05b602143098a571f46398c17680471f2e48b42eb868f07f6021c986406b9f6a00e40308031042219cc1b3848325663df4421883b107a0a7c3e9878324c206dc602860300d61c4c0e38a5714fe516c36982e91a4506de7da803900620d9c7be84830ce6018413c860310e5018601882111f163ed401c80611f8214ac3398607090609e2030c2110046003c16d8a571f46021473182e905da011c7cb8041245a2d242a58061279e268a042c00f1f46120423a8fbd1f7206dc04285a0839700e424186ea838f07144c041b780620d840db8fbb0e463ed20dbc587006a0bec018887b0fa221042e78fb5256610247e084730c1906d616d8e5e83470d7c184401183461dcc16d801f1bfe111c008931d0a0a2f441f3844b16d613444084011828600420cdc5b702a5004600881a30b6e110a008c1a30b6e068c01182db0a0a0f9c4658dff087a004406c8a01042a0c6c42340118346007c0cd80bb0a4e008c16d89ad087a14141f388cb0ee64c7419c85791a0231dc2398dff0e2619b40088e5b0bf2351c0da88110c2a14ac09b8b7f0cd60e320dacb27148a26543d093811ff5068e0cd857f0536050c19482ad0346066c2bf801f117e008c0d8865d11963bdc2ff80fd14520dfa0d1c2db1bfa068c15941b185b614120d1c65f0a09066e16d8db082ef02ac0ff85f882e30bf41798f6082c7118424841498b9e172c85d41478a2a49e2092c0fd2795041e7d986731f6103de523811917c5039e1ec823c81bf2f4457b80df078e0eec6718e211959037e0788a5716d5036e07585851779034e078843d0bfd03168d791c9221a1c7c7d9408f81e246bc8e4910d1f66095404740b589fa25f2047c0f101ca3ecc727910c811b05c443b408b82ee3a840cf81190add022607882ab1aa6033a042c01f0e663ad203cc4630a4d01de351821e80eb01140994073862e34ba030c2b50265016e08180a70f2610f2029c0630be20e92027c35b145d013607880da807f00fc027804d1eca42dc85690b509c21204029800f213605741b0853520c200c416b8b1c80a700fc0268f65216e42d485684e10902) (ReplayFast.packedGroup 6 0x5e00080f10556033c07684430116396c00b806517f1005e02b80f10002003c00b844f0556022c72d8995019e110c1f98021017a007c05a826f102201e43398bee80430004227809501e20aac02b8021079e022a010c001089e033c07882ab00ae003c00f84430116396c0108bef010a2042010c0f105560004067808b08860084042c26f0dce3182010c05701e200040078017089e0aac0458e5b132a19d433981fd019e008408083f301da103c1a0801f1022291c03c806517d6170c5f8837906ee1b245618ba280f30004007805701e20aac00b808b1cb6113c408810101da243465e802303fa254c0858109158601e45f1402181da122c01180af063a19943a989530216064200bc017012a000406780f10556015c2278d531779005e2c48001019e03c415581fd00ae003c2278d5301da005c38192b90042219c21e844318aa32f40c086ed281e021440883e0802f1dd40508583002d0286000844f012a0aac00784ad0b061d0ca078dbc812b156c05080950142156c000800f0eea029439a80bd02c50296000800f01c502862ad82ab0002003c00f84d9014202a40528acd161a2c4431280eb1b362acc4ae8ae6814b0284054800109b2113c02b80eb0002003c078855b0556366c559852b014a380c72d808a814b003c6548c0f075e099483a914b04b61f22050c0570002003c078844f019e0aac00f92ab1aa6265204ac0f1055600040078743281e113c3ba80cf00ae354c00b866680af0284583801f0142354406b8001001e113c59380570556325c1f98dbd000204c40508b6b003e354404a8a3515722e2c2e08b41259e2a3400092cf06e60de4260831d0c0a53645058a5080af02845939257003e354406b8b6b170e02945ae8a3515721dbc2b181a90c6a03cc1598b8516822d542638056814b2dcc050c095000202840fe82ab014a0fcc05e80c1165a035c64b8001089e02a4239800f01e203942958dbd029e02fa060c0a1014a00041f983a7017b008c00080cf01e2005c245831d0e76110c4768526802f000406780d7004616ac00780f10e6a512c3808a8d002e31f2050ca3515723c0454f80a116fd025638983a7012902961108000812b000404a8099017a0aac05292a7063a088205ec1f1012a098c389801f170e00041a0820d0e262d7459382890fd622a204ac0bd012902fe65e86151c9e04da05ec2ab003e2e1c3b38713146a2ae4593828903da0f1c05f81a71a710256000834103e22d7455c83bf115220cc3dd8513034a2d540bc8d3880b719cc02d408d81e20232047c001001e03c400f8095019a33947448918811b110c01b408b81e210f401b408581e20004067843d081e003c1a0801f102226544868bef0cea19cc561807915362f9c4d78be080f303c4000800f132a0394622807913623f241128e0e80f3448c4d24037803e00dc66f405b803e2a742694057966a315416983de806f2f4400080cf006e17fc0588c8515ee0d046568a8503ea507c41987bb105e1eb44d98cd50232051c66b80af0152067c327808c8073144449093da806f008c01b8001019e0d046668a85195a02c405481f50a762f4457b8c85106620ac3dd88190072336c0bc819f0232335201cc49301ca12d442c887917a200040678ccd0162321457b8cad150a07d406b852f08b64cc40658c0700ae156c9978c9526c6022a01bc001019e0d045428cad0a761dbc419882d0f761fb401c8037015a2f4457b8c8515c2376c13180570ad2335202bcb35285500e62398001019e025c04d80a70c0a2f4457b8c8515c21d4c2ab934b0ab64b3c2a3816e806f00040678cad06822a1429d882b103211cc5e880bd0072193c01b403981ae07e443b84bf0312060c1359327171e18b201bccd708e62f443138001019e32b41a08a850a7620bc405882b01ae07644288c710d7a4d1415f80372746129418f8b0a806f1dbc1ea8c97180e194c0dd82d9123a325201ac0a701e20eac04f402f884a027a014c7150c2e1a92000c05b16fe016c51a800103fa2c9c076802915722a4c08c8e21128a0d82000c001015202bc014805b01da03cc0178ab916fe28d408c8a93009500be1598293018229f4525846519120aba000c0f300b6007c6a88001010a1812000c0f100b6007c6a88b6b087a1074017802904062e1c39880bd197a01040008057006e2c9c31380390069015e02d8b6b16e600a400f805b170e03c40a98b271572189c02b8527146a00bc07880e50da62dfc08c90011eb617f482c4001805202f4020873100b62dac078843d003e354420e841f24ae054c94b8247048a0aac00080790662023a03cc0f102a601e419a808f99d6149a03cc0f100f2054a000c05b16d600bc014801f170e08341b880f1244e000403040298052016c00f80d70d3901c69148684805307e400f805b170e03c40a980b116d63544017843d0842000c497829d021237fc5938b730c4e00a418a8b4080b703c40a9805b00e2023c73780ad014e07aa047c05b011e035c06a8e5b0189023e02d81f901e202b4053846d011d031605880d280e301c402d80f1011f10f40fc801f0162034c32680858e960fd4639407181e248dc068405b80e2021402d80f1018a0aac1ab86a300fe023a062ca5300e30214038805b01e22cbc524835f055638840418e5b011e10f4267408580b603c4042808f8062)))) (q (q (ReplayFast.packedGroup 6 0x1ac40e19370813b02740f686a3008a04cc1148360813b0474043c69b0d42021c04e807c823b1ca40f686a3008a1dc4093894b0b621b0c09981f102d2012c317811d1bb107c63948771024e1b0c0f686a3008a07c43178dd9078224620f8c1f10af21a8c02281330ee21ca400886a10b62168c34d80f705f20bdc17581f483e31ca43b886a3008a04cc35081270d8616c42d181ed0d362e740f881f90c5e313411493d7189507e617c82f705d60f046ec81f483e31a8c02281330ee21ca409386c30b62168c34d86a103e20be417b82eb123207d680a894d1fdd07c65ce86a3008a07b40998ba1148a24649eb8b9e80eb1a8c03a41ed83da069e3b881a683db004408b41eb8ce647ca0f3c5c5121907960c092b883c7060446841df83024a4a0eec2db0cfd07460e886c483af0b6ca3641c783021dd494941b78ee219da094c12927a506a60498ada830306dc0c0800f033506060c082db0352061c2eb8c6683530b6c03e818105b616bc0e181c7035251bc22941c783860604a3982db001e175c79181b7035207ec6c48de702a506de0c081b6838706043ff41bb901a027a0c0c2db001e060403f41b785b6093a0d4c2db00fd069e181807e834710dc9d141a187b6030c1e540f997e62fc45f18bc712c2291a001c2db0126006406c8443087a26b450285f1299e214c0018dff1316211c0d08be2812703e4049865d08860064098c6051b1503e604982db151217cc221409385b62a24a5f80930a4d02ee150898a808f011c05d90a705f242da05dc2fd05f6467a023d0431fe2011c02540a381461a8c0d1852681471a8c34f81a327a603e43c580a30e521cbc098843900b21d7c528816f0869028e01d83070d3e0c4418782e90346003ca25937101ea02ec2f98633058605240a281fb1736028c47b40f98022110c07c41a3853600440d1419f8506067c16041a594c2259a0cec545049206720d1c0f9177e035a0c2cd2b030a096c640419f84b609346224177802202140cf857d02ee4a3c06b84a500f9067e0cf800f2896021400a898f0fb60214008807f07e60554488419f8022035a0bbc045271900060008176824b0004092403d800200f20c8c0010b91063e00082de831700040ef41838002078a08bc001022d055e00081568047008c299418180020d2207ec00101f902e600080b882df008c11f415d8002251a0a7c0230dbd05260008954827700041f1413980462b12098c001157d044e0008aae8217000414a41098002044a083c02315ad03ee0008b6081f300046ac40f7800218aa079c001150d03c6000833881df000419740ed800222fa075c00116d10396000844681bf000468240d78002280a06ac001147d034e000889281a3000456040cf800224c2066c0011211032e00089b6818f0004a6640c58002260a060c0010d8d02fe000924e817b008c49540bb800236e2058c0010b4102be0008414815b000459d40a9800252aa053c02311f102960008d608143008c305409f80024fe204ac001276d023e01181c2811b008c42f408b80462142044c0230c9d021600080ba80ff000415e407d80020ada03cc00103fd01ce00089f68057008c015406b800227ca02dc0011421015e00089ee806f00044f540358002283a017c00113d900860008a06803f00044f1401d8002279200dc00113cd005e5098001806e006c239801f005e00746a8806b002e07e40768001089e029c056802301e210f4022846d006a016a00ec06b005e006c239801701da00042278023003a015c2d5802105560ddc1218045011d01ae01786ed000100be011801701e210f4046802f0a4d006e01b80170162006a02dc08f0db5006e00d80010dda005c0fc80230002016c076844f014e02b400f8d5101e210f423680351b9a1b6a02dc02300ae3734000801b003a1bb4010401d802e07e405380ad01ae0acc63984a527460074236829d0f8a042418f4021800203c422780d7001e0aac1bb8c9726460b0c29c401b8002003ca2080210556006c06b8c97089e008c02b852705862f6a02bc0ef002d006e01082ab151e005c0008341003e01cc02b83230ed60fcc110801b0bea33bc2e1840f0189015e00f8cf28037005c05380ad03f2007c04f864f006a006c2cb84250a9a062414c82728043007c02b802119e5015e0008017002a0e046398023003a01aa010ccb32882007c0398cc50f46354200bc0ed01e6000400b802107020c5c1c182e9041e015c00780f100b601844868031064a096c045808d215a42ec84484831ace20e40c080658ff20b3c859405b80b621dc00b82b301da03cc011800100420e041c180f1003e019460f849b05a61c340c9818b1a7a254c11c92d70e163a2c65b93ef085a240c577406580b621dc00b82b3000200841c0838318e64e8c18e808d00ca02bc22e80790f8a080438a838f059609dc210868680f3008c11c823b031e14cc9b24065802e31cc18e82b3274603b4079800100420e04032832d0302079a032c7c504661c541c7831e80b7005c159802300020084107838100ae03c400f88e906560c9c486805b0f8a126a02dc017003e0c7c252849a8043000400780170566015c011802106f6019422780f100c200c412d805b21750196164807c804300043518375002e015c227807f01e2243491b808a802f0004227809501e2015c00b80891779) (q (ReplayFast.packedGroup 6 0x4fac52d41238da6047638986ac81a711340cf80d2822f082430a84e71b7902e601d808e816f1b4c1a98b7a8077004400c8651016e045c6c3803b017203442db838903f604ec4c584bf14b9045e05f81a30031041e00881c71bfa07ec0c0809d03ca512c08b80b3002a058c6488106822f071c3ba8910821f4e8c00c40fb81f6027a031ca250c4a018a085cce30c4a0402058c4a500310276245809c81473dcc3398f74813b1cbc04e81df0109027604e858301fa02c40518dff06290276003938d251d0006000809c821300040dd41018002337a07dc001032103e6000818e81ef00040c140f58002045a079c0011a1d03ae000815681c700045c340df8002059206bc00117dd013e000804e81ab0004a1b40d380020dc2067c00117a5033600080fa8197000407b40c5800203ca060c00101bd02fe00080d6815f000406a40a98002034a04fc001019d025600080cc812700040604087800202ba03fc001013d01f6000809480f70004586407980022aa201ac001006901960008c4e80c70004510405d8002329201fc0011a4d00e60008b12806700046944019800201f2008c00100fd002e185893a80030004a638001001600642db400b80020f74049803b05b605140a481dd24d6362c32c8189035a11c42484003834a0aa2000c0030002002c1708777036a2b3c1bb83028003000c227800108860b6c019800b064a071400882ad00720b0c5e84011836a000c00581c500660c94000844307320cac227801100ba0acc15281611316018401894d3007d01760da80030016071401983250002110c1cc8011025e0184159832b00f217e40da81c5064a0e6422782db054a021407880ad018a0b0c0ca86b31a2d002e0008443001500ce001844f036a000422182db07021dec1568c6f159e2dac012c81117a100060008025087a06d40194025800206d40128033835217fa012c0030002021400a844f036a004416d809300f603ac01281c51cb648dc50093cf0c2a0824152832b0196042c273898b09322092012c003089e06d41ce801105b620444ca890d07ce09bc3188737055a06141c083830f7a1322000c02516d6009400180330a220d040088093087a48dc5008063140a4a8419583010002042405988fe804b000c01981c508e6113c0da801105b60094049843d246e28040319317140a4a84029831706560c040918001033a0ba408480b301f232f41cc86150a564d942048031121e20e412d8064804b00cc0da800300ba1dec156825f14022b3c49d802480bb06d4159865f0b2500ce2398003006602fc043805d05d206f41c1408788e600cc05f8003089e06d41ce801107ce02a439b8383121a1ef40438bc719920ec46464087921a1ef40a8405d88e6002c01980bf0006113c16d8995087a19b43d082b30cbe0b84154838300ba021c408819d0c0e09e418989a4817f000c22782db132a32f41ce80110cda0ab4137890d0f4220446a580bf112a225c08088410fa606742048ffb134a0bf410e403388e60b6c001844f197a0e74008866d01c60ab41378b270c2a14ac09b80330812302442180310f922e2c3e983c31cda43aa071c0030152395c00183750a4e0c1c551400b96d6000c227801105b62f4400580991021002e5e882db121a204400582e281b3204407540bf85b62c9c7018bf2815306f41c040a180c2096c018400382a6000c3bb82e1036a07741f583e701b2304c72d8acf0a4a272c59a8570800702a415980d9053e02846ff84690006248c16d8077108e02b2001ca4b000502a679980a1817e028400880a901f102fe072868301b102a66ff80a905b6211a050c0e505b60282054c0e505b6292c050c77b055a134406c409d813e110c047cdd10871021e08180ab029d01ee04984ac80ef3e9403b81811f6501de0438faf090e023c1118f63182a0184145871900ee2b8c03d83471f1219b405f81b880ef023c1118f6300c20a2c03b408f9bfe3d8c047828b00c1023e7b18fa50096023c7d784e7014213da047cfa5010f120c04386211f4a023c7d280b1009637fc4808f630a5602a2047cdff1f6218847b1808f118a21b2047c8c5011d01de7d28fb1010e01dc7d7809d01c6012c239847d09be02947d489cf1f5501de27384e109b6012c0b48fab0082040c34681d1035e50142fc807681c73ec47d2809d009602a670780a185fa018204ec0a901620264047d06f0395021e7bd8fb11f4a0d9c6ff8f6280ef043c446814e80eb096c88c4045988e306462681411895001e00381a7013a1a8c02281c30e8616449ff807500ee1dc40508734800f069c04e86a30386038c0d3809d0d4601140e187430b224ffc03a807702861a6c35080070dca04e404388dd0d6a3ac4214809e810f1a8c61b400780ea03d403b819d0d4601140e18cbd034e02743a1859127fe0f940f686d310c2001c5ce86b519fa4c1c1db8709043501160d3869b0d421b8c043808f036e074c022839b0bed011603a80450d4607b40a186ed01aa03cc0c8804b06ba030207ac08703621a8407a86e3010e023c2d886ed045603d404385b10e061b8c23f809d023a058ca19411d810e0e2a07ac6a303860274a2580450d460474099894b126a1dc466887050eaa531c050c6a3038602740f680a112ae2704271844d05060b4466580f5051635bc70787e4823b1a8434d809d0d46) (ReplayFast.packedGroup 6 0x5600a8081056204ca00ac103002a1bec0958019035600540fd804107122f7c07f815313f614b200dc01f0036040c02081fb002a1bec03881b30a4e00640828d2d060a0e2404c8089097d006e6ff8039003e1bb400d8527003d006e012803d003e14843568039003611bc0fd8019006e02cc0558089097e02ec4968388806f006401e801f014a03b401b85808073006c237801f004a00ec01e86fb0d0a31743a393c313f6262a00dc0f1010a007c012803b009a006a01bc3f107e601b200dc019010a007c012803b007a10f400d8087094a122c5938565177a14f491b92a101060ddc006808b1585006e012801f007610f400c803d010a060401b84c7083e1294245845d003602f4293401b801a014c13383c10786084c01c8a25003601bc05140538062014c07193dd03d5014e0188213104a42ec33980d4806f02a40608093078e079c91b805301060472012c019003e0094237803701c24e8c4c584ff0a4900de012846f0bfe122c252807e804b2dac04280252662007c01b803d094a0604245840317a22ef44628dbc804b2dac00f806301ca10c4a49803d03ae00dc0dc83f107e625c4012808d072a10ba031d3a300fd013621e8a41269e122c9f840378076013200fc037003e064c0c3803d012e362c0638063003e061c04b8d8b088500de00f8187006e03943414037807a007c0c380971b16054c06381db0302006401b8753055201cc04e84a7246e020c006844316d63384080946b17a1027600f81db030e073c0ec80ef012e362c01e80370ea60064154807f2646020c07b408b801a035c564856517da099c1e285f517e901ce1bb9323246e129c03f403d800e00f201bc01f0326025c01b801903b6061c0728d8b02a6000c3348d19010a06042c28490806f007c0c380971b160fcc0a9401f803e054c678819b003f00dc00f803d00e60c1c356407391a60a841cb4037889e00dc039830d187a0e5a039c037003e00f41f880ff00e6020c193814b19320032039c5b701e2334c62a839703d2110c031c0db16d500de01b821f001a01cc04c8015040e07ec00f84a106fe02344c589bb0656052c04588dd016638f471790d500c60192046c2a1003100de03980190542081c03983e7006e122c3ed8000806f01cc0fd81e909420c3c00a801f007a0604052830718aa34040698ce901be03cc4ca84b1006d01ce76f8307003e00f4356401f8ef202341bb8379003e07ec10384a10032027476f93cf0d2e1d446d9839300e5027600c84a10102087c006809907ce0a842dd898b11ba2454059808908861ad200fc08d06f2020410f800d06ee1de40c080f10b6e027400c83f107ce231415080070b76315446e80af003e170455c806395862434368821302e23d1a00fc079003e018c4ca8a14815f2b24523811517e502761bb8cd3072d02363bc86850335018e031801f803e2ab42b38aa4807b1c140c0812501ca4ae404e8019011a00f425292e30336073c29692d3087a0f9c05a833c811b060438292b9013a006425285b701ca0c04039852d087a02d40cc8307001a031404385c1015101ce221807e80db2cd4387819307ce0a84093898d0a0203fa034c0830019019603c84b1003d00ae2638018805307ec2bf818103c61dd4353812526e23624059808d003200a405580dd00550146293803b177d012601d94c6801b00340324045817201da016c0b9298d003605780b101ce314402480af019601cc257845f08b601a4437887110ea218c3fb800d005a039c6288073095e012406580af08be116c034887510de218c43887f7001a30dc263935917fe2d040bf8c18805b196c2c88044801b31344b4896d015e30dc2888521008a312c52d80f506ee04fc0af81f3097a1d04097840f27462ffc45a81a1044e104c028817d02f60abc425802d001901a605780cb08b631342228049186e039c6288069000e14846298c4b01ea157c21d406981ce314405780cb08b6001c2af80af0196116c626844501ce314461b800718a61bdc29b8139188d0126034804915aa039c6288c2b015e032c222845b189a04d4096406980e6039c62880eb009208a452d813b10561fc441788630f5a20cc56a8c2b03ee0f544b4896d015e30dc2528bff0ca6030c45a810d1896196c09f814712260444a0c81cd069a01b403493bd02e605d209dc04915aa30ac0738c511b0204b60038c52809302bc0968048827312ec25e818d189504be6258a5b0cb613c2096c073015e032c22d8c4d185607dc61b8ba3020e314c2af86f70665043661681e12655039e03980e7019602bc998801881cf02bc61b810d098e2ffc32983db189a032c0c0876b0da6296c5a380e70246314c37b812f1972306435c812d1e1104be3698c37021a2d1c52d80af083a4d64367814b0ae236ac1a0833f1682089c03786dd0fc20982073c6d3021a2d1c52d80af186e131c5ff80c3083a313456a81ef02f20b1c07393590d9e052c2b88dab06820cfc5a0822700de05ac3ef826081cf32e40738c18821b311c369848918961adc6268c37019606043b5810d0246314c0df94830c4a2e8a091c57f020e1242086cc470da6122462586b7189a1dac56a85610246314c097810d118e0f5c437866f1cd504366258c4d188e12f40c08c23021a485c2fa8b40825f313462586d30912311c25e86b70ed619cc36c88b110ca))) (q (ReplayFast.packedGroup 6 0xe00282e90006110c01b801d089e067400883f10dda208c9c687130a4e05dc2398001089e0014174801306fe26544d288cf0c0e1e8498c8a988007113c22186ed000a0ba401b8011002a2b0c00980030122035a00ac25f054a0a9c00b4005800200540248011000a010c0cb800d06f2004c1f2830f006e007c4ca890d134a06741838a232566210c41383d107921c4c1c2838718ba1c543d0401f802a0044002800d06e648dc021802e800b003400a804900220de4187801f0082001200fc001001a0054024801106f2004c1b9830f006e10f491b8995134a120c028807d01f6007c2fa8f470cd63f8200fc0011fe6478407d4015802200540478694802b0034008837906e6110c0208028800b000406780ad1ee500060098001003e0332000c005042200440008015007100060088473000200540098023001a0de41b9801f0052383c0134023800a008c12d89c48053035c067805717aa02b45218bab0ed607cc5e78e0a804f26140144023800a000403082fd05e23d32002c0050026007e0c080030002084412940058032007c011801107e2004c0158031245a003417e8005004d00c6011800d002600ac17e801f064a0204013402b80020282013c0010422009a011c307003f007c01b8022803f004c00f82e91c1e11cc06640298052093403a402980022722013c03304b62a5a011c001001a008c03b804b05fa4654018821114ae2b2c40986190236137c2738473038623548cd804727b21fec8cb401f8002084400f402385ee00f2000c0130046019ca6380450076004400c8bdf0b6e0a6c1f8811f0001008ea63824b04b20d04108803b0302361c11b912b00620a2c008825706820532009c18116d600440098b27003a008c4928ab118ba00aa011cb7f16d62c9c00e80e300260a240118ab9004e1d9c0088a3528de00342c883c302362d2c090801b16aa32d417f88070e39009e0098b8a8047008c5934013812a009c00980290021009e0088181002637f40f18125164e087c00380fd0e02000c020800906fe2a8c01340139572004c5934027a1aa0722011c027008200742214013808200745588041000e00740c081970046031403c804d001a04cc1e080311bda19cc01f80670025008e00e81970002008c026c16f0262110a01fc44127a6107407c4035a8de0032019cff31ffe09347ac402f821e021a015c01b03910096523806b06ba01bc03b4021a84232c200fc54f179100760048010802f0fcc06440098a220024010801d007e00d407180f5002e01e42b583c7023203a200ec0090076007400b83c70c4a00ac012801e802f005c0108009007600bc00680331bfe000c0dc403386f22aaa017c00300760f046ff890c802f0084004803b002e006c017401780b6001c00b402f80de01841d78ca7000e32a200ec02100122e2400e8007171500ae0c080032721008636980210a4d007600c802f0962159c2578b73170a4cc45be40098086287c021801d00f600845848ab9007601bc4648b0f005601140308379000e0024006402b808601ec55c8341000e2c44312801e8043010c010802b015100860108019098e0312011c5df0019008629085110042046402683af0046006c65340238032000c1e0800d0b3a0f1c1d780b7009e04f42f087a90f6220244588321057e014c02e803303321c34365802280a71ae491f404f8036316a010c113000603cc68880210ed62dfc0e0806f0bea0034705859d18f5013608c801506c1010602080188087010c158804d1045010e1748015003237fc020803b033a0a4c0c08003197a013c4088615026e14ac02184730812398c41c87fd1b8a518a027d46f0036013404c8c5d0501010e00c80410076006c0218dff0302000c06c404d8032010408384a5017e0604091404380062a82020c011000601fc3e284a500364b4201ec2fb06c100960c08003061e00341e18d20803f06040018f83175d00161528c24800737fc002800f00220fcc1f88019038a0c0400d82a7054a08242d280251b0e14ac00f837906e648dc00182c3087e056c0278a710f920fa2001c0050006004400f837314720ba46ff800f1b0e006c01e85ff08e651d4671810b1456514a01ec0050022007c1b992370b4d007e0028d870006007c91b8a3906fe1bb421f807e803f0014180801107e2006415282a71bfe00340e2800f0412000c1bb823906560cb42fc80ff007a021400f898b023605b4674403d807a02cc053403d803603c40ca805f0d5900961838c64800b004400d83fd002200546ff80390d1e361c0c08cbd00360f9430a884704120094239852b02b222844218817007a0ba4002819701e20b9c18b8abb06d500f600d8a8b27fe03c40ea89f880730c540b3800c804b00446ff8d87030200541048847007214aa001c003007a004400c82a7054a060404d848b0446010c946818b004a16b40fd846d09ad00f60c08d87007a2404295403d80320a940088003091600dc4808041022e211c1f983f1009a0ddc1958a6101fe256c094803d0585013691b843d021101061a081530032000c2458011006e240408b803d813e057407a8b58806f005400840039202004400c82a7054a00f41f9809b010a03b44cf8003006e28ca01ec011120237fc0c088472976005429582090073056400f403794160552012c18b1afa004200fc065151d) (q (ReplayFast.packedGroup 3 0x1e007800280030004020801d000b02e40a94001800200b40a9400181ae2c9c005800717e2291c2fa8369000a0002005c00b148e00160088c4100d62c9c037807706a20da45d6800517e1002e523801101ae2fcc3b3806b164e01bc024807703720d441b48015175a2fc403480350b620ecc6ef8ac901ea1bcc692400580160032000c0012151000e0018711000601040028007015a033c010400580060104008800519c602b400d8061075a2eca001c001000a0ba40018c41007609ec00c801707e2034462184a100aa01640c38189035a2a2c680930711ba142407a93d2803316dc00140178be6000a00ac2a70031) (ReplayFast.packedGroup 1 0x380110002000c004800480070104000cbd10302000c002803b0002009400940018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36533 : (runProg 6 (evenMask 217) (s36533,get4 s36533 0) p36533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7066,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4864 u36 36) u48 48) u112 112),(R Z7757 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u36 36),Z6226,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3767,Z7198,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R (R (R Z5014 u36 36) u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1935 40),(R (R Z5639 u48 48) u112 112),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2912,(R Z6450 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),(R Z4126 u86 86),(R Z7329 u116 116),(R u65 Z434 65)⟩,⟨(R Z1314 u58 58),(R (R Z5168 u48 48) u112 112),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2225,(R (R Z5832 u48 48) u112 112),Z2225,Z2225⟩,⟨(R u127 Z3152 127),Z6594,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,(R (R Z4454 u48 48) u112 112),Z7601,Z643⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5296 u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6106,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3319,Z6774,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7109,(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4918 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1798,(R Z5525 u106 106),Z1798,Z1798⟩,⟨Z2753,Z6264,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7230,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),(R Z5692 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3002 122),Z6486,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z481,(R Z4206 u84 84),(R Z7374 u116 116),Z481⟩,⟨Z1364,(R (R Z5199 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2276,(R (R Z5863 u48 48) u112 112),Z2276,Z2276⟩,⟨Z3201,(R Z6662 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z693 u6 6),Z4548,(R (R Z7640 u94 94) u116 116),(R Z693 u6 6)⟩,⟨Z1501,(R Z5335 u86 86),Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z6134,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z6815 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3639,(R Z7132 u98 98),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z964 u84 84),(R (R Z4941 u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5559 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2793,(R Z6310 u98 98),Z2793,Z2793⟩⟩,⟨⟨Z300,Z3878,(R Z7252 u98 98),Z300⟩,⟨Z1236,(R Z5076 u86 86),Z1236,Z1236⟩,⟨Z2096,(R (R Z5739 u48 48) u112 112),Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R (R Z6524 u94 94) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4270 u86 86),(R (R Z7434 u94 94) u98 98),(R u15 Z531 15)⟩,⟨Z1394,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1394,Z1394⟩,⟨Z2327,Z5962,Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z6702 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4608 u48 48) u112 112),(R Z7679 u116 116),(R u15 Z732 15)⟩,⟨Z1517,(R Z5364 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2536 113),Z6170,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R Z6837 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7177 u94 94),(R u65 Z129 65)⟩,⟨(R Z995 u24 24),(R Z4978 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1905,Z5597,Z1905,Z1905⟩,⟨(R u127 Z2846 127),(R Z6412 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4012 u36 36),Z7283,(R u79 Z346 79)⟩,⟨Z1283,Z5127,Z1283,Z1283⟩,⟨Z2147,(R (R (R Z5784 u36 36) u48 48) u112 112),Z2147,Z2147⟩,⟨(R Z3097 u58 58),(R (R Z6558 u98 98) u116 116),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z583,Z4374,(R Z7480 u116 116),Z583⟩,⟨Z1410,(R Z5267 u84 84),Z1410,Z1410⟩,⟨Z2355,Z5998,Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z6751,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4726,(R Z7708 u94 94),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5397 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6198,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3515,Z7037,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7079 u116 116),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4888 u106 106),(R (R Z7766 u98 98) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1735 u36 36),(R (R Z5484 u48 48) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),Z6236,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3794,(R Z7216 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1085,(R (R Z5019 u36 36) u76 76),Z1085,Z1085⟩,⟨Z1958,Z5654,Z1958,Z1958⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6458,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,Z7339,(R u65 Z446 65)⟩,⟨Z1322,(R (R Z5179 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2237,(R Z5841 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3163 127),Z6610,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4470,Z7623,(R u79 Z648 79)⟩,⟨Z1453,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1453,Z1453⟩,⟨(R (R Z2400 u106 106) u112 112),Z6118,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3325,Z6781,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7114,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4923 u76 76) u84 84),Z922,Z922⟩,⟨Z1808,(R Z5535 u106 106),Z1808,Z1808⟩,⟨Z2773,Z6276,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z277 70),Z3854,(R Z7235 u116 116),(R u70 Z277 70)⟩,⟨Z1181,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1181,Z1181⟩,⟨Z2029,(R (R Z5704 u48 48) u112 112),Z2029,Z2029⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z6496 u94 94) u98 98),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z485,(R (R Z4216 u36 36) u84 84),Z7388,Z485⟩,⟨Z1371,(R (R Z5205 u84 84) u86 86),Z1371,Z1371⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5870 u48 48) u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u122 Z3209 122),Z6668,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4562 u36 36) u106 106),(R Z7647 u98 98),(R Z697 u6 6)⟩,⟨Z1505,(R Z5341 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z6821,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,Z7141,(R u1 Z89 1)⟩,⟨Z969,(R (R Z4950 u76 76) u86 86),Z969,Z969⟩,⟨Z1874,(R Z5569 u106 106),Z1874,Z1874⟩,⟨(R Z2802 u86 86),Z6320,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3882,Z7259,(R u15 Z315 15)⟩,⟨Z1251,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1251,Z1251⟩,⟨Z2122,(R (R Z5749 u48 48) u112 112),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6535 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4294 u86 86),(R (R Z7441 u94 94) u116 116),(R u79 Z556 79)⟩,⟨Z1398,(R (R Z5240 u84 84) u106 106),Z1398,Z1398⟩,⟨Z2338,Z5972,Z2338,Z2338⟩,⟨(R u127 Z3249 127),Z6732,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7685 u116 116),(R u15 Z738 15)⟩,⟨Z1521,(R Z5371 u86 86),Z1521,Z1521⟩,⟨Z2541,Z6176,Z2541,Z2541⟩,⟨Z3488,(R (R Z6845 u98 98) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z146,Z3726,Z7182,Z146⟩,⟨Z1038,(R (R Z4984 u76 76) u106 106),Z1038,Z1038⟩,⟨Z1918,(R (R Z5604 u48 48) u112 112),Z1918,Z1918⟩,⟨(R u127 Z2852 127),Z6420,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4050 u76 76),Z7288,(R (R Z374 u6 6) u24 24)⟩,⟨Z1288,Z5136,Z1288,Z1288⟩,⟨Z2189,(R (R (R Z5798 u48 48) u106 106) u112 112),Z2189,Z2189⟩,⟨(R u122 Z3109 122),(R Z6563 u98 98),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z588,(R (R Z4405 u48 48) u112 112),(R Z7567 u94 94),Z588⟩,⟨Z1414,(R (R Z5271 u36 36) u84 84),Z1414,Z1414⟩,⟨Z2366,Z6010,Z2366,Z2366⟩,⟨(R u63 Z3268 63),Z6755,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4774 u36 36) u84 84),(R Z7721 u94 94),(R u79 Z755 79)⟩,⟨(R Z1628 u24 24),(R (R Z5402 u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z6203,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7042 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7097 u98 98),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4899 u48 48) u112 112),(R Z7834 u116 116),Z864⟩,⟨Z1782,Z5509,Z1782,Z1782⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3811,Z7221,(R u1 Z213 1)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z5026 u76 76),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5662,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2952 113),Z6470,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4174 u48 48) u112 112),(R Z7349 u94 94),(R u65 Z452 65)⟩,⟨(R u122 Z1330 122),(R (R Z5189 u48 48) u112 112),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2242,(R (R (R Z5848 u48 48) u106 106) u112 112),Z2242,Z2242⟩,⟨Z3175,(R Z6618 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4502,Z7628,(R u79 Z659 79)⟩,⟨Z1491,(R Z5315 u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6124,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,Z6788,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7119 u94 94),(R u1 Z38 1)⟩,⟨Z939,(R (R Z4928 u76 76) u84 84),Z939,Z939⟩,⟨Z1814,(R Z5543 u36 36),Z1814,Z1814⟩,⟨Z2777,(R Z6283 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u70 Z288 70),Z3863,(R Z7240 u94 94),(R u70 Z288 70)⟩,⟨(R u88 Z1228 88),(R Z5059 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2046 40),(R Z5716 u36 36),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z6510 u94 94),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4240 u48 48) u84 84) u112 112),(R Z7395 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1382,Z1382⟩,⟨Z2300,Z5903,Z2300,Z2300⟩,⟨Z3217,Z6682,Z3217,Z3217⟩⟩,⟨⟨(R u70 Z712 70),(R Z4572 u36 36),Z7658,(R u70 Z712 70)⟩,⟨Z1509,(R Z5352 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z6826 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z7163,(R u1 Z104 1)⟩,⟨Z978,(R Z4967 u76 76),Z978,Z978⟩,⟨Z1886,(R (R Z5582 u48 48) u112 112),Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,Z7267,(R u79 Z328 79)⟩,⟨Z1260,Z5104,Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R (R (R Z5764 u36 36) u48 48) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,(R Z6540 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z568,(R Z4306 u86 86),(R Z7449 u98 98),Z568⟩,⟨Z1402,(R (R Z5248 u36 36) u84 84),Z1402,Z1402⟩,⟨Z2342,Z5984,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z6737 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4680 u48 48) u112 112),(R (R Z7692 u94 94) u98 98),(R u79 Z743 79)⟩,⟨Z1526,(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),Z1526,Z1526⟩,⟨(R u49 Z2547 49),Z6188,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z6869,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3738,Z7186,Z162⟩,⟨Z1046,(R (R Z4992 u36 36) u76 76),Z1046,Z1046⟩,⟨Z1923,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1923,Z1923⟩,⟨Z2870,Z6431,Z2870,Z2870⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4066 u76 76),(R Z7297 u98 98),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1293,Z5146,Z1293,Z1293⟩,⟨Z2211,(R (R Z5807 u48 48) u112 112),Z2211,Z2211⟩,⟨(R Z3122 u116 116),Z6578,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z618,Z4410,(R Z7575 u116 116),Z618⟩,⟨Z1420,(R (R Z5276 u36 36) u84 84),Z1420,Z1420⟩,⟨(R Z2370 u48 48),(R Z6018 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3291 127),Z6760,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4792 u86 86) u106 106),(R (R Z7727 u94 94) u116 116),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z6214,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7049,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7104 u116 116),(R u65 Z24 65)⟩,⟨Z887,(R Z4909 u76 76),(R Z7843 u116 116),Z887⟩,⟨(R Z1788 u36 36),(R (R Z5517 u48 48) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6255 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,Z7225,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1151 u24 24),(R Z5035 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2015,(R (R Z5676 u48 48) u112 112),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6478,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4186,(R (R Z7359 u98 98) u116 116),Z472⟩,⟨Z1343,(R (R Z5195 u84 84) u86 86),Z1343,Z1343⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3197,Z6624,Z3197,Z3197⟩⟩,⟨⟨Z677,(R Z4527 u106 106),(R Z7635 u94 94),Z677⟩,⟨(R Z1495 u94 94),(R Z5328 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2509 49),(R Z6128 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3366,(R Z6808 u98 98),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7124 u94 94),(R u1 Z45 1)⟩,⟨Z960,(R (R Z4935 u76 76) u84 84),Z960,Z960⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5548 u36 36),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2782,Z6298,Z2782,Z2782⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3873,(R (R Z7245 u94 94) u116 116),(R (R u70 Z296 70) u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R Z5728 u48 48) u112 112),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R u63 Z3025 63),(R Z6518 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4258 u86 86),Z7426,(R (R Z511 u76 76) u106 106)⟩,⟨Z1389,(R (R Z5225 u36 36) u84 84),Z1389,Z1389⟩,⟨Z2318,Z5939,Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6691 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4580 u36 36),Z7674,(R u15 Z727 15)⟩,⟨Z1513,(R Z5358 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2532 113),(R Z6160 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z6831 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R Z7170 u116 116),(R u65 Z118 65)⟩,⟨Z985,(R (R Z4972 u76 76) u106 106),Z985,Z985⟩,⟨Z1896,(R Z5591 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2834 127),Z6404,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3994,Z7278,(R u79 Z340 79)⟩,⟨Z1267,Z5114,Z1267,Z1267⟩,⟨Z2140,(R Z5776 u36 36),Z2140,Z2140⟩,⟨(R Z3092 u58 58),(R Z6552 u98 98),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z579,(R Z4332 u36 36),Z7466,Z579⟩,⟨Z1406,(R Z5259 u84 84),Z1406,Z1406⟩,⟨Z2347,(R Z5991 u98 98),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z6745 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4712 u48 48) u112 112),(R Z7700 u94 94),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5383 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6192 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3505,(R Z6875 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3746,Z7193,(R Z166 u36 36)⟩,⟨Z1064,(R Z5003 u76 76),Z1064,Z1064⟩,⟨(R u40 Z1927 40),(R (R Z5628 u48 48) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2881 u24 24),(R Z6438 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7321 u94 94),(R u1 Z414 1)⟩,⟨Z1300,(R Z5154 u36 36),Z1300,Z1300⟩,⟨Z2218,(R Z5818 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z6586,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4432 u36 36),(R (R Z7585 u94 94) u116 116),(R u15 Z622 15)⟩,⟨Z1433,(R Z5284 u84 84),Z1433,Z1433⟩,⟨Z2382,Z6024,Z2382,Z2382⟩,⟨(R u127 Z3297 127),Z6766,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4828 u36 36),(R Z7744 u98 98),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6220,Z2669,Z2669⟩,⟨Z3553,(R Z7057 u94 94),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,Z7070,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4872 u48 48) u112 112),(R Z7759 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6227,Z2700,Z2700⟩⟩,⟨⟨(R Z189 u76 76),Z3773,(R Z7199 u116 116),(R Z189 u76 76)⟩,⟨Z1075,(R (R Z5015 u36 36) u76 76),Z1075,Z1075⟩,⟨(R u40 Z1936 40),(R (R Z5643 u48 48) u112 112),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2927 49),(R Z6452 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4134,(R Z7332 u94 94),(R u65 Z437 65)⟩,⟨Z1316,(R Z5173 u106 106),Z1316,Z1316⟩,⟨Z2229,(R (R Z5833 u48 48) u112 112),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6595,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4456 u48 48) u112 112),Z7618,(R u79 Z645 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5299 u48 48) u84 84) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6108,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3320,Z6775,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,Z7110,(R u65 Z29 65)⟩,⟨(R Z914 u84 84),(R Z4919 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1799,(R (R Z5528 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2767,Z6270,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7232,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R (R Z5694 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 Z3004 122),Z6488,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z482,(R Z4212 u84 84),Z7375,Z482⟩,⟨Z1366,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1366,Z1366⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5864 u48 48) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3202 u58 58),(R Z6664 u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z694,Z4550,(R Z7641 u94 94),Z694⟩,⟨Z1502,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2516 49),Z6136,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3417,(R Z6818 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,(R Z7133 u98 98),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z965 u84 84),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5561,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2796,(R Z6312 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R Z7253 u98 98),(R u15 Z308 15)⟩,⟨Z1239,(R Z5077 u86 86),Z1239,Z1239⟩,⟨Z2107,(R (R Z5743 u48 48) u112 112),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R Z6526 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4274 u36 36) u86 86),(R Z7435 u94 94),(R u79 Z550 79)⟩,⟨Z1395,(R Z5234 u84 84),Z1395,Z1395⟩,⟨Z2328,Z5964,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z6703 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4634 u48 48) u112 112),Z7680,(R u15 Z734 15)⟩,⟨Z1518,(R (R Z5366 u86 86) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2537 113),Z6172,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z6840 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7178 u98 98),(R u65 Z130 65)⟩,⟨Z1023,(R Z4979 u76 76),Z1023,Z1023⟩,⟨Z1906,(R Z5598 u36 36),Z1906,Z1906⟩,⟨(R u127 Z2847 127),Z6414,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,(R (R Z4034 u48 48) u112 112),(R Z7284 u116 116),Z349⟩,⟨Z1285,(R Z5128 u36 36),Z1285,Z1285⟩,⟨Z2149,(R (R (R Z5785 u36 36) u48 48) u112 112),Z2149,Z2149⟩,⟨(R u122 Z3100 122),(R (R Z6559 u98 98) u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z585,Z4398,Z7481,Z585⟩,⟨Z1411,(R (R Z5268 u36 36) u84 84),Z1411,Z1411⟩,⟨Z2357,Z6000,Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z6752,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R Z7709 u94 94) u116 116),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6199,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,Z7038,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7080,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4890 u48 48) u112 112),(R Z7794 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1736 u36 36),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2724,Z6242,Z2724,Z2724⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3799,(R Z7217 u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨Z1094,(R (R Z5022 u76 76) u106 106),Z1094,Z1094⟩,⟨(R u70 Z1959 70),(R Z5656 u106 106),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6460,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R Z7340 u116 116),(R u65 Z447 65)⟩,⟨(R u122 Z1323 122),(R (R Z5183 u48 48) u112 112),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2238,(R (R (R Z5843 u48 48) u106 106) u112 112),Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z6612,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R Z7624 u116 116),(R u79 Z656 79)⟩,⟨Z1470,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1470,Z1470⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3326,(R Z6782 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7115 u116 116),(R u65 Z34 65)⟩,⟨Z934,(R (R Z4924 u76 76) u84 84),Z934,Z934⟩,⟨Z1809,(R (R Z5538 u48 48) u112 112),Z1809,Z1809⟩,⟨Z2774,Z6278,Z2774,Z2774⟩⟩,⟨⟨(R u70 Z282 70),Z3858,Z7236,(R u70 Z282 70)⟩,⟨(R u88 Z1216 88),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2033 40),Z5707,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u122 Z3013 122),(R Z6498 u94 94),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨Z491,(R Z4218 u84 84),(R Z7389 u116 116),Z491⟩,⟨Z1375,(R (R Z5206 u84 84) u86 86),Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u112 112),Z5883,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4564 u36 36) u106 106),(R Z7648 u98 98),(R u70 Z702 70)⟩,⟨Z1506,(R (R Z5342 u36 36) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z6148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,Z6823,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7158,(R u1 Z90 1)⟩,⟨Z972,(R (R Z4951 u76 76) u86 86),Z972,Z972⟩,⟨Z1879,(R (R Z5573 u48 48) u112 112),Z1879,Z1879⟩,⟨(R Z2803 u86 86),Z6326,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u15 Z317 15),Z3883,Z7261,(R u15 Z317 15)⟩,⟨Z1254,(R Z5087 u86 86),Z1254,Z1254⟩,⟨(R Z2130 u106 106),(R Z5753 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6536 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7442 u94 94),(R u79 Z557 79)⟩,⟨Z1399,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1399,Z1399⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨(R u127 Z3250 127),Z6733,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R (R Z7688 u94 94) u98 98),(R u15 Z739 15)⟩,⟨Z1522,(R Z5372 u86 86),Z1522,Z1522⟩,⟨(R u49 Z2542 49),Z6182,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z6846 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z149,Z3729,Z7183,Z149⟩,⟨Z1043,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1043,Z1043⟩,⟨Z1919,Z5606,Z1919,Z1919⟩,⟨Z2855,Z6426,Z2855,Z2855⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4056 u76 76) u84 84),(R Z7290 u116 116),(R u70 Z380 70)⟩,⟨Z1289,Z5137,Z1289,Z1289⟩,⟨Z2191,(R Z5799 u106 106),Z2191,Z2191⟩,⟨(R u122 Z3110 122),(R Z6564 u98 98),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z589,(R (R Z4406 u48 48) u112 112),Z7572,Z589⟩,⟨Z1415,(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),Z1415,Z1415⟩,⟨Z2367,Z6012,Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z6756,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4777 u84 84) u106 106),(R Z7723 u94 94),(R u79 Z757 79)⟩,⟨Z1629,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6204,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R Z7043 u98 98),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7101,(R u65 Z21 65)⟩,⟨Z875,(R (R Z4900 u48 48) u112 112),Z7835,Z875⟩,⟨Z1783,Z5510,Z1783,Z1783⟩,⟨(R u113 Z2733 113),(R Z6250 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3813,Z7222,(R Z218 u6 6)⟩,⟨Z1129,(R Z5027 u76 76),Z1129,Z1129⟩,⟨Z1977,(R (R Z5665 u36 36) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6472,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,(R (R Z4176 u48 48) u112 112),(R (R Z7350 u94 94) u116 116),Z455⟩,⟨(R u122 Z1334 122),Z5191,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2245,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2245,Z2245⟩,⟨Z3177,(R Z6619 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4510,(R Z7630 u116 116),(R u79 Z660 79)⟩,⟨Z1492,(R (R Z5317 u36 36) u86 86),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6125 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z6790 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7120 u94 94),(R u1 Z39 1)⟩,⟨Z940,(R (R (R Z4930 u76 76) u84 84) u106 106),Z940,Z940⟩,⟨Z1815,(R (R Z5544 u36 36) u106 106),Z1815,Z1815⟩,⟨Z2778,(R Z6284 u116 116),Z2778,Z2778⟩⟩,⟨⟨(R u70 Z291 70),Z3864,(R Z7242 u94 94),(R u70 Z291 70)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5061 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R Z5721 u48 48) u112 112),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z6512 u94 94),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4242 u84 84),(R Z7412 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1383,(R Z5222 u84 84),Z1383,Z1383⟩,⟨Z2303,(R Z5911 u94 94),Z2303,Z2303⟩,⟨(R u122 Z3220 122),Z6683,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4574 u36 36) u48 48) u112 112),Z7662,(R u70 Z715 70)⟩,⟨Z1510,(R (R Z5353 u36 36) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3446,Z6827,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R Z7164 u116 116),(R u65 Z115 65)⟩,⟨Z979,(R Z4968 u76 76),Z979,Z979⟩,⟨Z1887,(R (R Z5583 u48 48) u112 112),Z1887,Z1887⟩,⟨(R u63 Z2815 63),(R Z6338 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3980,Z7268,(R u79 Z331 79)⟩,⟨Z1262,(R Z5105 u36 36),Z1262,Z1262⟩,⟨Z2135,(R (R Z5768 u36 36) u106 106),Z2135,Z2135⟩,⟨Z3071,(R Z6546 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z574,(R Z4310 u86 86),(R (R Z7450 u98 98) u116 116),Z574⟩,⟨Z1403,(R (R Z5251 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2343,(R Z5986 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z6738 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4694 u48 48) u112 112),(R (R Z7693 u94 94) u98 98),(R u79 Z744 79)⟩,⟨Z1553,(R (R Z5379 u36 36) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R Z6189 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z6870,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3739,Z7190,(R Z163 u36 36)⟩,⟨Z1048,(R (R Z4995 u76 76) u106 106),Z1048,Z1048⟩,⟨Z1924,(R Z5615 u36 36),Z1924,Z1924⟩,⟨(R u40 Z2871 40),Z6432,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4070 u76 76),(R Z7304 u116 116),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1294,Z5147,Z1294,Z1294⟩,⟨Z2212,(R (R Z5811 u48 48) u112 112),Z2212,Z2212⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),Z4418,Z7576,(R u15 Z619 15)⟩,⟨Z1421,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1421,Z1421⟩,⟨(R Z2372 u48 48),(R Z6020 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3292 127),(R Z6761 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z7728 u94 94),(R u15 Z763 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2645 u116 116),Z6216,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3538,(R Z7050 u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7105,(R u65 Z25 65)⟩,⟨Z888,(R Z4910 u76 76),Z7844,Z888⟩,⟨(R Z1789 u36 36),Z5519,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6256 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3826,(R Z7227 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,Z5679,Z2016,Z2016⟩,⟨(R u122 Z2992 122),Z6480,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z475,(R (R Z4190 u84 84) u86 86),(R Z7360 u98 98),Z475⟩,⟨Z1355,(R (R Z5196 u84 84) u86 86),Z1355,Z1355⟩,⟨(R (R Z2264 u36 36) u48 48),(R (R Z5857 u48 48) u112 112),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R Z3198 u58 58),Z6655,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z683,(R (R Z4538 u48 48) u112 112),(R Z7637 u94 94),Z683⟩,⟨(R Z1496 u94 94),(R Z5329 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),(R Z6130 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3370,Z6812,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R (R Z7125 u94 94) u116 116),(R u70 (R u65 Z62 65) 70)⟩,⟨Z961,(R (R Z4936 u76 76) u84 84),Z961,Z961⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5550 u36 36),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2787,Z6302,Z2787,Z2787⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3874,(R Z7246 u94 94),(R (R u70 Z297 70) u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5071 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,(R (R (R Z5734 u48 48) u106 106) u112 112),Z2083,Z2083⟩,⟨(R u63 Z3035 63),(R Z6519 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,(R Z4262 u86 86),Z7429,Z512⟩,⟨Z1390,(R Z5226 u84 84),Z1390,Z1390⟩,⟨Z2319,Z5947,Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z6692 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4582 u36 36),(R Z7675 u116 116),(R u15 Z728 15)⟩,⟨Z1514,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z6162,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z6834 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,Z7173,(R u65 Z126 65)⟩,⟨Z986,(R (R (R Z4975 u48 48) u76 76) u112 112),Z986,Z986⟩,⟨Z1899,(R (R Z5594 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u127 Z2837 127),(R Z6406 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3998,Z7279,(R u79 Z341 79)⟩,⟨Z1268,Z5116,Z1268,Z1268⟩,⟨Z2141,(R (R (R Z5779 u36 36) u48 48) u112 112),Z2141,Z2141⟩,⟨(R Z3094 u58 58),(R Z6554 u98 98),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z580,(R (R Z4354 u48 48) u112 112),Z7475,Z580⟩,⟨Z1407,(R (R Z5261 u84 84) u106 106),Z1407,Z1407⟩,⟨Z2348,(R Z5992 u98 98),Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z6746,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4716 u48 48) u112 112),(R (R Z7702 u94 94) u116 116),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6194 u98 98),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3506,Z6876,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3756,Z7194,(R Z167 u36 36)⟩,⟨(R Z1070 u86 86),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1929,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1929,Z1929⟩,⟨(R u88 Z2889 88),(R Z6440 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7322 u98 98),(R u1 Z415 1)⟩,⟨Z1302,(R Z5155 u36 36),Z1302,Z1302⟩,⟨Z2219,(R (R (R Z5819 u48 48) u106 106) u112 112),Z2219,Z2219⟩,⟨(R u63 Z3139 63),Z6588,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4444 u106 106),(R Z7586 u94 94),(R u15 Z631 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5287 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2383,Z6102,Z2383,Z2383⟩,⟨(R u127 Z3299 127),Z6767,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4834 u48 48) u112 112),(R (R Z7745 u98 98) u116 116),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5421 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6222 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3555,(R Z7058 u98 98),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7071 u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4879 u48 48) u112 112),(R (R Z7760 u98 98) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1733 u36 36),(R Z5457 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2706 49),Z6228,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3774,Z7200,(R Z190 u84 84)⟩,⟨Z1081,(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),Z1081,Z1081⟩,⟨(R u40 Z1938 40),(R (R Z5647 u48 48) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2930 49),(R Z6454 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R Z7333 u98 98),(R u65 Z440 65)⟩,⟨Z1317,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1317,Z1317⟩,⟨Z2230,(R (R Z5834 u48 48) u112 112),Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6596,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4458,Z7619,(R u79 Z646 79)⟩,⟨Z1447,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),Z6110,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3322,(R Z6776 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,Z7112,(R u65 Z30 65)⟩,⟨(R Z915 u86 86),(R Z4920 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1800,(R Z5532 u36 36),Z1800,Z1800⟩,⟨Z2768,Z6272,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7233,(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R (R Z5702 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 Z3006 122),(R (R Z6494 u94 94) u98 98),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨Z483,(R (R Z4214 u36 36) u84 84),Z7383,Z483⟩,⟨Z1369,(R (R Z5202 u84 84) u86 86),Z1369,Z1369⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5865 u48 48) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3203 u58 58),Z6666,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4554 u36 36),(R Z7644 u98 98),(R Z695 u6 6)⟩,⟨Z1503,(R Z5339 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2517 49),Z6138,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3418,(R Z6819 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R Z7134 u98 98) u116 116),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R (R Z5562 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2800,Z6314,Z2800,Z2800⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R (R Z7254 u98 98) u116 116),(R u15 Z309 15)⟩,⟨Z1242,(R (R Z5078 u36 36) u86 86),Z1242,Z1242⟩,⟨Z2108,(R (R Z5747 u48 48) u112 112),Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z6527 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4276 u36 36) u86 86),(R Z7439 u94 94),(R u79 Z551 79)⟩,⟨Z1396,(R Z5236 u84 84),Z1396,Z1396⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z6704 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4636 u48 48) u112 112),(R Z7682 u116 116),(R u15 Z735 15)⟩,⟨Z1519,(R Z5367 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z6174,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z6842 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z7179,Z139⟩,⟨Z1025,(R Z4980 u76 76),Z1025,Z1025⟩,⟨Z1911,Z5599,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6416,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R (R Z4036 u48 48) u112 112),Z7285,Z353⟩,⟨Z1286,(R Z5131 u106 106),Z1286,Z1286⟩,⟨Z2151,(R (R Z5792 u48 48) u112 112),Z2151,Z2151⟩,⟨(R u122 Z3101 122),(R (R Z6560 u98 98) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z586,Z4400,Z7484,Z586⟩,⟨Z1412,(R (R Z5269 u36 36) u84 84),Z1412,Z1412⟩,⟨Z2358,Z6006,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z6753 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4764 u48 48) u112 112),(R Z7718 u94 94),(R u79 Z753 79)⟩,⟨Z1606,(R (R Z5400 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6200,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,Z7040,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,Z7095,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4894 u48 48) u112 112),(R Z7815 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1737,(R (R Z5499 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3800,Z7218,Z194⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z5024 u76 76),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u70 Z1960 70),(R (R Z5659 u48 48) u112 112),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6462,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4152 u36 36),Z7341,(R u65 Z449 65)⟩,⟨(R u122 Z1324 122),(R (R Z5187 u48 48) u112 112),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2240,(R Z5845 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3165 127),Z6615,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4498 u48 48) u112 112),Z7625,(R u79 Z657 79)⟩,⟨Z1471,(R Z5311 u84 84),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6122,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R Z6783 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7116,Z35⟩,⟨Z935,(R (R Z4926 u76 76) u84 84),Z935,Z935⟩,⟨Z1812,Z5540,Z1812,Z1812⟩,⟨Z2775,Z6280,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z284 70),Z3860,(R (R Z7238 u94 94) u98 98),(R u70 Z284 70)⟩,⟨(R u88 Z1217 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2034 40),(R (R (R Z5713 u36 36) u48 48) u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6500 u94 94),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨Z502,(R Z4234 u84 84),Z7390,Z502⟩,⟨Z1376,(R (R Z5207 u84 84) u86 86),Z1376,Z1376⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5891,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u122 Z3214 122),(R Z6678 u116 116),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4566 u36 36),(R (R Z7649 u98 98) u116 116),(R u70 Z706 70)⟩,⟨Z1507,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z6151,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z6824,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,Z7159,(R u1 Z91 1)⟩,⟨Z973,(R Z4955 u76 76),Z973,Z973⟩,⟨Z1881,(R (R Z5577 u48 48) u112 112),Z1881,Z1881⟩,⟨(R Z2804 u86 86),Z6330,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,(R Z7262 u116 116),(R u15 Z318 15)⟩,⟨Z1256,(R (R Z5098 u48 48) u112 112),Z1256,Z1256⟩,⟨(R Z2131 u106 106),(R (R (R Z5757 u36 36) u48 48) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6538 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7445 u98 98),(R Z562 u76 76)⟩,⟨Z1400,(R Z5245 u84 84),Z1400,Z1400⟩,⟨Z2340,Z5980,Z2340,Z2340⟩,⟨(R u127 Z3251 127),Z6735,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4660 u48 48) u106 106) u112 112),(R (R Z7689 u94 94) u98 98),(R u15 Z741 15)⟩,⟨Z1523,(R (R Z5374 u36 36) u86 86),Z1523,Z1523⟩,⟨(R u49 Z2544 49),Z6184,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z6854,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3735,Z7184,Z152⟩,⟨Z1044,(R Z4989 u76 76),Z1044,Z1044⟩,⟨Z1920,Z5607,Z1920,Z1920⟩,⟨Z2859,Z6428,Z2859,Z2859⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4058 u76 76) u86 86),Z7295,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1290,(R Z5138 u36 36),Z1290,Z1290⟩,⟨Z2198,(R Z5801 u106 106),Z2198,Z2198⟩,⟨(R u122 Z3113 122),Z6570,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z590,(R (R Z4407 u48 48) u112 112),Z7573,Z590⟩,⟨Z1417,(R (R Z5274 u36 36) u84 84),Z1417,Z1417⟩,⟨Z2368,Z6014,Z2368,Z2368⟩,⟨(R u63 Z3271 63),Z6758,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4780 u48 48) u84 84) u112 112),(R (R Z7724 u94 94) u116 116),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6210,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z7047,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7102,(R u65 Z22 65)⟩,⟨Z876,(R (R Z4904 u76 76) u84 84),(R Z7837 u116 116),Z876⟩,⟨(R Z1786 u36 36),(R Z5511 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6252 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3816,Z7223,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1141,(R Z5028 u76 76),Z1141,Z1141⟩,⟨(R u40 Z1978 40),(R (R (R Z5668 u36 36) u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2955 113),Z6474,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z4178,(R Z7351 u94 94),Z459⟩,⟨(R Z1335 u94 94),Z5192,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2246,(R Z5851 u106 106),Z2246,Z2246⟩,⟨Z3186,(R Z6620 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z669,(R Z4516 u36 36),(R (R Z7633 u94 94) u98 98),Z669⟩,⟨Z1493,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6126 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z6791,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7122 u94 94),(R u1 Z43 1)⟩,⟨Z941,(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),Z941,Z941⟩,⟨Z1817,(R Z5545 u36 36),Z1817,Z1817⟩,⟨Z2779,Z6286,Z2779,Z2779⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3866,(R Z7243 u94 94),(R (R u70 Z294 70) u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5062 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z5723,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3018,(R Z6514 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4248 u84 84),(R Z7423 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1387,(R Z5223 u84 84),Z1387,Z1387⟩,⟨Z2304,(R Z5915 u98 98),Z2304,Z2304⟩,⟨(R Z3227 u94 94),Z6684,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4576 u36 36) u48 48) u112 112),Z7665,(R Z720 u94 94)⟩,⟨Z1511,(R Z5354 u86 86),Z1511,Z1511⟩,⟨(R u113 Z2530 113),(R Z6158 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R (R Z6829 u94 94) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,Z7165,(R u65 Z116 65)⟩,⟨Z980,(R (R Z4969 u36 36) u76 76),Z980,Z980⟩,⟨Z1892,Z5587,Z1892,Z1892⟩,⟨(R u63 Z2820 63),Z6342,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3982 u84 84),(R Z7269 u116 116),(R u79 Z334 79)⟩,⟨Z1264,(R (R Z5111 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2137,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z2137,Z2137⟩,⟨Z3088,(R Z6548 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z576,Z4320,(R Z7451 u98 98),Z576⟩,⟨Z1404,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1404,Z1404⟩,⟨Z2344,(R Z5988 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z6742,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4696 u48 48) u112 112),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5380 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6190 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z6871 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3741,(R Z7191 u94 94),(R Z164 u36 36)⟩,⟨Z1049,(R Z5000 u76 76),Z1049,Z1049⟩,⟨(R u40 Z1925 40),Z5620,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2873 40),Z6434,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4080 u76 76),Z7305,(R u88 Z396 88)⟩,⟨Z1296,(R (R Z5150 u36 36) u106 106),Z1296,Z1296⟩,⟨Z2214,(R (R Z5812 u48 48) u112 112),Z2214,Z2214⟩,⟨(R u63 Z3125 63),Z6582,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4422,(R Z7583 u94 94),(R u15 Z620 15)⟩,⟨Z1424,(R Z5282 u84 84),Z1424,Z1424⟩,⟨Z2373,Z6022,Z2373,Z2373⟩,⟨(R u127 Z3294 127),Z6762,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4819 u106 106),(R (R Z7730 u94 94) u116 116),(R u15 Z764 15)⟩,⟨(R Z1655 u94 94),(R Z5417 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z6218,Z2665,Z2665⟩,⟨Z3539,Z7051,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7107 u94 94),(R u65 Z26 65)⟩,⟨Z889,(R (R Z4911 u36 36) u76 76),(R Z7846 u116 116),Z889⟩,⟨Z1796,Z5521,Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6260,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R Z7228 u98 98),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z5039 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2019,(R (R Z5683 u48 48) u112 112),Z2019,Z2019⟩,⟨(R u122 Z2995 122),(R Z6482 u116 116),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z478,(R Z4202 u84 84),(R Z7367 u116 116),Z478⟩,⟨Z1356,(R (R Z5197 u84 84) u86 86),Z1356,Z1356⟩,⟨(R Z2266 u36 36),(R (R Z5858 u48 48) u112 112),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3199 u58 58),Z6656,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z690,(R (R Z4540 u48 48) u112 112),(R Z7638 u94 94),Z690⟩,⟨(R Z1497 u94 94),(R (R Z5333 u86 86) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),(R Z6131 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,Z6813,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7126 u94 94),(R u65 Z63 65)⟩,⟨Z962,(R (R Z4938 u76 76) u86 86),Z962,Z962⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5554,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2790,(R Z6306 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3875,(R Z7249 u98 98),(R (R u70 Z298 70) u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5072 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2084,(R Z5736 u106 106),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z6520 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4266 u86 86),(R Z7431 u116 116),(R u15 Z518 15)⟩,⟨Z1392,(R Z5227 u84 84),Z1392,Z1392⟩,⟨Z2321,Z5958,Z2321,Z2321⟩,⟨(R u63 Z3235 63),Z6695,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4584 u36 36),Z7676,(R u15 Z730 15)⟩,⟨Z1515,(R Z5360 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z6163,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z6835 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z7175,(R u65 Z127 65)⟩,⟨Z990,(R Z4976 u76 76),Z990,Z990⟩,⟨Z1900,Z5595,Z1900,Z1900⟩,⟨(R u127 Z2840 127),(R Z6408 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4000,(R Z7280 u116 116),(R u79 Z343 79)⟩,⟨Z1273,Z5118,Z1273,Z1273⟩,⟨Z2143,(R Z5780 u36 36),Z2143,Z2143⟩,⟨(R Z3095 u58 58),(R Z6555 u98 98),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z581,(R (R Z4356 u48 48) u112 112),Z7477,Z581⟩,⟨Z1408,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1408,Z1408⟩,⟨Z2353,Z5994,Z2353,Z2353⟩,⟨(R u127 Z3259 127),Z6748,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4718 u48 48) u112 112),(R Z7703 u94 94),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5389 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6195 u98 98),Z2594,Z2594⟩,⟨Z3510,(R Z6878 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z174,Z3763,Z7196,Z174⟩,⟨(R Z1071 u86 86),(R Z5010 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1930,(R Z5636 u106 106),Z1930,Z1930⟩,⟨(R u88 Z2900 88),Z6442,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4116 u76 76),Z7327,(R u1 Z423 1)⟩,⟨Z1305,(R Z5156 u36 36),Z1305,Z1305⟩,⟨Z2223,(R (R Z5824 u48 48) u112 112),Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z6590 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4448,(R Z7592 u98 98),(R u15 Z633 15)⟩,⟨(R Z1443 u76 76),(R (R (R Z5288 u48 48) u84 84) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2384,Z6103,Z2384,Z2384⟩,⟨Z3317,(R Z6768 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4855 u48 48) u112 112),(R Z7754 u98 98),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6223 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3557,Z7064,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,Z7077,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z7761 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1734 u36 36),(R (R (R Z5469 u36 36) u48 48) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2707 49),Z6234,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3793,Z7215,(R (R Z191 u76 76) u84 84)⟩,⟨Z1083,(R (R Z5018 u36 36) u76 76),Z1083,Z1083⟩,⟨Z1941,(R Z5653 u36 36),Z1941,Z1941⟩,⟨(R u49 Z2932 49),(R Z6456 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,Z7338,(R u65 Z441 65)⟩,⟨(R u122 Z1318 122),(R Z5175 u106 106),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2236,(R (R (R Z5839 u48 48) u106 106) u112 112),Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z6608,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,(R Z7620 u116 116),(R u79 Z647 79)⟩,⟨Z1452,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1452,Z1452⟩,⟨(R Z2398 u112 112),Z6112,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3324,Z6777,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3604,Z7113,(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z4921 u76 76) u84 84) u86 86),Z917,Z917⟩,⟨Z1801,Z5533,Z1801,Z1801⟩,⟨Z2769,Z6274,Z2769,Z2769⟩⟩,⟨⟨(R u70 Z275 70),Z3832,Z7234,(R u70 Z275 70)⟩,⟨(R u88 Z1162 88),(R Z5050 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R (R Z5703 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 Z3009 122),(R (R Z6495 u94 94) u98 98),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨Z484,(R (R Z4215 u36 36) u84 84),(R Z7385 u116 116),Z484⟩,⟨Z1370,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z1370,Z1370⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5869 u48 48) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u122 Z3208 122),Z6667,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4560 u36 36),(R Z7646 u98 98),(R Z696 u6 6)⟩,⟨Z1504,(R Z5340 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6140,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,Z6820,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7135 u98 98),Z88⟩,⟨(R Z967 u84 84),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1873,Z1873⟩,⟨(R Z2801 u86 86),Z6318,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3881,(R Z7255 u98 98),(R u15 Z314 15)⟩,⟨Z1248,(R (R Z5081 u86 86) u106 106),Z1248,Z1248⟩,⟨Z2121,(R (R Z5748 u48 48) u112 112),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z6534 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4290 u86 86),(R Z7440 u94 94),(R u79 Z555 79)⟩,⟨Z1397,(R (R Z5237 u36 36) u84 84),Z1397,Z1397⟩,⟨Z2330,Z5970,Z2330,Z2330⟩,⟨(R u127 Z3248 127),Z6731,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4652 u106 106),Z7683,(R u15 Z737 15)⟩,⟨Z1520,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6175,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z6843 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z7180,Z141⟩,⟨Z1026,(R (R Z4981 u36 36) u76 76),Z1026,Z1026⟩,⟨Z1912,(R Z5601 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z6418,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4046,(R Z7287 u116 116),(R u40 Z371 40)⟩,⟨Z1287,(R (R Z5134 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2154,(R Z5797 u106 106),Z2154,Z2154⟩,⟨Z3107,(R Z6562 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z587,Z4402,(R Z7486 u116 116),Z587⟩,⟨Z1413,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1413,Z1413⟩,⟨Z2365,Z6008,Z2365,Z2365⟩,⟨(R u63 Z3266 63),(R Z6754 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4767,(R (R Z7720 u94 94) u116 116),(R u79 Z754 79)⟩,⟨(R Z1627 u24 24),(R (R Z5401 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z6202,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,Z7041,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7096 u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4898 u48 48) u112 112),Z7833,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R (R Z5505 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3809,Z7219,(R u1 Z211 1)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R (R Z5025 u48 48) u76 76) u112 112),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u70 Z1970 70),Z5661,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6464,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4158,(R (R Z7343 u94 94) u98 98),(R u65 Z450 65)⟩,⟨(R u122 Z1329 122),(R (R Z5188 u48 48) u112 112),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2241,(R (R (R Z5847 u48 48) u106 106) u112 112),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z6616,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4500 u48 48) u112 112),(R Z7627 u116 116),(R u79 Z658 79)⟩,⟨Z1490,(R Z5312 u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6123,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,Z6785,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R (R Z7118 u94 94) u98 98),(R u1 Z37 1)⟩,⟨Z938,(R (R (R Z4927 u36 36) u76 76) u84 84),Z938,Z938⟩,⟨Z1813,Z5541,Z1813,Z1813⟩,⟨Z2776,(R Z6282 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u70 Z286 70),Z3861,(R Z7239 u94 94),(R u70 Z286 70)⟩,⟨(R u88 Z1218 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2040 40),(R Z5715 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6504 u94 94),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4238 u48 48) u84 84) u112 112),(R Z7392 u116 116),(R Z506 u76 76)⟩,⟨Z1381,(R (R Z5212 u36 36) u84 84),Z1381,Z1381⟩,⟨Z2295,Z5895,Z2295,Z2295⟩,⟨(R u122 Z3215 122),(R Z6680 u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4568 u36 36),(R Z7650 u98 98),(R u70 Z708 70)⟩,⟨Z1508,(R Z5350 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,Z6825,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7161,(R u1 Z92 1)⟩,⟨Z974,(R Z4966 u76 76),Z974,Z974⟩,⟨Z1885,(R (R Z5581 u48 48) u112 112),Z1885,Z1885⟩,⟨(R Z2805 u86 86),Z6334,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,Z7263,(R u15 Z320 15)⟩,⟨Z1259,Z5103,Z1259,Z1259⟩,⟨(R Z2133 u106 106),(R Z5758 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6539 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,(R Z4302 u86 86),(R Z7448 u98 98),Z567⟩,⟨Z1401,(R Z5247 u84 84),Z1401,Z1401⟩,⟨Z2341,Z5982,Z2341,Z2341⟩,⟨(R u127 Z3252 127),Z6736,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4678 u48 48) u112 112),(R (R Z7691 u94 94) u98 98),(R u79 Z742 79)⟩,⟨Z1525,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2545 49),Z6186,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,Z6861,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z158,Z3737,(R Z7185 u116 116),Z158⟩,⟨Z1045,(R Z4991 u76 76),Z1045,Z1045⟩,⟨Z1922,(R Z5611 u36 36),Z1922,Z1922⟩,⟨(R u40 Z2865 40),Z6430,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4060 u76 76) u86 86),(R Z7296 u94 94),(R u88 Z385 88)⟩,⟨Z1291,(R (R Z5144 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2203,(R (R Z5803 u48 48) u112 112),Z2203,Z2203⟩,⟨Z3116,Z6572,Z3116,Z3116⟩⟩,⟨⟨Z591,(R (R Z4408 u48 48) u112 112),Z7574,Z591⟩,⟨Z1418,(R (R Z5275 u36 36) u84 84),Z1418,Z1418⟩,⟨(R Z2369 u48 48),Z6016,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3273 63),Z6759,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4789 u36 36) u86 86),(R Z7725 u94 94),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6212,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3531,Z7048,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,Z7103,(R u65 Z23 65)⟩,⟨Z886,(R (R Z4905 u76 76) u86 86),(R Z7840 u116 116),Z886⟩,⟨(R Z1787 u36 36),(R Z5514 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6254 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3817,(R Z7224 u116 116),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1142,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1142,Z1142⟩,⟨(R u40 Z1983 40),(R Z5671 u36 36),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2956 113),Z6476,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,Z4182,(R Z7354 u98 98),Z471⟩,⟨Z1341,(R (R Z5194 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2252,(R (R Z5853 u48 48) u112 112),Z2252,Z2252⟩,⟨Z3192,Z6623,Z3192,Z3192⟩⟩,⟨⟨Z671,Z4522,(R Z7634 u94 94),Z671⟩,⟨(R Z1494 u94 94),(R Z5327 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6127 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R Z6807 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7123 u94 94),(R u1 Z44 1)⟩,⟨Z943,(R (R Z4934 u76 76) u84 84),Z943,Z943⟩,⟨Z1853,(R (R (R Z5547 u36 36) u48 48) u112 112),Z1853,Z1853⟩,⟨Z2781,Z6288,Z2781,Z2781⟩⟩,⟨⟨(R u70 Z295 70),Z3868,(R Z7244 u94 94),(R u70 Z295 70)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5063 u36 36) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z5724,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u63 Z3024 63),(R Z6516 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4250 u84 84),(R Z7424 u98 98),(R Z510 u106 106)⟩,⟨Z1388,(R Z5224 u84 84),Z1388,Z1388⟩,⟨Z2316,Z5918,Z2316,Z2316⟩,⟨(R u63 Z3232 63),(R Z6690 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4578 u36 36),Z7673,(R u15 Z726 15)⟩,⟨Z1512,(R (R Z5356 u86 86) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R Z6159 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R Z6830 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R Z7167 u116 116),(R u65 Z117 65)⟩,⟨Z984,(R Z4970 u76 76),Z984,Z984⟩,⟨Z1894,Z5589,Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z6402,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3986 u86 86),Z7270,(R u79 Z335 79)⟩,⟨Z1265,Z5112,Z1265,Z1265⟩,⟨Z2138,(R (R (R Z5775 u36 36) u48 48) u112 112),Z2138,Z2138⟩,⟨Z3091,(R Z6551 u98 98),Z3091,Z3091⟩⟩,⟨⟨Z577,Z4324,Z7459,Z577⟩,⟨Z1405,(R (R Z5258 u36 36) u84 84),Z1405,Z1405⟩,⟨Z2345,(R Z5990 u98 98),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z6743,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4710 u48 48) u112 112),(R (R Z7695 u94 94) u98 98),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5381 u36 36) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6191 u94 94),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3500,Z6874,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3745,(R Z7192 u98 98),(R Z165 u36 36)⟩,⟨Z1063,(R (R Z5002 u36 36) u76 76),Z1063,Z1063⟩,⟨(R u40 Z1926 40),(R (R Z5621 u48 48) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2876 40),Z6436,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z406,(R (R Z4084 u36 36) u76 76),Z7320,Z406⟩,⟨Z1299,(R (R (R Z5153 u36 36) u48 48) u112 112),Z1299,Z1299⟩,⟨Z2217,(R (R Z5813 u48 48) u112 112),Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z6584,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R Z7584 u94 94),(R u15 Z621 15)⟩,⟨Z1427,(R Z5283 u84 84),Z1427,Z1427⟩,⟨(R Z2374 u48 48),Z6023,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3295 127),Z6764,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4822 u48 48) u112 112),(R Z7743 u98 98),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6219,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,Z7056,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7108 u98 98),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1797,(R Z5522 u36 36),Z1797,Z1797⟩,⟨Z2750,Z6262,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3828,Z7229,(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,(R (R (R Z5689 u48 48) u106 106) u112 112),Z2022,Z2022⟩,⟨(R u122 Z2998 122),(R Z6484 u116 116),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z480,(R Z4204 u84 84),Z7368,Z480⟩,⟨Z1362,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1362,Z1362⟩,⟨(R (R Z2268 u36 36) u48 48),(R (R Z5859 u48 48) u112 112),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R Z3200 u58 58),Z6660,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z692 u6 6),Z4542,(R Z7639 u94 94),(R Z692 u6 6)⟩,⟨Z1499,(R Z5334 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6132 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z6814,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7131 u98 98),(R u65 Z64 65)⟩,⟨Z963,(R (R Z4939 u76 76) u86 86),Z963,Z963⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5555 u48 48) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2791,(R Z6307 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3876,(R Z7251 u98 98),(R (R u70 Z299 70) u86 86)⟩,⟨Z1235,(R Z5074 u86 86),Z1235,Z1235⟩,⟨Z2095,(R Z5737 u106 106),Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4267 u86 86),Z7432,(R u15 Z519 15)⟩,⟨Z1393,(R (R Z5228 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2326,Z5960,Z2326,Z2326⟩,⟨(R u63 Z3239 63),Z6696,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4606 u48 48) u112 112),Z7678,(R u15 Z731 15)⟩,⟨Z1516,(R (R Z5363 u36 36) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6164,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R (R Z6836 u94 94) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z7176,(R u65 Z128 65)⟩,⟨(R Z992 u24 24),(R Z4977 u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1901,Z5596,Z1901,Z1901⟩,⟨(R u127 Z2841 127),(R Z6410 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4006,Z7281,(R u79 Z344 79)⟩,⟨Z1282,Z5125,Z1282,Z1282⟩,⟨Z2145,(R (R (R Z5783 u36 36) u48 48) u112 112),Z2145,Z2145⟩,⟨Z3096,(R Z6556 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z582,Z4370,Z7479,Z582⟩,⟨Z1409,(R Z5266 u84 84),Z1409,Z1409⟩,⟨Z2354,Z5996,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z6749,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4720 u48 48) u112 112),(R Z7707 u94 94),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6196 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3512,(R Z6881 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z180,Z3765,Z7197,Z180⟩,⟨(R Z1072 u86 86),(R Z5011 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1932,(R Z5637 u106 106),Z1932,Z1932⟩,⟨(R (R Z2906 u104 104) u116 116),Z6444,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4122 u84 84),Z7328,(R u1 Z426 1)⟩,⟨(R Z1311 u58 58),(R (R Z5161 u48 48) u112 112),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2224,(R (R Z5828 u48 48) u112 112),Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z6592 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4450,(R Z7593 u98 98),(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2394,Z6104,Z2394,Z2394⟩,⟨Z3318,(R Z6769 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4861 u36 36) u106 106),(R Z7755 u98 98),(R (R Z810 u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5427 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6224 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,(R Z7065 u116 116),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36533 ok36533)
