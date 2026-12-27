import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301994975412276) (lf 57349) (lf 57349)) (node (lf 63225878470707) (lf 12482936890) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 122606686879780) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 118757188632656) (lf 974959) (lf 974959))) (node (node (lf 2885902347) (lf 98965710602256) (lf 2885902347) (lf 2885902347)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890961569) (lf 882810542271004722) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 801731997163995174) (lf 3162411) (lf 3162411))) (node (node (lf 12282159251) (lf 15033171992) (lf 12282159251) (lf 12282159251)) (node (lf 1026930679425286276) (lf 113263389507662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 111063493050442) (lf 16040943819) (lf 16040943819)) (node (lf 3277145) (lf 945857083797553208) (lf 3277145) (lf 3277145))) (node (node (lf 2214830097) (lf 900822190524940316) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 12819005535) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896983) (lf 1098953083654209544) (lf 7986896983) (lf 7986896983)) (node (lf 810737552788455440) (lf 120953259130960) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 1204359) (lf 981886984287633466) (lf 1204359) (lf 1204359)) (node (lf 8929061900174174208146) (lf 14362935382) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956382669815962) (lf 6375997476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 9932996712) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1679505) (lf 7084360451406527102992) (lf 1679505) (lf 1679505)) (node (lf 1126004372998078618) (lf 1008905279020630068) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 5369225276) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 972868785957175334) (lf 3359035) (lf 3359035))) (node (node (lf 10537361555) (lf 864793387331960856) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 1080987069293920352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 134148203995216) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 945866977925742652) (lf 3539297) (lf 3539297))) (node (node (lf 1335331) (lf 112160655704092) (lf 1335331) (lf 1335331)) (node (lf 120410953375891) (lf 891817738707189768) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248985305) (lf 882796796362391590) (lf 17248985305) (lf 17248985305)) (lf 13087506460))) (node (node (node (lf 1220741) (lf 123158993854560) (lf 1220741) (lf 1220741)) (node (lf 134702322573461) (lf 14362001492) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709890977997) (lf 134148203995172) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 101160438923300) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 8043645186436697161744) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 864793388674187322) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1004418178778546244) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 972875381952970802) (lf 3293509) (lf 3293509))) (node (node (lf 1279072875734892573) (lf 1080983764853276696) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12175328513094792527882) (lf 1008926176989413466) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17181843694) (lf 120953259155548) (lf 17181843694) (lf 17181843694)) (node (lf 3342701) (lf 7969885260326791331908) (lf 3342701) (lf 3342701))) (node (node (lf 100617059360903) (lf 8855446047466539712540) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544308438262711230546) (lf 105014501736486) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980599019) (lf 882806691967041592) (lf 16980599019) (lf 16980599019)) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 810727101253746704) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 900819993112264756) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 945860936248999974) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 107757508788260) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 837755296490422296) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 927853686309896256) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 990893079265771576) (lf 3211601) (lf 3211601))) (node (node (lf 86441664369572614215221262) (lf 6641611578635998052380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832738501) (lf 9298167932724164952142) (lf 14832738501) (lf 14832738501)) (node (lf 9224480056519836713138) (lf 945837294735736840) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 945864778902536262) (lf 3416479) (lf 3416479))) (node (node (lf 11142328850567594852366) (lf 12080283700) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 122609640570962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 9932996668) (lf 68727329366077) (lf 68727329366077)) (lf 13825761358)))) (node (node (node (node (lf 548869) (lf 107214463991860) (lf 548869) (lf 548869)) (node (lf 92487031319406406334308386) (lf 13423345728) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104576584825607806998102042) (lf 122607492284452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105583) (lf 134150351650896) (lf 2105583) (lf 2105583))) (node (node (lf 1269899) (lf 13422952464) (lf 1269899) (lf 1269899)) (node (lf 105565532897460) (lf 981894682009878580) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564941984) (lf 1004421476105519154) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 882796790993616934) (lf 3359023) (lf 3359023))) (node (node (lf 14429905047) (lf 927837185984806936) (lf 14429905047) (lf 14429905047)) (node (lf 12027664488512300269574) (lf 131955087179888) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930661) (lf 122609103372362) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490139) (lf 9002983986652628320312) (lf 3490139) (lf 3490139))) (node (node (lf 4362346521) (lf 8264979100320919928860) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756686) (lf 14966128703) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023667) (lf 990866690986868744) (lf 2023667) (lf 2023667)) (node (lf 981891930814890000) (lf 134148204068944) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 1335435) (lf 112163072270400) (lf 1335435) (lf 1335435)) (node (lf 31339638579237) (lf 16913072252) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555816989) (lf 122609640030244) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 91264834125860) (lf 8657969249) (lf 8657969249))) (node (node (lf 918820095555354756) (lf 7896017190651223769104) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 68723839311931) (lf 8855419039062914973748) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 14966128700) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 5369200682) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 1008911876090232856) (lf 12550627475) (lf 12550627475)) (node (lf 119310502125765) (lf 981897982155374670) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 115455701016658) (lf 16175194287) (lf 16175194287)) (node (lf 3342691) (lf 118753162035260) (lf 3342691) (lf 3342691))) (node (node (lf 417827) (lf 1135019266753396764) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 74773166686216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140753999134936) (lf 101165002326058) (lf 140753999134936) (lf 140753999134936)) (lf 864780749122306076))) (node (node (node (lf 1543577607) (lf 119857706909780) (lf 1543577607) (lf 1543577607)) (node (lf 134152566751380) (lf 123159664394326) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733389981) (lf 860288695038050342) (lf 121510733389981) (lf 121510733389981)) (node (lf 3285391) (lf 107756703416356) (lf 3285391) (lf 3285391))) (node (node (lf 10035389081661512728584) (lf 112163608985616) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1581247) (lf 1135017069743407162) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 107764958167108) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 7969876243231931924530) (lf 3227975) (lf 3227975))) (node (node (lf 10805813397) (lf 100066027552796) (lf 10805813397) (lf 10805813397)) (node (lf 129206509478091) (lf 1135039061183922288) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896947) (lf 1098999268176199772) (lf 7986896947) (lf 7986896947)) (node (lf 3482023) (lf 972885277557784644) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531652258) (lf 13423198254) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426915254355) (lf 105015307042866) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315707) (lf 972878684514615352) (lf 16846315707) (lf 16846315707)) (lf 13087703092))) (node (node (node (lf 13745036271621) (lf 1080943082922508304) (lf 13745036271621) (lf 13745036271621)) (node (lf 9076653869361651925158) (lf 8043600170231632674868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 1004423674323501094) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 972886377069330468) (lf 3359007) (lf 3359007))) (node (node (lf 99516339626131) (lf 1080949679992307736) (lf 99516339626131) (lf 99516339626131)) (node (lf 1614019) (lf 1135019269169315904) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 108858631249990) (lf 15503777959) (lf 15503777959)) (node (lf 3195219) (lf 882806687403638840) (lf 3195219) (lf 3195219))) (node (node (lf 1564833) (lf 900818891990007836) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465358) (lf 1008926169741606996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 74772159692808) (lf 68727329169461) (lf 68727329169461)) (node (lf 3383707) (lf 972886378143219782) (lf 3383707) (lf 3383707))) (node (node (lf 1071961176664227982) (lf 131953475846196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106603545) (lf 120956211945564) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 972885281584382020) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 14362894422)))) (node (node (node (node (lf 548875) (lf 1080962877555081268) (lf 548875) (lf 548875)) (node (lf 133602945179827) (lf 117660629778496) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 107764957872164) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 115458653913170) (lf 2056431) (lf 2056431))) (node (node (lf 10537279627) (lf 117657408552976) (lf 10537279627) (lf 10537279627)) (node (lf 32439015923739) (lf 112162266316852) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 1004411580903374904) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 972868784883204134) (lf 3162419) (lf 3162419))) (node (node (lf 48932092846089) (lf 98961684070424) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007486189767) (lf 117661166649428) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868458) (lf 118753631862864) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293533) (lf 909834881834975292) (lf 3293533) (lf 3293533))) (node (node (lf 6510092321) (lf 7600923335263932383260) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 105012487553032) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 9932603428) (lf 16577880279) (lf 16577880279)) (node (lf 13423370264) (lf 9003002015344788996178) (lf 13423370264) (lf 13423370264)))) (node (node (node (lf 7158066364012550996100) (lf 1080969474624847936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412517) (lf 14631403610) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057749) (lf 122610311200804) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 115454224187428) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301723147) (lf 9297969740255699828752) (lf 5301723147) (lf 5301723147)) (node (lf 35738221977629) (lf 7084387493895012302902) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 1004411581708681284) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 120952453726250) (lf 3473729) (lf 3473729))) (node (node (lf 14698373275) (lf 981897974504865816) (lf 14698373275) (lf 14698373275)) (node (lf 118760746303684) (lf 117661435084884) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 1098993770618060882) (lf 16040911023) (lf 16040911023)) (node (lf 3260777) (lf 134148203872316) (lf 3260777) (lf 3260777))) (node (node (lf 1315106070263537698) (lf 8855364982673246896156) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 64327403610195) (lf 105012488110088) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753998905528) (lf 134150351650858) (lf 140753998905528) (lf 140753998905528)) (lf 89620667334684))) (node (node (node (lf 9597689991) (lf 1008923975214694486) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508531) (lf 138553095848026) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103322218653) (lf 882810541465698342) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293449) (lf 115454224334884) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 927853683088670736) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 8265069188806141919290) (lf 1581121) (lf 1581121)) (node (lf 16376438980) (lf 107759388057668) (lf 16376438980) (lf 16376438980)) (node (lf 3162443) (lf 1098976173398556722) (lf 3162443) (lf 3162443))) (node (node (lf 990879889489084564) (lf 13691486236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478226456770) (lf 1135020364117213262) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846332147) (lf 14966161512) (lf 16846332147) (lf 16846332147)) (node (lf 3228021) (lf 1098986069003206724) (lf 3228021) (lf 3228021))) (node (node (lf 58827831894059) (lf 123156980039726) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748119) (lf 122608701046852) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 1098979474081218616) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13087752250))) (node (node (node (lf 79174032212100) (lf 6862891436130552741904) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515577) (lf 837768492375031860) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 91266713640998) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 118753162035236) (lf 3178789) (lf 3178789))) (node (node (lf 98966516703378) (lf 12482723864) (lf 98966516703378) (lf 98966516703378)) (node (lf 1613893) (lf 8855365002464456196160) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 122608834936902) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3342675) (lf 7969885253729721565240) (lf 3342675) (lf 3342675))) (node (node (lf 1826971) (lf 7896017197248293535772) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 1135039055815114836) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 828737102253850632) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 89620667195420) (lf 9003002010946742485066) (lf 89620667195420) (lf 89620667195420))) (node (node (lf 1581201) (lf 13691699254) (lf 1581201) (lf 1581201)) (node (lf 12691792317210438565912) (lf 14966489192) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140754468946164) (lf 1098986071150985284) (lf 140754468946164) (lf 140754468946164)) (lf 15033172035)))) (node (node (node (node (lf 1204357) (lf 864793393975787578) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 138551351017536) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 111063492804644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 1098997066267263064) (lf 2023647) (lf 2023647))) (node (node (lf 1679499) (lf 138548129792016) (lf 1679499) (lf 1679499)) (node (lf 94905178124558541550600218) (lf 1080976072835465268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942147) (lf 101162318291000) (lf 942147) (lf 942147)) (node (lf 3424567) (lf 7969885243834116915238) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 1080962874132037656) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 981902379933450326) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 6980100176) (lf 7584211047) (lf 7584211047)) (node (lf 3440993) (lf 972886377069330492) (lf 3440993) (lf 3440993))) (node (node (lf 12953329809) (lf 9298023790048298139676) (lf 12953329809) (lf 12953329809)) (node (lf 102157552558725185994768402) (lf 860285394489851912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 118757188632612) (lf 16577650871) (lf 16577650871)) (node (lf 123158389325848) (lf 1098999263142936668) (lf 123158389325848) (lf 123158389325848)))) (node (node (node (lf 4630814725) (lf 117661167542358) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299813) (lf 13825114190) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861204) (lf 12818677796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105569) (lf 97861903990820) (lf 2105569) (lf 2105569))) (node (node (lf 11745222795) (lf 8264979093723850162192) (lf 11745222795) (lf 11745222795)) (node (lf 11658630518499585720348) (lf 864791189650931766) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876069) (lf 107764957970500) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 828760191998033970) (lf 3178821) (lf 3178821))) (node (node (lf 1279072873855819802) (lf 131948912214040) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 118760746303624) (lf 138552156323924) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856946281) (lf 122610042863704) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195245) (lf 1098997064119550012) (lf 3195245) (lf 3195245))) (node (node (lf 1368103) (lf 8043744272225569259548) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 122604674187272) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 945853788215459890) (lf 8389615675) (lf 8389615675)) (lf 1008895937198424092))) (node (node (node (lf 11208351879) (lf 1135030262339436640) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 8855274920576303972398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 909832139229970470) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490065) (lf 7248248868) (lf 3490065) (lf 3490065))) (node (node (lf 12013707411) (lf 10469212184) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705568800) (lf 8855446063959214129210) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567)) (node (lf 3359055) (lf 891813885987225656) (lf 3359055) (lf 3359055))) (node (node (lf 221207) (lf 119857237147676) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 8265123242996786741326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 828743704423890952) (lf 16577880243) (lf 16577880243)) (node (lf 3449251) (lf 8117540277710028996676) (lf 3449251) (lf 3449251))) (node (node (lf 10994736881380117200906) (lf 105565196386356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 9932890192) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 9932767292) (lf 68727732019261) (lf 68727732019261)) (lf 1638563))) (node (node (node (lf 109960827576454) (lf 7895909104260166680592) (lf 109960827576454) (lf 109960827576454)) (node (lf 35737953542169) (lf 900825490670485556) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095537184) (lf 12818645034) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309861) (lf 134148203872292) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 13825064984) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 8265105220901695832128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 122609103142986) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 101162049732664) (lf 3424599) (lf 3424599))) (node (node (lf 1564815) (lf 9297969746852769595420) (lf 1564815) (lf 1564815)) (node (lf 999912930287337614) (lf 9298167937122211463254) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549813) (lf 74772159889416) (lf 16980549813) (lf 16980549813)) (node (lf 9663963152) (lf 115455969345616) (lf 9663963152) (lf 9663963152))) (node (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 134153237594228) (lf 14564384969) (lf 14564384969)) (node (lf 140754468896988) (lf 972888580119265354) (lf 140754468896988) (lf 140754468896988)) (lf 16912769148))))) (node (node (node (node (node (lf 90117) (lf 837768497676632116) (lf 90117) (lf 90117)) (node (lf 63225610002451) (lf 123157785346106) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357961290) (lf 12818137124) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138689183988937637950) (lf 120956211920976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5033385995) (lf 100065222246416) (lf 5033385995) (lf 5033385995)) (node (lf 12416639157) (lf 112163609280564) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564942040) (lf 1004410480989077554) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244331) (lf 801731998506172454) (lf 3244331) (lf 3244331))) (node (node (lf 14429642899) (lf 16107044888) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878448541828) (lf 13691846740) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 111057654505546) (lf 16846250187) (lf 16846250187)) (node (lf 3342681) (lf 8117540271112959230008) (lf 3342681) (lf 3342681))) (node (node (lf 4362346525) (lf 837755298235498524) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 107764958093380) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896951) (lf 882780299124572168) (lf 7986896951) (lf 7986896951)) (node (lf 837759150552727568) (lf 120953527566416) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 1335431) (lf 1008908582051905594) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 14631370842) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 14965932068) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 134150351650920) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286277) (lf 918833289694183440) (lf 1286277) (lf 1286277)) (node (lf 137451705688218) (lf 1080962874132299828) (lf 137451705688218) (lf 137451705688218)) (node (lf 1876163) (lf 6375997500) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 101160438923306) (lf 3440955) (lf 3440955))) (node (node (lf 10537361547) (lf 963872580610506776) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 1135030264822464608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 1004421478253002834) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 972888576092618812) (lf 3162467) (lf 3162467))) (node (node (lf 303139) (lf 963882480913006620) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 1004411577682149384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248985273) (lf 91269397872678) (lf 17248985273) (lf 17248985273)) (lf 878300893853155356))) (node (node (node (lf 1613957) (lf 138552156905596) (lf 1613957) (lf 1613957)) (node (lf 134702591025301) (lf 15033172052) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218715) (lf 105014500868134) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 972878680487821348) (lf 3187075) (lf 3187075))) (node (node (lf 7600842263877932630150) (lf 8265006115321614434320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 7896071256936496496698) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 1004421477313478724) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 97863783120946) (lf 3342661) (lf 3342661))) (node (node (lf 10537361557) (lf 1080987063388209176) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519691862294538) (lf 1135026966556016730) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 122610311299164) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 909834882237677636) (lf 3285391) (lf 3285391))) (node (node (lf 127005875364007) (lf 9298167905236374257692) (lf 127005875364007) (lf 127005875364007)) (node (lf 12544308438262711230532) (lf 122606687780902) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16980599003) (lf 891813891221798968) (lf 16980599003) (lf 16980599003)) (lf 13087653934))) (node (node (node (lf 7305658333200028598407) (lf 864770297587499024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107859607) (lf 918834391621746740) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1004418176765280294) (lf 778331) (lf 778331)) (node (lf 3473693) (lf 107759119400996) (lf 3473693) (lf 3473693))) (node (node (lf 14161240211) (lf 864776894657298456) (lf 14161240211) (lf 14161240211)) (node (lf 581699) (lf 112163071623232) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1004421477447696454) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 101162049568824) (lf 3244369) (lf 3244369))) (node (node (lf 1319067) (lf 6715425576528734748700) (lf 1319067) (lf 1319067)) (node (lf 120960038027460) (lf 981902372551442516) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 990873291009523720) (lf 2007157) (lf 2007157)) (node (lf 3506557) (lf 990900775847329862) (lf 3506557) (lf 3506557))) (node (node (lf 11142328850567594819598) (lf 117659824472116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 118757188690008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 134150351650876) (lf 68727329235005) (lf 68727329235005)) (lf 13826023502)))) (node (node (node (node (lf 90119) (lf 963877534721294388) (lf 90119) (lf 90119)) (node (lf 92487031301390908245950482) (lf 13691781184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 105015708942372) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 972892978165776466) (lf 2105567) (lf 2105567))) (node (node (lf 1663115) (lf 13691387920) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 1008916279774150708) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 97863783407666) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457327) (lf 891803990382575654) (lf 3457327) (lf 3457327))) (node (node (lf 963870385950048390) (lf 1080959575597105176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736546106338197510) (lf 963883583377424462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 990893080071340088) (lf 3539291) (lf 3539291))) (node (node (lf 6509830169) (lf 9297996768450533867548) (lf 6509830169) (lf 6509830169)) (node (lf 1513262256791076880) (lf 12818645087) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023655) (lf 74774039101448) (lf 2023655) (lf 2023655)) (node (lf 1008895936393117712) (lf 134148204101712) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1597579) (lf 927847087293972544) (lf 1597579) (lf 1597579)) (node (lf 64325255864371) (lf 13826097230) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 118760074313764) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969217) (lf 4026875940) (lf 8657969217) (lf 8657969217))) (node (node (lf 1171471) (lf 8043591143241168617488) (lf 1171471) (lf 1171471)) (node (lf 33539064504349) (lf 9298140896832749518900) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 12818677820) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 6979813418) (lf 3375425) (lf 3375425))) (node (node (lf 14698111123) (lf 13690896408) (lf 14698111123) (lf 14698111123)) (node (lf 110514274869385) (lf 1008919579919646798) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 122609640210514) (lf 16040943823) (lf 16040943823)) (node (lf 3178857) (lf 120952453726268) (lf 3178857) (lf 3178857))) (node (node (lf 1368227) (lf 927827290783072284) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 122604673957896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753999134904) (lf 9932603434) (lf 140753999134904) (lf 140753999134904)) (lf 112161126055964))) (node (node (node (lf 2617319431) (lf 123151745450019) (lf 2617319431) (lf 2617319431)) (node (lf 134152768102548) (lf 131955757547606) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103053766813) (lf 1004403883113906214) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 108856349261860) (lf 3318163) (lf 3318163))) (node (node (lf 1187983) (lf 927851484065415184) (lf 1187983) (lf 1187983)) (node (lf 1564859) (lf 112162668970042) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 107759119622212) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 990889780731052082) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682645) (lf 102265050841116) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410282221707) (lf 963883575726997582) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255332403) (lf 1098999263142862940) (lf 8255332403) (lf 8255332403)) (node (lf 3506545) (lf 990899676335702084) (lf 3506545) (lf 3506545))) (node (node (lf 1035923583015338118) (lf 13691633710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834326425623) (lf 122607493087282) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 990893083024130104) (lf 16846250203) (lf 16846250203)) (lf 12215148598))) (node (node (node (lf 1188959098322862084) (lf 85771570872336) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9076653869361651925142) (lf 9297978767246163886132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 105014501376038) (lf 1827035) (lf 1827035)) (node (lf 3473695) (lf 111056043720740) (lf 3473695) (lf 3473695))) (node (node (lf 99516339626117) (lf 11677319192) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630403) (lf 927847081992372288) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 122608834904134) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227987) (lf 7969876246530466807864) (lf 3227987) (lf 3227987))) (node (node (lf 1269911) (lf 918833290499489820) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929432590) (lf 1080983764853276756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798484) (lf 747672308961034248) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3473791) (lf 990900776921169990) (lf 3473791) (lf 3473791))) (node (node (lf 1581231) (lf 138550545711156) (lf 1581231) (lf 1581231)) (node (lf 53332287348761) (lf 122610311659612) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245789) (lf 990899680093896772) (lf 139105067245789) (lf 139105067245789)) (lf 14631067738)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320561684532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816485367955) (lf 119859653066816) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733373595) (lf 122608700391460) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 1098993767732379730) (lf 2056415) (lf 2056415))) (node (node (lf 1187979) (lf 119856431841296) (lf 1187979) (lf 1187979)) (node (lf 67623924949035) (lf 963882482523619380) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 101161445752888) (lf 876647) (lf 876647)) (node (lf 3227955) (lf 91266444918822) (lf 3227955) (lf 3227955))) (node (node (lf 10330573015638421454856) (lf 963869282075574296) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 113812943986823) (lf 119860189937748) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441399517284) (lf 122610042732624) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3318163) (lf 107757508788284) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 864776895999770652) (lf 10805813393) (lf 10805813393)) (node (lf 63227757764691) (lf 122604673597448) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 107762072191012) (lf 16577880247) (lf 16577880247)) (node (lf 13086916632) (lf 990910672525819992) (lf 13086916632) (lf 13086916632)))) (node (node (node (lf 1089541) (lf 1135012670153392192) (lf 1089541) (lf 1089541)) (node (lf 33538930286629) (lf 15034056800) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555767837) (lf 12818645028) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050849) (lf 134148203560996) (lf 17249050849) (lf 17249050849))) (node (node (lf 5301723143) (lf 7084369458605781860368) (lf 5301723143) (lf 5301723143)) (node (lf 68723839311925) (lf 918836590779252790) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 6979977258) (lf 3506497) (lf 3506497))) (node (node (lf 8043618171440365453450) (lf 1008919572671741976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 972888033719779464) (lf 119860458373204) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040714415) (lf 1098993765584724050) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 990910671452045372) (lf 3309929) (lf 3309929))) (node (node (lf 1315106069256880132) (lf 981870486714220572) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995625029) (lf 74773770788872) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753864687800) (lf 97866467475506) (lf 140753864687800) (lf 140753864687800)) (lf 107212853379100))) (node (node (node (lf 10134560903) (lf 1008923977362178134) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 131956428636256) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053652125) (lf 1004410480183771174) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326217) (lf 118753161871396) (lf 3326217) (lf 3326217))) (node (node (lf 5570453523) (lf 112159850397712) (lf 5570453523) (lf 5570453523)) (node (lf 11806208975238779568160) (lf 8855364999165921312826) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 122608700719172) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 8117540267814424346674) (lf 3195211) (lf 3195211))) (node (node (lf 270363) (lf 113260167282716) (lf 270363) (lf 270363)) (node (lf 8043708269824413548682) (lf 8043744299713359953998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662547) (lf 134148204068959) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 7969939303522319876164) (lf 3277173) (lf 3277173))) (node (node (lf 10994520702000933650442) (lf 131953073193006) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 135804250415303) (lf 122608835264582) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 107762072191036) (lf 2072701) (lf 2072701)) (lf 12886237248))) (node (node (node (lf 900799099506311300) (lf 7084252365015470014480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737953558581) (lf 7896044232040197341236) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555800657) (lf 122606687453222) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195173) (lf 120952453726244) (lf 3195173) (lf 3195173))) (node (node (lf 98966046916740) (lf 12885426200) (lf 98966046916740) (lf 98966046916740)) (node (lf 1459221260487139394) (lf 9298086860234290741312) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 197919140266084) (lf 1098987168514957382) (lf 197919140266084) (lf 197919140266084)) (node (lf 3391829) (lf 7969903268128231079992) (lf 3391829) (lf 3391829))) (node (node (lf 1237135) (lf 8043591149838238384156) (lf 1237135) (lf 1237135)) (node (lf 131405532717199) (lf 8265123247394833252438) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549875) (lf 7969822176946659196936) (lf 16980549875) (lf 16980549875)) (node (lf 1335363) (lf 972892974139195472) (lf 1335363) (lf 1335363))) (node (node (lf 1974465) (lf 12214501430) (lf 1974465) (lf 1974465)) (node (lf 1549291054346960920) (lf 12819005548) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 1153060609606975708) (lf 108861583917126) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 112162669617210) (lf 1335429) (lf 1335429)) (node (lf 6863008549520194945170) (lf 1671368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191345281055680184474) (lf 111057050353700) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 120956212019292) (lf 2023615) (lf 2023615))) (node (node (lf 1187973) (lf 6641611572038928285712) (lf 1187973) (lf 1187973)) (node (lf 138001260109979) (lf 1135019268364009524) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 107764957872188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522871) (lf 990883183661285414) (lf 3522871) (lf 3522871))) (node (node (lf 3959660571) (lf 1135006070465789976) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 1008923977697722454) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 14966128720) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 990900775847247932) (lf 3473761) (lf 3473761))) (node (node (lf 15100813457) (lf 1008916278163537948) (lf 15100813457) (lf 15100813457)) (node (lf 102158438002440724053245970) (lf 105012487749640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896665) (lf 120956211920932) (lf 16577896665) (lf 16577896665)) (node (lf 10469269532) (lf 1098999263142969436) (lf 10469269532) (lf 10469269532)))) (node (node (node (lf 1122437) (lf 123158725419104) (lf 1122437) (lf 1122437)) (node (lf 11363716799950966136882) (lf 123159127523406) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 7248535588) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105537) (lf 972875381952888868) (lf 2105537) (lf 2105537))) (node (node (lf 13892706443) (lf 7600923328666862616592) (lf 13892706443) (lf 13892706443)) (node (lf 11658900736126696767540) (lf 963882482657837110) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7315726437) (lf 107758515519556) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 7969822200036403380274) (lf 3195205) (lf 3195205))) (node (node (lf 10478164998020239958042) (lf 1008923970718318616) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 118760746287240) (lf 981902380201885782) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129722695761) (lf 118754504335448) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244397) (lf 120953259130940) (lf 3244397) (lf 3244397))) (node (node (lf 56628540203047) (lf 8265105201110486532124) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327672078421) (lf 1098953083654496264) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255332411) (lf 972875385979732018) (lf 8255332411) (lf 8255332411)) (lf 1008913529384468508))) (node (node (node (lf 13355835527) (lf 702640708586242064) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730988573316399126) (lf 1008901980485746734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1135028616763637916) (lf 1004413778718703654) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3424537) (lf 134148203708452) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 783712100156669976) (lf 14161191059) (lf 14161191059)) (node (lf 12953526433) (lf 9298167921729048674362) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535)) (node (lf 3457359) (lf 909828284765143096) (lf 3457359) (lf 3457359))) (node (node (lf 221199) (lf 123155772080156) (lf 221199) (lf 221199)) (node (lf 121509793849541) (lf 8855419053356566134862) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 81372987752456) (lf 16846315731) (lf 16846315731)) (node (lf 3187075) (lf 9002983993249698086980) (lf 3187075) (lf 3187075))) (node (node (lf 1433647) (lf 13423247412) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 14966489168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889492573) (lf 118757188632636) (lf 70926889492573) (lf 70926889492573)) (lf 1638467))) (node (node (node (lf 109960827576452) (lf 8264843985735028801552) (lf 109960827576452) (lf 109960827576452)) (node (lf 1405154423445291032) (lf 918839889179967540) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 106390194929471084095471648) (lf 6980100138) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326245) (lf 990910671452045348) (lf 3326245) (lf 3326245))) (node (node (lf 3691192343) (lf 688152) (lf 3691192343) (lf 3691192343)) (node (lf 125907840344261) (lf 8855446067257749012544) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795)) (node (lf 3178841) (lf 101162318168120) (lf 3178841) (lf 3178841))) (node (node (lf 1826959) (lf 6863008536317934354460) (lf 1826959) (lf 1826959)) (node (lf 1071978770998050958) (lf 8855446081551400173658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547829) (lf 990866690986704904) (lf 16443547829) (lf 16443547829)) (node (lf 10939924496) (lf 1098993765584617552) (lf 10939924496) (lf 10939924496))) (node (node (lf 32439284441139) (lf 105565599039546) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272265) (lf 134150351650911) (lf 15101272265) (lf 15101272265)) (node (lf 1056863) (lf 990902978628780106) (lf 1056863) (lf 1056863)) (lf 16913031292))))) (node (node (node (node (node (lf 155653) (lf 878304193998700596) (lf 155653) (lf 155653)) (node (lf 63225878437907) (lf 131953878499386) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 14965620772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 9932963920) (lf 2105595) (lf 2105595))) (node (node (lf 5033517067) (lf 102264245534736) (lf 5033517067) (lf 5033517067)) (node (lf 12953526455) (lf 927851486481334324) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714764448) (lf 1004411580500721714) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309867) (lf 828753594928267302) (lf 3309867) (lf 3309867))) (node (node (lf 12282159239) (lf 16912449560) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 117661436018774) (lf 1630279) (lf 1630279)) (node (lf 137454927306954) (lf 122609103339594) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359067) (lf 972878681561825336) (lf 3359067) (lf 3359067))) (node (node (lf 6509830173) (lf 7896044218846057807900) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 14965932095) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 945830694042075144) (lf 7986798647) (lf 7986798647)) (node (lf 864780748316999696) (lf 1098999263142838352) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 1597575) (lf 1080966176089964602) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 15034024032) (lf 1482805) (lf 1482805)) (node (lf 53332555817045) (lf 115461539381284) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 134150351650924) (lf 8658067553) (lf 8658067553))) (node (node (lf 1679493) (lf 7600869285471334072336) (lf 1679493) (lf 1679493)) (node (lf 35738222026805) (lf 1135006070466052148) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 115455096930364) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 972878680487821354) (lf 3506491) (lf 3506491))) (node (node (lf 12550643867) (lf 1008908577555300376) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 113263388557390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 990907379560972370) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 990902974870536252) (lf 3195235) (lf 3195235))) (node (node (lf 319523) (lf 981896879422521372) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 909832137216704520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443449529) (lf 945847191145693222) (lf 16443449529) (lf 16443449529)) (lf 878301993364799516))) (node (node (node (lf 13221666949) (lf 1080977167783411747) (lf 13221666949) (lf 13221666949)) (node (lf 101167217918100) (lf 16107044948) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709890977949) (lf 860285396503117862) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 101162317971492) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 8855301925681393827856) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 8265006138411358617658) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 990899682979577924) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 1098976173398392882) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230805) (lf 95667980976156) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233317385788735498) (lf 1080987069562355808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 120953527591004) (lf 7852679251) (lf 7852679251)) (node (lf 3375473) (lf 7969903274725300846660) (lf 3375473) (lf 3375473))) (node (node (lf 127005338427527) (lf 98967723868206) (lf 127005338427527) (lf 127005338427527)) (node (lf 1761367) (lf 12819005482) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 909828289731313720) (lf 16980598971) (lf 16980598971)) (lf 12080021539))) (node (node (node (lf 1122313) (lf 927820693310210064) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 819754093865517108) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1004421475300212774) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 107759387836452) (lf 3490077) (lf 3490077))) (node (node (lf 14161436819) (lf 963856087935844376) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 963882483328925760) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1004423676470984774) (lf 16577781959) (lf 16577781959)) (node (lf 3293521) (lf 101162318004280) (lf 3293521) (lf 3293521))) (node (node (lf 1319063) (lf 6862999529118679597084) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 1008923970718318676) (lf 1695823) (lf 1695823)) (node (lf 68727329415253) (lf 1098959682066612232) (lf 68727329415253) (lf 68727329415253)) (node (lf 3539325) (lf 108858899562566) (lf 3539325) (lf 3539325))) (node (node (lf 11745419407) (lf 119858847760436) (lf 11745419407) (lf 11745419407)) (node (lf 1777753) (lf 122610043224152) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 107762072289348) (lf 68726792364093) (lf 68726792364093)) (lf 1335380)))) (node (node (node (node (lf 155655) (lf 981891933230809140) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 113262583201856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 101161445556260) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 990907376675291218) (lf 2105535) (lf 2105535))) (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 1135017069340753972) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 105015708975160) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 909818389160493094) (lf 3506479) (lf 3506479))) (node (node (lf 48929945346057) (lf 109963242799128) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736550504384708614) (lf 1008919579651211342) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 115455096930384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244381) (lf 990893080339775544) (lf 3244381) (lf 3244381))) (node (node (lf 4362346513) (lf 900825489059872796) (lf 4362346513) (lf 4362346513)) (node (lf 1513271053890756624) (lf 12818677855) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023639) (lf 97866467393572) (lf 2023639) (lf 2023639)) (node (lf 1597464) (lf 8117540285406610391122) (lf 1597464) (lf 1597464)))) (node (node (node (lf 1335443) (lf 105564055699520) (lf 1335443) (lf 1335443)) (node (lf 33538661834789) (lf 1671252) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398294557) (lf 122610042732580) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657838145) (lf 107756703268900) (lf 8657838145) (lf 8657838145))) (node (node (lf 3154255887) (lf 8264952072126085890064) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860085) (lf 9298167918430513791028) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 7248535612) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 107757508788266) (lf 3408193) (lf 3408193))) (node (node (lf 12550627467) (lf 113255335444504) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125705) (lf 1080977173957705806) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 115455969452114) (lf 16040943791) (lf 16040943791)) (node (lf 3211625) (lf 6979977276) (lf 3211625) (lf 3211625))) (node (node (lf 1466531) (lf 8043708243428550230044) (lf 1466531) (lf 1466531)) (node (lf 51133264076883) (lf 1004418174752014344) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153056760913395896) (lf 9932767274) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 112163273539612))) (node (node (node (lf 4764803079) (lf 123156241842260) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 139103322218701) (lf 105014501015590) (lf 139103322218701) (lf 139103322218701)) (node (lf 3350935) (lf 111055640952868) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 1008916277358231568) (lf 1187977) (lf 1187977)) (node (lf 1564855) (lf 963882482926272570) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 122608700686404) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 97863514849330) (lf 3293511) (lf 3293511))) (node (node (lf 14832378013) (lf 105563585773596) (lf 14832378013) (lf 14832378013)) (node (lf 129207314800843) (lf 981897974504915022) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 12818677864) (lf 7718199347) (lf 7718199347)) (node (lf 3178869) (lf 107759119499332) (lf 3178869) (lf 3178869))) (node (node (lf 1035927981061849222) (lf 113261375242286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 12819005500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 101165002719288) (lf 16846250171) (lf 16846250171)) (lf 13087719478))) (node (node (node (lf 1188963496369373188) (lf 6420169578360718196752) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9076653869361651826838) (lf 900822192135553076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 91266445205542) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 972888576092618788) (lf 3490079) (lf 3490079))) (node (node (lf 810733704834072708) (lf 12080021528) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663171) (lf 8043708263219759530048) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 108864469827654) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277139) (lf 882806689014251576) (lf 3277139) (lf 3277139))) (node (node (lf 1269903) (lf 7600869292068403839004) (lf 1269903) (lf 1269903)) (node (lf 100949364644899552838074382) (lf 1135026961187029076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936101522781798452) (lf 74770817564680) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3506559) (lf 111057922818122) (lf 3506559) (lf 3506559))) (node (node (lf 1433745) (lf 105565330604086) (lf 1433745) (lf 1433745)) (node (lf 53332287332377) (lf 12819005544) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719069) (lf 107762072485956) (lf 141304224719069) (lf 141304224719069)) (lf 14631329882)))) (node (node (node (node (lf 1106053) (lf 107214598209590) (lf 1106053) (lf 1106053)) (node (lf 133603213615283) (lf 123158187999296) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139035) (lf 108864469516324) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 990910675210174552) (lf 2056383) (lf 2056383))) (node (node (lf 1286283) (lf 123154966773776) (lf 1286283) (lf 1286283)) (node (lf 67623924883483) (lf 981896881033134132) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 122607895183416) (lf 942183) (lf 942183)) (node (lf 3277107) (lf 91266713354278) (lf 3277107) (lf 3277107))) (node (node (lf 10330573028833030774806) (lf 981883680853491736) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 127008023060679) (lf 123158724870228) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441600868452) (lf 120952655151184) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3375457) (lf 107759119401020) (lf 3375457) (lf 3375457))) (node (node (lf 12953329821) (lf 7896071240443822080028) (lf 12953329821) (lf 12953329821)) (node (lf 50033618214931) (lf 860278797419986952) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 9932767268) (lf 16577781975) (lf 16577781975)) (node (lf 117658683621400) (lf 9003002018643323879512) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 2483101701) (lf 13691846819) (lf 2483101701) (lf 2483101701)) (node (lf 64325524332597) (lf 16107798640) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057693) (lf 6980100132) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050817) (lf 828760191729549348) (lf 17249050817) (lf 17249050817))) (node (node (lf 5301985295) (lf 7084387473004291375120) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311901) (lf 9297996782744185028662) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 7248412714) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 1080977167783411736) (lf 1286173) (lf 1286173)) (node (lf 110514207752328) (lf 123158993305684) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855513644349823500462) (lf 1004423677678944344) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 118754235842620) (lf 3342697) (lf 3342697))) (node (node (lf 10773348927598900822020) (lf 1008892084881096732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 64327672045651) (lf 105012488142856) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615731) (lf 882803393432158258) (lf 8389615731) (lf 8389615731)) (lf 981874339434151964))) (node (node (node (lf 11208302727) (lf 1008926174237950042) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 138553498501216) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520908) (lf 891817740720455718) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3375377) (lf 120952453562404) (lf 3375377) (lf 3375377))) (node (node (lf 10134659219) (lf 1008918476381487120) (lf 10134659219) (lf 10134659219)) (node (lf 96718788228421268288241696) (lf 1135009369000935482) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 1098986074036666436) (lf 7449944167) (lf 7449944167)) (node (lf 3244363) (lf 9002983983354093436978) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 10469670940) (lf 270351) (lf 270351)) (node (lf 8634004080183119200394) (lf 8265105228598277226574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 134155384815720) (lf 16443662515) (lf 16443662515)) (node (lf 3342709) (lf 8117513256112264724548) (lf 3342709) (lf 3342709))) (node (node (lf 10994736881380318601250) (lf 100067638165556) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311441649815) (lf 111063493410890) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 108861583835196) (lf 68727732084845) (lf 68727732084845)) (lf 13087801408))) (node (node (node (lf 900799099506311300) (lf 7600761199080276983824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339772813337) (lf 8264979113515059462196) (lf 31339772813337) (lf 31339772813337)) (node (lf 106390194929471084095537232) (lf 1099000915765919782) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3227941) (lf 6979977252) (lf 3227941) (lf 3227941))) (node (node (lf 810733704834072708) (lf 1638424) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1459221259480481796) (lf 1135012667535818816) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 197919610052710) (lf 1099000917913403462) (lf 197919610052710) (lf 197919610052710)) (node (lf 3424597) (lf 972878680488017976) (lf 3424597) (lf 3424597))) (node (node (lf 1564823) (lf 8264952078723155656732) (lf 1564823) (lf 1564823)) (node (lf 131405532684431) (lf 8855419057754612645974) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662517) (lf 882780298319200264) (lf 16443662517) (lf 16443662517)) (node (lf 734172510832263184) (lf 990907372917112912) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 1974417) (lf 123157516910646) (lf 1974417) (lf 1974417)) (node (lf 123709622509769) (lf 9932996703) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754468946140) (lf 1098987170662613062) (lf 140754468946140) (lf 140754468946140)) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 112163273785402) (lf 1597573) (lf 1597573)) (node (lf 8929061901273753084066) (lf 13826064462) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675162) (lf 122609103093796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 120956212052060) (lf 1958111) (lf 1958111))) (node (node (lf 1286289) (lf 7084333429808762830864) (lf 1286289) (lf 1286289)) (node (lf 104466155454618) (lf 963869282075836468) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892581) (lf 107758515421244) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 91266713518118) (lf 3211577) (lf 3211577))) (node (node (lf 6107144219) (lf 109963377033240) (lf 6107144219) (lf 6107144219)) (node (lf 127008023044231) (lf 1008926176720978010) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 7248535632) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 108858631045180) (lf 3490145) (lf 3490145))) (node (node (lf 15101075617) (lf 1135017067730141212) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222074355730) (lf 882810539452432392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896633) (lf 134150351650852) (lf 16577896633) (lf 16577896633)) (node (lf 10940022812) (lf 134148204101736) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 10000343173) (lf 113263389466702) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740181) (lf 131955220676686) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839492374438441861148) (lf 14966161444) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17248952545) (lf 1098976173398310948) (lf 17248952545) (lf 17248952545))) (node (node (lf 11745222791) (lf 864770298930003984) (lf 11745222791) (lf 11745222791)) (node (lf 11658900734477227950108) (lf 900825491073138746) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7852597349) (lf 122608700489796) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 9002839868166017318962) (lf 3227973) (lf 3227973))) (node (node (lf 10478164998020239958042) (lf 1080981565829988376) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663051) (lf 1008923977966157910) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 122610042896472) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3260781) (lf 7248609340) (lf 3260781) (lf 3260781))) (node (node (lf 10847144907794593103878) (lf 8265123215508996046876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327403610181) (lf 12819005476) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255135803) (lf 1098976175546335282) (lf 8255135803) (lf 8255135803)) (lf 1080953531236483100))) (node (node (node (lf 11208417415) (lf 9663873040) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 6863008549512073887796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232406172) (lf 105014501179430) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3490073) (lf 891820483057057828) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 810733698323546136) (lf 12013723795) (lf 12013723795)) (node (lf 17248559289) (lf 1008916280579457088) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 108858027147334) (lf 7986798631) (lf 7986798631)) (node (lf 3490127) (lf 101160438956088) (lf 3490127) (lf 3490127))) (node (node (lf 778267) (lf 131951865233436) (lf 778267) (lf 778267)) (node (lf 13758980293) (lf 9298140911126400680014) (lf 13758980293) (lf 13758980293)) (node (lf 16846315699) (lf 882786899952435208) (lf 16846315699) (lf 16846315699)) (node (lf 3219847) (lf 9003002007648207601732) (lf 3219847) (lf 3219847))) (node (node (lf 25841409253391) (lf 13691682868) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 115461539922002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889361469) (lf 120956211920956) (lf 70926889361469) (lf 70926889361469)) (lf 1638595))) (node (node (node (lf 1138699) (lf 8855139796094808195088) (lf 1138699) (lf 1138699)) (node (lf 1405158271937331224) (lf 864790090139303988) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 106390194929471083827036192) (lf 7248535594) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162407) (lf 1098997064119549988) (lf 3162407) (lf 3162407))) (node (node (lf 5838675991) (lf 14362001432) (lf 5838675991) (lf 5838675991)) (node (lf 1026932878649893058) (lf 9298167925027583557696) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742763) (lf 1004421477716131914) (lf 7315742763) (lf 7315742763)) (node (lf 3211609) (lf 1098979471933440056) (lf 3211609) (lf 3211609))) (node (node (lf 8191210140627507527822) (lf 7084369465202851627036) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998018190) (lf 9298167939321234718810) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135041812513980596) (lf 74773770502152) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 9664225296) (lf 990910671452045392) (lf 9664225296) (lf 9664225296))) (node (node (lf 63225610018867) (lf 13423296570) (lf 63225610018867) (lf 63225610018867)) (node (lf 123159866687688) (lf 134155385077876) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007735) (lf 1098989369685868618) (lf 1007735) (lf 1007735)) (lf 878301994572759086))))) (node (node (node (node (node (lf 286725) (lf 112163273736244) (lf 286725) (lf 286725)) (node (lf 92484965266054652776169490) (lf 138550948364346) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357895706) (lf 105015306240036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 9932996688) (lf 2105591) (lf 2105591))) (node (node (lf 1171595) (lf 105562780467216) (lf 1171595) (lf 1171595)) (node (lf 12953526453) (lf 109963243061300) (lf 12953526453) (lf 12953526453)) (node (lf 9445746397716005191840) (lf 97862910869554) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326251) (lf 7969822193439333613606) (lf 3326251) (lf 3326251))) (node (node (lf 14429642887) (lf 810743593928343576) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504854511682) (lf 123158994157664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 111057922941002) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391835) (lf 972878681830260792) (lf 3391835) (lf 3391835))) (node (node (lf 2214797329) (lf 8043618171436002656284) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192721) (lf 115461539487826) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 972852292208951304) (lf 7986667575) (lf 7986667575)) (node (lf 107212048072720) (lf 7248609360) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 1204363) (lf 1135009371618508858) (lf 1204363) (lf 1204363)) (node (lf 33538930286643) (lf 16107765872) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057755) (lf 115455096930340) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 91263491948580) (lf 8658067521) (lf 8658067521))) (node (node (lf 1679517) (lf 810727103401459728) (lf 1679517) (lf 1679517)) (node (lf 35738222026781) (lf 8265105214304626065460) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 6980100156) (lf 1925351) (lf 1925351)) (node (lf 3277117) (lf 107756703416362) (lf 3277117) (lf 3277117))) (node (node (lf 14698127515) (lf 109964048203800) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 963883583645859918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1004423677276291154) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 111057654333500) (lf 3309923) (lf 3309923))) (node (node (lf 352291) (lf 1008918477186793500) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 1004413776705437704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248755897) (lf 1098969578476568614) (lf 17248755897) (lf 17248755897)) (lf 837759151358033948))) (node (node (node (lf 1105927) (lf 117660831105108) (lf 1105927) (lf 1105927)) (node (lf 134152768102578) (lf 16912449620) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766861) (lf 1004400584578973734) (lf 139103053766861) (lf 139103053766861)) (node (lf 3252619) (lf 1098979471933243428) (lf 3252619) (lf 3252619))) (node (node (lf 1225023081257508878) (lf 9298023783451228373008) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 516143) (lf 1008916280176803898) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1004423676336767044) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 882803388868755506) (lf 3211591) (lf 3211591))) (node (node (lf 14832345243) (lf 98966515908636) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 1135030265090900064) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 122610311331932) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 945863679390908484) (lf 3457393) (lf 3457393))) (node (node (lf 819750800901554310) (lf 100067235512366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106587207) (lf 14966489130) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 101165002522680) (lf 16846315739) (lf 16846315739)) (lf 12080144436))) (node (node (node (lf 13745036271623) (lf 1008885487810838544) (lf 13745036271623) (lf 13745036271623)) (node (lf 7010591510958326464662) (lf 7896026217641687826484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 990896932522786854) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 108857020432420) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 1008892084880637976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 1080976073640771648) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 108864469794886) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 1098979471933276216) (lf 3162451) (lf 3162451))) (node (node (lf 1319055) (lf 7084360458003596869660) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 1080981565829988436) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329300565) (lf 74770817515528) (lf 68727329300565) (lf 68727329300565)) (node (lf 3359103) (lf 1098987168514834502) (lf 3359103) (lf 3359103))) (node (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 120959098060892) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852675792889672658288700) (lf 945863683820109892) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1597524)))) (node (node (node (node (lf 155659) (lf 1008905283517022260) (lf 155659) (lf 155659)) (node (lf 102816619602099) (lf 12885590080) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439131) (lf 12818284580) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 115458653880402) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 9664364560) (lf 13624369291) (lf 13624369291)) (node (lf 33539064422427) (lf 927853685504589876) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 882810542673657912) (lf 876645) (lf 876645)) (node (lf 3522863) (lf 91264834306086) (lf 3522863) (lf 3522863))) (node (node (lf 31338296188937) (lf 927840484519739416) (lf 31338296188937) (lf 31338296188937)) (node (lf 118211393167559) (lf 1080977173689270350) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639371844329750628) (lf 122609640030288) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277149) (lf 891820483057057852) (lf 3277149) (lf 3277149))) (node (node (lf 6509830161) (lf 918839887569354780) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 105013293678600) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 101165002326052) (lf 2023607) (lf 2023607)) (node (lf 105564055535640) (lf 9002984000946279481426) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 1597587) (lf 1008911880586788928) (lf 1597587) (lf 1597587)) (node (lf 64325524299827) (lf 14362968150) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 120959097602084) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 5369053220) (lf 2105597) (lf 2105597))) (node (node (lf 5301739535) (lf 8855247882485865283600) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 9298239976024551850036) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 891820491177246788) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 111056043720746) (lf 3440961) (lf 3440961))) (node (node (lf 14698111115) (lf 963883575726948376) (lf 14698111115) (lf 14698111115)) (node (lf 119310502109321) (lf 1135020369486250062) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 122609640243282) (lf 16040911055) (lf 16040911055)) (node (lf 3228009) (lf 7248412732) (lf 3228009) (lf 3228009))) (node (node (lf 1315079680977813508) (lf 8265069172313467502620) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933972369477) (lf 1004423672310235144) (lf 48933972369477) (lf 48933972369477)) (node (lf 135256306548920) (lf 120956211920938) (lf 135256306548920) (lf 135256306548920)) (lf 927831143905607708))) (node (node (node (lf 4765048839) (lf 123158389325908) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890863261) (lf 122606687060006) (lf 123709890863261) (lf 123709890863261)) (node (lf 3211529) (lf 5369200676) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 1080973871396290576) (lf 1319057) (lf 1319057)) (node (lf 1564847) (lf 1080976073238118458) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 107764958199876) (lf 16443547845) (lf 16443547845)) (node (lf 3342663) (lf 97863783284786) (lf 3342663) (lf 3342663))) (node (node (lf 14832345237) (lf 13423050780) (lf 14832345237) (lf 14832345237)) (node (lf 120410416439435) (lf 1008919572671791182) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 7248609375) (lf 16577896691) (lf 16577896691)) (node (lf 3195253) (lf 107759387934788) (lf 3195253) (lf 3195253))) (node (node (lf 8486322024707295297670) (lf 11677630510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441748167) (lf 107764958527556) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 101165002752056) (lf 16846119099) (lf 16846119099)) (lf 12483584058))) (node (node (node (lf 1188963496839159812) (lf 6715317483540607893520) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 9076653868811560468630) (lf 918836590645035060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 105014501408806) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 115454224498724) (lf 3522847) (lf 3522847))) (node (node (lf 85771907383428) (lf 12214255640) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 8265069192104676802624) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 108858899685446) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293523) (lf 882806689282687032) (lf 3293523) (lf 3293523))) (node (node (lf 1564827) (lf 810733700471226396) (lf 1564827) (lf 1564827)) (node (lf 131405532717255) (lf 1135030259721961556) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724904574675183108148) (lf 801715504489578504) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 3539327) (lf 990902975944425546) (lf 3539327) (lf 3539327))) (node (node (lf 1974447) (lf 13423263798) (lf 1974447) (lf 1974447)) (node (lf 1549291054346977364) (lf 9932963935) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153060609606975708) (lf 107762072518724) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 15033720928)))) (node (node (node (node (lf 1138821) (lf 1135014320695902262) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 131954281152576) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 122608834625572) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 118757188796504) (lf 2023663) (lf 2023663))) (node (node (lf 13758603403) (lf 131951059927056) (lf 13758603403) (lf 13758603403)) (node (lf 94905178124558541550665754) (lf 1008918478797406260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 122607895380024) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 882796791798988838) (lf 3424565) (lf 3424565))) (node (node (lf 84628054252200188107210760) (lf 1008905279020367896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118210990497927) (lf 138551887888468) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 122610311200848) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 108857020432444) (lf 3408225) (lf 3408225))) (node (node (lf 15100813469) (lf 8265006121918684200988) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222141603906) (lf 1004393985495842824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 115458653700132) (lf 16577781943) (lf 16577781943)) (node (lf 117660831105048) (lf 120953527664732) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 4630585349) (lf 13423370324) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864357) (lf 16913105020) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718556701) (lf 14966128676) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105585) (lf 97860561813540) (lf 2105585) (lf 2105585))) (node (node (lf 13892722831) (lf 8043618164838932889616) (lf 13892722831) (lf 13892722831)) (node (lf 68723570810909) (lf 900825490804703286) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 107757508788287) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 990910671452045354) (lf 3547567) (lf 3547567))) (node (node (lf 1279055281669775386) (lf 123151745450008) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 972888033719779464) (lf 131955086458964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 118754235899992) (lf 1974385) (lf 1974385)) (node (lf 3178861) (lf 118754504278076) (lf 3178861) (lf 3178861))) (node (node (lf 10773348927598900822020) (lf 1134992876326518812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 64327135158341) (lf 74774039224328) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 97866467639346) (lf 8389615707) (lf 8389615707)) (lf 981891931620196380))) (node (node (node (lf 13355786375) (lf 1008926176385433690) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258007) (lf 138554572243056) (lf 65424633258007) (lf 65424633258007)) (node (lf 1008927827197264028) (lf 1004411579695415334) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3457297) (lf 6979813412) (lf 3457297) (lf 3457297))) (node (node (lf 10403094675) (lf 1080976070419546128) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705601568) (lf 8265105217603160948794) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 1098986069003329604) (lf 7986815079) (lf 7986815079)) (node (lf 3293515) (lf 882806686598266936) (lf 3293515) (lf 3293515))) (node (node (lf 778273) (lf 117658213859356) (lf 778273) (lf 778273)) (node (lf 8634058123378647646346) (lf 8855401038958056620110) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 134148204101727) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 9002956971651933814852) (lf 3252619) (lf 3252619))) (node (node (lf 10994736874783047434250) (lf 102266661453876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 122609103700042) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019293) (lf 111060607123516) (lf 68727732019293) (lf 68727732019293)) (lf 1638435))) (node (node (node (lf 109960357789828) (lf 702640712344371216) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558553) (lf 9297996781644673400884) (lf 35737953558553) (lf 35737953558553)) (node (lf 106389051217826615441096736) (lf 107764957872170) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3260709) (lf 7248412708) (lf 3260709) (lf 3260709))) (node (node (lf 98966516703364) (lf 1671192) (lf 98966516703364) (lf 98966516703364)) (node (lf 11953940565910645915652) (lf 8043744292016778559552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197919610052708) (lf 111057050402890) (lf 197919610052708) (lf 197919610052708)) (node (lf 3408215) (lf 990893079265935416) (lf 3408215) (lf 3408215))) (node (node (lf 1826967) (lf 8855247889082935050268) (lf 1826967) (lf 1826967)) (node (lf 1071978770998051014) (lf 9298140915524447191126) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 891787497708158984) (lf 16980549861) (lf 16980549861)) (node (lf 878287698908119056) (lf 115455700910160) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 131954281660560) (lf 131953610063926) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101272279) (lf 14966489196) (lf 15101272279) (lf 15101272279)) (node (lf 139105000128732) (lf 111060607172682) (lf 139105000128732) (lf 139105000128732)) (lf 16107724912)))) (node (node (node (node (lf 1138823) (lf 927843788759089210) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 1638484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029609626) (lf 12818448420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 1098999265290518620) (lf 1958079) (lf 1958079))) (node (node (lf 13758603409) (lf 6862999522521609830416) (lf 13758603409) (lf 13758603409)) (node (lf 137451705688242) (lf 981883680853753908) (lf 137451705688242) (lf 137451705688242)) (node (lf 1925349) (lf 122608834625596) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 1098969576328790054) (lf 3277113) (lf 3277113))) (node (node (lf 6107389979) (lf 100061195714584) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 1080983770759037018) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927727) (lf 14966161488) (lf 7449927727) (lf 7449927727)) (node (lf 3514795) (lf 111056043720764) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453062800) (lf 927853683893977116) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133605361377491) (lf 1004410478170505224) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577667257) (lf 828753600833847334) (lf 16577667257) (lf 16577667257)) (lf 10469531676))) (node (node (node (lf 13221568645) (lf 117661435715670) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025331) (lf 138552290541646) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492374438441811996) (lf 134153237332004) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17248821441) (lf 101159096746020) (lf 17248821441) (lf 17248821441))) (node (node (lf 13892706439) (lf 7896071233846752313360) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 7600923351756606799930) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 945863686705791044) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 97861904072754) (lf 3260741) (lf 3260741))) (node (node (lf 1279072875734867994) (lf 1008926169741606936) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12175328519692063694914) (lf 1135024767532761174) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323209296) (lf 1098997064119607384) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3309933) (lf 891820483728162884) (lf 3309933) (lf 3309933))) (node (node (lf 10847144912192639614982) (lf 9298140883638609985564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045637) (lf 14966489124) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599027) (lf 101165002358840) (lf 16980599027) (lf 16980599027)) (lf 1134996726765027356))) (node (node (node (lf 13355901063) (lf 783705503086870544) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 7084369478396991160372) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 122606687223846) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 909834881834975268) (lf 3375389) (lf 3375389))) (node (node (lf 14161207443) (lf 819740897712504856) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231119008) (lf 1135017070146060352) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 122608834707526) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 972878680487854136) (lf 3178833) (lf 3178833))) (node (node (lf 188431) (lf 138548935098396) (lf 188431) (lf 188431)) (node (lf 14832738507) (lf 8855446074954330406990) (lf 14832738507) (lf 14832738507)) (node (lf 16309182643) (lf 81372987916296) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 107759388131396) (lf 3391869) (lf 3391869))) (node (node (lf 61026049810471) (lf 113261777895476) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 115458653806674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 9932963900) (lf 68727329366109) (lf 68727329366109)) (lf 1671331))) (node (node (node (lf 2885804043) (lf 95667175669776) (lf 2885804043) (lf 2885804043)) (node (lf 1405158271937314840) (lf 7896071253637961613364) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 141302345474265) (lf 134148203995178) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326247) (lf 7248609316) (lf 3326247) (lf 3326247))) (node (node (lf 5838921751) (lf 14630469656) (lf 5838921751) (lf 5838921751)) (node (lf 918844288368394372) (lf 9298239982621621616704) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891)) (node (lf 3227993) (lf 7969939296925250109496) (lf 3227993) (lf 3227993))) (node (node (lf 2214830105) (lf 7084387479601361141788) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 105012488036360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 74774038937608) (lf 2023543) (lf 2023543)) (node (lf 13087408144) (lf 1098997064119550032) (lf 13087408144) (lf 13087408144))) (node (node (lf 63225878454323) (lf 13691732026) (lf 63225878454323) (lf 63225878454323)) (node (lf 1794139) (lf 105014500835364) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 115458653700176) (lf 1007711) (lf 1007711)) (lf 878304193596047406))))))
set_option maxRecDepth 524288 in
private def p23738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8409d86678d6e199a826c191209916f608f85bd0722101282cc5c5053d40f681e8d9288fb118423e4301807e0c0282bc5250a4612da82ac461030a10cc23c505380aa414601e8070874f157c1d3504f8c6217c21d3c0e5074d4136230862d08f23efc16b4fd980863f62150c2cb05411a1e354868686070d6c181504b81b60ea2824c01d004a01c2823c03d01de41160108070a08711ac23683a289cf139c2718620841706a4105504185de036c1d3503f8b8a0a8281ecd970766366a16fc63505bd40ee17783a6a073136402684f300da1946399864d8e2619422a4c0ad03c5137626e854904aa126c0df864d0e510a8e16582a2a06f0b2c2e282a2a06b12fc27945318a6214b425b5033897e0bda818c60f0c0a16c2342c2e509fe1a14817c1a7010a0762360c7130d8140b630886050a81174625384a90ba13b9e2748ee6a0571854308860f038609bc0b981e8838b185430881c503d140a6164863f033a0b7a813c63f0911409631a85f4a0470e1c0c780ad0caf1c6c3a48657018d408628e82c7015a078280fc62705a940762308629070e11ea2fcc0a7013a02542fc80590061406e17084c505e9406626180350d01405e26185e10a2540567ff862f0c41404e175846f08da0c9a245c63f0915404604281d68d231d6c348448b88d2067424543ab81ca0eaa12cc2c504b1126624c86baa01f0f9c1f5892a9e130b04784500d806e0bd20f3c2eb00b6030419341cb835601840f381caa017022c1a95009824e048c1a9500788da3ebc018812102f923461c3838111a1401635586898ed21a22801c46108f604e4800c7170cc31d843304fff8b8216fc25b4ffd8356072a7fdc08b06a93b9e0d58ee69ff30b2416f4ff78b86112c2fa437b88de03041bd4fed81160d5a7f4c44b0bed3f8623081911e1211ec7dfc6b30e3b1c7c38e4f0983220b6277fc5bd023e0a5a779c2cb0b9a148c3104ef188d60b2c2e786209ae7157c072821e8c87126c3218512836b13040da473b89be013c186472d9c6a193e03586478ce612663ae864e800f001c78243ff9c863fa47844007800e35cc24c83fe8c8b1cac27945b38b8a18822d7c5b30c0e16ba24cc0351c850ffe25c8e431e0e38d477a853b097219cc33a86450c8e1cb439d81b789e2124c287402b9fe219d2003c007036e001c7838fed1e1200ac2a28eff0932125c03e80270972128c25083a91dea0ffc29d83431f7e143a17cc6bd0a76191c39d850e80573c1c72180071fda12e40d184d105f20b9427d802b06563bd4778853b09b2143c743c49b0c871cdc3ad8722805713ec01542f9800e06de0458ef2800f37247528e4303463fb47848007094a128c17c81b71dd600fc01880d91d76151c06884b91e0e06c433886430d22082c12680db1dfe1c8c173849d09fa126c26d81cd1d0d06c60d181b08cfb14ec325c4fb0a1d0be625284a30462372475d803d01b200c20dbc1b7007a37220dbce430072001c7f68f0909721294251803105f21b0432586790072068c0db82310cfa3722340c1a3047206da33ec0d91d750be617082f91b920edc06d8efe836713f428740079e0e3b7c75281b300ae3bc426c80551d0e011c0108e4309fa000c0d28fed1e1212e425284a1047206c433886430cfa1a0434881bf03b2001c126828b04463aea0d9cfe100aa06cc7434ff585ea144c7f9c6bd1fe31d5c39d41b3834a12e40d98e429fc33c1c25c8fe09fdf08e42f085709fc319cc322872d00ae3bc426c8fe109e13f8e7f186809fdb390c2678eeb00720b8425c82f51c86133c775803909723fae360864b0cf238d27f4c2391dbd3f9e2cc810904d53f960d181b69fc71d6c35c4fe18a763bd2015cf071e0a12e424e807d05ca3bd429d802b0a1e3efc1a0402b8056007c1b2836706463bc27efc01f002e01d27eec14f01dd3f6e25984a11fb30d8418140f78b3204241ef40f1830a058423c86690ed21c5203dc0f7003203c203cc07b002a01e228ac4690915144628a848f0a2103b67d380ec9faf13ec2894fa781ae03540be437b8a660dea1bfc46f0a660dfa17fc2e905fd17e60a18149012a05f406a8fa68bef17dc30285f89f4f06ac0548031028605247d34ebd835a090475e4fc58012000c7e2467f88de0dea326c64d0cfd1b3638986cc8da31d6c3684fd585d20c0a362c6430d893f1e06c80f2800f001c002822f1f8d3f4e362875b0e553eee1748fba9fa31d6c34046ed8d8e1b4a324c6490dd93f3e00480011f9b13641854fcb8c8a1cb27e4c4f3092a15aa7e3c28d0a8e083234ac6490d291b1e32286c69f8b13ec1a04fc385d20c02342c3410dae1a127e0c5131f7f1b443ad87369f7b188c29f4fbb899e0c0a7dcc0d901e91b5e32586d68d271d6c33e46838d261d5c3414fb789b613ca7dac0db01e93ece38d8fb18e92195a7d7c103020e00c27d6c105020200c27d5c5c3024e1072773c06103990b5e16082d69d8b08f406c821e9d7b03642aa821e9d73048c09383569c8f18343058145029605f271ac1a3036508ae71a8e470456396c1148ec49c7b183430282a29c6b38d411a8227046638f2115c22b046e38da723ceb91c6b391c11782391c69391e723822d1d793ae671f8eb904623b9a7d4cb07070e23227d3c05d02f93e860218fa09f4b010407a4fa3875e0ee47064fa186ba0c0a7cfc19105a9) (q (ReplayFast.packedGroup 6 0x3f2c35d50ff87da416287ec1972185436616590d8a1f700f487ccff500e143de01f82fea127170c84950f59f4e03ca879c31306f943c62268488a1df1c1c38b50ed832e113c86144038722100a875c49f1fd943a616b90e7827a439633286b2a1c702bc06346858d0a101a85ad0b505ed11463198450a18b046c86241238242048c01850c5855e4312870cfb10cd5437e0929036a1bb181c30785f4a1b714841b450d98b920a842acc5590c41435e29081e0a1ab13cc869cfcb0ce54346359871d08f9433e02b8072a19b173415150cb8b86110c2fa509d856a4272864c4350c4a11ea857c2b5215d431e30882a2a18b16e414c50c38c7a1222860c4cf1f8542fe16b85e90ea61ab285ec127212541f60c8907ca0eb41d429e50bb88fa419c08b50b99f961ce285bc04305fd42d633d86c2a1673ecc23e46558d121952858cfad04d942be0c18435215142b62e78420a157026c0498030a1530e1c83e50a7808202a2852c7050cbd199e3338764a14704f481380c6a14301547fe509f8a52150284ec62705ad426e093841ea13313a41925097823a10bc84ac5b7080d424e1a3841ea12300ac289505b830a416a847c197089e1222846c30f06f1422e187837d0c2e0f82844c18508f5421e0c190858c560b5a841c445091141ce32c86b288a3114483950818c5a0b5a82dd05b203941fe38e868ca0fb18b416b8fbf08f541ee3a3853ea0f3170c20f50778336122283ac74b08f941ce0cb84888cbb19743595071823a16dc837c391080941b623d874b8e3a1d2a819c52103c5409e7d88662a03f192435f5011a03a3ecc064500d832e1452343c6870cdd400e32087149feb0144029817c9fdf05843934fe18a4e0df27e6c5270a813f2618783e09f3f02bc064476f81ca157c110476d802a008407a476b8bce130c2f445f9808217e2322c4c90c8903c623080f08ed30b847fa4767897a3f2226ec1a509b91d860c290028ebf00d4396475d89963fba3adc2c11fc116f623185bc8eb300dc8194685810a1a12181c2ed0605152616385488eaf11a481347498582407a38fc2e120191c4e27f90108e130b8c7e6468189961a020dac1a30369081e0d48206835f068c0d742d985820b620f0c2c703c107560d381d483b3069c0ec41d7834e075a1a2c2e5068911ee230847a860f0b8c183430d85c60c320dfc1a5037d06f60d281bc83c70b1c0f1434185ca0d0212dc2c504b5074e0d381d2841b06a410642098352082235bc2c11f3d0b5616082d485a70b0416942f585c20bd2179c2e105e50e6e173839a86130b8c184430b85c60c2a1cbc2e7072d0e76173839c87330b9c1cc440788c6101a1b4c46706d1100e23184028cd31adc33446b58d6e1ad234dc6b70d351a3e35b868e82c31c7c0b046658e3e199236ec71f0db91aa638f87088cb31c7c32c465d8e3e197233dc6a90cf5194e35486528e231c4c38846e58e261b92377c7130ddd1d1e3a487468db71d2436d468b8e921a2a37ac7590de91a5e3ac86968df31d6437c47538ec21d7a383c7610e0d1bce3b086f28e4b1da439246418ed21902382c7690e091b663b486d88d431da435047438e861d4a387c7430e1d1c063a187008d4f1d0c353469f8e861a7a386c7570e191b8e3ab86e28dab1d5c36a46fd8eba1bf2370c75d0dc11a763ae869c8e471d6c39140138eb6004a373c75b0dcd180e3b586028e531dbc30147278eda180a392c7670c05126e392849a8e471c8c24d466f8e52126a336c7270935058633681608cd719ac0b046698cde0582320c66902c1004e3208012a0bf01147ea429785860a5a14cc2c3053110262318408880b118c20243cd88ca0f321b6c46706d90dae233836a86870b941a1433f85ca0cfa23cc46108f111d6230847488ef118423b50598322417a825c2cb20b10c06174830085bf0b2416f4fd985d23f6281fc2cb207d40be177904aa03b063c80e4f098c5a3c220e2c4ff205d02f605e81c4a0130bb4804500b85da402a1d5c55f07553fb61768fec9dff0b0c77f4ffb85da3fea39dc2e30e753f6e0218fda9f57112c7d541e9859e07a27d0c2ed1f411066235841885fb0ba417e435985da0d621a9c2ed06a50d4617683509d8b06b4762437988de0de21bbc46f06ed0df6237837c84d30b34134426d859a09b2137c2cd04dd0e8e17783a2853f0b2c14f429d85960a720e6c1ab039907260d581c8839f06ac0e7421b835a086a10fc1ad043d0e9617783a4838f06ac0e3432585d60c921f1c46d07c50f8623683e087bf11b41ef4267859a099a135c2cd04d5088e0d68222843b06b410e4221835a0882193c2eb064d0c8e1758322863f0bac18f432185d60c821aac2ed06a90d5e176835687530bbc1d443db88da0f6a1eec46d07b9121e2348486884311ac210441d88d6107220dc46b0835107e235841e9d730bb475c448588d21212241c469090512262348488a0cb0bac832504385de410a07bc46d01ed35ce0d68d729fcf0b347f3506b808a3eea834c11520cf1c6432dc7590cb5072e27481ca8d331d6434c4da19b42369a832c06109d20c9a831c1ad0b8a16fc11140b9817a02e401842f785c20bda830c4ab004a3ff282fc4610c5a11e271ec12d1c79400631683ed08664154800905e9b4b415c2a043a785de0e9a6d0cda5076e368282fc183054e417608d813aa0b7) (ReplayFast.packedGroup 6 0xedc2a28225181e17842b887511fe2405a10dc2cb059a086c5de41bd8d2606f25d0c645182212fc619464586022e843228bec9a63006401380a89a4b0bdc7f9850e998b0ad44fd4cbfa03e0e6a5fcc04b0ebd2e868ad82cb059a3af45d080d90436150c1128bf9197e06c433b87431936010466a8ccf0eba0ed47ee8cc497f3456c1668ebd01b22fe401c82cb043608948b34bf980822fe402083b7077e3f746924bf99a620ecc7ee8d488c8b0b2c16690350072191485a821a8c8b40d401c915b05960b345ee8645076e2fe42aa821d216b08948b6464580720b2c166864517f2155410e8225216919168ad8bdd05c206a426d81a50a8a2f14322872309fa2fca85ad0b5036945b68b681b4a06b0b2c1669035044a452610d8bcea06b40d40d844ef89b613ba8a0c03b019a01ca81ac1a909b6435280dc2cf059207da7f5c4d909e53f8e015850e99db013467641a98352187c3068541059e0b246734fcf89b23f1629d84f09a030ce47e14ced86ce0c2a673c0a103ed332614686828ddb0d9c7e286ed1f9d32e626c84f0995f12ec26c853b09e242e42874c798dda0d02637c2f5176b2ed435d4b8f97fe2e3a633c5df0ed1318611b8fe498bb1b343364b499fc60bd20d4cb4903520c0618084c1097e3042180ccc9099a30ca0d4cb4903520c0260ac6731f9640d25dacfcb09dd2e9686a81b097430b2c1668b9981b2088a559d14913a9297e026806c919f08b464d4205802a00840794203807238d43398fcb228107f616582cd059e08140e341a985960b3416781a903fa080c102c021044612a40e44203859a0b3c0e341fd859a0b3c6408c07038e00e402a8b9918c238d20d4c1a9199230cc6a688cf1762297c673804d00720b3416781fd1a020724269820318f107f652f861f02f20b3416781c9094e0df47fd41a9982a08140d488cf173906a60d488cf176906a60d4803903fa1b140ffc6b905e907f652f82cd059e071c0e488cf008e007c2538ba1174a0d541b28708835300e417081ff035213ec8b881fd18b219ba0ffca5f059a0b3c26984d9039e01545d041fd85960b340ff81fd1565081660a88cf1721080e27e82e103520b2c166808505ea1ae43918013040a080c5594c1594be31746578c1518ce33b2635cfeb05e9319e01c8e350cf21b0480d4c5d80ca297c30f860d18ba30e42a08c1f066a14ec5844c618cf21b0438f4c5d89b2013401a8c5d1c6a19c433c86730d8a19347e5870900d613c41c28cb898bb1c7c01a8fea98b319ec71a4b4986020b341678b49093a072262ac6ef0735314601a82310369313624d84f2988713fc1a04bff806a2ef25e0c0191fa92d265a483008d9719243654b95898243540da46478c8e38d2377c6ef0cf12d2616682cf1faa00540e34a5f859a0b3c2748061039d0c065e0917518a20c048358c5d22ee185430f860d18d6150463785ef0a7631345a4430197fe31bc2638c43189a3f048ba8c5117fe297c6378c4302de45dc30a835d083e316401a8b95000631746338bc106820d0c1b3840118aa3184195902f09420c0252fcc6f22ea31445ff8a5f044a0d7462c8c4d22ff131c7f2802b1fad31368bb8c670bca31328bec01f015145de5ff8a5f044a45dc8b98c50a2ef31745e08c6f22ee31ac29d8c4320be12e45ff8a5f044a45ee28791798e8219ec0d85177a2ea0d84628517597fe297c1129173899a45c601c916f9fca45b633c86c105e945ae088806ca2d3130401c83af22cf42d47f2516589b20c1a8b1c53b0a1d458602b8324a2bf133c7ec515d86be02a28adc2cb059a03942af8222a2b3010c7ea51578cee1d0c2b64c4389fa310a8aacff10a191a0e001800503b21a0c10647458e8a14fa8a9c555043929de1538a76a2a3053c7d2496592ce25941548978a29f1364026830ca287133c180514189b240d2624c3cf2081311606d80f294d7133c197830094c32984486827714f1298e01e84cf065e3f0a52fca5f2282311252fcbff059a0b248a18c49189a0b341648a5f0596297430a860d05520a9c53589630bea114c5314c49859a0b241448c488adf15bc8a6c755228b19ec7f24c49a28a0b248a48c48a297154c817514991da09dc4ec5147859a0b241445145a282311416682c917fe450e11482891891450616582cd04362f02467c2cd059e233602a81c69197233c4658b0d070a2332465c3870702232a467c8cf161e0e0c590513f80723fac17945598aba156289ec16b0841436e05a90daa27718e42d651398c7244ca878c63321e141ce83982d8a26f046c2dc8296a26b113489a4757833a1d5a89ac6330be944ce0cb8486a263066c28a512f831e0e0c87146a38d321a8a896c435148d44ae26682f6a25304241f150bb831642ea893c0e301be05f255dc0fb01fa2aea892c1890566189c13c82d4a2470b2c092817ca1e702fc29390f2a2430494151511f8a6603041be510f81fe443a88ec04501e5440e88182f4a1030644840511b824a40fa870d0e1018d400e23083eb01fa400c23e5119809606fa88bc17f02754426884813aa22b1b6c38d4eff83f63bfa10dc0d90435444e08483e0a2230bbc176841aa21f161c12c434b869604bc20f510d868e1814304841f221705b433f50278192409c09d51098cca1a92883c6670bcd101608e8404a20b05b420f449b9f96126a881c4f32203))) (q (ReplayFast.packedGroup 6 0xb945f34bcb978e2f2a5f2c46b08de022c1ac4bc789fa2f1a5e9c0431f852f2e68d8bbf00261874305846908d611bc5e58bd122be2fac5f08bd7080215045ed853b16b62c7c5bd836708e62f4c1948be497c311ac237835d20152f2e260803917b60be617c82f4875711b423585450a8e2f841d58bca9a871c7c8808fc4961f0d9c5874d3984f2045432e82d49a5734242008d2e9a3733145f04d05885e10d45b44c9788da11bc26d84d9192d33d611280f299d70d9c0274ce38d220822666c181204d32a601e904501e5325e678906518e530de30586190b5530be136821e97e3136c26c8bc39802419460b4b89832218b416c8fbf20b12dc6236846f09b613645e1906517a52d46234846d07f9003624b8493001924ee236846f1275296e1c180af031e42cc064493f88da11bc26d84d91097314c8328cb08db711b42378c6520ca338a2eec03d0ad7015403b443f88da11bc63a906519e90f2606c8220872b11b423784db09b231a48328ce486db0a340e2417b8aaa036412082208027346c0bd8d39002633342b58cc51a5611a4235836d1a860eb42398bf116d224fc835436d8ad6004c8af8ccc82f715ac0098ccd02f6457c6a1417b802633342b5846908da0ff41948ceb1a3632a42678cc51a56184c30584231f4235442fa8d050bca0d9c5a84013995230dc26680390ad633146958013075e34e42d28c97046645ba009c17b1d0e004a0bdc4c51aa1004e2b582f70d8619ec00985a5192e30dc6178fe481670d7c805404f809e137c185401385ee2fc430c860b016611a42368d390b6211bc5a7856b198a34ac173884b0d7211ac5b48b65072a004c1e483c70d7e1c3c121807b026a05ec2e9843f1a86114c59a417b88d215ac121807b08de11b46759065169e11ac5b48cc51a562e2430e817b08be2dbc2db814f1a8610040f48a5b0a420db436d86030bba32a2059cd3901660fac2368a4096a311ac2378b5d165e24fe200835d1a0915ae2b58ccd1272350c49f8d550c3a184c305846908de346c6a885ef0a82177c5b78b5107022dc24a0c46908da0cbc1fe493f97e235546768d2b076a24e46a1456b9aaa25047438d55127e151426482f70d7e1d0c2b58d510bc232a284cd06908f12db602b901292830edc49fc94117e124e6309860b08d211ac1b085f108a924c6236846f00ae0cac190492f88d211ac4db8b6d08522dba496c555044102ce49790991a5624b430e860b08d211ac68d854101660e4449c893e925b11ac2378931072224b284ccced17e141ee1f28d24928333b469549398702250249bd15f0be102ce234846f126e24b41c08938802702c40598012a08711b423583aaa06b184c30585f4985f08cc654493d816a435a497c61d0c1615044978d1a92770cb4617492f88d211b4237892f12760e0449e4fdd830a1d2e3a5847a9d0f00e461b4d498c56146c0c683851a920b625bac629070e40743a5c74b0a7d2d4e234846d08d611bc5b98b7507022d4a6a4d07b0d6101be323806e9a4b182c30c85a899db11b42358c54998b154c8214c5581b60e921d5c2ef075530be02b83209367109c4d94c2b8b9e04c41514c258c4e16dc85f4c0789f613146924bf380c242622d9c6310b652ed65da82f297db18dc2d4839b8c2e1502006c39b001a0c325f3ce8722c52f762e1841897ab130471a4bcf8b1a0f6a5e6c4bb1f9e2f268698e34978b18dc2a04bbd88aa049c22e4ba1824e10825c0d0d51c692ae62a280d318aa314255ac4d9009a0c2a4c3c4d919d922de12e81cc8d2b17142f8468389b64462322c59922510ae6069822d041a0ae47f244918d0612440d886711fa21a44322468384121a0c34a8677035d19be26680391c6919161048207092e003c0ec4409807244aa15fc4cd00723f9215cc6910ce1074e0c190e881032f342f9821b179e19145e48039099a08947f286751fe219dc35386710d223f4433d8bc5051a02040ea81d3092e0696007820c81030a341708bf309fa02040ec800f040d02060d481bb04aa094c0ee81df051a2e040d282bf09fa076433780810a960ae428682bb057a18ac0c18fee85730a3455a82b90c4e06a40dd825504a607740ef828d038a2f545c081a505960afc27e85e50bb207643378be70e4e02042a686a902c22f74204818d0816261c04e88b6956b0b2c1648cc49563133452ec03922cd19163228bc88ea313f42894645978a08b416587508be72ef410d8c110c8a17cc6078c0b180e0b341648a5d045e30fc2d28c2b15622ad40fd82a515712ad66088c0f045e30fc2d28c2b1562303c30a82cb0c1a0b2456082b10566260c56a814f0be92ac602083af0772309461780db029e03d252ec2cb181e086c6038c110c8a17cc6018751851a275a2f9cc07177a300c6058243187e29742648041044a303c30a82cb0c1a0a343a880d1156203bc0a785f315a92ac616582c90bc630bc0a78983056a2b023a8c28d0a8e0834348874d0ea1297602083b7077e309461780db1fb91d462b885e1187119163a88c070352093c13882cb059a303c52e824518060a3455a8645029e30bc2f28c388ea3301c1388c0f0ea2297611381a9049e0b2c1668a5d051a300a3a8c579048d082e348820a8c8b0b2c16682c915622ad415a897a8437191410d8751187e09045de47518c8a2e8410d8c111872300c27e915b184a) (q (ReplayFast.packedGroup 6 0x2d8a041c00d22be2f84662808305ce11ac2378cfd1a6a348c20090b31a7a344c29d836716b5003604182e705c60e5405884bf075633b4087800d185a34f46918c89034600e42a682030e4607fa101c4f909f62f9467e400d821e0eac676808305ce02c4182833107560b9c00682e30bba080c6048c2907960f1c2a680d3075e32fa101c4bf04050f2e5c98c29075e1d62087c0830756003475e825d19c102c60418cc305ce0eac6098ced19820f1c2608cc305ce0034182846908da05dc5cf8337006a2c6c58883ed2071020e36d808319a61b6c0418cbd0db6020c60982e7179a1bb465a8be509f232ba041c2e7109601342678cc508d211ac23790b3010630f468f80351fb22f846a38d091a560d9c55a8b5916b61b3c1c3865300d5020e26785a505ce212c0268cc5072a117c49c8d0f192a308c5c280351fb22f8468b8cf909f610045ea86710cf21b14368864d061a0d0c52f806b0796020c08790e101622ad249cc4bb05ce3f3c39587350d8a19ec55a836709762f8460e80351c69212e2678a6b198a0b9c235846f175a3f645f090b317722ebc5d38bab0a760d9c2008b5a8db70b9c178800d060a2d4419a8177807624fa006c2e705c60e540bb8619001a31941d58c0119da068c2608c6310962a7449c85a504da3af4623854d16d6314c5af8fe518e619c436d872296d70eac6768c63153a24e430e860b08d62f848af8c5b18be15046348c73080214ec527493998ea0edc1da8c53127231a254ec61d0c16317c2a08c730a762912425c84b18ea08e4627484b82ee18642d28c4b04da08a454e46cd8af22782006c2e70d9a0034629846d08de0eac6768be118c6316c1e3884b161500361738395097e2d7c1d58c010346346c17183c7075e0bdc35c86c50dce003439185450a9a31d45f38c4696bf00e460046cd8d9a0b9c18283e506611b363668c6916a7457c49c46cd8d9a316c173846908de31cc8598c5f14c711cc29d836716bd212e1b38c5e8d9b0b9c18283e517c20cc22b7c39509e510fe19a83fc87271b3433c42e785ce11b42378bc285cf0eac1738ced186d0b9e2b78b97006a13040d1839505ce0e4c21f85451096298c391867116e23f92531c4f917ca298a425c46d08de41941c9843f0a8a0b9c26081a3072a31cc36d87230e562d4a36dc4f909f62f9462d439385ce0e4c1d5804108d211b4235846f1746212c2678be11fb23f0c8598b6b20ca0ca462d8c6918be1b6c200847316d12dae2358cf116da336c66f84010a762daa5d1c3930ade2e5c260839508da11bc3ac86bb1f962d4c8328cf11f8a337a5a9c4c1072a31cc7e28c5e909711b4237884a872713042b78b97072a11b42378ba320ca0e4c6588cf11a86337a1c9c3ab19da30dc237846d09822e8c8328bd705ce068c1ca82f117c22db46788cdb2166100466f84fb16a63f141c9849a97af10fc1da83b719ca24e46584ba3875633b461b8c57174610fc1d883b70db6314c1948b5097470eac6768c37008215bc5cb83951746314c6398d4318bd2e8e62b84cf1fb23f0c6348329075a1b6a5b6ccb122be339252ec03517a923f648088fd07ce23ea2b7c56f075611bc236906518be24c4629893b0db629742538ced186e300463983af17ca00e429d8c0718b5298e66d84fb19e129765b6856e927f01545f5456f98ae2f5c1d5439589a6136c26c856f072a2e5c5b68bf11746298c1168c9e872b136c26c839518ae2e8c531856f17e208b46a8439589b613645d18a6314ba0e541f280650ade1234236846f20ca2fc411883ab087e321489f893e990b01042678d0097470eac06c804119ea15ba52ec56f09b2136c52e843f17e22dc611c8d5494c711b42378c8494bb136426d86db0b4a136426d856f02ee11b430c846f1922297421f83ab17e208a4531906504da2a7675e8c4694c715bc26c8bf10466327a52ec56f046e2fc22b7c4d909b6134c52e86db0ade24fc5318c57153a2e5c5f8803516a23a1c64b4a9d865e15ae01f856a94c711b42378329063d15be26c84db14ba1b6c53183ab17e233b42d28039186e10fc1db848d092a15ba52ec61907ca182c2d4839508d211b45b88a5d15420fac54e4a5d96e229748298bf109b613645cb84cf07ca123426980351fca19e43268ba307560114680505389b2136c4988c57075641ac829809f00f52dc6531824316e142ce30e860b0a81297649f8395091a29745f850278486404e0a7807a872b136426d9013087e33141ca8c37075e24fa809c4d909b60ec48098c36872b136426d8cc5186e0eb48af8394a02733b41d54c85990a41946234a6394c6338630c860b0b6130de236846f18c641946704a6394c62dc25d1d013008e01b25cbc46d08de2e8c8328b9694c713645f8846908da30dc1fe8c971d0e00e401a893f0652298c5d14e8789b212347f286790ce61b047e584f70a763a1c49f832919bd3a1e24682f49aab327c6a8c46d08de41946274c9188da11bc64890651895346e6768c6298d708f47e346478c8e01b2633c23d17fb03645fbc04101e52fc6236846f17e12fae066807097cf184c0b882a302f52f6e260917097af033482943ab87562fda5e5c25d04392f1e01c8c6a8757004c5df84c108d611bc5e38bcb17fa0eac5eb900b17c20d7c5e88beb0072319a1d5cbbf03462f2c00984c117b62f1c5b88bfd0756) (ReplayFast.packedGroup 6 0x39fa8bec14f22f906d601a81b49f5718e47d54d0f8b86343a648c59919212bee2748afaa34f138425b51a58032008403b4d4392a227fc1538a0a8cbb00f46a14117822e197416951a380aa461a8d0c12d0545467e6ce83b71b2d467627181c88d0f13fc3438712a0db18a4836853ca32f18243089196a337083c825519987d229228cbc5790be146565c48a0a945728ac51a464f89820134327519391ee282c13b89f0a26f282c1e58a32945728cc1c08a2a9a03062c6804e33943a28941c08a269c6344dc5844c43810a310a716ce331c5a0edc7185191884a25628c7cb37166a0e04592500fa01e28ba8c6c24b226a091a8c5c24b04ba09228c4c5f122be17d27ced1711a6a132c2608f9c9cff131425f8e7e9ebf130426384cd1ebd461e2718ffca30b00e45ca518389b62e528c0c3d9084135766ae8d61076e35928bec041217915c62a28570a2f70a9c8ad474b8c521d2a8bbc52b1fda42728bac579074945c6025864e9a6b012c263864f806a193c7f24a9d953a34d401083a88adb15142b640e58abe03928b6c4c71fc9459e30886090be9458e2148b32a2b7046c0e94d358c2e138469a9092a2a3187c30e81529c1b38341db8dea83ff047421481fea27f18ac16c4bc7899a2f1a89bc381160144d606c80eea0eb18a483a512b82fe04e2894c5790b55231e17582e90665199e33382a9056a2622333cadb054e270a2f4c5b90236199c2f4487190e2231a88cc76f0c89445621b813a90e321c443982af1169266615582ad133144067fa9100a22700ec054487185520ad44385103832211f2072c0e50751414e1079053054132166428514a20300ec03950ff8c2218242f850e9803600a405450d7802a45f268fc6110c2e347a55ec2ab1579434601c8de8a193265c56282af15f93b46768822d1cf142fe7278ebf04623cc285ec0db01dd42d61548980a167138419350a98aaa087a84ec0b706f142660c881850316238a849c4e1063d420e24e90829a5734bc695498b854a0ac4159898a9d3305fc5dc42d589b63a62037c4c700dd050615882d521ca0502841c49f0a6941c62628498a0d314041aa50678112021c0be43cd879a222a82cc05b0645414e0b5826aa073009c07740f188520474078500580a6042a784c6251e11400e06c915085ab060c15882d482b3062415a84370e921abc359865b0cca05627e7c16507bd3f161358269020a3ff2708c625086a38421c9c393229d344e21b8d129f570fec8984f0983160fb421890989d0f06ac0d682689c2305fc23c87190e2e196c330815982b204526f7c43717732ee4157811b2211177629785dc9aab08541504113886611dc83381129aa338441d78dee9a87187c30e8fa701dd312e07d818b04ea312a69ec04101dd34d61ef83db020e0c8a697c2ef05d60f6a695cfaf07c1349e061817c997f0f8465f83da9a4740ec2104d1f884205ac1f14d1b831603ec6804d138bce199e333813a9a1f112c84d4d09804e00840614d01a0d211da67ec10904dd2dc60ce90f0879b11c45b840ff81fe0f3266dc6090c2e336a67dc6090c2e0a1c2d54cf9850a16aa67ac18b030e2252678c05706f133860b1841c99bf0e441e64cdb87f616a2662c435056a1ada65fc1030751327e07d8114992f3e9c085406f806a01ba2eac5d50e493256098812907513246084826c99130fdc2d841bd837a19c2642c16507c131d638386ac82a7449c1d4413f827e054c0a0415982b204ea639c897111a31a61c0889498cb240c50b827713ed318e1b082fe98bf1dbc1374c5b920629141f68a5298af111c2f74afb80c23ff2131c05d04c52bc6578838315f50c9602f83d50649314e2d284d0989f0154029826e84c7098c0e64c478322311a625d06908f91ade82c8fbf0d6d311e31690d10d6d126601b806b09321c7a45bc4a1093a097445b8021044517e60d585f8986f12fc8814c07898e45ea15cc54d057130060c590028ed313143b44939831a24e25f8c4bb1f8911b60c7846c8b670b2c2d94be78486451a5f2c4bb1f9d2f5e2628fd68cfb12ec33e4bc3831e42a25e0c42d20e1209e266882697730abc89b4bad8b8a44d25d5c19721052e8e0c1909c972f06148644b85888e424a5bdc44921791c4e0d387128d6f18b435b483388d63eaa413c03905e91efe4198b7b104e0a9c3df4b7b85520ad43d34833903220cc15787a896e328ac1c18a3296db102c1ab4b6b884a43fa5b3c03d099e0cac7e14b5f8b32444a5adc47b222a0daa5abc12708392d4602f8320962314041ac4a9d89c20c8a531c05b02f925c66dd822d1b3124e616990050a91212e2ac82208f2f11bc05b817c8f2b06ac17584e91ffd1d6e3ca8797096d1bae38686ea8eb30e442168e0c8ddb0a9415389748db70a9415389708bbb14ac25b448788820d1c886848902c6059c20f86110cfd11b605683870cae40721e5c62d0eb50f1e0ce863f090d023e047841306ad0e9631785a8840706547fc41ff830a04ea058c7210d6a3c22041c3a509422f02006c00d198a020c173915f0161043e267915881632f8430e860b08da11bc2a080b11a2e349c67f8d470a760d9c1e38b5681631874305854108d211bc0588d2b021e33ec5318d0e821f11b41e383ad08022d9c29d8cf8816302c430e860b0a8211a42358d2f1a1e14ec2398b7a816311b423583c7075a)))) (q (q (ReplayFast.packedGroup 6 0x2cf459d84130822102c1a281b708760c0c22f848108fe0bf463e837106de2e2c192916102fa2e0c37d803716fd2e2e22f84e51716188263ec45f171646ea1a2c345170f118c23083f716c30fe458e434587ee0d1237dc4c90dd62e1a1a2c303036e1bec2058345076e34a21a2c3030df60d14205846708c211042238347169e2d841db8d2d0bc2329237dc30308ce118437d835b0882111c1a38cd118fe2d8261dc01b005a03ba388c01720711bee21d81b7199612f682f8bee868b118459a41b786060d1425e81b6871707b457d4345860630ec1a28cd107160efc1db8f9c871712f4668838b1a76119423082f30d721b1437386df072e33bc69683cf0df6352c2208b648df7118c2328b62868b1bec69d8c3b0876010c1ae8fc31a0e0ca467786df0d921b541a246fb98760c0c37d83bb06c2351237dcc3b0e221bec368835d1a0e0d161a28c7c995b05ac1ef4c998c72120a645c03f1fa931861dd8be2987730ec21d905f17e930ee6688303097a31843758039187531866968c6118e3355c6a24c61897a0e2c2318423077e0bcc69f8d53073e2cca1a2c46708c6021427f834496b3119c231846508c22dcc1878b5898b318cc898443d8c66120a21dc4d109720c0c21e81b708753146233846117f60e2437086d2976f149c5e24ab98b1a16a2381c7010e6110ee61d84a109721c0c69d843b15711c0e02190f30df61c0c38086c50cf61cc436f8cef17ea2edc01a8c5118c213cc6458c9909b63b1412e8c70976f2edc5c6c0cd19e52ae661d8b8d15722fd25c6cc3b09720cbc1948bb719de00d436f8c590d9d2ae602190b706c235146708bb708ca42f40778d2d01b20ed455c8c8a8dff0084077443b98762e34250845f026a1bfc69d91411a8a10ec5fa8143029232b411c81b5176e033419791008e1b0cbc03c46ff826a43cc37f870d1a9e35148a0c14f17e9353e23184611a9d43ce38883bb07623e766a28d2d1aaf45f45fa471188ca11841f7443b88c6118433886790d8a1c4436f843b19de0eec1da8bf51a7631246964d4f877610ea580c46708c22c02685c03f19e70cac86741b788ce118429d83890dc21b9439c8733036d329e19582fe887b13446a784b9060610f41b0835d1a82340c2ef8d5698f71cdc7eb443d9a9e12e41818cf3026a31ec21e8d4098f7118c2308d0b194e17845a18445168d10f623184610bbe10f4387873d0a2613f463d4cf389a2010c61a8d4f093a0c0c233846319e601f40458d0309f60d143688737202e329a679cd4f08ce119405480c503da03346538bb3047240647ce867118da1b147fe8afb008e33ca80fc53b19953f0600b80709aaf2fec27d8fc09aa71ae435d86c50dc21b7c5dd8d451a5a33bc1df8d3b079e0e8c6a5c46708ca34fc1b1834716952eee2338461177534fe2328b308717119423083bd07160bca699c0411a6203ba685c46308c2112c2288b408e3f102c681871f0d721b445fd8d4e9883118c2308c4099e70c2467446eb876e0bdc80f839788c611942a283968873118c2328545076a10e4375839699c34694077443988c611842ef83b50871335e02b9140993b022c0184c7f8bc23272620c5df08712fee233846309f60cfa36fc46708ca45921c5c6bf0e020fba181cbfb1aa60c0c685838b0dbe119c2308d57177714ec1c4438b88ce118c368833f09f6355a181c38b19ae01145dd8d57060612e46208d530e7214ec0d98c7e97770e2c66b804505d2119c23184611a96355c8f191af1faa12842528d530a760e2436f86c5177634fc6708b33205e0eb46994bbb88ca0cbc1948bbb229e33ca670cd4b08ce118469f8ce1166a2cac5a283ad21e60d3c69980db0061479631c908e99c3120c89c84850c0a42f467051e387160d7466b51e18c7a120a580cb0916022c1c8efc63d1f993106233846123bd0e2e620838b1776209c361867b14ba354a1c5c03d1882119c23088270d721aec36286e107160314038846708ca011c02b830919e5474e233846123a5477e37083890a76354a036c0351c6a19e4326804b00d9114e22985f6868713ec1a1472d806a02a4062872c99c719ec52e46878c5211ea286c5e109861432290c0b50a4106be12781af092219c424b8ce2834f069c34348c991922c1c1c18b00a3bb15cc2bb85dca3b70b342c78620a3b301842748322a3af16541f051098ab20872862c11b221243128eac55b0aae18828e9c82707121b8c35e51d18aa2153c31051cf81d203ac05c51cd8542039c2e785c9074540ce05a9032a39704ec33086ad05a516262c58589096d472631d8287040514f628d83850a7941ce0c69072a38f16348e2c30f1f9205cc1be5073a0e603228e1c5c30b7e183c1fc83a50aee32fc18a8ffea38318a40c7838708f946fe2c683e0a37b18e41fd8482a3770c7c84991b989ca18828dbc1ab03d12a161c28a84a36b12747e151ab855a0acc56050db831a0b5a290c52121b646ac0f151b3a0e6031a8d8c553074501d603a805100ae0df28d7c04505fd317e0848b5f01ee2bec62f51ad8af217da8d5c6dd0d1900360068012a34f18e428a4fdd8c523f72579c2a912952afe17591a693fb27f44a782a7141126464c88abf055e2bca864c94d14320abc4fd46678cce432257fc6290c4a2bfa8d4ca4d14aa10bc4ad51918866464256ecb2315ba0ad44cd4e7f899a) (q (ReplayFast.packedGroup 6 0xc1e2e386210cfe16441a684b680670c240198ab9060d0d263048607238900ce31c8032860f00cc31c803306920c24241844108ca2cc401983090692120c220900d09160c1c0ae815708ca2b944d182b51746439488a430780660c241a4848308861104181c465167d06de2438d3e80670c240db8303060e1414264803308ca11841a7834b09920c2423284610c910d2e2648349061210ec232846105de0e7c264803308ca11841a74307899200cc1a4830908761194230834b060e0d3c174846508c20e7e5b2839f109a0f72183c309099200cc0db834b06060c1c1e9464987b62d921e9c46508c20ce41a7c30f16c90c1e23384650656447c6748d29072e1ba436383070e76134c8508c6c86971924181843b06120d24264834f006606dc5f786cb05d21194230804501b63f541e98d07061e0c4c42880310b8e0d2a1e9c04507a5192618181b70c920c240db8d368d970d1c7ea804518c22fa42058be307622f7a1a7c2e9099200cc1a483090876119423084a9095a0c4429783dd069e0dda264c46708c210ec0db830909922d3c1818d3707763f646a04649876234a2095c12b0061132618484c9067600ca264c303087606dc18483490992119c2308b4f0a0b1b2c69b44c988ce118401f8d37169e3f541dd83b11a822fbc69483d3889242f2019c46108ce2c341a483090876118401982ef07a60e7c41d85dd07ba0c642e384b7069a14121eec5dd06ee0df41a6817323ae12da1e9c46508c22c6a1a7c347167900ce2328461006606dc21d830307a62d92019c34906120f6c0198617063718441b7913d07bd00ce1a483dd02e619fc1a7810306120f6c18d82eb036e10ec1818d2907a60e5c32486bf0df606dc1818461199620ec26482f7006600c237dc34705f90f7618483d687b70f741ed81730c2e0df21a4c6fb06920c24231846108ca2dcc2c683db16b22c7237dc30908c6119437d89b910b22dda594d1a70b1a3f3a4dcc58d06120d241ef8165234d1bee18483490c66120c28a844d02ca1bec1ebc58d07bd0d26184846308ca0d241eb89b916ee18cc2418af7889a2cea4dcc30906920f5c42cc6390dd7122c232846315ee40344dc82b50dd619843568ba28dd7118c232815d02ae44545b143d786120d24375848b08ce118c0ae815710b20c3c1eb8aed16522d748d386392276065c2418271135a108c15a91ca9653118c23386eb06120d2442c830f0c66120c566c44d165121668d38165237d20fe233846316511c7e01e90bc8dd70c24375846308ca2ae458c46eb8c720d22365c3bd199511fe30485a8869311842318a4c864b0d2425b430988c61194230832506122d845b943d39a520edc3654309861206dc1818b5507a611fc566837706f218440b6842088ff2d54184871f06ee0c245aa871f1a0e0bbc192843b08c211fc22386eb073e21042ee471f87a631fc0db830306520cb46658bb309920efc38f8d408dd71194230883f1a0d11fe1e98b5518fe0c9418481b70606119423083f916f215a42b38aa708fe0ca46658b8b077e350223fc52706f6427467d81f687a72d5419283090876119423083d316fe0bbc68f847f16f22164652447f96aa0c2419283d316fe347c177843b08c21bac683844708fe20ec65246eb864a2dfc63f81b708760c0c2328461079e2cf422386ea9a3f1194230867f06ee05b41e78b79170a2cf25bfcb5506120c941e98cf308c22c8c2238b06907f111c59e43d3864a0ff41848d1f08760c945aa8461107e0bac1e9883b16fd0f4e1848b551a3e20fc1e982eb19de31fc192843b02ae11843088ba11076266c56385dd0ac207e46f74d1f88760c241928b5508c20bbc1fe83cf073e0ddc41d85dc9a0f0ddc1bc8611220933ce20c841b0c22442a5aac46708c20c942328b5507f22c32677c131215931fe21d8309064a31fc6778461162933be233846308c22d3c4268b69109e0c3c5bf8d1f194b0e7c2ee4c7f864a11942308b64864b119c23283f7064a31fc5a58487166131fe1fd81b708760c0c63f84810dd531fe31c848907f60c9422083f7160b11945824c7d8cf645b2192c3f706492ee61438ff8971706dc181832d159a332c38f8bb296ff0ddc33f83cf063205b42e38420907f347c1bb45c78b8e172c25b44bd8a4e19fa184cb7f07ee20fc18481b7060611846a084bd19960efc59a44bd836e20fc21d84bc9707132c1da85e3047215c25bfc83f08ca118459e883f1a7e0fec18481b708761bac181483f88ca1184233883f068e2dfc5aa83fb16152dfe41f8347061206dc21d830307ee0fe423384610dd62d3a593c0b706f920fe1848325036e10ec181846308c20fe41fb8b690dd735041df86cb99962fbc1a2c0451f850c96231846108ca1b2a184c46308ca11841a28309064a1b2e5b983fb16310c96233846508c211041a38b5486130c94181843b036e20fc2058acd08ce11946748d290d960cbc66584c9076e1bac1cb800106111b2e56684bd06690c263658308959b0ca41968bb3199634a401b84c90dd520fe1a286fb88c6119459d4325868a118c232847f064a2cea23fc4650827118459e43258822102c1928345084610ec181847f08861114176846708be1194593883f16622cfc4d1834d0ad22a4c2c484130bba0df40bc86208827055c232856103f208545dc8acc864b0d14231846508c2) (ReplayFast.packedGroup 6 0x11ea4cfc59919f91a8e15681fb1dfe1a8c887499b809645aa22fc45f20c91046281841106ad2666267857c92ff102c1d44965846208e46d949319bc608b46de48cf830644fc3598659031a438a42cc2a7210d20fe88c8fe69077127c257857c906b457c0a8476592ca262c4cc897e8e77185430685f48e0f0d8482f46fb818a07da37bc0af070a1acc32c80c68de7156411146eb83ca3ff2374d11b054217242be4669858a03ec33446cb88f20f0c37987168d8f189c08e842f03a519fe1fd848a8c9317246aa45ff87ca122a2fdc5c5204917b624e84a90af9172e31d8202869b18ec1a64153818247540a94591850a153e2c785b08a0b039432244c9865e43da248c4c10361123e64b817c88bf03dc773421b832e469a106c58f04d506be64d8c77035e0a3410641af835e083610d8c80835f13241128c11035206bc1068c8f049e06c42478490841b06bc2648c11059e0b24106873708be00d40408b9d019a090c66781f719aa13f429b850c88bf13241128c1106023f92106c4c9044a3044348845f091e125c7f28005041906be2648225182206a43388691035e141464741af849e06bc00282068a0b19c4282845f8d223f44264822503b20204007824308be0832282c4fd199d13262648c11119e13240d482cd228e323c12789d489930b2c16691491901117e2a38cd48893354470b443b83120634433441793422ce421a8b34800330c400984c10002345c29d8d4680032f1c6638be119fe0e54278872b0e6a1b1433d8e3514ba00045d7893119ca1c241b38d168827007c7e0440d870e28ea202c4cb229a15c21f0cdbd076e36e21eec35d008602a21edc4c114ba434c7f541bd837a38d21e9d1c11f7e44fa18dc42516d643bc2de41b7824e065c222815082f3446c0928bfd02a10576216840482af02b4870412f8e0e1bda019c033036e05e4233846507f60fdc5854033836e122c0bc80330ac617fc233846302ba055c2fd812f15da0f4c1ed8b5d169a0f74227831b13590f760bc883e87b706dc0bc846708c62b321e9cc99036d0e7e2229138825f06dc09786330886120a097c5fb02ae057423385ff006605e40db91a70916158c31c8483088204bc5708b2f06362c92097c1b7032e05e4233899e825704bc095434f807632720dbc17908ce118451d4179869e05e41e98349036e1184583834f02f20f4c1a481b7073e18140198461221a2dec2f6863b162a2c8c23081b7069e05e41e9834913360d3c0bc83d3069206dc01985630bfe05740ab85fb08c22b7468943d3836e0e7c0bc86050066158c2ff815d02ae17ec232846107a644345bd85ed13762de45b2863b06362be21e9c465036e104a1cfc1790c7205e41cf86090066118c23085a1238e2c721cfc46308ca118431c8b72869f05e42d08032836f18e40bcc46102f206dc521434d850a080a0dbc1b707ee14540b28167211605e42318b13090e2c0a0dbc17908c611945b18179036d0c1e09883038b9e0a8216bc7650d6a0b5a0bcc30302f211942308a48860705e42318465060e0fec2458483201a0c0c3758af716ed050613c8140860705e42438443060605e401985ff02ba055c2fd84651346158c68982b5055e30ac561430782f20c1c2438b0486370ad4689430782f2118c2328b1882f30c1c0b3817302f20c6c2318461163a0d2e2c683f91f910c961988c8b067105e6183816702f20c6e1fb851482f30c6c18383250b1a05e40b9845f0c420d2c1878461160d0d2e1f1841706ed0c9618d834706ee0c6418782eb060e05b45c2817908be00cc8e881730bfe05740ab85fb08c2163477886210b960c941a583df081a0d8a1a5c30f090e0d1c2b183cf19e611241a6431b860e05cc0b680330ac617fc0ae81570bf6118430b86110a5e14ac1ba83e107c60bbc2a983f907ee2c1c41d8b7b170a12dc4cd8b230af6344c15b8a8a860f0c1c1fc834b063611841cf834f0cfd0e7e18d8611060e0d2c1cf83cf06de33bc6798ba105d600cc2b185ff02ba055c2fd846107a6111c1a6cb2313360d3456343d39082477422e439f88c20de41a7c347160d0d3621b82af220e44521a5c3f7060d0c962678fc3003612da18dcb87060d0c260a280ee860f00cc2318461060e0c6c30b83090aa60f6c1ef830f02ca145458e43098c2e14ac0198cbf061e0dbc18484cf1f86006c55f43098a4e118c184834f203e2c7a18dc3070066118c22f84610cfe0df41a5830f06320c6c1848541163a118c58f853b17de40bc594431b85da133c7e182fd00360c92184ccd11a760ebc5fa902f1a590c1e184867f06fa0d1c187831b060d0d2e8e88553073d0c1e1be8319061e19fc1a6834705da00cc22f8461069620d425b8307073f153c0ba83de86970bb42a9840b096e120c420431b80661184267854106360d2c665853b1642120c2058b28869700cc267831b08c22c04583853b090634dc20583af1a510c6e6688d3b075e0ee4696840b1a890c26019846106360c24267834b068e102c1b7848306622c1a184c0330636154c30b8d2f0a5614bc18484b6869700cc267834b069e32cc665853b18a10d3e1a78bfb1a06306c29d91d2869f1b4435c86d30dc22eec4138c34869700cc2678cd11a760ee4638431b8c2e0c6c1ed43098c221184184816b02ca1454420834723020de2184c61708c23f2441a84871075))) (q (ReplayFast.packedGroup 6 0x1f3a256c4ad0fdd095614882538526094c12a8fee8f1b02bc8394789886620b23c3c7b9054e208a3bfc7850f060a9c3ba47778efe21543bb87b88eff1dfc3da84250f611dfe214843310911dde216884c895b1f040f684ac8b7b063489f44ad8c7212b225ac1ad053a0a7c0b68611236d12b63e087df0fb216f41fd8269096a00b401184ad0906145419c844102ca059c19383a9236e185c1ef47598c7212222dec023003601c2134c0c10a6646da097c12f0b79099e14281ad035609a41338607096504e609881388a5b14b40f4447d83160fb423e42e985d216bc2c7828884070a0410142a18c1e181c3c482a0841306fc24a82088d3b13348b845a1803a18dc6d245878b36168431044ab829e022c853447f95420e1c45343d38c2e11fa1dec58b09d50ee615989a8866700dc3b4431b877a0ec47aa430387760ee41d68f5685df10b421b843316f904e60d6830281ff108420d85c308b903d607a82b3056226da07acaa5056a25ba012ca4312aa283c6628a46803b1f7407a80250faa064400e8b8701ea00943ea813905de0e0441e40f5866603d41fd87f2804b07c4012401d827200741998b8907a603fa177c01d066602c2175d07f08ed0ba631b85a8816318b405841398fee07d401287dc81ff108c3c3402f8b0e03fa012c2e905d6412419a401d8f1a04e400e8fab0fb9007600e813909561e4200ec02f003a231c17582ef0c8a0ff200ec025003a01dc017c1391f5600bc0f887d50fa21f9c3f99001013a1e8209cd0490272231a176c62f225104e63ee83fb07f200bc138833305de04e417687d50fa21fa43f387f320020c6c3d087ed167a20cc21187ff0ff50bb6168863b16e60bb2259c1651ff104e613884ab16e61f542e58138895709dc3e64139805e1f741fd83f90eee1e643e8877f0fd21f9c3f987c30f42119407e80ad023610cc320865f0271128e34e8672805f00bc13b87cd005e09e413887c91652083c0ccc16b053900be1388b730faa18ec7fc8199094600bc3bf80ad0f85128e31d82ed9ff205948308478805f09c45b987d50f7618ec101802f20521ecc3fe881501f61fcc17782ed19de1fec19988430fd911e62c7826c839f189423c402f84e21eec3ea82ef05da33bc01782e9003a03bc0e7822520521edc22c8deb1c362f6c6cd41cf84e20bbc17581cf0c8a00bc00e80ef0f761f5417782ed19de40a422c8758839f12cc13887bb094615f4017801d01de2dcc01282e909560bbc10f81cf1b421e9412783e11b691e96259802f04e21eec251857d003a03bc40b87a5100215a415b8de28f771f5431d8b73066612cc01785c51ff2058c0b282a101ea41842f8859b0af230ba3dbc7bb084a10cc3db47bb8f7610b442b47ff8552413207fc39101fd02c605891028f330b0c16387fe8eef05fc0c387768f270abc82e479183e21f523adc3ad1bcd12c615a86c6866712c43c984b106661e441f4883686670f9419944b187ca2d84258885307ca20e4199cfab066512c642384b3094612c4255875a8f271e644278b2f0f251e661f383e90f311d6e1f6875a900f439c86d433385d20bac8248332900b060c08e813a8bcf16dc31385e682e305c431047e384e21eb62c782688f47049414e439d88ca118c1ce476584723862224c765131503d63f180f5005e00740798dda81eb2ecc3f18bbb0f5a1124116881d104e1af47f887a3047212cc01784a3003a03d42be8e188f4700bc00e82ed0ba603d46fc8bd71c2d112601782e9003a0bbc40387a316c6203440480f521a211242638b611fca202c33c83910d82209c7a947a38f460bb41778813055e0ad440287d519de2ebe24584589087189407847ad8fc61eb440382e905da0d8a3d6cbbb0f5a02845d7481d85d200747648fb91bd11eb63d682b705560ac4421881d0bf61f525ddc8c7013a41223f1c7e3044a45cc5d9c2eb1cd20bb47368e7106ce2ebc5c3883d814220f25d7d049118d1f8e463904905d20bb47a282eb1e822e1c3f183671e912e7601a84c71fc638d2463c8c70fb92e2e30785f08ffb0b1416387fc96c7111c5b14b8785d60bb484e4b7f815a031e0c780c68caf063c32b847a92cb10d40c2862507ce2f048778478926325944984b7b87d642ea3c4c1631ff11e1e3c4878696f30fec1e34789886610943bb8b3d0f112dde0ca82de96e707ac3ea4b6b850e40a25b1c2ed05de2f725b0c58d1a5d2d762b48d1296ab0fec5664b4d82d605940a84b3f9f1a3d641db8f94967b049c8884b3b8a4e0dda32ad12f0caa24f2597c3eb165e16344234b2f87ca0fac697884686ff03041bf4b29841e0832591c2391c751d6617787e70fd21fb43ac87a08243048407481509633156c1d14a77963228ca3b2c2b50ec9262e3b2898b14ed2c8621b89a6963f3bf473c82331e612c7658e823912612c766ce822f1b192c6e8c891a8963325446628a36962b18bc1fe85b093db09e413a89ec962710c451b4b0d998a21aa585d0671a4d2c162a9857c960708dc1198f38960318bc2d8445f86f6117a57cc14f227128f651e838314a52bde08183d695db185c30485b095cb3d7c73f8e650976398a570c5730aee12da2c8c63b0b211a5631a869495bb12fc26d8c6e959b18cc2268482958f025438841a5851a06940ec4a8b870624d24dcc527216526b631785f10c1e0e924d1c1850852) (q (ReplayFast.packedGroup 6 0xaa435b428185020a84829826b0c0a12ca3cec63b096608323c7c03b21f11e2e2bd8575087516b62c685ac8f13435452e44b5823a12d23c3ce151f4637aa31fc63f211d1e1602f8a628f0718a484440bf817e00c23c0c0a3012a11223bfc553192a40fa3bdc387031e40423bbc38518d10c2e62e830a8eeb170c2f84773907e476464847718c2e18242d546fb846606c227ac0451889123627b848d09e9138627091b8825f04bc017401d803a2b821a7c01d069d171e00e85c6825700740954123803a048a350c01d2385162600e85888cab00748e74643803a42c2301c01d23b9177600e85dc8a63007429845f9803a42aa2f4c01d20ad16ee00e85f88b0b007480a451f803a401a25bc01d1ffd12b600e8fac889300747d74031803a00c221dc01d096d04561f68114805b03f43168b7a803700b400d80f287bb18c42a0431ba17213b208bc189022d05c60b7817082270fb408942d387760c6a14bc2d108910a561418b28852718ec5dc4291832210ea133c08b07b9095e3168afe84ab00cc5ec4253806632ea122c033175108060198d1883f700cc68a41df8066324a0eec0331841074e0198d1c83a300cc67b41bb806634320d0c0331a4106760198cdc830700cc68840b9803a076c13480b882ab0abc2f4411382fe044a0a0d177164d04ee0bf9114827306240a04029856e3842004c7df014e1e74014877b03ea07c400481ad0272412c0aa87cf0fa61fd40c188590d66199408d863320ee108c09d415583e204e40d6904b0f9e0a9c3e94029818a00a40048139033a43c48744029818a00a409c80090c6643a4226813d8bea18442a041378c66432a08fc033190d00260d681392096002409b811f104612b43dc411f82aa04dc08f8009035a04e482588250f7a0aac09e4155826e07c400481ad0272412c134815508da1e0c3ba82ab048a1e020aac1370272108c3bb9024826f04dc00487a9035a04e4825882f023e20c4134882901421dfc3c4846c826f06b409c904b00121e1c08f82690f3a0a9c1588825100604dc3bf846d084646b209bc1ad0272412c050881a823f00240d681392096099c3ce82a70f9d00a613481db0df5002608f87cb035a04e482587cf0caa04e42e98269035a06840d581d103763a04713820103f600a428f8e95098e144c321874100124512014c1ad035606ec74081fb0caa0a4c148826903a21fbc0e98461058e04dc01481e30d1a07740b0815501f607cc3c741dd8d1a1a2c0b082570c0500a60d582690caa02d471381390ba600a474a84c70a261cdc3a086d10cf6310c15f8fe51d1a3a2401a83dd019a35aa09bc1ad035606ec74082010caa0a4c148826903a21fbc23082c70c5a420435986ab0cca1c942c28e950356389c26387ef03a604e42e981a10c8604dc3b841bb8caa09a40e887ef03a6118409c85d3058e06b40d081df03ba06ec1298e3704aa1f4c31690810d560a5c08d82950ee21c947618583098e190a14bd0810d561a8413481bb052e16ec0d68e370272174c0d08ec3098e1dcc321425583a611840f881f30fea1dec314838704a9094e13481dd03be1184163829103f6094c316815504cf07cc3e941d38322063c0c287a903e21dd20aac62d0c5220c409ec2451021047e133811f105e1ee442081ad0356267c4288465030604e48258823023609a4050878b015a04f435987e305a504f609c8269058e06b40d5866502c204f407c87b6823f099c0d681392096055408c81d30f0a028484086b30cb21e943d38775023e44bc3da8b850f5d1e9608c81ad0272412c08d811d0f0620848978b85103d1e160d681392096206c08d87aa83a7206408d87a882ab099c13481d3015a05543c281f50f61055613481d3015a099c0aa877503ea1eca0aac1d321021acc3328155026d074e13381ad0272412c3dd87a7103218b440d87a503a618c43df47bb84ce1eea3dfc139084617d43bbc5c30eed1eee3e9862d21321e74230813904d20b1c0d681ab21021acc0b080f922f61ede137842321b9195632a81f30caa04e4134879d0fde1fd40f886290ef60e1c810868d0e3a40744d184230fd61e662e19024895b0aac25646558f3220bc32a87b18f4a20a232ac13904d218c40fa87850caa3f3441547998f3206b409c904b04d21ec415387b90f6e18c40fa877f0caa3f343d747b78f321ec415387b38f4a1eaa3d8c7990fde064484086b30cca1e7408d81368f3306b409c904b10461e6413481db03ee06b409c904b04d21e0c31886551f9a207a3ccc1ad0272412c0fa87a5103512d6217911685330a5c25a82988f2300cc65141398f321fe409c87908f4b09a40ed8ce68f231e4409a87bf0f9e1e443e987a5086e1f923d2c62722b504e609c87f88d8f07147e88c7a827306b414e81250f221b1c09c47a18a9a332415c46c78fa60ad43ce41398f2206b414e812502721f4c3f586c70f391e460f881f30f221fbc3bd87f50ff21e843e787990f470abc21a811b20b51e861c38269035a1e8c8118b970f391e4624583fb0fb113765e38f14896b074426e44ad901e09168e481ad050e30ec12242c5850606b40d587ac84d31f0413481ed0ef5095616281ad03563afc75482551d1d09a613487c103d61f4a134c4ad031e1f041348791096a420437b87e0896b12d415387998f3a029c3ef479183de1fd225ac7c1096a) (ReplayFast.packedGroup 6 0x207e40f8dc69387279c13c8900937f09ac74384ac896712cc4ed49bd95ea0adc4c949b792b629544808e991405190e7438642923b29841398279123926ce070817c9353253c51482b51411268e31b85aa932f27741598a36931326cc4d44817902e2412425c84b13451bb64c486ed15020aac56246ed8dda0ac453a4989932e1bb44c449b3a1920ad41538a069353257c579894c934f084c14e49a5842a0a7a4d1ca551202290c50a815912b525c64b88dda934317dc3ba84569263279c52a82b712b51ade4988d7a852f0a5c35b498b88920f7a215c42b056a0a9c564492f88e224ba4a0c96914f20ad4546493b852e4322498cf3b1caa0f6c78d492f882e10c421989a891fb163458046318b860b8209ec6310279231e07480eb0061218e29185251035216601e8ce090af148c292878b0ee10eae0dc81c9043306a41d54215842a086414445c7862a0c5c2e348558256106a247d12d12a9048e091848e90a70a6c070822290a33b646b88e3f0c9e3b8a3eec2a302521f7414f45cf8b9e348a427c2cd095a00c40be80e104dd0cb619683bc8053253c47a8a2913b600a4512484d91ea28a44f78a25143e03ec784484b9202285413b89f490930b9c0774847886610c44af47a78f4e2d0459a842d134d04be8ca89f514862934524812f140521165198951086628b2420c4bf176920f601f8b8c8b2b1654275411781fa045a41cc529234520de53b8a0a90670b2c0be4831801200742f8482f8c6215043089188905b183430f85408737181c1cd482b86ba3fea414c03915b920961738d3c810b13fc042836718f233aa411c04b20e102c650480b114490fae51288f507d62882410c4570eea117240fcd95046e382240eca030b7229522c4c5890b511e3e31d878e838f1f040e345978b2e0b8240dc3d315da1e2c14448198f62221a40bc27713f1205621a896a9027062c4314811803a1dc2273c4e72075203e27083228b2f165c2c9843a8b8f171c20fc12b083d203628182e0901716742d182e09013167c2d382e09007455439743d5866a0f5419d48018ffa183c17647ff8b8a1ff62bc87fb8c5e17c23fcc16d0fef059c0a847f58c1e18142d547f3829a051c0be447f88fe2a8a3f7c4db1d151fb672683671c951fae06c80308fd3033c065817c8fcf014467847e5899e2c123f1c44907c51f862f285e31f150d0e36886e70686003c1cc47dd8aae087a3ecc50306b11f5674e8e8f0bca3a6a3e9cef71dba179477d47d19cee39cc2f28e4e8f9f22241c18a1c8f9b171c20f47cb9b8e08a46db412d825a04a401847c99262364203acb2700e90a0610782808f8702e40f447c180ba01640be47bf82da402475c852b06f91ef61c088668f770d9c1c447b5804e03ca3d2c7a50f6a384c1df8de68f6b0ecc1da8df08f4b383470f478f8b1e33e21a9c35506a6140c20e47858b1a0fe42d846f3898e06c2000c0010f091b5e00090f88d7700043c744e1800213822c3c0010b0d19b600091088c430004585448f8002123a30ec00121e9186600086f28c270004425460b8002419a2ddc00123a916ce00091d08b0b00048dd456f8002476a2acc0010b65155e000855889e3000489144e78002449a24cc00121f511be00090d888d700047fa43ab8002139a185c0010b750bce000858485df000477942e780023e9a170c0010c4105f6000817c81db23f40768a4307d62902076c3ed233102ce000814301d9004e31c83f7157100362548557214209ba000c2f3016611ac00682e105ce0bbc0008013075612fc0a78d3d01b2126460e87b5187a3024237854d12760c2c60b44998f760032237c00d0f6a0ebc61642f388de003417984c518790bce006801305e61aec7e5856e88df00343098ab085c70fb4553400d85c6003469242e385c6250417342e385ce1264661893b196232f40598cb505c6003466c87a519a6130c185439583ea2322185c4fb06ce1874305846f002615041ca853b108a19b418586d700160d0224cd07b001b12641778001001a409c5e8400d893202cc65a82e70c32330c49d8cd31962004c00684bb072a32f42798fd319d51266177915f00010b9e173846b85de00045a9861300260e5465e918518450b9e17380b3174e3074177800116a602cc65a84cd006e184c8b740b385de0004235846f01650b9e177800116a6004c1ca87bd1726304c01b82e7097e0bd435c86bb0da23f2c24c838509e11ef63098bdb072a184c5cf81b50ce63f2c5f88cd28933310c60242e7897e0b9c24c47bb8c2645ca3dcc6730f6f3f2c65c47b5985233b45df47b3806a2e5230cc60b0c320f942d847b1870628323d0c91707ce244a171c2e105c632c23c4c4c10f11184e11282ef0002404c1d544b391ea09e45044469851a1e82215c4b313390bbe177842320690bbe30982ef0f6224ba177c46908d60bbc3d984250856270a3d9c46b08d20bbc4df843113791ec6309846908d61ec44d989b48f6311a42358d048c27029c30947af8e363ec4063440188022da2309c4230c26182c2fa846908d61eac5a08b4708562cd23d5c7ab086210945a147a98f522d1c5a0842f134d1ea63d489a9084e26923d5cb39084e2cca3d4c429086a2d0a3d3c7a70866458a3d3c9a5084a2682173c04b009a0b9a3d2c5450a8e33048218c8282a714cc23782cf02a512ce85a898c8543))))) (q (q (q (ReplayFast.packedGroup 6 0x3f923d2c2471732092a3c6c0e906151e1e03086428ecb13f45ce475b869e2aca251c4c7036509fe13f84a31fc91bfe26c87b284db476413643ff8c7a427a192c32507fd199e4f98a0f04e6278230fcaed178913963e78a2484db324418f8b5109ca09b230cc533018207a22e3d0cd0875168604587d88aeb005437f455d82ca0b7a296c0dd044510ae2e3902e87b329dc83243bd84723b721a7c9ed11dd0cc64ed88f504ea27ba192cb031ca608d473e42e981ba0882156c21f1ae62bda14bc42b1411095e53a82a9155903d607a89bd14f900b60168adf056e263210ad11f03ed0036006861f059e03345e281f6810b163c042414b8af22ca43fe41459f461d6c3c341179bd2382c1d98e14810b14c41de400d801a01960668078805b0acc158899c804b2b141568afc801b009400688d303ea00242d2859d0b460cc401f84cf00e215042d088630aaa313a012c0cd001a234c0fb85a50b3a0cc401f84cf00e200942ba85551685009603880550abe02e40048324801b234c13880cd0012104c0a282890b1e2cdc016863705d240b42a08fcd213e0f9419783fb18a620e42f48ca9007601c4256904f134a313c00681f900ca140c30c80a70f4a0092032c03b1952104c03280850152298c3d2898f022d02160538363084600946d08085178e26dc49d8f13052e2062016c145005a0fec5a0402d8296234c06681f7223e05141448b3704e2019465480ed1b3210341ec802c829705140668ca9065e169c1f288d303ee447c1448b370b1e157c209800904e208540a58b110eea0d3c30c80a7189e2c740124215828a0334654832f18a6169c1f288d303ee447c1448b370b1e157c209800904e2019401d817700e202e41928c4f0a5a12a41d3855d042a20c412b80a914c6199a12bcca903ee447c03280a706c6108c20682571bb11b5e11c8e0887b31d947944145828a0334209800911a60fe42c68bcf1a5646fc01f83d88c3300ec2098a6322b9140e2a08fcd20d112be8cf8d92864b14c40f44145819a157c1419005028a0fec8d3816702c618e42af8cdb16520a8c30c8b35049105160a286d682970d5424f85030649051614180cd0abe2cbc257814b019a051411e83a70f1a1e94516478d94c61172257c0cd03ee157c257803f065e0f4c03880b900aa07a2257c3a711a603340a284af03ee447c11e827100ca199e3d2878c895f07dc88f82830abe104c5de8455074e30ac11184af0aba0d542104145819a157c0a283fb0436411c124828307f6469c0b1863919b62ca41518618828b03342af8667119a05148d648cd85062cba333c0cd0cce00fc197807107a601540288bed10e307a40fb46678dae08f433383a70f4a234c053827106620f9401246678dae08f406688d30cce0cbc1ad814b07a60ddc20680ed1c01199e36b823d0506089406688d304e224ac19885a707ca108c004827103de3f3426888cd0b420854053835f0cce36548b989891e25199e5748667171226441c1887092570cc41f281f7223e298c211806508b230ac12b8d9122e6374a12bc66704ae2e244c88a5b10e11b5e066824916f6411a0a5c32f17d905161249047007a052c0a286d6822f2cc4495811715c52cde1fc8b5e937726ec1f488e6964b0fe48df4b1d874e1e92042ce2d233e398472e80851cbd013e362804e95d32ba48b98f0f1e223a240428ea695d3392c7158e27010a39321dec3bd05e5263e5718b3905662a424b5c9b90a810ee61dc8a7b12d60ad454d48d3819a015c01d80708f932c743e443b987722ba415b898e87730ac41dc478d8f1a2c944698385166d2e0631c8ac9091114ae1bc8b270a56023a5bec12b08412a2e3de8387151526ce30d860d0b51117e22f8afa81bb03744d943d987b20f441984b7b8076050c0a486d696db1494275454f8c72153a4bfc2890c72163c2d448ef91de09cc47943bd83860ef2419c4c1170120365b684af12fd140607080dd106608721abc50106ad1e364698b3715c62c94315878c8c6318d431845018a02203246ac88113d20e1c4f348d191a22352588c7d9162215ba596c5dd164d235e5508b8914f9140e28085031011234646888d707062cb2547ca8f15320e0454b4b73845e08e471c402d93c6279c476802d13b12d8e2608bc896c3279c4ef838113d12d7600482f296a715dc17947bd90d21ef443242e387d20b8a5a2d00f14652d0e62782889683336c31c85af165215bc1444b3d9532228c1c38a96966b411c8068e472271165e1668596902f205c50c4b2b93fe282c1548a3691ab2354595838516892cbe83187fc9653183c30285a88ac3185c30885610bb92c1e7188b0696170ecc7c74ad18552280a51eca3d141e311c5214a3d9402283c1548a4693830e1c1c28ad0936326c443e8383138110366398a3d18e61ddc2064b058bba0df257fc61106f92bce51a888b070e28ca0aac17f086e0552570c5d10431157e00c9044822b062c08a400d8abe00323a8c4c70ea12b260218c628f3b0a143ce44ab86be12aa429c55d10a52ae6205835b093e0d5c01384a1075108660dc8218900f060440348cf870a233a558c17f1a252a9e15b8b5c8dd304943744aa3831234e2172c1292399069e17281a68b33166462f4a8d855e431253bc37b15f50f361e68a3294c705340a386ba948308e46e84a21810e030a503c1290545) (q (ReplayFast.packedGroup 6 0x2b441be4afd861e182430b83f519092bd650588f704f22772578c4fd03b11e2e004878a8fc716343f1448f8b9607da23ac475091d2bbe22291328c8f00d432344df80a2030a16ac4df05aa3da2574ca171712294a4d4c62f21fe26a43fd4ae19f562e0256fc3610bed2b662ef8b1694e70c8c1fa8326821729cc701405f80be042a56bc3d109cd137e26c84df1d412af626d81be931b0eb41dd8f7a930316bc580857c9297252c4c682b113012ade00484d10b8d193e3d3864e86430c8418f8015236914162828fe6900712ec29d880317c9193e7c08d891ec6193c7394a978356018401849df899e0d124c6cabd1319205654d8815152d1f2e3e58d9483d32fcc0f48619212524a675b8f331da63e4c73d8f8d08d313f423445d5956e365229cc5390ba9204e14888128e4f0a4439381871185039e0b980e7017523be2178435149920e60bf88ee8843108441c8b7c8e4f0a44409892882af061c0ab40c7831e031a1c0c38115e20e1c3934813831e204a1a9c353083526e644089df0706279a4cfc7c914f5041630b899f04de04144dc47b197121ec24bfc75712fd204600a8021062511d623a881114a92b56294918695870ca41bc49c193822b6253ac60714e9249656b83e9124929ee54b8a9108622a6a4dbcac7136d29be4ad83ed11b1275e31c83fb0b6126c619a8afb005126564eb89eb05522762426c99505562b0a3f5c4c1174916567b18d891ce60f6c7c040b382de02ca184c0d7061105161f281448a5f14bc2ca45598c721562318c2c90c6106b60d687ea853317f414c4331866221324d2c181214517262e489a48167058c0594469845a11a22e7c1310b9d0a6e14d84a1208124ae0538d3c86270c4c56a4875936224ac1c389b110ea24aa070c21f043a038481b425784ae2a422c9c4a90b263f12185c1b903520c2a520ca9b14f60aa4537423594822b7c6c882351b3929066df8a411b1d0ef61de8b1f046a08dc72743bd963e0ef47204adf846608dc6f14a07843e281c10e4a7f87f6086a539ce09076a37fa36dca730db629fa14dcc55024e0a6a56ec3db1f112b6e6c28e6f1ec20f6c7bb4a2f88621b2a4f8cf7d1efe0ed47b946a3946e28c451789f113fe1a8c4ee4ad581760df21c0c38111892b4e2a3823122ae06c2568c1670a292b1658d848e95030ac45404ac182ce12221c0c38111851fde1be87bf0fed2ade6ec822d1b6d211e1c3838315a511d6423848e82471ebc23a40eb81d6048a559c569145125fe1fd897e86070e9c181824894f3025405180308f1b06e40d4878c94db01047d28fb901ae0a724a5ca6d14f20a9c4b447cd854a252a3daca7d15820aac4c9429ba082315425487cc84c31ed407984ad01b209ba0b8c25f04c20a6c0b8817c87030e041c388ba955b3cb46bc8e4f07b63c5a540c2b714311ef64448a27070e2892393c38515dd178e3de8933070a250a29ac51d0e4d10162f18404817f14d417040bb817602fa4c0c2a5130129de7d48b0887931b5c1e4899094eb18242754875870221d22cac3190b2926464c890be8f6b005c3da4535843214d22cbc4cb22ae3f920e5cee70396165a0dec4db03790a6e0be829b05d1298e256826e94c3170c58c4a5b95c23ff24f9ca4712aa0adc4f045bb8f8607da181c5bb20810b4e18182d293df46ac57a82a515a9247603d87c886070c0c4f783bf123927be1818b0b1eb5095e54a8425152d009612b802505660a9456d448f891e290a12bc257150126be52a8ad114290b4e59f82d31eba0ebc7c841fd824e106a0e3c1fd038d26a62e2866c90a70394615876e838f07240e388530431055e1638156932f1694245499196e63b42497c92f132208bc59149919daa08b473e492f9e723b041188e52925726c443d8385135d1406280821e924f447c7738618923b0ed47a946d79bb21b5c6ca4621829a051c31042f585ea143a466c9d7128e0a9c4ec48579c46383c1db8dec905328cc5898a2c902310dc4ad47ad946e254421b8a2c8be324bc5908b468b8f12dc2f8446f88de171a015c51100561bca309c0d90c2515662c68c88827b0fec19d4029827a00a430f83fb0c7a00240f98857096504f6014861f07f6286c014861f07f600a40f990ed0a6e20a44d4844d027900a62ac8637137a11e40b28ff902d632441668029125612ca2acc029137a07cc3ad43d594c224744938275156d00a64de80290b1e1eb431b85ab08f2040449683d502ca3fe440889970b1e0264052864287ab0f542ac48119dae3a146b88ee31c7e136c60a8a5c805300a45e283d58012148c2928810805326f40f985371322265c5e280a70ee223344de8537132207cc0f7863703ea067c4c48bc50c22149c01483d5053e04a485449ed8c6e00242b985770bd2150242bc8570a812736188831907f91fbe26c87ee937b002442b8bc48f9f13f43e742a1912a221c44c82a1110926de0a790a69283221c44a8b0d113100b60168940933b221c43582b511310bd67f982f4932f265c50543d5866a20b40fa892b00020f5431049919dc635c476b8e85131f00dc56e48299c7e3b8c76b88291d0924ae2a08335000226e2477c18110cd23361f2861e90c7468414f8213054600c40b5883982da018a418c1ef15f5031e23b8fb3018e44bc05689cc9033028c04a86428ffb182c05447d98f5a1d6a3e7c4c71fc6) (ReplayFast.packedGroup 6 0x37646c884ed1ab629746f08d910a76131c30a867489db191c6e984ed06c237646ee86471ba614cc1978ddb08e60cac6ea8de10a7613b45f2873306ba1b943dd8dd68a6713b46f086471ba637741ae8dd709f6376432980570bbe14cc4018d0b1ba9194e32391431ba513b63238dd3007e329c6ec8de10a7636442638dd509b2194c27646bd9f76015a329cde10a76364426386150e5d191e6ef8de11bb214ec2628d91104e1af430acff1036636aa306c4c516921c4a29acab50e8914ce6ef8dd91bc214ec0fa834f814228d2166c233044e3632164c91b056a23720d4c2c70a6905be29981f682d30654144412f868a1284624408189b61e22035c0810592307c166812f035205a40b78c3309b601ac61c853b17e21cbc3238c0f18063fc413384fd0a1a20d461f406b8592208c5c881a91866136c0978bff0096307c062806b0ca61cd45f88c38859b08941649147069e302a164c2c9044a20b40978823171e06a480d80c52306353469a8bb085930b2404086150c1a24dc39d42c9905a0b34164914720361d6c04e826519190d3e16682c9069d208e41680cd2035191e0d484db09762fc439a872f0cf63fc40d8867d18310d6e1ad864690430aac45a481389b630da040c12f010120362a98c488fcf033482847dd87f20ce23dcc637213d1c9e05d83788d8f131436346f1908e27020c5c187031621ea091c3870c52048a375c0ed14791a76143800c8a8f3f44348854703490d961b28d948ca312dc2fa464795723f5400b80191019186e26391450de111a62638468811b023405d83548be72bdc07b821e8b27053456b87f2885b00242c94051825e0142189c42d160107a606081e88047008c18945f183362b820e7c431039d016602c86ea825304a44d345c78e4e11c44094261830a20e20e5c00910c502161668084835706ac0e5401b803609821e4c225079111be004846e85970b2c3ee4313802a0c4a295c4cb15a5051600485c6822f051408b416d82da14aa2f7c44d0bed073e0c583ed039d14561da8d60882f366c6ce83b51b2d09961328a1913d60ac44af4073807e0cbc0394365806a357a180c53b17390bb614381f6859f18dc4b540778be2105a02bc0570601013e01a8e3517f219c41c2804e80af0bb41678d65007e388c7128e090a76145403b8dfd1c120d9402b87e7161e37d228ac2ed059e35941ae90f685db388c1678d651b3a0cac6fa8e091c4a0bb46d8439f86ba0e7c8758fd48a1f23441cf900a85db130429d82ed036510767db865113350b3e20e8e23059e382220ece251b621d946ce43659b62389427e83651aca14dc5ce8d9c86cb3674711851500aa369c02b8df5083a011c29b8e25098213bc395872f0d8a3fc4384864b0a1e0d946fe84f9105514560fa85151bea107401f80708a2b07d401d90cf06560c061808df0883b36746f880391c46130429b8b6319710c6e088864686032f1c6ce42ed89b20c6a167c53b1c49091e18c8bce80bb06e40d490d700b201743f941af829e17da0bad0dd22ce0bca097c12f0be604bc0d7882d05da091c0a78174848f0b24167882d03ee04bc06280a1019a01ec11281af03520b2c164869d1a862e6a0bac1a90c2a0b2c30682c920360314066809d0bde26246558823173504be41682cf059207dc28a83e506020bb40ba8615059618340b782cd0c360b24020809d217a44d403d80a1216e20841238329083a09c41f187a7025d145617689b2860318340b485150c1a05a424483fb15910bb63dc892d17ce186c1768225018a06a416582c9013a02844c480cd20d6303c5cd830122e124b604e807a8d771aec3dcc82d20350aee311862b05751db621185e7149d155e1a38cee825b002406e822102e204b486340eb81d621220b8c55702e11da62778d9e8b2704b481b42118422164a196c611065a40c20ebc00b008e075c0ed8ffc8e7f22044f389e908da2712360c62f1341144606285f9008e1d7a17ac4c10f722972159c39b134502ce26282f480a31db4028801501660524235426584ca0adc15a89d884cb251c159894c82f309941bb81791dde144433d866f1c89144636188271c8905e6132837702f23bb476b880116ee029c00e851115322b9c15290df159d144629d8ee882f309944008b770ba6029c0bc801d21be144429d8e4100721da427e8ea28a23144454c8ae7159e1cfc15286c1104e38fa0bcc0a3014e09944008ee31b9a2ddc0a78149188a3c2c0bc8f0107662b2a247ceeb1e0e13147828e431d4a00e427e82f91de90996132880116ee1d6a132c0090c5e163c2d5857704ca12dc4d681c3013a007424742658c5e163c2d585730aee0b34400800905c214c44d690df04ca08344968021230d188604e862084cb09940518095137d26b62c7881887bf0f7c00487808adb02ec846437786ee133c1bf43778bee114c7f490ff08a2174c04e814f06fe42dc7ed84b9093e3fb441789ad065213241bb88d10dae0fe41d18adb1b2a357c01a8fe50cee1d0c2b68add1ecd2bf629d82d989f62e72148c29105b11fde3fb8ffa95c7181c5c5437f814e028c7ea401d80120f7487f85230a4a00720f4c1e906fd2b2e5718acb054a2a42280cad702f905c60b88500861f2bf41874b01823a41ba568c1b9035206ac5a94349829e209203cc1f500f1045607d827502290c3e1fa830f0692))) (q (ReplayFast.packedGroup 6 0xd841298bd284af36a46c78039099a373c27e82f91b9909562f2865084a7372c6e78dc506c613ec1298dc3065609546ac8d8f006a194212ac5e51b7d094e29d84fb09760d9c12286c90e12002c1a087b70da5091627d86e30daa3fc41c4833f084e142a10cc32f1b9200fc10c86bc848313fc18042198ac60f942d74201844a2472017c3e9005d028e89087a51032029c051878d1f76092a0fdcf830bc23e120efc0fd19bd077600f878683a70cdc267882283a3298c1444051864641640838050837703943bf41a9919a06a44a682ab13f506a615887cc82d308647fe4109801217a207bc2e30f41030e0ed82690a6102f686f8179018616942ce862f1fee00242b985770af2114404e80a3012a029c4f680bd01ee262c1449153229607ac4b882570e7d02f631780a713da027406185a50012114405e85f50f76053c30188d11c0102f63178ff723620ddc2bc857715ca029c4f6809d0186169400484510bd612dc05e8109069a454c494825712e232a419d8a1a817b184404a80a3013a00240f580bd051200c40e1902b01b21fe443840c388a2030c0764109813a27b40fb40c38b4a16743178ff7001215cc2bb857901ee0a240b481090c0614c465f8a9d062e07c404a80c322a20f7a084c5a50ae618bc7fb859d197e15e42bb800901ee0a241798319063a07c40f580950186147a07bccbf0212166407b853101ca0b843ca826e806700cc0d441578066055a0cec0330a71060e019866882c300cc335411f8066058206fc0330c81034e019872881a300cc39240978c061eea039c32f235d016e77b8f0d0a763c2a028c7f321ad00ce06f819d00b601440c181dd04020744129803300e606ec1d9824080e701440c18073101a0952019c0510306074412981dd012e077c019807301a206ec1e7880d074e1f2c8b940d184aa047c11482bf0dde034a04bc0d1012e094c0e8c0730086068619490c081a3095402d820103ba01440c18073101a090481381bb076607ea02dc05b0489025e028818280b7234c02d405184aa014404b814900b60104039846308ca42f4129915f16ce41ac1ae824503f607440e981bb00f60eb41a18201044a19c40da81dc812f014403980d10e22025c835825281a3016c02083e500e6034485e825322be133c4ef8fa1090a2d64004857510a9034602d80410286053c0048735188a094c03984cf13be3e843ac841b16b1016e06f819c80a3014412a804100b603440a490bc80b7002406d804101be021c018805b0339034602080d1028642f2068c0730aa64104004804102fa2b1c224405184aa08040ee8051044a45a40dd405181a201443f340d1848a12fc2328461006e068417b86b90d7e1b9c38083f102220904039846308ca309c6068399048603445fb4241897e00dc17b8ce30d8506861d781ba81bf068436286b901be094c41381dc81bf01cc26782010dbe3e8436481d301be074208fc073023e07ec120900283431b7c10040d38a9a034c1ce40df8daa2fea039c25501be01cc0d081d309860e5c8be81ba872f0edc1d8825303060954021836115921324194814f03ba09140ce804d0e221cb206fc1d30342037c0dd83970dce1d342a281dd0eba1e4206fc073077e094c1b0804308ce118c232846106b63f5417f84a501be2d3c5b48b65074215b206fc3bf04a601cc233846501be004c5a540df9fb60d8402182ff061e020c81d83a3081e037c0cd873a877f01cc0d081d30986118c0ee8039077e06ec17b86b90da22fec0e8835f08150efe01c83970c3608e43c840738342074c0fd83bf00e6094c620870f0d7e10240ee407384aa07ec1df81d3034201cc0c185df0402119423083ef0e021bf4398874f0ecd01ce0e981a10bbe10e403981ba877f074c0d085df076a0efc1dd81bb04a6060c12a807383ba1b3c122871f0992027c0a1814908d601ca367c201006a21248d78329033a1b7c27a86cf044a31f2424c03506ba074427d8650825f0ca4097440b88162cca2d6c3f70c7216b2104c24f04520822423c24904960a0c29643a3874640ec2228d30841b08343ad48398b1e190a41ac4f105d1020e04183a2905b27bc53e8a7105522a92412c18d2365208643988211141208e3998336903f207c48f82731221207e13c827714c9164e2c98b5517a5194626390911c6913ae86e84eb0ca1203e5608b048a2b015c28a8d628b27113426785f680d701ac2c9412d80d604b2296c06b0a5903ae03580ea901701ac424417580d605d21a4c06b069118860358620901301ac4d4417180d605c2401c06b10491ff603587fc817f01ac05f430380d60c0a309c06b0c251fce03587f285d301ac174435780d60d5a06ec06b01b9139e03584e68fd301ac5ae47c180d6203a3ddc06b10151e5e03588088f1301ac3e0474580d61fa2000c06b0001138603584e08b0f01ac2c3466d80d619b230ec06b0c39182e035860a8b6701ac2d9458580d6161239dc06b0f2d1266035849888d701ac23542f380d60bca173c06b05cd0b8603582e082fb01ac0be450180d6140239ac06b0286231c0a480008e670ce45e9472f86520d8a389c2ab09d91b967fc85a50bed0386070904a8ca707d4515422f845e015a1cac395160d104e20991128c2b05fc64f41bd898206f228fc06b032a028c28f4533903e454c3e542178032085c4df44ed9bbe) (q (ReplayFast.packedGroup 6 0x13f43284007891e001c7ec40839516178a039c07b09d901ae06686ba80c710645ab82668063010c7dd8221010e023c38690b700d602340188173169a417c0d7849f1fda0de405580dd0f7246f446880a88063022485b808d00d6010c047800900e6021c7dd822122b2020c24f85f71fda028c305812100621c9c03180b901ba02ae3ab80aa81bb07dc87e80ab879a02a64148594814717dc004827102ce065c0a4819500c60de41248a7901ca04a43ee83cd02161baa044c08d00d6023c039808700863eec11091590106127424f85f700b23fb41bc8089032e0524124918b01ca07243dc88d1155a042c2ca87e10f562dba044c17d09e2050c044408f813a021a044c8b7049101ce0218fbb00e6132404140738112021c0218221049601cc0a781af029203a403582b3013a16543d5830b146612243ab86090b7502260218fbb056600240219159093e13240358fed04423eec0418087049603a43938149011a128404488d10912181c30280a28113033403581f5044217c457981411455021e02180890152021c1978fde81130334043c08700863eec0714087810e033404780aa810f010c11082670152021c85b915909923eec56184a100d602342fb808907f61ea42ca88d103e6067a044cd31075217dc054808701121ff440580dd054638f4816848911a21ea47c1810b05c502ae112808d00d60884062864f00d608840a0900b019e032c0fa8043011a3eec05587a71006463c20b85151b5e387470d82411bf5020e046806b216e010c1109159093e3fb407180830292277406b8fc704561874065897f01cd035e4c88c6b0779020e03590b70442035c3ee808281af023406b806b22b2127c7f690b7011a038c3fc8ac309420884077808f151e07d407340ef8ff22d343e48835019e065c07340e380f6023403580ab0086456425090b70442035c07184170a2a03bc1fd8417006a17dc8ac849f1fda12e43d48fe50ce219d43628ff101ea048c07f84ec82473dbc7b589871f2d03fe2f08a9a81eb3e6c7b8867d1f3103be2fb83fb0f520be2071c0d70bee038c11a87c901de03d46ee83fb0f5103be3ab82db05ba03bc0fa8141231d03be86b80a9010e04b2071c96f154a2a7c2588a7d0eae07c40f9847e81af1b5c0858a9081574564250808307520f4469880e30e89023603590b7011a0fec22b408f87f642da046d0b700d60fec1bb845480d7023c04e808d011e11147ed80431f7642dc110806b01ae02ac073c3cd16762bca055c1730156039c0f78b3b0c4200843ee903a81cf02ac61583c9089611140a784230fba2ab41d382490e7e07ac4ca40ab98560f24225844507ca2e8481680ab08461fd4556827101ce07ac57482a1024626ba073c42305da1cfa06bc043011a01ac043808f1856112c0a38445029e3f64252849f1fb63eec110841106aa0d6c1b980e701ae08745db8797069a08d459e8a411559035e3cb824a80d703bc046808f029e010c7dd8fdb029a30ac3f980dd00d63f642528ba101ae03fa06ec24b0492037412f822281ff025425682890fe903be077808d1fb2127c110808b06aa3f8410a40ef811a023c3f98043185611140a6814f1fb2129424f8fdb1f76108c11080d701160d5425681f303d60df42968cfb0f921cfa06bc08d1fb6023c0358043185611140a6814f1f76108c85b8ac31742181481688d10792035c12482030a59035e0f5873e811f02347ec84a51fb6010c7dd90b7011e435c05482670256021c06b850107f603fa06bc48108ba43fc5718631033d023e021808d01ae3f64252849f093a3f6c7dd8221018a07d406580cf02de03bc0b5816d011e103c20a813103da07c421081c92106462c17487c90f2e09ac1068ae312762142077c08d1fb61d1402180d71fb212947dd80cf0196024c0f88c2b095a14b4077416f819e032c06e830703e203be12481a909d9035e07783091a6603543a2408d808605bc04680ef01aa035c3a28d30811b05bc82f84a50942127c11090b720d6010c09381af029206dc04a83012082036c28083c507ea447405d808d044a426c81688d110523e0c6c48f811ec639cc1c986f28603049c5ab83530c0a18448168bab102206b4463830115e626420dbc1270196033c048850116ae2bfc1a9416fa16e30ac0b780cb019e027404981f1008608848ac8fbb093e12842fb81b706061224302860908320df41aa4303908e24ec174899f0d6d06de25087dd09cd05be6158009216e010c110816f1a0e06dc86b80a91a6204ac42a841f010e41e42ad902d1f7640ec28083f5033e234416d83c9231a20542ca41b7a16e08840b78d071856010c0fe8d0f036e426c30286110ab640b47dd88d107921f742ca830314f505be110808b04ce1efc3fc8151032a3e8424f83550fee3f840b7430194f62cf42ca42e39e563dd47398f850a8a0b8a17ccddd05ef08e402b42e38eba1d5433d90191ac5088619490b6841b088410642bf931a3dd41d88f8484df2d1441b42698bbe3caa12bc70307e5094e34780d28433371c6c78dcd1b9e12ec29d82571b8209a4267805704320d741b082531b8a372c27d85df0a161ce47e5826f1b5209042b58d5884df37346e784bb0a761da210cc2571b82010c17f82571b8209a42678d8f1b9a373c29d82191ab200d46d482350f9d09a612b8dc122b2095c6e08dcd06ba) (ReplayFast.packedGroup 6 0x393c6bc8e8f1e5a00d402581bc82fb09740e34173847e2ca2094c86b112a10d444c412785b6067a08cc01b00f5044e15b84ec81e709840c540eb817a114c50d40e9832e0ce2072c3851f3d02e650e8889070a289a04bcaf5011d00be04b80b913d203cc04b8903148a044c4fb80fb017227a413a8f0914a600bc50b80e912ba03ac0178a17012e240c522811313ee03ec05c89e904ea3c24072402f812e240c522811313ee03ec05c89e904ea3c2452982d10c4e05cc551828912ba0f9489c8423005d044e5228903012e02e44f48119024e285c0b9895d022604a41fd8a2682e744940a8c6b30cca10dc09f4129822618e44818097017227a40938a17224a1ab43a98119148a15a489c8aef0ed9049e08982852051046604b80b913d203ce15b80f28227025c52280b913d2240c52981cf0e421ad48928a1702260adc1a6895c8227240c04b80b913d229140e787210d6a449450b834d00e500be04b8903148a0d3c44b81870e921acc38e81cf14a61ab43a986af0df23b842228a4f0bce158c2d6802f149502e605c80f381e62572075c44f146902e604b834f112e240c0c38a4501720ad41578a17140a03a40f5828114a6316c4e989f7039e0b1c05680fb0e361c840c188431f620464143863b149e19240758307144e2bcc20682130f0a0d1c2e740b9812e291421b8903017203a452981cf0e2e198409f40b99206291404b8a1701722814083811d1856293a05cc0971206291405c8a16812f025c50b80f312ba044c4f482b100e5044e04b8a1714ae03cc4ae8903148a0d3c0898a5318b640040948a0523363192089ca570af217bc51a409794ae025c1438800812f295c04b816301e625744f48073055640dc502409794ae03cc4ae8a4501d2294c2198c5b0c6a240c1a780091ff209c4149828513d201cc4fb82ab1a36281420685c5012e1a52079c0a7146903ae1a7889703d62dfc4e940e9826a2dac4f480e914ae0adc03940e996e228d2072c75714a5035608e81068173046c0834015802a007c0e086428163110424140a981b2447204ac195024e006c0a84091974631d484b4071870e044c0af877a80bf0c4c2fe816a80b340ec1d382e480ab0ca417d8b6d0875006e0388af9028605240208c6b003647243ce863b188a1874079820500d62bdc02a80bd0bda167402c833b066101664ef84cf03a603a419340558292010400d91c90c3a032c0388c4501e62bdc0a1806b18d6015457c814f01da24bc46a80908037006c0208c6b00e200240a1814900b21274253858b0b12025402f860b01521cd427481d0815312a4820849d0292050c0358af90012053c19c8a750e661e2416983eb118e24bc543405f82e6035430e828301d6017c3c48a74812b00243c080090292010404a405980e200240a4804100b21e0404ad1bf0c160f5c39a8c4480b3027402a81f700e2006c1e98149028601ac02a804118d62be4004814f012a03040f383391196264402c409582fa098c43840598172195406d8095150d006e0a48041048602f42f6859d0c3a0a2402c801a812b0afc4f840919ce23ca46c38f7d1efe27c47b9803508090156020814901221874079805517890246038824317d901c604a80cb012a002404880cd029e027c01885a700e2052402080e50e6a122421f40958b4e053c0a48489028605242d280a70062134404a81af0b3e169c0208c6b00e200240a7827107fa067439a8001188a187405890b306a602a43cb829d0ba102c6004831106e21584060846f032602c20cec07107fa050c0a48499014e065e01883348163002452d8a630d4501c61fb8071001202541fc85a5013a029c02087e30e6a02c453b80d713b502c60208095001201c43f1873501e6169c3c08149028605f402a854080e3002404a8781013a029c0a4814302fa010406d8c4501720fdc2d382ed0a060f441e7827107ca472459280710161064e14d81fc82df479403d408d86c202320b6c2b7096905ae1f481de82c3173414f414d802a07720a0c027042d008e010802280ab07d402a40eb81d61872098c043073d04b613887d88257386c6f683b31c1d04a631690550e421ad42388290820f2e8c15a90e50275040e05b908b0206041c2fc41238ac6188c091819c824b0494107829c824715fc2d44121905244da085c4cb098e3e2a07fc0cd082503d6119864681df10dc54640e986ea00242d982f30af9039e1dd8ad881cb01ec0c9861c81c7002458240dd899e155408440aba30e1502029c18d00a502a619183f9064d01c653b8b3b1191015629485271a11014e31382d70bcd001600280a9065e015419580cd007e01c42af800d00a62c940f980ed1e520024579840d06ba1c9a02ac48b00190016054832b065e033401f807100a6015400285af099e089459280dd01da3f648de40058152033401f807100aa014c2af832b065e16bc7dd91bf15da11e405590a901da001206ec2d51e6a1fac7294005800e3ca47488f191e6a3cdc7298ec101ba2f945e68229049e125c3958005041503767948f191e6a32bc79b40ab8c722b342d98998815313b442c803f014e0bfa051c1610d160782047c07b0431022681191c0810f09143644007810e001c78140879e0a3b7c7528f071c8617943a887370e823f4433d808700062bc410c828b051a3aec0bd83250921021e7218ea51e0e)))) (q (q (ReplayFast.packedGroup 6 0x39d4796802b044a08cc1168ef91c0a3b34020801b1f7100ae0128f871d6613f473a8537180d009606b807f0a6e00fc0128dad0eca357a012c039014e07cc06b8bc701ae01fc29b8003004a20bc015800a807f00e405381f3007e035c5e380d700fe14dc0018025105e0014015c95f150200aa01fc039014e07cc06b807f0a6e36b427684fd0946301c3a082250cf60994337882f000500e606b807f007e14dc085803b01fe047c6d684fd09da036402b80391f76000a01cc10b01ae03fc08f807f1b5a13f429b80390165047e0a4814300d5042e06b811f178e000c417810a823f035c01f853706ca357c71a82f50ce637cc7e5883109de368a085c025146d0366286823922f1035e03f8e2f007e14dc0d987391f9600fc29b8cb909de399c4188e2880ff39dc06b80d9178e000c197807f1c0d035e6c58035098214dc5ea86731f9613bc06b8e9c81b32f1c001839b0a6e123431b85a900221cac2678fa11d9e3f4475a8f2f06da3db206bce770a6e20c417a8f64807f130401f40a3858e028a069ca4314720e0c44740cf89da0b3410c40cda3ca2a0a013c1a90095005e01380170f85032e08d811e813f0edc6ff4093895e0bdc276406f89da08bc1f081d0808f028450d8047013a026c06680cb019e202c6af40478012011c001809f019e032c04e809b018a01bc1c5809317f214441738da28127202c6ca406f81420334074404783da0284049809b008e365417880a120d600940378a36808f0bc406680c501a62fe43af804701ae368c0d6906b004a3a0c2958e9e81af2bec07440d38216131c8358e06813f131425f8f86810324ec276407d8eb6185c7e284e3025901be0018ae315be00c41d2406d98b226da005cf2d000a35e472780351e5e002c419402580fe000c036832f06522ab406b806d010201fc1fd800306520cbc1f285d300fa158c267906b00de02a403d86e90b96027c41680250b8e1894517406f844a1f440378f871b161bfc7b240818b4a01f2037c5e50b2901b603f80d70006036402485e502f6133c2e9806d048613d42be8f750aaa3b2c3e884691d6101b603f80d70006036402485e51efa1f4c2f287d1098e1bec3398fcb00da36241958f811fd63d8a036c4c70df619dc34f86790c9a08cc2f28111006a0c6c0368a5f04f6011c74d8f63049a13a40e6404981b200146bc8f2919423cac2eb85db01021f4c08887d1098e00d4037831b00da38d402486770d3e3cb441984d509ae034406986ab0d36436c13f827d0452096a040c0051af205ec26785d30486168c7968339107615f42a88e4f010206ac3ea417b80fa09a479840db81b610ac81d40d99e5e01f42e984cf1f0646f41bf847481af000c06b85d3001202de02283610e0e053c24f845d08b626dc89880b722fa15d4302882b16f9035e0018361006101fe00189df235e01fc06b836100f9035e00191af06c203640228f83235e39dc4ef8f8b00fe035c1a284b9036219dc3a18b83036e3de206cd1af06ba01144ef80d7068a12e406c8e7906ba39ac7398fd70e7a1d0c0db8e6f076a15c206cc6f30cea3fc43a8851309f63aba03fc9df008a035c8d78345097200146bc8f2d1c9e3cbc0da86751fe201fc1ae8fd71e3d01fe4ef8f2f1e6246bc2ef83611e5501f63f081fa807f12ec73b403d807a09748ce817d0a82033c0fb403d84ba0b6c16e81c680232f1406e8bec801f00fc49f400380063ab2005c4930ca1000e7a78e6109fa05ec6f2800b1b063c4c066800f1dd208cc7a684910ce23f440ec81c500063d0c25582551e95003e0058d831bca006c01e400b9e2639840bd8035098e077c7748e350ce23f440e281e709fa075428e81d900fe01f4008800b0cee1a9c34886930d8a37940208cb704660aec0078ec701b206940d18495037e3a5c29081e3152e1a2429a8f3e8347398401a84c71c6a19c4349804103461c8c7a68abd09b23a5c54b8f3e834b03647748e61046600d41268ebd1ea207842f0821f0a86165a007c23303b201fc007800b03aa0694103820904a2152c12981e283c33ba47308233006a131c71a86770d4e1d0c7a885e1057a04d40f041df9cc200d46f284fd098e3c4c0ef8225047a090c7f28ec71ea2151c33841df9bca3c4c00d80411cc200d40bd84fd098e07f47a88f4d14ba19c47e8869303aa076c0ef8e970d06093475e8ec705723ed47a341fd9bca3c4c00d80411cc200d427e8681047219c42a38fb91d8d079e3b28e6083c33c4c0208f511cc2079c85e8f4b17063d1a0bdce6102f63d440f08ee9046e1bcc33a8ff109fa405c78941e7829e01048c641e183c2319c6f2417b83c20a2c0bd8de483c33b1c1468f1283bf3d347308afb07b63cfa0eec335111100f601e857517d507466e9822f1b6907260e4896711ba09dc4b141c98392238c13988de839309e413a897c803f007c00b8bea838304cc03541bd8c060bca080c1010bf106de06d892a833b1204093419787f645d2089c1951486044c143863b032e1e1450f4197911e065401781eb139e03b40444113832a290c0cb8955032e01ec447802f022607ac4e789e109da0aac50085fb084611b2089c19700f6291c08989e0832f029c5164195832a2dac03d819713e613b20cdc3fb175e2de20cbcb711459065631f8a2c83270bac49e40b7816e066c1a4418b92ea25bc21289728097) (q (ReplayFast.packedGroup 6 0xe1412a825913690956811847a8223094c2b985770186042401789cf0af2077c36680bd05621ed40888aeb070a096412a8a4284b32eb451642578ade0b2a12ad0230f05077621185f4838b15e42f581dd038a2a848de8a86838b094c2bc81dd14fa02f44b785c514e20a9c2e18a9f038a18442148bc3178a00ba0eec1dd04a707cc08941dd817a17142bc81dd04a201ca0eec07b03b9094615282b11305065e15282b111c101668208058801315dc00440878c1e065a030c061010d093e00d81d4849b18bc372424b844a14ca028c051063d05e63788178812f0e4404b41c383860752124c76102b6195a03ec07d043109162c3824381860752095d03d172a04aa10bc003178e39dc717860d1cd504de23a82170f62212a055c1ef015503d66f58d9b01ea0862045c451205218cc045813706ae163c1ea808e848300b403940ffa1ba459c07f85a515a213a40e98a1a846f459c11b41dd8f6a13b2069c94b00e5008e01180d2837b008c0ee4009801206f2089c023022503ce01180f2833b008c0ce40b9804602e2093c023024d04a6011812880ab002402a40638046018a028c02300a108fe0118a20847b002453c42398046208211bc00909d508d6004880e80bb008c02e423180460bb20bac00902e908be0118870845b0024531422b8046137a114c02304c1088e01189b88443008c1c040bb801202ea10fc0231679020e0118082843b008c3de42178046250210ac02309c9084e011899c8423008c1e6408580120212106c02311a9082e01188748413008c2af420780462bca101c009109d07f6004881a83f7008c20641f780461dda0fac02304cd07c600486a083db002430141e780122afa0f0c02321ad077e00485dc83b3008c67a41d7801212da0eac02303ed067e011819e83a3008c43441cd80461df20e3c0230ef1071601188a6837f008c44f41b7804622c20dac023115106ce01188ac8363008c43041ad804622420d5c02310fd0696011888a8347008c44041a18046220a0bec02310d505ee011888682f3008c45c414f804622120a6c02310d9052e011889a8293008c44e41438046223209cc02310c904c601188ba825f008c444411f804621da08cc023111d044601188bc8217008c462410380462292080c023115d039e011889481b7008c42e40d98046217a06bc0231145032e0118866818b008c44c40b7804622ca059c02310e502a6011887c8143008c42d409d804621ba04dc02310f5025e01188be80ef008c461405b804621e2024c0231155011e0118892808b2304011c09d0092028442281f5014200bc022805b04e207c40118629146e23dc4a88a0b02722e244ee83e50295008e02381f50092028451581f10136286c0178045142a24044ad8a550c5604e44f391970046256c8bd842d1405011602281f10ba602840fa804900b609c40238a2b0fbe09bc1fc810280db0474895405b83e20274050809700da02a404e80a1009207d403b845d00b600ba036c0b701960b14059806d0189032e0509192818b2cb4593857b0ee102de02480470142194a059c1ed042102a6054880101422bd2054c80102f2023a043d06523b20c5453940499f5601160508a1a806b029c46c400b8586032a002cd67000a2f1c6ba40059afe35b46bc84fd000a013465780431aee13b40d0800a800b01346b684fd1af214ec6c08c07044a001411884ed015235ba005c00b04860462005c04d010e013c00484cf22be3e8402289df104602cc0058ee51afe3cdc01a841d08be3a52005d15f13be002c0268087009e00242678fa1008a208c059853b009202dc0628f231e4a3c8408884f708e60eb412b40c5809a133c8af8fa113be013c005804915fa02da024c53b1ae20b6476d400b8092002a05bc2711afe35e429d861f005d027e2d08362810f130425d8e5880ff03ec2c180d10a960962036c58f029a3a1c1c5810108f1013e72c84ed00da395403f8e53009e277c72d85f701cd01b61b0804f235e13b2027c07f001201b403f8e53009a393c29d84bb1caa013c239838d0dc21ce404f84cf1f42192c726404f809a393c29d80c5010e3954027809f005e3e84726807f1ca6393c72a8473000a0ce40218009205a478427680b31ca2018c1d684008167154c06d409f80fe394c7278e5508e6013429d8e5b0bee0eec2ef802f23c22dba027c07f1ca60bec267804f1cb5021e03f800900db457c1b084ed029e02dc03686c080ff13b401883611caa39641ae8e4f008600146b3804d00fe04bc19481a11ca2396c56f83b515b101fe29d84bb1c9a392c3f68087130d013e1dd8a2c809b0134002807e809b3cf46be807f009a02cc0178e931cae131c796809f009e3c7406c835d01ae0dc41b7803115e6122c43840d99cae131c0268d7d006a38d433886d1016600bc7498f2d1e4e03641c28c431d5503665fc8e56809b01fc72b84c7016635f401a8f2d013e00bc75584fd1c6a19c47e886d1009a1d7c1c28c431e4e0d74133803102622bca06bc35d04ce00c4287404d809a075c2748f1c81673cf46be8e571d5613f429b8b9c813f3cf472b84c700fe00146be80c50ebe2fe40268e9307163c7203fc4dd1cad01e672b88411c9101d63ad90310add01065db80a703ea006c01583cc807f00ec66b80748073006c7e68394805701e41cd89d6804b027c704401b804a) (ReplayFast.packedGroup 6 0x17ec2c89153078e065c4f6805b001225c412383ea808b00fc0038579001e17ec2c89153078e065c4f685730aee01142ce8175009225c41f58cbf0632016e71985d4809315e44ed4045832e003c003811111fa46c408b400f807e001c2b985770b36169402287e9049a40a40b3800f139a038a007c0450b0e170401f859b0c62001c05e800f06a207d404f400f801e065c05e811113da169402285770b361fa401f8007205207ec1b2858700920fe453084d30c62174c02d872f06521e9c07a812a80b70d9455682191c0e36546fb823322fd012602285870b4a00fc81480070b3617ec318819713da15dc2bc8e33162a1dcc1258a8317a6027a01fc007007e10f42bb8049000e00fc0cb89ed0ae615e431785a507f60fdc10c805b03aa1d6c136808480b7016c3088065046a0d8c3ca8371045d019604581e903a901264f685730aee0914024405b8b260bf2024c03f000e10f201fc049007e27b400780070aee15e405e862f0bea17142e1903100b6076c01387950e66027c07f402783f6009a02dc9ed03a9012605e857913da00fc00780070aee18bc2fa85c500921e540fd81d50352076c0254049800e18bc2fa85c30b8a15dc0ba9167017a15e44f6803f0b4a065c0078111046e070c33680cf16c22ab42ca86ed0866062a01fc03f03da161c4f685730aee075406086190f2a038a01fc0070c5e17d40078577007e2f4c0eb831103a500fe2e1819713da001c08880bd0c5e067c0ea8153022d003e2bb800f0b3601143f485870b4a00fc0bb832c807f003c02285870b8629ac003803f013e286a01fc03f008b001c8b3400f800e459c00385770c5e011441e800f046d011605e8579008a01ec3dd8065000e04440f88a61022d01162bb8573000e15e486e8980800f01cc02285770ae6001c08480c301e20752022c0ed000e011402485730aee04240ef80bd0416030c21180c712b501262b98577000e04240ef81fb00920aac003811f008a01a405e80f301da108c038805b0092047c1558083140501c605e80f30ae615dc06189d1022215cc2bb81090186077c28b86170bd6108c2b1862f0ba611dc38c865b0dea04541e189c700ee02fc27c808314b241d4199807080ef0a142ae847880b702b43d78476808b01a402480ed0ae615dc00381090186077c28b8423022215e405e856300b60114059820b013609e41e5404581e60ac403b810b044208e40a481310c5211dc62580b50e321c5405b8b5b0dea1b6418283c106d20e3c19e8cef0c8a025c022405b8ae615dc00381df028601a405e80f3009203b42bc85730aee001c08480c303be145c2118083029e0b0c155820b0152053404d80a108ee02d4314828f0e422d6c6008183060a016c04e8285107d0286079820b029a064c04d40838ae615e40709037050a058c16f4069809203b42b98577000e042406181df0a2e108c08880bd0ac6174c06b80a101b204e40e882ab016a01a404180cb045211dc31490750e2a1b2c34486d9127a1b1c1b440d780d2035a078c9972051035e2b98577000e04240618423017a035c47388e908da236a06bc0ed0ae615dc00381090186077c06b89331212022449a40d78302012415581110ae615dc003810903be020c0768579017a01ec06185170846158c2e980af01ae242c4a184770e321c5438d86f50d121b647d883c3127a40cc1b480c90d8e263c71040d78ae615dc00380c311d6108c2368900809315cc2bb80070212030c2118579009206c448c890700d211b448b4069889a23da024c0490af202f44a3404981da15e42b98577000e042406181df0a2e185c21181110ac605fc03481010206052c16380b502c22d840d984770c521c6438a8b5b0df21bd4382830507820e3c06b8447009203c402f80f907c606d20b0c44d01ad01a60348579089a2772034c5730aee001c084802f000e03b42bb857303be15e40848b610222030c28b84230ac6279c0bf84770c523f7403887150d9601a434489c510261522076c1110af203b40b081bb07da279a0ddc0ed0af223b20b0c44d11ee0f94245811107d203b41f28443089a001c30b85730aee15e405e8a931a8632fc0dd81e70be60582076c0ed023f15cc2bb80070212090a076c111017a03b42ff8a6e81db0f9424582ab000e0f942c885730af2185c08880ed055a047c3bf8cad207d047e47883ed140501d649283e707da248a003c5eb0af202f43dd807b043217ac3dd8007205218bc170858d01da01d42238579017a001c03d862f0bd607cc2c3856f0ae60774113811e83bb1eec8148587043e38020e2c9bb07ce0fb447240758af202f4003807b0c5e17ac3dd902905c216342c3856f0ae601d411380ed023f281c6dd4075a36215e405e807b022203dc4f18e0b07222792003c5eb0c5e15e412b811f0bd618bc170858d0b0e1eec0888579017a1b6c0e286ed07ce01d400341c5817a11346a141978af202f403d411f8bd618bc170858d0b0e1eec2b781110af202f408f82a50562095c4c2897b04e6001c1f48196823f17ac31782e10b1a161c3dd856f022215cc2bc80bd04ae281c426807b011e089c0e48dbb05560fa44904111838a18bc088857904a61eec2b780bd0cce023a088c1c50c5e077408880738af202f403941118ae615dc084802f0186273c0ef86cd04a602f4088811f132626ac0c682510c56))) (q (q (ReplayFast.packedGroup 6 0x279c3148005031e407438c871516ea41b434c8689097640842a484fd09b6251c2e5834d04e223b400f807f13a900a60d189e7086600a40118185000a408c3434029938a000c0f589d913ce0614011800508661a1c39086b5174627aa00fc4f30f8a1f1c24d4005803e068c01389d9005a0b44001802f237a108c0148a9b12a200145d1802b8d66199409f4029805a000c014802b12de2a942588a9e805700a4017802d031a0e14001802b12360b2446e890f122a421418785b70d66244c3548312805700a401791bd084600b431582d1000600ac4bc8aab023a0994403402b805200b4015402f805a000c4868a8312d228a40148a8701aa2a22016ca7f019900ae01580d5128d00ae4b98ba3056a0542014c487088246f45424027a0521d5c0ca82870006009c220844f00f6066c24585a500ae2acc4ed40278cfe286a012c1db001d000600080b88047000401740218002087200fc001041900760008206803700040fd4019800225da00bc001155d004e0008a9880230004554400f80020752006c001005e06b41c38a48800b000c1dc400180022edc3dc801f0456082431b8541234600ec0f9800d005601044de87711072067c32e90a9025a0862000c01d0002001419d863717da2f1429285230f1607cc007821b0481003e00e8039014e0902002c005001e03a450d400f8002003c09e8bb7000a084400d400f800a003c31b8038801f40b431e91df0f8213840f0805121f9001681680110c7a477c00283fb07ee1612002c001066a005c008863d0a82145c00783ff21da40b4138801d03e602940028297039600b2002c1f3066a0f9429b8005009a253c51488f51412004c3f78159131e01e417a8f0e802f004431e85410a2e003c1ff90ed23be40b40008271003a06e4030803d066a0a7c0f9829700270cd40de89c912722822008c011001e40b4000801d03e6029c0f78831066a090431b8283075500460f9800100220cd45db800f0036005c00982230b4a0fe45e282cf020a008c42982050125005e5db801b07ca09c400e80a7026d004e141800e8023006c5db82148003000400880a70061004600c80a70003010c0078025073640b4009809903de000431e8017004205a41168c670021005e69e8011804a0d8400090c302c6005c0f98013001e007414180808003009404c81f30026010c816801b06c207d4007801d004e008401480110002018c69e82830ede1f943e4822280030084093813300020a0c49d8ac50d6d0046009802503e640b41cd800f003a172414f825d041e29b431b801105de015401684ec805302ec25e4027976e009400980430132003c09381ef073608fc1018ad51789004e021802506c2003c138801d03e60a245e2852503e6148c0fe83e50f1640b40f7863707563f34112801b004e04dc009832103962624002804d009e1fbc3d9402787ca46f409b4025806200660878bec802f40b4151400f801e187c31b87b9205a26f400b802913622bec1d583fd107e30ac2824017937a18dc2a087710f720374267837f00f607cc03e400f8c3e18dc1fd801700864304007401787f607cc0148017137a12cc04740178c6e479487e805d0155001e003862f18ad003e1cd85aa80130e44852815c8007002440080090d3a005c002800715c600648ba83e50c5e003c55b87fb010e17dc21187ff21fe0a1c138822507ba0cd4012831108a6009c00191731ad1009e110820b17120a9c0bc40178012001c00c862f001e2adc3fd80870b8243fc3ba869d05060f7419a82311dce0c440ed801706b207ec0018037042d00960048287000e43fc00c83dd001e1a7419a87fb0c5e2adc18880870bee108c1388a2b226d006600387fb1652001c87f83dd0012001c2fb8a1b089a0ff4317800f156e03ac0ce87fb0b7e1ffc34e82870462076c012852f1c660062012c1e5014a202c423401993fa012a007c0091002002400387fb0bee2ca434e808c801300240038ae3074a003c197808d0bed003e00380090c5e1dd42fb87fb0fea17140f88a61001e0b6c0f981130032009403d8d5d0412007c0e04025835e051c0358d5c8033006400781f30012044c00387fb03e229843178ab709a600940d7807a804b215c3d984ae80330024003800f0f1e20240f981130ff61fd40f88a6104e22b8c1d283fb07ca17dc211806f00f6114c47b8abb1466081c680400f800e1fec81680070ff61fd457183a5001e0ddc629800f06ee001c22981d500121fec3fa8ae3074a0a240f88a6104e20fec1f285f7084616fc2e290ff0c5e051404289cd1456000c8158613004a0f2446b400f83aa001c00487fb0fea2b8c1d2828907f616fc360800f06520bec042400f800e00243fd87f515c60e942fb819d03aa076c00683fb0b7e171487f862f001e05c45e580c1004d003e004800715c60e941fd86c10ff61fd40ea828921fe003c00b80a50459003e00480070ff61fd457183a5001a0cd41fd86c103e217dc1af83d88013001c004878f101203ac10089da8013001c3fd80eb0b8a034a003c007007e003c00c8009007e001c2bc800f0bf616448a983c7032e044405e862f0b3a459c2fa863103e2011407b89e513ce251c2148e14808b25c40e2871300e9002601f80070f3200fc0078007001200668189024801315cc02290c100320ea42bc89db007e16740038579001e) (ReplayFast.packedGroup 6 0x5c0568003026a00240058023002211d41c38a4303ee006c01681d900020b1c00a813b0cbe037c07c80fd0696003200ac0230a3a04d40ec82af1262280c1408c2b13ea293407d81830b6e028c38586848023008c09a802d00120764000800300221fc40098019002a00740108a4d0b6e007c501802512620a044fa80fb02ad009605689a4803f02b400f4021815a1fc40ec80231856280c40e801f855e333415780ad0a3a188c033801f0d1a1a943b1803303c61dac14c401f8cca1e4a00ec009002f047408d8a4d1856280a00ac13508e9004e0f58000802300d4011400f80120004011801d146600d40d2400b8002009c0058001000600840118a25025e28a401a894e801700048e4834d0012000c1984009804e00060058639000229fc8478a1a8003009400480030046003c0008265131200f4008895f102e233c00a40118002000c1328989001e00f4012802d0012062401182b50f3e1e6c4a48277227e249c4a983850025000601d800f004a002c0168009000600e4000894f0046062484286b10e8e1acc35486af0df21aac31c862b05820fec8de80b1084625544ac85b700a630940918011070a254c1bd830f067a100c4ab40118046004429f89530c020c3c0b58956800300b4004800b000246f42118023031200ac8424001805a000c004800b004a00ec01c802303124214007801f0002287c24380171445007e004801f090e0dec19e80911445007e35887470012008c3eb87db003e287201cc95f1452008c0c490850d66199431c83fb007246f201dc003146e002401681890076254401190850d66199401f88050f2628c461589fe807f000c3d6403b801200ec15a89508077000c51b40398162108c4028a50804b002c01291e5034900960168009000603140be8119020e005c08d80471856053a005c003005a00e40128a550012256c5d186b30cca0ad40058005138605b4526803b00f6020201dc6af0d2e0c1c0fc823b0ad2290a005c02514aa00244ad8ba30d66199415a8189007627d407d800b185623bc4028a4c801729545d186b301ce280c00580ad015e00644938a3a8077009452a800912b600f4501811b020e290a012c0090312008c012827904ee001401f821300763efc842403f8012008c23a8bc3131200f44fc90af129100f61078199052900960048189004644fc359871d004a00ee06281cf023100e605380090006008c00e803b000a28cc0d28a37007242bc8c98951024a2cac414907c807700b40048279007300740018120806f00bc018c1eb003100be011808902f900b6018802301b600b448083870006241401788d9006b2e5c0f59023003100c6004802301b600b44808003120a42bc46c802f814e23da016c0270046000c482862301b600240c688f7005a436c8f288d9005e23fc00b88fa805f008c06d84870dee23e2016c0090006241415a8034805311d412a402588ea407200fc01f002100660078019004e274200cc9cf035600644a28433004618a41c382488033029c4e5401797461acc33282b5086e201200ac927147d004e00f8d488023146c7de40099416029c00889fb000628642dc88f302f6008c4a6898902361e8c50a8013070a28245068a0f061e121c09d8a110012284a009c02302f623cc00889fb000628644a689890f46285431c811b0b72188c1618187141e10dc09d8ab10aca159c07781550cbe198c382874714120fec0588123049e284c29f81db002a101a008cc2b1412000c0088a0b014e23cc011817b142a0e1c507862908fa1c5438287190df2284c21283ed129a116402f8f7d07f22842008c011129a029c50540119426008c0bd8003143223cc0c386230b6e283c08e8aa7000a28241fd91a702c60a8c14e81732061001e5cb87170cc210d43c94005800e001401389d8800b276c003801313ba1acc32c81a300220014014818d07f605bc00b815f019204347004017802e001c00989dd13b646f4211863907f602c40d18011000a1acc35486ab0c5600940c682c1000600644bc8973005a037c84a80ad015e0cf44b0837b12d900b60ad88248033001c4ee89db0c720fec058816f0006006455582b509d90066003801313b646f421186b30cca01b40144017800e276c00989dd0c720fec05886b30d521abc37c8029004a0b4413882770ab2153c0e4881f14ce017c5344013802218ac0d1802505a2000c13290da8023005c0088012802f000c00b802500320ad431390db034500464ed8007004a00640018017005a004422091bc805b1acc33282b5085e2012014c0031236276c00383fb0c72009400188dd05922e8c35988f70cca46f40588423100a2452012c02d000d007e057851b0c56063416086b30d561ac432c86dd0e8e03941b5853d00ce13642848507189a13cc2da872b01a21b142c0830c800f001c4f040158a32069a003c029004a2764003801f004600144f38003005e052c0db83cb20fa0aa400a81be805f007c4e2800713ce008c002802513b2064434387210d6a16f45e180290006265400ac27122421d6c3078141002a08f2014c029128d00960f5801f1389001e4f38425086200a4012897912e625442e18006804b000c0538a7a803f00a44f3801f08461094012802f204a170c54a80a712e500be4f3801f086200a453d80a712f1007e0ed800f0052068c011851d058e)) (q (ReplayFast.packedGroup 3 0x29442128a46800b000c0028009018a008c52a83870c5204d401681d9000207ac0148018800b04d4016800903b200040018023001a039c094800b000e053c0f58019058e14743a5906d0022008c2848507172e1c540e681c70c460adc2ec800501a20a0426b81a10b063132005c02d00160024007800d000604d409480e70046188c0ec8001003604641f690550e321c5c32d86610f26053c00882b7000a0a040d0861504e218ec3c28ff9035a058c0b289650c9201642ab80468023008c0168009001a046400181350252076407383ed0c46415438b86610f26053c0ff8c2b008d00360048001004600441c381eb0032) (ReplayFast.packedGroup 2 0x2001400380030c760a142c785cb0b620f9401b4003800e000c0028001005a00c400483ed04a5002601785cb04e2002c07d80088017008c04481a080133c241294007800a00244ad80a71465000e001800914aa001c0628023002611b400c40078006108c0048a55000a257c00085cb012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23738 : (runProg 6 (evenMask 217) (s23738,get4 s23738 0) p23738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h70 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1248,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1248,Z1248⟩,⟨Z2300,(R Z6172 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R (R Z7153 u10 10) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4770 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1421,Z5538,Z1421,Z1421⟩,⟨Z2493,Z6410,Z2493,Z2493⟩,⟨Z3517,(R Z7321 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1762 u106 106),(R (R Z5753 u36 36) u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2738 113),(R Z6618 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3729,(R Z7675 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z760 15),(R Z5128 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,(R Z5883 u10 10),Z2038,Z2038⟩,⟨(R u63 Z3030 63),(R Z6838 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3994,(R (R Z7827 u104 104) u116 116),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1286,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1286,Z1286⟩,⟨Z2347,(R (R Z6207 u82 82) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3263 127),(R (R (R Z7170 u10 10) u116 116) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u86 (R u70 Z289 70) 86),Z4815,(R u86 (R u70 Z289 70) 86),(R u86 (R u70 Z289 70) 86)⟩,⟨(R Z1496 u94 94),(R Z5568 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6505 u94 94) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3589,(R Z7389 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z645 79),(R Z4991 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,(R Z5783 u36 36),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z6651 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,(R Z7706 u94 94),Z3764,Z3764⟩⟩,⟨⟨Z811,(R (R Z5158 u38 38) u106 106),Z811,Z811⟩,⟨Z2122,Z5994,Z2122,Z2122⟩,⟨(R u124 Z3109 124),(R Z7058 u10 10),(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4606 u38 38),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1324,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1324,Z1324⟩,⟨Z2376,(R Z6231 u82 82),Z2376,Z2376⟩,⟨Z3317,(R (R Z7231 u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),Z4854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6548,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3639,(R Z7583 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z5048 u76 76),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R Z1894 u38 38),(R Z5807 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6691 u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3817,Z7736,Z3817,Z3817⟩⟩,⟨⟨Z960,Z5187,Z960,Z960⟩,⟨(R Z2159 u10 10),(R Z6106 u10 10),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3152 127),(R Z7108 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4737 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1371,(R Z5511 u36 36),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6270,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,(R (R Z7250 u82 82) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z449 65),(R Z4909 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5717 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3690,(R Z7639 u94 94),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z741 15),Z5088,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u70 Z1968 70),Z5834,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2961,(R Z6742 u10 10),Z2961,Z2961⟩,⟨Z3875,(R Z7776 u104 104),Z3875,Z3875⟩⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R Z6148 u10 10),Z2240,Z2240⟩,⟨Z3195,(R (R (R Z7126 u10 10) u94 94) u118 118),Z3195,Z3195⟩,(R (R Z4222 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4396 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1257,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1257,Z1257⟩,⟨Z2321,(R Z6184 u82 82),Z2321,Z2321⟩,⟨(R u127 Z3250 127),(R (R Z7157 u10 10) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4774 u20 20) u36 36) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5546 u36 36),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2504 u104 104),Z6432,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3536,(R Z7343 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z557 79),(R Z4958 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1787 u36 36),(R (R Z5758 u36 36) u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,(R Z6624 u118 118),Z2764,Z2764⟩,⟨Z3739,Z7681,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z764 15),Z5134,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5942 u116 116),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6865 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z4032,(R (R Z7831 u104 104) u116 116),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4518 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1290,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1290,Z1290⟩,⟨Z2352,(R Z6212 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u70 Z295 70),Z4820,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1504,Z5578,Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3613,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z656 79),(R Z5008 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1846,(R Z5791 u38 38),Z1846,Z1846⟩,⟨(R u127 Z2841 127),(R Z6663 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3774,(R (R Z7713 u94 94) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5164 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),(R Z6003 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z7070 u10 10) u85 85),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4654 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5299 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2383,Z6246,Z2383,Z2383⟩,⟨Z3324,(R (R Z7238 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4859 u36 36) u38 38),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5671 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6558 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3645,Z7592,Z3645,Z3645⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5060 u20 20) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1900,(R Z5815 u38 38),Z1900,Z1900⟩,⟨(R u49 Z2927 49),Z6698,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3830,(R Z7749 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5212 u20 20) u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2192,(R Z6118 u10 10),Z2192,Z2192⟩,⟨(R u127 Z3163 127),(R Z7113 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4200 u20 20) u84 84)⟩⟩,⟨⟨⟨Z152,(R Z4748 u76 76),Z152,Z152⟩,⟨Z1389,Z5516,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6280,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3460,(R Z7260 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z491,(R Z4918 u76 76),Z491,Z491⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5724 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6591 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3699,(R Z7645 u104 104),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z745 79),(R Z5105 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2001,(R Z5843 u106 106),Z2001,Z2001⟩,⟨Z2984,(R (R Z6757 u82 82) u104 104),Z2984,Z2984⟩,⟨Z3881,(R Z7788 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R Z1181 u85 85),(R (R Z5232 u20 20) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2246,(R Z6155 u10 10),Z2246,Z2246⟩,⟨Z3201,(R Z7132 u10 10),Z3201,Z3201⟩,(R (R Z4232 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4410,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1265,(R (R Z5262 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2329,(R Z6194 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R (R Z7161 u10 10) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4778 u20 20) u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1464,(R (R Z5552 u38 38) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6460,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3553,(R Z7348 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z585,(R (R Z4972 u76 76) u106 106),Z585,Z585⟩,⟨Z1797,(R (R Z5768 u36 36) u106 106),Z1797,Z1797⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6635 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3747,(R Z7689 u94 94),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z768 15),Z5140,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,(R Z5962 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R (R Z7042 u10 10) u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z4084 u36 36) u76 76),Z7839,(R (R Z4084 u36 36) u76 76),(R (R Z4084 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1297,(R (R (R Z5280 u20 20) u38 38) u84 84),Z1297,Z1297⟩,⟨Z2360,(R Z6220 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R (R Z7196 u82 82) u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4825,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1512,Z5587,Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6536,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3617,(R (R Z7470 u85 85) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z660 79),(R Z5031 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5796 u38 38) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),Z6670,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3797,(R (R Z7717 u94 94) u104 104),Z3797,Z3797⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5169,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2139,(R Z6018 u116 116),Z2139,Z2139⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R Z7081 u10 10) u85 85),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4678,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,(R (R Z5306 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2390,Z6254,Z2390,Z2390⟩,⟨Z3357,(R (R Z7242 u82 82) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z406,(R Z4868 u38 38),Z406,Z406⟩,⟨Z1606,Z5683,Z1606,Z1606⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6563 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3661,(R Z7617 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5064 u20 20) u38 38) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1918,(R Z5822 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2943 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3845,(R Z7753 u104 104),Z3845,Z3845⟩⟩,⟨⟨Z1038,(R (R Z5218 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2219,(R Z6132 u10 10),Z2219,Z2219⟩,⟨Z3175,(R Z7117 u10 10),Z3175,Z3175⟩,(R (R Z4208 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4756,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1394,(R Z5525 u106 106),Z1394,Z1394⟩,⟨Z2454,(R Z6287 u118 118),Z2454,Z2454⟩,⟨Z3488,(R (R Z7273 u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1712,Z5729,Z1712,Z1712⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6596 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3706,Z7655,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z750 79),Z5109,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,(R Z5851 u106 106),Z2016,Z2016⟩,⟨Z2990,(R Z6818 u94 94),Z2990,Z2990⟩,⟨Z3903,Z7814,Z3903,Z3903⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5238 u20 20) u38 38) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2264 u36 36),(R (R Z6160 u10 10) u116 116),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7136 u10 10),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,(R (R Z4239 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1274,(R (R Z5267 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2342,(R Z6202 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z7166 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u86 (R u70 Z283 70) 86),(R (R Z4783 u20 20) u84 84),(R u86 (R u70 Z283 70) 86),(R u86 (R u70 Z283 70) 86)⟩,⟨Z1471,(R Z5556 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2521 49),(R Z6487 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3575,Z7365,Z3575,Z3575⟩⟩,⟨⟨Z618,(R Z4976 u76 76),Z618,Z618⟩,⟨Z1808,(R Z5774 u36 36),Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R (R Z6643 u104 104) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3760,(R Z7700 u94 94),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z792 79),Z5147,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2105,Z5978,Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R (R Z7048 u10 10) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4108 u76 76),(R Z7850 u116 116),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4568 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1306,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1306,Z1306⟩,⟨(R Z2369 u38 38),(R (R Z6226 u82 82) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7220 u82 82) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4845,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1521 u22 22),(R Z5601 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2541,(R Z6542 u104 104),Z2541,Z2541⟩,⟨Z3632,(R Z7567 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),(R (R Z5039 u76 76) u106 106),(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5801 u38 38) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2860,(R Z6680 u116 116),Z2860,Z2860⟩,⟨Z3811,(R Z7726 u94 94),Z3811,Z3811⟩⟩,⟨⟨Z917,Z5178,Z917,Z917⟩,⟨Z2147,(R Z6024 u118 118),Z2147,Z2147⟩,⟨(R u63 Z3128 63),(R Z7101 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,Z5451,Z1364,Z1364⟩,⟨(R Z2397 u106 106),Z6262,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3397,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1631 u24 24),Z5702,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3680,(R Z7634 u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5068 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z6736 u10 10),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3861,Z7759,Z3861,Z3861⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5224 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,(R (R Z6143 u10 10) u104 104),Z2230,Z2230⟩,⟨Z3186,(R (R (R Z7121 u10 10) u94 94) u104 104),Z3186,Z3186⟩,(R (R (R Z4214 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4762,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1406,(R Z5532 u36 36),Z1406,Z1406⟩,⟨Z2477,(R (R Z6338 u85 85) u116 116),Z2477,Z2477⟩,⟨Z3495,(R (R Z7277 u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z512,(R (R (R Z4929 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨(R Z1737 u38 38),Z5739,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,(R Z6604 u104 104),Z2700,Z2700⟩,⟨Z3719,(R (R Z7670 u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z754 79),Z5114,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2025 u104 104),Z5859,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3004 124),(R (R Z6832 u94 94) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨(R (R Z3981 u20 20) u84 84),(R (R Z7821 u104 104) u118 118),(R (R Z3981 u20 20) u84 84),(R (R Z3981 u20 20) u84 84)⟩⟩,⟨⟨Z1235,(R (R Z5246 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u124 Z2276 124),(R Z6166 u10 10),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7147 u10 10),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,(R (R Z4250 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4374,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1251,(R (R Z5254 u20 20) u84 84),Z1251,Z1251⟩,⟨Z2316,(R (R Z6174 u82 82) u85 85),Z2316,Z2316⟩,⟨(R u63 Z3247 63),(R (R Z7154 u10 10) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4771 u20 20) u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u124 Z1424 124),(R (R Z5542 u36 36) u38 38),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2501 u104 104),Z6412,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3521,(R Z7325 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1763 u106 106),(R (R (R Z5754 u36 36) u38 38) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2743 113),(R Z6619 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3732,Z7678,Z3732,Z3732⟩⟩,⟨⟨(R u15 Z761 15),(R Z5131 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,Z5915,Z2039,Z2039⟩,⟨(R u63 Z3031 63),(R Z6841 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z4002,(R (R Z7828 u104 104) u118 118),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1287,Z1287⟩,⟨Z2348,(R (R Z6208 u82 82) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R (R Z7171 u10 10) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4817 u38 38),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5569 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3593,(R (R Z7427 u85 85) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z646 79),(R Z4996 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,(R Z5785 u36 36),Z1814,Z1814⟩,⟨(R u127 Z2834 127),Z6656,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R Z7707 u94 94),Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5159 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u106 106),Z5996,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3110 124),(R (R Z7061 u10 10) u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩,Z4136⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4620 u38 38),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1330,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1330,Z1330⟩,⟨Z2377,(R Z6234 u85 85),Z2377,Z2377⟩,⟨Z3318,(R Z7233 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z349,Z4855,Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5657,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6552,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3641,(R (R Z7586 u94 94) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u70 Z702 70),(R Z5051 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1896 u38 38),(R Z5810 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,(R Z6692 u116 116),Z2912,Z2912⟩,⟨Z3823,(R Z7741 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z961,Z5189,Z961,Z961⟩,⟨(R Z2162 u10 10),(R Z6108 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u127 Z3153 127),(R Z7109 u10 10),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4196 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4740 u76 76),Z139,Z139⟩,⟨Z1375,(R Z5512 u38 38),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6272,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3455,(R (R Z7254 u82 82) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z450 65),(R Z4910 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5718 u38 38) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6584,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3691,(R (R Z7640 u94 94) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z742 79),Z5102,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5838 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,(R Z6744 u10 10),Z2965,Z2965⟩,⟨Z3878,(R Z7778 u104 104),Z3878,Z3878⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5229 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R Z6151 u10 10),Z2241,Z2241⟩,⟨Z3196,(R (R Z7127 u10 10) u94 94),Z3196,Z3196⟩,(R (R Z4224 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4400,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1259,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1259,Z1259⟩,⟨Z2326,(R Z6186 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z7158 u10 10),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z4775 u20 20) u38 38) u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1447,(R Z5547 u36 36),Z1447,Z1447⟩,⟨(R Z2505 u104 104),(R Z6443 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3540,(R Z7344 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R Z562 u76 76),(R Z4963 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1788 u36 36),(R Z5762 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2774 u38 38),Z6627,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3741,(R Z7682 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z765 15),Z5137,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5943 u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6867 u104 104) u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,⟨Z4034,(R (R Z7832 u104 104) u118 118),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1292,(R (R (R Z5277 u20 20) u38 38) u84 84),Z1292,Z1292⟩,⟨Z2354,(R Z6214 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3273 63),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z300,Z4821,Z300,Z300⟩,⟨Z1506,Z5580,Z1506,Z1506⟩,⟨(R u113 Z2532 113),(R (R Z6526 u94 94) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3614,(R (R (R Z7441 u85 85) u94 94) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1848,(R Z5792 u38 38),Z1848,Z1848⟩,⟨(R u127 Z2846 127),(R Z6664 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3793,(R (R Z7714 u94 94) u104 104),Z3793,Z3793⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5165 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,(R Z6004 u104 104),Z2135,Z2135⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R (R Z7071 u10 10) u85 85) u94 94),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4657 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5300 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2384,Z6248,Z2384,Z2384⟩,⟨Z3326,(R (R Z7239 u82 82) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4860 u36 36),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5673 u38 38) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6559 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3647,(R Z7614 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z710,(R (R Z5061 u20 20) u84 84),Z710,Z710⟩,⟨Z1906,(R Z5817 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2930 49),Z6699,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3831,(R Z7750 u104 104),Z3831,Z3831⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5213 u20 20) u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2204,(R Z6120 u10 10),Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z7114 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4751 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1390,Z5520,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6282 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3464,(R (R Z7265 u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z502,(R (R (R Z4922 u20 20) u76 76) u84 84),Z502,Z502⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2645 u116 116),(R Z6592 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3701,Z7647,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z747 79),(R Z5106 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2002,(R Z5844 u106 106),Z2002,Z2002⟩,⟨(R Z2986 u60 60),(R Z6768 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩,⟨Z3884,(R Z7792 u118 118),Z3884,Z3884⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5234 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2249,(R Z6156 u10 10),Z2249,Z2249⟩,⟨Z3209,(R Z7133 u10 10),Z3209,Z3209⟩,(R (R Z4234 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1267,(R (R Z5263 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2330,(R Z6196 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3255 127),(R Z7162 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),(R (R Z4779 u20 20) u84 84),(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1465,(R Z5553 u38 38),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z6467 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3557,(R (R Z7350 u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z587 u10 10),(R Z4973 u76 76),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1798,(R (R Z5769 u36 36) u106 106),Z1798,Z1798⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6636 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3756,(R (R Z7690 u94 94) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z786 79),(R Z5141 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2086,(R Z5964 u82 82),Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R (R Z7043 u10 10) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z4096 u76 76) u106 106),(R Z7844 u118 118),(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨Z35,Z4550,Z35,Z35⟩,⟨Z1299,(R (R (R Z5281 u20 20) u38 38) u84 84),Z1299,Z1299⟩,⟨Z2361,(R (R Z6222 u82 82) u116 116),Z2361,Z2361⟩,⟨(R u127 Z3293 127),(R (R Z7201 u82 82) u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4827,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1513,(R Z5589 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3618,(R (R (R Z7471 u85 85) u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z669,(R Z5032 u76 76),Z669,Z669⟩,⟨(R Z1866 u104 104),(R (R Z5797 u38 38) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2852 127),Z6671,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R Z7723 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5173 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2141,(R Z6019 u116 116),Z2141,Z2141⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z7096 u10 10) u94 94),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R (R Z5307 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2394,Z6256,Z2394,Z2394⟩,⟨Z3359,(R (R Z7243 u82 82) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4869 u38 38) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1627 u24 24),Z5684,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R Z6564 u118 118),Z2594,Z2594⟩,⟨Z3663,Z7623,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5065 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R u113 Z2946 113),(R Z6707 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,Z7754,Z3847,Z3847⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z5219 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2223,(R Z6136 u10 10),Z2223,Z2223⟩,⟨Z3177,(R (R Z7118 u10 10) u94 94),Z3177,Z3177⟩,(R (R Z4210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4757,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨Z2465,(R Z6288 u118 118),Z2465,Z2465⟩,⟨Z3489,(R (R Z7274 u82 82) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4926 u20 20) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5731,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6599,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3708,Z7662,Z3708,Z3708⟩⟩,⟨⟨(R u79 Z751 79),Z5110,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2019,Z5853,Z2019,Z2019⟩,⟨(R u124 Z2992 124),Z6824,(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨(R (R Z3907 u20 20) u84 84),(R Z7818 u104 104),(R (R Z3907 u20 20) u84 84),(R (R Z3907 u20 20) u84 84)⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6162 u10 10) u118 118),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R Z3226 u94 94),(R (R Z7138 u10 10) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R (R Z4240 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4478 u38 38),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1282,(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),Z1282,Z1282⟩,⟨Z2343,(R Z6203 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3259 127),(R (R Z7167 u10 10) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4799,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1492,(R Z5558 u38 38),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6494 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,(R Z7379 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z621 15),(R Z4978 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,(R Z5775 u36 36),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R (R Z6644 u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,(R Z7701 u94 94),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z793 79),(R Z5153 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2107,(R Z5986 u94 94),Z2107,Z2107⟩,⟨(R u124 Z3100 124),(R (R Z7049 u10 10) u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨(R (R Z4121 u20 20) u84 84),(R Z7851 u118 118),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4574 u36 36),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1311 u10 10),(R (R Z5288 u20 20) u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2370 u38 38),(R (R Z6227 u82 82) u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7222 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4851,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1522 u22 22),(R Z5619 u38 38),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2542 49),(R Z6543 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3633,Z7573,Z3633,Z3633⟩⟩,⟨⟨(R Z694 u10 10),(R Z5043 u76 76),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5802 u38 38),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2871,(R Z6683 u118 118),Z2871,Z2871⟩,⟨Z3813,(R (R Z7727 u94 94) u116 116),Z3813,Z3813⟩⟩,⟨⟨Z935,Z5179,Z935,Z935⟩,⟨Z2148,Z6027,Z2148,Z2148⟩,⟨(R u63 Z3137 63),(R Z7102 u10 10),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4733 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1367,(R Z5490 u106 106),Z1367,Z1367⟩,⟨(R Z2399 u106 106),Z6264,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3434,(R (R Z7247 u82 82) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z441 65),(R Z4906 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1649 88),Z5704,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3684,(R Z7635 u94 94),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5069 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1955,Z5829,Z1955,Z1955⟩,⟨(R u113 Z2955 113),(R (R Z6737 u10 10) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3866,Z7762,Z3866,Z3866⟩⟩,⟨⟨Z1129,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1129,Z1129⟩,⟨Z2236,(R (R Z6144 u10 10) u104 104),Z2236,Z2236⟩,⟨Z3191,(R (R Z7123 u10 10) u94 94),Z3191,Z3191⟩,(R (R (R Z4215 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4764,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5533 u38 38),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2478,(R (R Z6339 u85 85) u116 116),Z2478,Z2478⟩,⟨Z3496,(R Z7283 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1750,Z5747,Z1750,Z1750⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3725,(R (R Z7671 u104 104) u118 118),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z755 79),Z5115,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2027 u104 104),Z5863,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3006 124),(R Z6835 u94 94),(R u124 Z3006 124),(R u124 Z3006 124)⟩,⟨(R (R Z3982 u20 20) u84 84),(R Z7822 u104 104),(R (R Z3982 u20 20) u84 84),(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨Z1236,(R (R Z5247 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u124 Z2285 124),(R Z6167 u10 10),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3235 63),(R Z7148 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4252 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1254,(R (R Z5255 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2318,(R (R Z6176 u82 82) u85 85),Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R (R (R Z7155 u10 10) u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4772 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u124 Z1427 124),(R Z5543 u36 36),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2502 u104 104),Z6416,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3524,(R Z7332 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R (R Z5755 u36 36) u38 38),Z1765,Z1765⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6620 u116 116),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3733,(R Z7679 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z762 15),Z5132,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,(R Z5926 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3036 63),(R Z6863 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z4006,(R Z7829 u104 104),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4502,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1288,(R (R (R Z5273 u20 20) u36 36) u84 84),Z1288,Z1288⟩,⟨Z2349,(R Z6210 u82 82),Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R (R Z7172 u10 10) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u86 (R u70 Z292 70) 86),Z4818,(R u86 (R u70 Z292 70) 86),(R u86 (R u70 Z292 70) 86)⟩,⟨Z1501,(R Z5571 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2529 113),(R Z6511 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3595,(R Z7429 u85 85),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z647 79),(R Z4998 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,(R (R Z5789 u38 38) u106 106),Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z6658,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,(R Z7708 u94 94),Z3767,Z3767⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5160 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),Z5998,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3113 124),(R Z7062 u10 10),(R u124 Z3113 124),(R u124 Z3113 124)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5295 u20 20) u84 84) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2378,Z6242,Z2378,Z2378⟩,⟨Z3320,(R (R Z7236 u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z353,Z4856,Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5659,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6554,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3642,(R Z7587 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z704,(R (R Z5058 u20 20) u84 84),Z704,Z704⟩,⟨Z1897,(R Z5811 u38 38),Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z6695 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3826,Z7743,Z3826,Z3826⟩⟩,⟨⟨Z962,(R (R Z5208 u20 20) u84 84),Z962,Z962⟩,⟨Z2189,(R (R Z6110 u10 10) u85 85),Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7110 u10 10),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4197 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4743 u76 76),Z141,Z141⟩,⟨Z1381,(R Z5514 u106 106),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6276,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,(R (R Z7255 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z452 65),(R Z4915 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5719 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6588,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3694,(R (R Z7641 u94 94) u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z743 79),Z5103,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,(R Z5839 u106 106),Z1977,Z1977⟩,⟨Z2971,(R Z6747 u10 10),Z2971,Z2971⟩,⟨Z3879,(R (R Z7780 u104 104) u118 118),Z3879,Z3879⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5230 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2242,(R Z6152 u10 10),Z2242,Z2242⟩,⟨Z3197,(R (R Z7130 u10 10) u104 104),Z3197,Z3197⟩,(R (R (R Z4226 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4404,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,(R (R Z5260 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2327,(R Z6187 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R Z7159 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4776 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,(R Z5550 u36 36),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6450 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3542,(R Z7345 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z574,(R (R Z4969 u36 36) u76 76),Z574,Z574⟩,⟨(R Z1789 u36 36),(R Z5764 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),(R Z6631 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3745,(R Z7683 u118 118),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z766 15),(R Z5138 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5947 u118 118),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7040 u10 10) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨(R (R (R Z4056 u20 20) u76 76) u84 84),Z7833,(R (R (R Z4056 u20 20) u76 76) u84 84),(R (R (R Z4056 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4526 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1293,(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),Z1293,Z1293⟩,⟨Z2355,(R Z6216 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3274 63),(R (R Z7192 u82 82) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4822,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1507,Z5583,Z1507,Z1507⟩,⟨(R u113 Z2533 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3615,(R (R Z7446 u85 85) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5029 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1853,(R Z5793 u38 38),Z1853,Z1853⟩,⟨(R u127 Z2847 127),(R Z6667 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3794,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5167,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2137,Z6008,Z2137,Z2137⟩,⟨(R u124 Z3120 124),(R (R (R Z7075 u10 10) u85 85) u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4658 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R (R Z5303 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2388,(R Z6250 u94 94),Z2388,Z2388⟩,⟨Z3328,(R (R Z7240 u82 82) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4864 u36 36),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5674 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6560 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3649,(R (R Z7615 u104 104) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z5062 u20 20) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1911,(R Z5818 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R (R Z6702 u116 116) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3842,(R (R Z7751 u104 104) u116 116),Z3842,Z3842⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5214 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2212,(R (R Z6126 u10 10) u94 94),Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R (R Z7115 u10 10) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4204 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4753,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1392,(R Z5522 u36 36),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6283 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,(R Z7267 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5727,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6594 u118 118),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3703,(R Z7649 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z748 79),Z5107,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2003,(R Z5846 u106 106),Z2003,Z2003⟩,⟨(R Z2987 u60 60),(R (R Z6782 u85 85) u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3885,(R (R Z7801 u104 104) u118 118),Z3885,Z3885⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5236 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2255,(R (R Z6158 u10 10) u116 116),Z2255,Z2255⟩,⟨Z3215,(R (R Z7134 u10 10) u116 116),Z3215,Z3215⟩,(R (R Z4236 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4444 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1268,(R (R Z5264 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2331,(R Z6198 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R Z7163 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R (R Z4780 u20 20) u84 84),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1467,(R Z5554 u38 38),Z1467,Z1467⟩,⟨(R u49 Z2515 49),(R Z6468 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3559,(R (R Z7351 u94 94) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z588 u10 10),(R Z4974 u76 76),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1799,(R (R Z5770 u36 36) u106 106),Z1799,Z1799⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6639 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3758,(R (R Z7694 u94 94) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z787 79),Z5142,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2096,Z5966,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R (R (R Z7046 u10 10) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4098 u76 76),Z7845,(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4554 u36 36) u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1301,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1301,Z1301⟩,⟨Z2364,(R (R Z6223 u82 82) u116 116),Z2364,Z2364⟩,⟨(R u127 Z3294 127),(R Z7215 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4838,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1516,Z5597,Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3619,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z671,(R Z5033 u76 76),Z671,Z671⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5798 u38 38) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2855,Z6676,Z2855,Z2855⟩,⟨Z3800,(R (R Z7724 u94 94) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R Z888 u20 20),(R Z5174 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2142,(R Z6022 u118 118),Z2142,Z2142⟩,⟨(R u63 Z3125 63),(R Z7097 u10 10),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R Z5309 u20 20) u84 84),Z1356,Z1356⟩,⟨(R Z2395 u106 106),Z6258,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3392,(R (R Z7244 u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z434 65),(R Z4872 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1629,(R Z5692 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z6566,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3665,Z7626,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1920,Z5824,Z1920,Z1920⟩,⟨(R u113 Z2947 113),(R Z6708 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3849,Z7755,Z3849,Z3849⟩⟩,⟨⟨(R Z1045 u22 22),(R (R Z5222 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2224,(R Z6138 u10 10),Z2224,Z2224⟩,⟨Z3182,(R (R Z7119 u10 10) u94 94),Z3182,Z3182⟩,(R (R Z4212 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4760,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1397,Z5528,Z1397,Z1397⟩,⟨Z2475,Z6292,Z2475,Z2475⟩,⟨Z3491,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5737 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6600,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3710,(R Z7668 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z752 79),Z5111,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2022,Z5854,Z2022,Z2022⟩,⟨(R u124 Z2995 124),(R Z6829 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3978,(R Z7819 u104 104),Z3978,Z3978⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5243 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2273,(R (R Z6163 u10 10) u118 118),Z2273,Z2273⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7144 u10 10),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,(R (R Z4242 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4480 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1283,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1283,Z1283⟩,⟨Z2344,(R Z6204 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R (R Z7168 u10 10) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),Z4802,(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5566 u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2525 113),(R Z6495 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3582,(R (R Z7381 u104 104) u118 118),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4981 u36 36) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1811,(R Z5779 u36 36),Z1811,Z1811⟩,⟨(R u63 Z2815 63),(R (R Z6647 u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,(R (R Z7702 u94 94) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z794 79),(R Z5156 u36 36),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2109,Z5990,Z2109,Z2109⟩,⟨(R u124 Z3101 124),(R (R Z7052 u10 10) u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩,⟨(R (R Z4122 u20 20) u84 84),(R (R Z7852 u116 116) u118 118),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4592 u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1317,(R (R Z5289 u20 20) u84 84),Z1317,Z1317⟩,⟨(R Z2372 u38 38),(R (R Z6228 u82 82) u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3298 127),(R Z7226 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4852 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1525 u22 22),(R Z5653 u36 36),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2543 49),(R Z6544 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3635,Z7577,Z3635,Z3635⟩⟩,⟨⟨(R Z695 u6 6),(R Z5044 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1871,(R Z5803 u38 38),Z1871,Z1871⟩,⟨(R Z2883 u24 24),(R Z6684 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3814,(R (R (R Z7730 u94 94) u116 116) u118 118),Z3814,Z3814⟩⟩,⟨⟨(R Z940 u20 20),Z5183,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2150,(R (R Z6102 u10 10) u82 82),Z2150,Z2150⟩,⟨(R u63 Z3140 63),(R Z7106 u10 10),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,Z5509,Z1369,Z1369⟩,⟨(R Z2400 u106 106),(R Z6266 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3437,(R Z7248 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z446 65),(R Z4907 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1650 88),(R Z5713 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2609 49),(R Z6575 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3686,(R (R Z7636 u94 94) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5070 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u70 Z1957 70),Z5831,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2956 113),(R Z6738 u10 10),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3868,Z7765,Z3868,Z3868⟩⟩,⟨⟨Z1141,(R (R (R Z5226 u20 20) u38 38) u84 84),Z1141,Z1141⟩,⟨Z2237,(R Z6146 u10 10),Z2237,Z2237⟩,⟨Z3193,(R (R Z7124 u10 10) u94 94),Z3193,Z3193⟩,(R (R (R Z4216 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨Z194,Z4765,Z194,Z194⟩,⟨(R (R Z1419 u20 20) u60 60),(R Z5535 u106 106),(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨Z2479,(R (R Z6343 u85 85) u118 118),Z2479,Z2479⟩,⟨Z3498,(R Z7286 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1759 u106 106),Z5749,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2707 49),Z6612,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3726,(R Z7672 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z757 79),Z5116,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2028 u104 104),Z5865,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3016 u106 106),(R (R Z6836 u94 94) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨(R (R Z3983 u20 20) u84 84),(R Z7823 u104 104),(R (R Z3983 u20 20) u84 84),(R (R Z3983 u20 20) u84 84)⟩⟩,⟨⟨Z1239,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1239,Z1239⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6168 u10 10),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),(R Z7151 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4388 u38 38),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1256,(R (R Z5257 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2319,(R Z6182 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R (R (R Z7156 u10 10) u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4773 u20 20) u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u124 Z1433 124),(R (R Z5544 u36 36) u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2503,(R Z6423 u104 104),Z2503,Z2503⟩,⟨Z3525,Z7338,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z556 79),(R Z4952 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1786 u36 36),(R (R Z5757 u36 36) u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,(R Z6623 u118 118),Z2755,Z2755⟩,⟨Z3735,(R Z7680 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z763 15),Z5133,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2050,Z5931,Z2050,Z2050⟩,⟨(R u63 Z3037 63),(R Z6864 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4024 u106 106),(R (R (R Z7830 u104 104) u116 116) u118 118),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1289,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1289,Z1289⟩,⟨Z2351,(R Z6211 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u86 (R u70 Z293 70) 86),(R Z4819 u106 106),(R u86 (R u70 Z293 70) 86),(R u86 (R u70 Z293 70) 86)⟩,⟨Z1503,Z5573,Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3602,(R (R Z7434 u85 85) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5002 u36 36) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R Z5790 u38 38),Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6660,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,(R (R Z7709 u94 94) u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5161 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),Z6000,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3116 124),(R Z7067 u10 10),(R u124 Z3116 124),(R u124 Z3116 124)⟩,Z4142⟩⟩,⟨⟨⟨Z88,(R Z4652 u106 106),Z88,Z88⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5297 u20 20) u84 84) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2382,Z6244,Z2382,Z2382⟩,⟨Z3322,(R Z7237 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4858,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5668 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6556,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3644,(R Z7590 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z5059 u20 20) u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1899,(R Z5813 u38 38),Z1899,Z1899⟩,⟨(R u49 Z2921 49),(R Z6696 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,(R Z7748 u104 104),Z3829,Z3829⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5209 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2191,(R (R Z6112 u10 10) u85 85),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R (R Z7111 u10 10) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4199 u20 20) u84 84)⟩⟩,⟨⟨⟨Z146,(R Z4747 u76 76),Z146,Z146⟩,⟨Z1388,Z5515,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6278,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,(R (R Z7258 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z455,(R Z4917 u76 76),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5722 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6590 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,(R Z7642 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z744 79),Z5104,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,(R Z5840 u106 106),Z1978,Z1978⟩,⟨Z2982,(R (R Z6753 u82 82) u94 94),Z2982,Z2982⟩,⟨Z3880,(R Z7781 u104 104),Z3880,Z3880⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z5231 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2243,(R Z6154 u10 10),Z2243,Z2243⟩,⟨Z3200,(R Z7131 u10 10),Z3200,Z3200⟩,(R (R (R Z4228 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4406,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1262,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1262,Z1262⟩,⟨Z2328,(R (R Z6190 u82 82) u94 94),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R (R Z7160 u10 10) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1455,(R Z5551 u38 38),Z1455,Z1455⟩,⟨(R u49 Z2510 49),Z6454,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3543,(R (R Z7346 u94 94) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z582,(R Z4971 u76 76),Z582,Z582⟩,⟨Z1796,(R Z5765 u36 36),Z1796,Z1796⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6632 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3746,(R Z7688 u94 94),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z767 15),(R Z5139 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R Z5958 u10 10),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7041 u10 10) u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨(R Z4078 u76 76),Z7836,(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1295,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1295,Z1295⟩,⟨Z2358,(R Z6218 u82 82),Z2358,Z2358⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7195 u82 82) u85 85) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,Z5585,Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6534,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3616,(R (R Z7461 u85 85) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z659 79),(R Z5030 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1859,(R Z5795 u38 38),Z1859,Z1859⟩,⟨(R u127 Z2849 127),(R Z6668 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3795,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3795,Z3795⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5168,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2138,Z6016,Z2138,Z2138⟩,⟨(R u124 (R Z3121 u116 116) 124),(R (R Z7078 u10 10) u85 85),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4660 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1343,(R (R Z5304 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2389,(R Z6252 u94 94),Z2389,Z2389⟩,⟨Z3352,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4865 u36 36),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5677 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6562 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3651,(R (R Z7616 u104 104) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1912,(R Z5819 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2940 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3843,(R (R Z7752 u104 104) u118 118),Z3843,Z3843⟩⟩,⟨⟨Z969,(R (R (R Z5215 u20 20) u84 84) u106 106),Z969,Z969⟩,⟨Z2217,(R Z6130 u10 10),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R (R Z7116 u10 10) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4755,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1393,(R Z5523 u38 38),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,(R (R Z7272 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4924 u20 20) u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5728,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z6595 u118 118),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3704,(R Z7650 u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z749 79),(R Z5108 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2015,(R Z5849 u106 106),Z2015,Z2015⟩,⟨(R Z2989 u60 60),(R Z6807 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩,⟨Z3886,(R Z7813 u118 118),Z3886,Z3886⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6159 u10 10) u116 116),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R Z3224 u118 118),(R (R Z7135 u10 10) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z4238 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4468,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1273,(R (R Z5265 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2338,(R Z6200 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R Z7165 u10 10) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4781 u20 20) u84 84),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1470,(R Z5555 u38 38),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6484 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3566,(R Z7355 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z590,(R Z4975 u76 76),Z590,Z590⟩,⟨Z1800,(R (R Z5773 u36 36) u106 106),Z1800,Z1800⟩,⟨Z2806,(R Z6640 u104 104),Z2806,Z2806⟩,⟨Z3759,(R (R Z7698 u94 94) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z788 79),Z5144,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2104,Z5968,Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R (R Z7047 u10 10) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4100 u76 76),(R (R Z7849 u116 116) u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4564 u36 36) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1303,(R (R (R Z5284 u20 20) u38 38) u84 84),Z1303,Z1303⟩,⟨Z2367,(R (R Z6224 u82 82) u116 116),Z2367,Z2367⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7216 u82 82) u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4844,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1519,(R Z5598 u36 36),Z1519,Z1519⟩,⟨(R u113 Z2540 113),(R Z6541 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3620,(R Z7479 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R (R Z5038 u76 76) u106 106),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R Z1868 u116 116),(R (R Z5799 u38 38) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2859,(R Z6679 u116 116),Z2859,Z2859⟩,⟨Z3810,(R (R Z7725 u94 94) u118 118),Z3810,Z3810⟩⟩,⟨⟨(R Z889 u22 22),(R Z5177 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2144,(R Z6023 u118 118),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R (R Z7100 u10 10) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4696,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R Z5311 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2396 u106 106),Z6260,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3395,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z437 65),(R Z4873 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1630 u24 24),Z5694,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),Z6567,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3668,(R Z7633 u94 94),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5067 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1922,Z5825,Z1922,Z1922⟩,⟨(R u113 Z2952 113),(R Z6711 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,Z7758,Z3854,Z3854⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5223 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R Z6140 u10 10),Z2229,Z2229⟩,⟨Z3185,(R (R Z7120 u10 10) u94 94),Z3185,Z3185⟩,(R (R (R Z4213 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4761 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1400,Z5531,Z1400,Z1400⟩,⟨Z2476,(R Z6310 u85 85),Z2476,Z2476⟩,⟨Z3493,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1736 u36 36),Z5738,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),(R Z6603 u104 104),(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3718,(R Z7669 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z753 79),Z5112,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2024 u104 104),Z5856,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3002 124),(R Z6830 u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨Z3980,(R (R Z7820 u104 104) u116 116),Z3980,Z3980⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5244 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u124 Z2274 124),(R (R Z6164 u10 10) u118 118),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7145 u10 10) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,(R (R Z4244 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4482,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1285,(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),Z1285,Z1285⟩,⟨Z2345,(R (R Z6206 u82 82) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R Z7169 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z288 70),Z4814,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5567 u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2526 113),(R Z6500 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3585,(R Z7382 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4984 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,(R Z5780 u36 36),Z1812,Z1812⟩,⟨(R u63 Z2824 63),(R (R Z6648 u104 104) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3763,(R (R Z7705 u94 94) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z810 u76 76),(R Z5157 u38 38),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2121,Z5992,Z2121,Z2121⟩,⟨(R u124 Z3107 124),(R Z7056 u10 10),(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4598 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1318,(R (R Z5291 u20 20) u84 84),Z1318,Z1318⟩,⟨(R Z2374 u38 38),(R Z6230 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3300 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4853,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1553,Z5655,Z1553,Z1553⟩,⟨(R u49 Z2544 49),Z6546,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3637,(R (R Z7581 u94 94) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),(R Z5047 u76 76),(R (R Z696 u6 6) u10 10),(R (R Z696 u6 6) u10 10)⟩,⟨(R Z1892 u38 38),(R Z5806 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2884 u24 24),Z6687,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3816,(R Z7734 u104 104),Z3816,Z3816⟩⟩,⟨⟨(R Z941 u20 20),Z5186,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2153,(R (R Z6104 u10 10) u82 82),Z2153,Z2153⟩,⟨(R u127 Z3151 127),(R (R Z7107 u10 10) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4736 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1370,Z5510,Z1370,Z1370⟩,⟨Z2401,(R Z6268 u104 104),Z2401,Z2401⟩,⟨Z3451,(R Z7249 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z447 65),(R Z4908 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1655 u94 94),(R Z5716 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6576 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3689,(R Z7638 u94 94),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5072 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u70 Z1959 70),Z5832,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2958 113),(R (R Z6741 u10 10) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,(R (R Z7766 u116 116) u118 118),Z3874,Z3874⟩⟩,⟨⟨Z1142,(R (R Z5227 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2238,(R Z6147 u10 10),Z2238,Z2238⟩,⟨Z3194,(R (R (R Z7125 u10 10) u94 94) u116 116),Z3194,Z3194⟩,(R (R (R Z4218 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4769 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1420 u20 20) u60 60),Z5536,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2492,(R Z6347 u85 85),Z2492,Z2492⟩,⟨Z3506,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1760 u106 106),Z5751,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3727,Z7673,Z3727,Z3727⟩⟩,⟨⟨(R u15 Z759 15),Z5127,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z5875,Z2029,Z2029⟩,⟨Z3018,(R (R Z6837 u94 94) u118 118),Z3018,Z3018⟩,⟨(R (R Z3984 u20 20) u84 84),(R Z7826 u104 104),(R (R Z3984 u20 20) u84 84),(R (R Z3984 u20 20) u84 84)⟩⟩,⟨⟨Z1242,(R (R (R Z5249 u20 20) u38 38) u84 84),Z1242,Z1242⟩,⟨Z2295,(R Z6170 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R (R Z7152 u10 10) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23738 ok23738)
