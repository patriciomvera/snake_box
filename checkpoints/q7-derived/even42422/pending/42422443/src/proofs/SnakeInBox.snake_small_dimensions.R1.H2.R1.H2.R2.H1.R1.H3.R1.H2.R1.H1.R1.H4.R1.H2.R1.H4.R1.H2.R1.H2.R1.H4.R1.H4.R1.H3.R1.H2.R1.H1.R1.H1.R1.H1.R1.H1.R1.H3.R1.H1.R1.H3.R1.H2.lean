import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34725 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342667) (lf 107763548586026) (lf 90119)) (node (lf 57728185999397) (lf 136347495284760) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101424440460528091144) (lf 1008908577555415098) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 1044909888126124040) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3375485) (lf 936849885348102200) (lf 13624270987)) (node (lf 7583670289) (lf 1116978477548290076) (lf 7583670289) (lf 7583670289)) (node (lf 62127843434513) (lf 1008926170815397978) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 1062958370958917644) (lf 7852679219) (lf 7852679219))) (node (node (lf 954848892909928580) (lf 113262784528448) (lf 114362497499206) (lf 954848892909928580)) (node (lf 4362543159) (lf 981877083783823400) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248573974) (lf 12819251250) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 8117450179329202356244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 1008885487811018768) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 1008900882047959084) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 1044909887320064008) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 909830483788398628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7453367409167124955186) (lf 1597587)) (node (lf 32438747504683) (lf 117653516058648) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 113257214492736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080077480) (lf 93461307228172) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 5301985295) (lf 89619862257680) (lf 882808888842813500) (lf 5301985295)) (node (lf 1089971177395601554) (lf 1116978477548437532) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123159329751184) (lf 14966390792) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147495) (lf 15570108428) (lf 8121147495) (lf 8121147495))) (node (node (lf 84626873552489231146975240) (lf 138551552344136) (lf 8707854105766852788298) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 9298122875837170237480) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 891820483057057855) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606779068) (lf 115458653700116) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627507527822) (lf 1134986279256588304) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 123151745286190) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005126304) (lf 765686706262540296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490079) (lf 13288128548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 8560280139982768406578) (lf 4764803079)) (node (lf 59926403964941) (lf 1117009263874179096) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315529741) (lf 136347495825472) (lf 7315529741) (lf 7315529741)) (node (lf 7584194661) (lf 11408850956) (lf 7584194661) (lf 7584194661))) (node (node (lf 87970662170760) (lf 92363272028195) (lf 8707908141265799938108) (lf 87970662170760)) (node (lf 3825508373) (lf 9298167905236374257692) (lf 3825508373) (lf 3825508373)) (node (lf 120410953375891) (lf 81370236092436) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393785) (lf 9932406804) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627475) (lf 1116971880478343184) (lf 990907374527807570) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 1008900880973807660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369947) (lf 1062958370959122502) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 936839987327189028) (lf 2056431) (lf 2056431))) (node (node (lf 319523) (lf 981870486713761816) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1117009263874179118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 7305712368694143107080) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 950308) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 8707746009480191049784) (lf 40134926082057)) (node (lf 3154436111) (lf 8043537106642709839900) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 138546787516488) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 1062950674377408524) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 10939269166) (lf 115461874925636) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 963862685005758504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 111057050353700) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 801722105317441556) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 9297915697060171284496) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 981879282807078956) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 15839256684) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657969217) (lf 936846584397053988) (lf 8657969217) (lf 8657969217))) (node (node (lf 1035927981061849222) (lf 94561087356952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575865442498) (lf 1135007169977516086) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 129757943210180) (lf 882780301540491272) (lf 129757943210180) (lf 129757943210180)) (node (lf 3547567) (lf 882796794214907942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 114360618450986) (lf 1138821)) (node (lf 7046766601) (lf 954863182198259736) (lf 7046766601) (lf 7046766601)) (node (lf 6107553867) (lf 981886980865081402) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642313) (lf 801722100888010764) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 909820593553129611) (lf 3473789) (lf 129754720993336) (lf 909820593553129611)) (node (lf 7583834129) (lf 819740901605031964) (lf 7583834129) (lf 7583834129)) (node (lf 7584096337) (lf 1135030259722092640) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 13556596748) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 123158389325888) (lf 129755660517446) (lf 1677910023)) (node (lf 35737953558569) (lf 1134999473396121640) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 846777891391242296) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 7453376399873705295892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 819734301314039824) (lf 1319063) (lf 1319063)) (node (lf 139100906021037) (lf 100059853537326) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 6124985639985762959368) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1044938474622779428) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 882803391284674610) (lf 1409359877)) (node (lf 129205167038635) (lf 136347495432216) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436432397) (lf 1117009263874179136) (lf 5436432397) (lf 5436432397)) (node (lf 7181262891) (lf 107756703219724) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 10939269144) (lf 111063291478076) (lf 13892706443)) (node (lf 3825623077) (lf 1008892084880998428) (lf 3825623077) (lf 3825623077)) (node (lf 63228026200147) (lf 6375637004) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130803) (lf 120954064437260) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598984) (lf 123158389456992) (lf 120960238452816) (lf 10330428900450345598984)) (node (lf 136901614297257) (lf 9298167911833444024360) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 13154115652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 120956211920916) (lf 1056891) (lf 1056891))) (node (node (lf 4362346525) (lf 954842293356625936) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 116553870278702) (lf 565315) (lf 565315)) (node (lf 876647) (lf 891787497707962376) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 936859778536783908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 1062947376379822130) (lf 11208302727)) (node (lf 4094009357) (lf 1135026961187029016) (lf 4094009357) (lf 4094009357)) (node (lf 7315628045) (lf 113257214492744) (lf 7315628045) (lf 7315628045)) (node (lf 8389500973) (lf 846774590507466764) (lf 8389500973) (lf 8389500973))) (node (node (lf 936836693155233928) (lf 92369916395560) (lf 891820486144081988) (lf 936836693155233928)) (node (lf 7852236837) (lf 774711497971826728) (lf 7852236837) (lf 7852236837)) (node (lf 8043744303020015894674) (lf 9932890132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 7748380189865518874644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 702640714223419408) (lf 14764900444) (lf 14698373275)) (node (lf 103916399583387) (lf 819749694476828716) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 14966931530) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 801734195516096548) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 774711497837576216) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 119854284357678) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 801715508247674888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 127551134302244) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92918464454791) (lf 3539313) (lf 8560181064089500958776) (lf 92918464454791)) (node (lf 3154485265) (lf 9297915703657241051164) (lf 3154485265) (lf 3154485265)) (node (lf 8781650092566125297862) (lf 963883577471844430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 12616957964) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 123156241842222) (lf 120959433146436) (lf 1220629)) (node (lf 135802102669491) (lf 1134999473395974184) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509764628) (lf 120952655151140) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599027) (lf 101165002326036) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 7895981161854204739600) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094124061) (lf 1135001672419377196) (lf 4094124061) (lf 4094124061)) (node (lf 123709890928797) (lf 950367) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249018081) (lf 97864319909924) (lf 17249018081) (lf 17249018081))) (node (node (lf 22542605918217) (lf 954857684640038936) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 1135007169977581622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 8560199052099731406856) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 909818391979180070) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 101167015591986) (lf 1138823)) (node (lf 128104447402121) (lf 1135007169977434136) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385788735498) (lf 116553870278720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807456308923179341512744) (lf 891794094777597964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020038157) (lf 3383707) (lf 1044936276405190712) (lf 3020038157)) (node (lf 3959873587) (lf 9297996768450533867548) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 860280996443275272) (lf 53331750363153) (lf 53331750363153)) (node (lf 1126035163082014898) (lf 111058459639820) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12282159251) (lf 13087146048) (lf 1062958371496099910) (lf 12282159251)) (node (lf 66524279136297) (lf 1008898681950765096) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 936853738202202168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180221) (lf 891794097865015316) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269911) (lf 837748703044780048) (lf 1269911) (lf 1269911)) (node (lf 138551150198956) (lf 102259413696558) (lf 138551150198956) (lf 138551150198956)) (node (lf 106390194929471084095471648) (lf 6936642379230459625480) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522841) (lf 909834881834975268) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8707773027779420438578) (lf 4630618117)) (node (lf 1053936882281627786) (lf 123151745351704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7315628107) (lf 1117010363385823296) (lf 7315628107) (lf 7315628107)) (node (lf 15906726059) (lf 294924) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 136352529055768) (lf 8560226102284798001212) (lf 1140973577)) (node (lf 4094058517) (lf 8043735265026314502172) (lf 4094058517) (lf 4094058517)) (node (lf 102157552558725185994768402) (lf 111063492804620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 765693303332306964) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 756683904919994384) (lf 8560280156475442823248) (lf 1946378251)) (node (lf 136351858475176) (lf 819749693805674540) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956382669815962) (lf 1062957271447494724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 8707854076080038838292) (lf 974959) (lf 974959))) (node (node (lf 6509830169) (lf 9150593946049359642640) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 136347495497774) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1044909887320260616) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 13959299108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 8560136028093227171896) (lf 11208417415)) (node (lf 59926403915789) (lf 136347495825432) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1135023662652096584) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1062947375842476044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570207763) (lf 94562295316515) (lf 8117477227315245695044) (lf 5570207763)) (node (lf 11363716799950966112276) (lf 774711502401011752) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1744981) (lf 105015306240036) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 765693308298412052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 756683905322778640) (lf 1044956067614490716) (lf 51131384569877)) (node (lf 138001260109995) (lf 9297978762848117375020) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 14093639762) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 11408850980) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811084653856798556166) (lf 92363808899096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 136347495825454) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181)) (node (lf 3244349) (lf 7231952430489609371686) (lf 3244349) (lf 3244349)))) (node (node (node (lf 92368171745412) (lf 3408249) (lf 111063023042616) (lf 92368171745412)) (node (lf 7583686697) (lf 7822194192156302082076) (lf 7583686697) (lf 7583686697)) (node (lf 8781650092016033906830) (lf 963886876006727764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 936856480001851404) (lf 7584194665) (lf 7584194665))) (node (node (lf 1677893637) (lf 100066497396790) (lf 8707854102468317904964) (lf 1677893637)) (node (lf 135801968418983) (lf 9150404808059149271080) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 12819152934) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 103364025614356) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939732) (lf 9297933711458680799248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575917) (lf 1135001672419442732) (lf 4362575917) (lf 4362575917)) (node (lf 1008927827197329564) (lf 129757338304620) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195139) (lf 909828284765110308) (lf 3195139) (lf 3195139))) (node (node (lf 7046766631) (lf 1116987273641295896) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 1116992771199991862) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 936823497069035528) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 127554489745446) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 7674692309255023198258) (lf 1204363)) (node (lf 127554691580040) (lf 1135009369000722456) (lf 127554691580040) (lf 127554691580040)) (node (lf 1053962173398212802) (lf 7516782656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080093924) (lf 990873288056143884) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1171471) (lf 107212047761424) (lf 7674728343549600366652) (lf 1171471)) (node (lf 133602945163411) (lf 963856087936139292) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573265) (lf 909832137216704520) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566549) (lf 1044949469739221004) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429905047) (lf 138551552344128) (lf 120959835799626) (lf 14429905047)) (node (lf 8120705081) (lf 927833889731887144) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357961242) (lf 990896933730746424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 114359142055956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237135) (lf 981863889644290064) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 113254932676654) (lf 516155) (lf 516155)) (node (lf 141302345375905) (lf 8559955857719852957704) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 1062957271447273508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 120958225186866) (lf 13221666949)) (node (lf 3020251149) (lf 1008919572671741976) (lf 3020251149) (lf 3020251149)) (node (lf 7315529797) (lf 1117012562409111616) (lf 7315529797) (lf 7315529797)) (node (lf 16846250155) (lf 7784923148) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957257) (lf 89620667170844) (lf 127555966140476) (lf 5435957257)) (node (lf 7852154901) (lf 8265123215508996046876) (lf 7852154901) (lf 7852154901)) (node (lf 120410953392339) (lf 778252) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 882786895388770324) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 79169669234704) (lf 1044949470544724048) (lf 10537361555)) (node (lf 33539064487979) (lf 927836086473179180) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 13289119814) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 765703198936973348) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 774704900767711256) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 963886874261880878) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 91268592222216) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 114356994572324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3178861) (lf 7674728341350577111096) (lf 1122313)) (node (lf 15839109290) (lf 756690503600504860) (lf 15839109290) (lf 15839109290)) (node (lf 100949364644900102929432590) (lf 123152819290184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598572) (lf 936849882931986444) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 94565516541987) (lf 8117504248913009967172) (lf 12013707411)) (node (lf 31339772796967) (lf 92363272077352) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 107764957872164) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477880) (lf 7305712375291212873748) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127663781805736280084) (lf 7822176171160722800656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 94562832351276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 14967079004) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 846774590507466788) (lf 8658034801) (lf 8658034801))) (node (node (lf 819747502366670982) (lf 981877083783626776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 98531217821735768226848834) (lf 954863182198341686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 846751504521461768) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 828753598686363686) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 114361557975096) (lf 2885787659)) (node (lf 4362444841) (lf 85766739181596) (lf 4362444841) (lf 4362444841)) (node (lf 7583965263) (lf 9298167936022699835476) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 1044942872669356044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117108525670533) (lf 102265521045562) (lf 1062957271984472132) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 92363809095720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 882798991828877354) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 7453367392674450538516) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 79169669414928) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 954857686519414828) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 801715503818178568) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 1044936275599491108) (lf 3318163) (lf 3318163))) (node (node (lf 3825541157) (lf 116553870065688) (lf 3825541157) (lf 3825541157)) (node (lf 44535120437257) (lf 1008908577555349562) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 828755797709619242) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 8707746001783609655338) (lf 155655)) (node (lf 57727112224777) (lf 138546786975768) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532530700077023240) (lf 1116994970222919738) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 1062924286635638792) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3391869) (lf 115461069619256) (lf 11476885643)) (node (lf 4362412049) (lf 1134992876326207516) (lf 4362412049) (lf 4362412049)) (node (lf 6510223433) (lf 9298167939321234718810) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 108859436351500) (lf 7986896947) (lf 7986896947))) (node (node (lf 116558702747780) (lf 116561319460928) (lf 936857581929496646) (lf 116558702747780)) (node (lf 3825655849) (lf 1008898681950699560) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 14966734898) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 8560172037099036901396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 79172353769488) (lf 188431) (lf 188431)) (node (lf 68723570745373) (lf 9298167914032467279916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1062924286097981448) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 936852081955274788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7674728338052042227762) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 119852807749656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436432453) (lf 1117005965339246656) (lf 5436432453) (lf 5436432453)) (node (lf 1925227) (lf 97859890610188) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 107212048302096) (lf 7674737350748855124028) (lf 9731956875)) (node (lf 1089973376418857106) (lf 1134992876326354972) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15034097808) (lf 990896930509520904) (lf 15034097808) (lf 15034097808)) (node (lf 8121147479) (lf 15838576652) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330320810210796666888) (lf 1008923975214694486) (lf 990902976481296458) (lf 10330320810210796666888)) (node (lf 66524816023593) (lf 981877085260431400) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 891820484734795844) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 8117513229723985657876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 1008885487811231760) (lf 1318945) (lf 1318945)) (node (lf 4362575929) (lf 7516717102) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564843680) (lf 801715503818375176) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522847) (lf 1044943972181000228) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8707854092572713254962) (lf 4765048839)) (node (lf 4094009381) (lf 117655261069336) (lf 4094009381) (lf 4094009381)) (node (lf 7315628101) (lf 138546787516480) (lf 7315628101) (lf 7315628101)) (node (lf 8389533805) (lf 1044928579017981964) (lf 8389533805) (lf 8389533805))) (node (node (lf 936836693155233928) (lf 92369916002344) (lf 1062952873937961020) (lf 936836693155233928)) (node (lf 7852204069) (lf 1116978477548830748) (lf 7852204069) (lf 7852204069)) (node (lf 133605092909203) (lf 882810540257738772) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 1062930883167944724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 6198808649475800924176) (lf 1044950570056351826) (lf 14698111123)) (node (lf 103916399648939) (lf 94565516558380) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869853) (lf 1062972120894373958) (lf 6241869853) (lf 6241869853)) (node (lf 2056415) (lf 11140382756) (lf 2056415) (lf 2056415))) (node (node (lf 352291) (lf 1008892084880637976) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 1135023662652096558) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 7748434226463977652232) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1044956066809085988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 882806689819557944) (lf 79790579942186610048679940)) (node (lf 91277957943849737030778894) (lf 8264898035527627112476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 1135043453861691464) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 101162854842380) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 13086752814) (lf 8117513256112264724548) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1008898681950552104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 1564708) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 6936804515414115024916) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 774698303832293392) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575931) (lf 1008900880973955116) (lf 4362575931) (lf 4362575931)) (node (lf 121510733455517) (lf 15838576735) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657838145) (lf 11945787428) (lf 8657838145) (lf 8657838145))) (node (node (lf 1384489) (lf 819749693805658136) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 963870381587365942) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 108860778528776) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7674737338654227218470) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 11409457194) (lf 1204357)) (node (lf 57728185999369) (lf 1008906378532012056) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181393995) (lf 1008908578629353530) (lf 7181393995) (lf 7181393995)) (node (lf 66528037642281) (lf 828743699054886924) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140957195) (lf 3506557) (lf 12348981304) (lf 1140957195)) (node (lf 11215908652483279650832) (lf 837755296893321244) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510223377) (lf 9298276029010826690656) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 990902974870536204) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 7516717091) (lf 13288505414) (lf 3691192343)) (node (lf 35737953558553) (lf 927833887450136616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 882806688410271800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852565098911132447113276) (lf 108861583835156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319055) (lf 819734304535265296) (lf 1319055) (lf 1319055)) (node (lf 139100906021021) (lf 100060390408238) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 6272559592575707807752) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424537) (lf 1062952873400696868) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 108863597101106) (lf 2483101701)) (node (lf 129204227498123) (lf 138546787123224) (lf 129204227498123) (lf 129204227498123)) (node (lf 6241738821) (lf 1135023662652096576) (lf 6241738821) (lf 6241738821)) (node (lf 16040960235) (lf 108856349065228) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 13086752792) (lf 8707773033276978577468) (lf 13892706439)) (node (lf 3825623061) (lf 85769423749148) (lf 3825623061) (lf 3825623061)) (node (lf 50033483997203) (lf 105014769303564) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130791) (lf 1062977062656868364) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345582600) (lf 136350381572208) (lf 127557308317776) (lf 10330428900450345582600)) (node (lf 12416630952) (lf 1116985074618597416) (lf 12416630952) (lf 12416630952)) (node (lf 8191345281055680184474) (lf 14966882372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 127553281785876) (lf 1056887) (lf 1056887))) (node (node (lf 6509830173) (lf 963849492611383312) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 119852807815214) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 909801896485879816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 13556596772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 7231970454783723536440) (lf 13355786375)) (node (lf 7315365933) (lf 123152819290136) (lf 7315365933) (lf 7315365933)) (node (lf 12249124504285802479684) (lf 1008922871206674504) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 110016824881924623630630956) (lf 11945787404) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114359947894920) (lf 107213658914856) (lf 7674755369545411149892) (lf 114359947894920)) (node (lf 7852236821) (lf 6715389554328785485864) (lf 7852236821) (lf 7852236821)) (node (lf 8929188018558074372242) (lf 14966489108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 747678909788897300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1286173) (lf 9150287701274697891856) (lf 129757942218856) (lf 1286173)) (node (lf 138001394393259) (lf 7896026213243641315372) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 1062960575552520266) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 828755793682972708) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 92362064068632) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 123152819290158) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7231952413996934955016) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 129750157590564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454789) (lf 3309941) (lf 8707755016679445807160) (lf 92918464454789)) (node (lf 7583686701) (lf 774704900902060060) (lf 7583686701) (lf 7583686701)) (node (lf 8191291231262545068174) (lf 1008919573745631310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1062952873400696844) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946329107) (lf 10939662382) (lf 127556503011396) (lf 1946329107)) (node (lf 101717107859607) (lf 819747495453573160) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 127556167467044) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 8560117993903508357140) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 8043555114444149587984) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107771) (lf 1008900880974020652) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218653) (lf 1826932) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304157634784) (lf 846777889042399268) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 57727112241189) (lf 981879282806915096) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 954863184077553718) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 8707773004689676255240) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 114360350015526) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 828760195756130354) (lf 1204359)) (node (lf 128105521160329) (lf 102258876825624) (lf 128105521160329) (lf 128105521160329)) (node (lf 129207314800843) (lf 117653516124224) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751456828358694338600) (lf 909808493555515404) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946263557) (lf 3506559) (lf 1062950674914705464) (lf 1946263557)) (node (lf 92487031319406406267060242) (lf 85766739329052) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843385361) (lf 860285394489851912) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867093) (lf 945870276460675084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 136350381572160) (lf 114362765934666) (lf 14429642899)) (node (lf 66524279136281) (lf 92366493515816) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 12819300408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 111060607123476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269903) (lf 79169669562384) (lf 1269903) (lf 1269903)) (node (lf 138551150198940) (lf 954865381221548078) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 7231790284410349322248) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375389) (lf 936856480001851428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 114361155321906) (lf 4630814725)) (node (lf 1053944578863022218) (lf 7516782616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241738765) (lf 1135024762163740736) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 120952453365772) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 756690501989851164) (lf 8707800054874742849596) (lf 1140957193)) (node (lf 7852236851) (lf 8265096193911231774748) (lf 7852236851) (lf 7852236851)) (node (lf 102158438002440724053245970) (lf 111057050353676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 801722100888141844) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 79167924404240) (lf 8707854109065387671632) (lf 3959660571)) (node (lf 136351858475176) (lf 837764092583591980) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 107764958265412) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 990873289667346452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1116971880479064080) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 138546787188782) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1062924286098178056) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 990906273405468708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 846777892800528440) (lf 13355901063)) (node (lf 130304812884139) (lf 138546787516440) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523139655) (lf 1008923970718318664) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930598572) (lf 846777889042399244) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570453523) (lf 94568939257900) (lf 8707773037675025088580) (lf 5570453523)) (node (lf 11363716797751540088852) (lf 9150359772062875484200) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 51132995625029) (lf 105015708942372) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185273) (lf 6789203541226405904404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 6715371526736136437776) (lf 1062970466124005468) (lf 51131384569869)) (node (lf 138001260109979) (lf 837764092986343468) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 1004423677276291154) (lf 8389369941) (lf 8389369941)) (node (lf 8658067569) (lf 1044928579017981988) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811120682653817520134) (lf 927833887449874456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 138546787516462) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258149) (lf 8707691939896383438856) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368641532038) (lf 3424633) (lf 8117477220718175928376) (lf 92368641532038)) (node (lf 4362461201) (lf 774704905331245084) (lf 4362461201) (lf 4362461201)) (node (lf 1712209) (lf 8265123246295321624660) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 945863679390810124) (lf 7584194641) (lf 7584194641))) (node (node (lf 5704458261) (lf 107214598045750) (lf 990899677946413124) (lf 5704458261)) (node (lf 135801968418967) (lf 9297978760649094119464) (lf 135801968418967) (lf 135801968418967)) (node (lf 120960574963908) (lf 14966636582) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846315707) (lf 8707709960891962720276) (lf 16846315707) (lf 16846315707))) (node (node (lf 990895282853224602) (lf 819734300642885648) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575901) (lf 8265069181109560524844) (lf 4362575901) (lf 4362575901)) (node (lf 1135030266232520860) (lf 666607512983797768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 936849882931986468) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174537) (lf 1135001672419213336) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 1135007169977909302) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 945830696323792904) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 6789203553321033809962) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 103366038880306) (lf 1335435)) (node (lf 1044936279962468488) (lf 4832362520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 981897982089117834) (lf 136347495497792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425576) (lf 1062930883167813644) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3154255887) (lf 89619861864464) (lf 107764756545596) (lf 3154255887)) (node (lf 133603213598867) (lf 981870486714056732) (lf 133603213598867) (lf 133603213598867)) (node (lf 15034097870) (lf 936853734980976648) (lf 15034097870) (lf 15034097870)) (node (lf 112434676557187077582389332) (lf 1062963868517138444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 963870385950048390) (lf 116553870278691) (lf 127556905664586) (lf 963870385950048390)) (node (lf 3825541145) (lf 954855487496159272) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 1062954527768805432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104127525053) (lf 8117504222524730900500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826967) (lf 1008885487811166224) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 116553870213166) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 8707529810309797806088) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 107759924707364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 107762072748165) (lf 3408225) (lf 127555295051826) (lf 107762072748165)) (node (lf 7315234859) (lf 113257214492696) (lf 7315234859) (lf 7315234859)) (node (lf 5436383245) (lf 123152819290176) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 11140382732) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907356971112272592904) (lf 107212853215260) (lf 129754989428796) (lf 82209907356971112272592904)) (node (lf 4094107685) (lf 9298140883638609985564) (lf 4094107685) (lf 4094107685)) (node (lf 133605092925651) (lf 1826828) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 891794094777729044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 954842291477086224) (lf 120960372670546) (lf 10537361547)) (node (lf 94902964506261946789871642) (lf 954857684640055340) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241869909) (lf 14966898758) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 828753594659684388) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 85764994203672) (lf 15100813469) (lf 15100813469)) (node (lf 5704851525) (lf 981901273039798318) (lf 5704851525) (lf 5704851525)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 14764703780) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 107764488110136) (lf 13745036271621)) (node (lf 129754989961386) (lf 756690504137375772) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644899552838074382) (lf 1117015860944044104) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554371768492) (lf 12348489740) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14161191059) (lf 94568939651116) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 30239992635415) (lf 92363808948264) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 107758515421220) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708339384) (lf 7674647256766074994708) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85837127663781805736280076) (lf 8043537100045640073232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 927836086473326636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890978005) (lf 15570821224) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034785) (lf 882803388063301668) (lf 8658034785) (lf 8658034785))) (node (node (lf 1035927981128999074) (lf 92366493253656) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 98531217785703672605851654) (lf 1008906378532094006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 7453367386077380771848) (lf 15906709733) (lf 15906709733)) (node (lf 3473729) (lf 7674728331454972461094) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 3539321) (lf 8117504242315940200504) (lf 5033271307)) (node (lf 7583670313) (lf 954848888547033116) (lf 7583670313) (lf 7583670313)) (node (lf 53331750412361) (lf 1117009263874408532) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 1062957271447273484) (lf 1990771) (lf 1990771))) (node (node (lf 85771907383428) (lf 4832362531) (lf 111063962566726) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 927833887450071080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960574849172) (lf 860288695843356722) (lf 120960574849172) (lf 120960574849172)) (node (lf 9298289549712696230074) (lf 7674728321559367811092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 954842291477266448) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 9150539918246993887276) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 846751500762972168) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 1062950674377408548) (lf 3350935) (lf 3350935))) (node (node (lf 2751766537) (lf 119852807602200) (lf 2751766537) (lf 2751766537)) (node (lf 57729259970569) (lf 102262098100282) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9127755784) (lf 16577781959) (lf 16577781959)) (node (lf 3490121) (lf 103365502009386) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 8707755008982864412714) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 100059853537304) (lf 3825541129) (lf 3825541129)) (node (lf 12101532530700077006856) (lf 1135009369000837178) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500755017) (lf 81366276538380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3416479) (lf 120958627840056) (lf 13624369291)) (node (lf 7583834153) (lf 819740898383806492) (lf 7583834153) (lf 7583834153)) (node (lf 7583965257) (lf 1117012562409291866) (lf 7583965257) (lf 7583965257)) (node (lf 7718199347) (lf 936859778536783884) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 117660831105088) (lf 120959567364166) (lf 1237015)) (node (lf 3825655833) (lf 92366493450280) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1044940128856637490) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 8707745989688981749780) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 1116971880478523408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 95509714830349899919622172) (lf 1116987273641852972) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1827031) (lf 74774575415304) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 12616957988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3539285) (lf 107764085456946) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 123151745286168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241787979) (lf 1008922871206674496) (lf 6241787979) (lf 6241787979)) (node (lf 7315742795) (lf 101158828146700) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 10939121688) (lf 108864268189756) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 954848888547246108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728595) (lf 81370235961356) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 950284) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 117660831318102) (lf 1062960570519355466) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 9298140890235679752232) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 909834883244310596) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548160517701820) (lf 8560235087493820203028) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214830105) (lf 79172353982480) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 136347495432238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 828737101985251336) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1062958370958917668) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 990889782341763122) (lf 9597689991)) (node (lf 3020201997) (lf 1008926169741606936) (lf 3020201997) (lf 3020201997)) (node (lf 6241689613) (lf 1135043453861691456) (lf 6241689613) (lf 6241689613)) (node (lf 68727060930605) (lf 1062942977795899404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114358941237384) (lf 92363473551400) (lf 7453376426261984362564) (lf 114358941237384)) (node (lf 7852204053) (lf 1134992876326748188) (lf 7852204053) (lf 7852204053)) (node (lf 133605361344659) (lf 1004417076045676564) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259515496) (lf 81371645378580) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550627467) (lf 702640709794234384) (lf 127558113624156) (lf 12550627467)) (node (lf 103916399648923) (lf 1116987273641312300) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 108864469893190) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 1044926379994693668) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 85769423388696) (lf 417827) (lf 417827)) (node (lf 125358554259650) (lf 117655261069358) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990851) (lf 97865662087176) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 120954064437284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 7674737348549831868472) (lf 79791760605864921497911300)) (node (lf 3154485289) (lf 756690506821730332) (lf 3154485289) (lf 3154485289)) (node (lf 114912858267791) (lf 954876378217087054) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 882808885621522444) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 13086818350) (lf 8560235113882099269700) (lf 14161436819)) (node (lf 101717107957927) (lf 92366493302824) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 778276) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 774698305040252944) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 94565516705836) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 15839518828) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 990889780730806308) (lf 17249050873) (lf 17249050873))) (node (node (lf 2751782949) (lf 94562295316504) (lf 2751782949) (lf 2751782949)) (node (lf 1035941177349128326) (lf 1008906378532159542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 891787500795248648) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 108862791794726) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 6936804531906789441586) (lf 1335429)) (node (lf 101716168335497) (lf 100063074762776) (lf 101716168335497) (lf 101716168335497)) (node (lf 6107521035) (lf 1116994970223247418) (lf 6107521035) (lf 6107521035)) (node (lf 62129453998121) (lf 846758097832804364) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1946263563) (lf 3539325) (lf 8707854095871248138296) (lf 1946263563)) (node (lf 11216124835160998084624) (lf 837755297430192156) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 7583965201) (lf 1135043453861691504) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 1044946171204288524) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 10939662400) (lf 8707854103567829532742) (lf 5838675991)) (node (lf 66524816023607) (lf 963862685005971496) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 891817741928415288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792886373586534460) (lf 8560181044298291658772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 139100905906333) (lf 100063074762798) (lf 139100905906333) (lf 139100905906333)) (node (lf 12986944728738600452128) (lf 6567707497755597504520) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473689) (lf 103361878130724) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 891810590539431986) (lf 4630585349)) (node (lf 837764100167843978) (lf 113254932742168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7315480645) (lf 1008923970718318656) (lf 7315480645) (lf 7315480645)) (node (lf 16846266603) (lf 111055640756236) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 10939662360) (lf 909830486607085628) (lf 1187857)) (node (lf 7852204083) (lf 1116978477548503068) (lf 7852204083) (lf 7852204083)) (node (lf 50033618214931) (lf 105015306240012) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 127551134302220) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 136352529055856) (lf 129756331606096) (lf 1269787)) (node (lf 136351858475176) (lf 1134999473396514856) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 1044942878508122180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 129752305074196) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 981863891120898064) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 123151745351726) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 936823494652755976) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 1062960569982205988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 7674692312553558081592) (lf 11208351879)) (node (lf 7315234829) (lf 1117015860944044056) (lf 7315234829) (lf 7315234829)) (node (lf 12249052440094292082700) (lf 116555749425224) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 139104127639725) (lf 990889780730806284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 94568939110444) (lf 7748542345840383574084) (lf 1204243)) (node (lf 7852040213) (lf 774711499179786280) (lf 7852040213) (lf 7852040213)) (node (lf 8929206032956583854226) (lf 1062972117538930708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 6567806583544469602324) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 9297861653864642740240) (lf 15570206824) (lf 33537050976269)) (node (lf 138001394393243) (lf 819749697698054188) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389402717) (lf 13959422032) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 891806189405683748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88255274378863047984037892) (lf 819747494782369816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 1117015860944044078) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 7305739390291907379208) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 93469628776486) (lf 3440955) (lf 3440955)))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 891813889074315320) (lf 756683911430455428)) (node (lf 4362461225) (lf 774704902110019612) (lf 4362461225) (lf 4362461225)) (node (lf 8781650092566125297806) (lf 9150593980134220103758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 103361878130700) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1946361877) (lf 13087146030) (lf 129755526299716) (lf 1946361877)) (node (lf 135802102669479) (lf 7600878305864728363048) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 129755190755364) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 828743703081713684) (lf 16980599003) (lf 16980599003))) (node (node (lf 846764701413228692) (lf 8264916043329066860560) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570860077) (lf 94565516771372) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717661) (lf 127556167565416) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 882806686598234148) (lf 3162371) (lf 3162371))) (node (node (lf 3825541159) (lf 1008900880973791256) (lf 3825541159) (lf 3825541159)) (node (lf 57729259987013) (lf 1008906379606097974) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 909801899304763400) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162439) (lf 8560226090190170095654) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 7231970451485188653106) (lf 1335431)) (node (lf 101166412513416) (lf 102259413696536) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410416439435) (lf 119852807815232) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915945) (lf 945837291111350284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3020136461) (lf 13086752803) (lf 7305793462074738245692) (lf 3020136461)) (node (lf 102816619585683) (lf 927827290380304412) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192721) (lf 860290892048072712) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 13959299084) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282159239) (lf 136352529055808) (lf 8117504252211544850506) (lf 12282159239)) (node (lf 4362543145) (lf 1134999473396187176) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 12348809272) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 8707773011286746021908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564827) (lf 954842291477413904) (lf 1564827) (lf 1564827)) (node (lf 138551150084252) (lf 102262098051118) (lf 138551150084252) (lf 138551150084252)) (node (lf 141302345474257) (lf 7305577260705321746440) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391773) (lf 13153894436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 936846586813218866) (lf 10000343173)) (node (lf 1417261) (lf 136347495497752) (lf 1417261) (lf 1417261)) (node (lf 7315480589) (lf 1008926169741606976) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 127550328438796) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 756690503801831452) (lf 936852084371357756) (lf 44531361882121)) (node (lf 3422855189) (lf 954848890426392604) (lf 3422855189) (lf 3422855189)) (node (lf 102158438020455122562727954) (lf 122609505796108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 828743699055018004) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 819734300642705424) (lf 990906275016179792) (lf 6107144219)) (node (lf 16644513960) (lf 94562295332908) (lf 16644513960) (lf 16644513960)) (node (lf 6510321755) (lf 909835989198389318) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 1044916485195890708) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 1134986279256981520) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 954876376337989678) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 74774575611912) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 1044949469739221028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 7305793459875714990136) (lf 13356032135)) (node (lf 12617883818) (lf 756690502392545308) (lf 12617883818) (lf 12617883818)) (node (lf 100949364644900102929465414) (lf 117655261069384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833233580) (lf 882806686598234124) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10134659219) (lf 94562496806956) (lf 7748569367438147846212) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 819747494782418984) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 64327672045651) (lf 101161445556260) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477928) (lf 6936777493816350752788) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 85835946946058649289785356) (lf 756683906530738192) (lf 1062977063193772136) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 837764096207568940) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 1062972121699680338) (lf 6241820701) (lf 6241820701)) (node (lf 8658067553) (lf 93466273333284) (lf 8658067553) (lf 8658067553))) (node (node (lf 100616656707719) (lf 954855485616750616) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435608825863) (lf 1135043453861691438) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564549) (lf 828737106011947016) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 101166210285606) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92368641532036) (lf 3449251) (lf 8707773031077955321912) (lf 92368641532036)) (node (lf 7583834159) (lf 9297933718055750565916) (lf 7583834159) (lf 7583834159)) (node (lf 5436465225) (lf 981901274516242516) (lf 5436465225) (lf 5436465225)) (node (lf 8657969257) (lf 13153894412) (lf 8657969257) (lf 8657969257))) (node (node (lf 5704491029) (lf 102265520652346) (lf 8707908145663846449220) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 837761893963087912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960574963860) (lf 860285396771553322) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846250203) (lf 846758101591228436) (lf 16846250203) (lf 16846250203))) (node (node (lf 990895282651873428) (lf 837748699420803088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 927836088755142700) (lf 8389140541) (lf 8389140541)) (node (lf 1135028616763703452) (lf 74769206706184) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 12348489764) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999399) (lf 4295344152) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 102259413745722) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 120955406614536) (lf 15638257831) (lf 15638257831)) (node (lf 3375433) (lf 801734199945347114) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3342675) (lf 8117414167024857743410) (lf 1597579)) (node (lf 127555698237576) (lf 113254932676632) (lf 127555698237576) (lf 127555698237576)) (node (lf 1053955576127045770) (lf 138546787188800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108541542568) (lf 81371645247500) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5301723147) (lf 79169334018064) (lf 8560172059089269456956) (lf 5301723147)) (node (lf 837769598262853778) (lf 1008892084880932892) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027440272) (lf 945860934235734024) (lf 14027440272) (lf 14027440272)) (node (lf 2023543) (lf 115456506216460) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 10939662408) (lf 129755928952906) (lf 31337759301641)) (node (lf 8120639529) (lf 9298113868637915480104) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 14966816828) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910172) (lf 8707800032884510294036) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564815) (lf 79172353916944) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 117653516058670) (lf 516143) (lf 516143)) (node (lf 1013431976714698912) (lf 666607519426314248) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359007) (lf 909835981346619428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3440993) (lf 129754318340146) (lf 1105927)) (node (lf 24741897609229) (lf 1008922871206674456) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315628113) (lf 1117015860944044096) (lf 7315628113) (lf 7315628113)) (node (lf 1941613) (lf 891806189405683724) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 92369915854888) (lf 12617416764) (lf 114908697059465)) (node (lf 4094107669) (lf 1008892085954936860) (lf 4094107669) (lf 4094107669)) (node (lf 118211795902611) (lf 129755190755340) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 909808493555646484) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 1008885487810838544) (lf 129756465823826) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 963864884029014060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 1004423676470984774) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 846767993437601828) (lf 2105535) (lf 2105535))) (node (node (lf 15100813457) (lf 85766202163224) (lf 15100813457) (lf 15100813457)) (node (lf 6778593349) (lf 1008922871206674478) (lf 6778593349) (lf 6778593349)) (node (lf 1892515) (lf 747672312719130632) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 15570108452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 8117450199120411656248) (lf 40133852209157)) (node (lf 15839232173) (lf 7822176177757792567324) (lf 15839232173) (lf 15839232173)) (node (lf 114912858300615) (lf 1135030259721961544) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 990893079265738764) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 94565516730412) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 65424633258023) (lf 927833887449923624) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 108864469516324) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315186360) (lf 97866467393556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663780156267462668) (lf 8264898028930557345808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 954857684640202796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 15570108511) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 891810587452260388) (lf 8658034753) (lf 8658034753))) (node (node (lf 1035920284480454790) (lf 1116985074618007576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 100063074844726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 7748515307749944885286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033517067) (lf 3187075) (lf 8560226100085774745656) (lf 5033517067)) (node (lf 4362444817) (lf 1008892084880785436) (lf 4362444817) (lf 4362444817)) (node (lf 62127843434569) (lf 1135023662652325972) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255348851) (lf 107759924707340) (lf 8255348851) (lf 8255348851))) (node (node (lf 116558702747794) (lf 10939334720) (lf 8117477228414757322822) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 954855485616947240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 882810542271004722) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 963849490866225168) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 963864885774172204) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 882780298318807048) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 101162854842404) (lf 3178761) (lf 3178761))) (node (node (lf 7046766629) (lf 123151745138712) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 1116994970222854202) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 990866692597579784) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 7305793452179133595690) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 1106053) (lf 3408207) (lf 111062083518506) (lf 1106053)) (node (lf 7046897705) (lf 100060390408216) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 954865383100809274) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 765693303332175884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3441021) (lf 127555697705016) (lf 13624500363)) (node (lf 7583637521) (lf 819740898920677404) (lf 7583637521) (lf 7583637521)) (node (lf 5436416017) (lf 1117015860944175200) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 945866977925742604) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 119859854393408) (lf 127556637229126) (lf 1677910035)) (node (lf 8120639543) (lf 1116985074618204200) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 1062954527366152242) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658288700) (lf 882786898610257940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 1134986279256440848) (lf 1319067) (lf 1319067)) (node (lf 103916399599773) (lf 1135001672419770412) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827023) (lf 666607514057605128) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 990895278289027108) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8707746006181656166450) (lf 872488965)) (node (lf 102815948431499) (lf 7516717080) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315529803) (lf 116555749425216) (lf 7315529803) (lf 7315529803)) (node (lf 7315742763) (lf 103358119837708) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 100066497314840) (lf 8560181066288524214332) (lf 13892722831)) (node (lf 4094107699) (lf 981870486714122268) (lf 4094107699) (lf 4094107699)) (node (lf 50033618231379) (lf 12818087948) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1062970465587003404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428896601853558792) (lf 123156241973344) (lf 8707809073069113884752) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 1008898683024703528) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855771) (lf 13154902084) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060608667254972) (lf 945837293393559572) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 2214830097) (lf 1116971880478736400) (lf 2214830097) (lf 2214830097)) (node (lf 1597507) (lf 138546787123246) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 882780298319003656) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 108859436351524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 8707908135768241799218) (lf 10134560903)) (node (lf 7315234853) (lf 119854284357656) (lf 7315234853) (lf 7315234853)) (node (lf 7315431437) (lf 1008919572671742024) (lf 7315431437) (lf 7315431437)) (node (lf 7584194605) (lf 828760191729549324) (lf 7584194605) (lf 7584194605))) (node (node (lf 114359947894926) (lf 107213658521640) (lf 108864805060676) (lf 114359947894926)) (node (lf 4093943829) (lf 9298275991627431346204) (lf 4093943829) (lf 4093943829)) (node (lf 8929206034056162730178) (lf 12819005460) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 7231871355800711905300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 702640711002193936) (lf 129757136912476) (lf 14698111115)) (node (lf 138001394393267) (lf 1135001672419229740) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321749) (lf 13556768842) (lf 6510321749) (lf 6510321749)) (node (lf 2023615) (lf 1062940778772611108) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 1134992876326060056) (lf 1368227) (lf 1368227)) (node (lf 116561454579844) (lf 1008926169741606958) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990819) (lf 8707664918298619166728) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 1062977062656868388) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 108863999754296) (lf 79791760605869319544422404)) (node (lf 4362461229) (lf 9150341751067296202780) (lf 4362461229) (lf 4362461229)) (node (lf 131405532717255) (lf 9150539936938691559502) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 909830483788398604) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 119857706909742) (lf 945863681672626244) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1116985074618056744) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 1826852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255135803) (lf 7674674278363839266836) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638229) (lf 774698305577123856) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026781) (lf 1116987273641459756) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 1564788) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050849) (lf 1062947375842476068) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338833174565) (lf 927836086473162776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 1116992771199664182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 111059801817096) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 111061815083046) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 7674674294856513683506) (lf 1597573)) (node (lf 128105521160359) (lf 1116992771199516696) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979639883) (lf 113254932742208) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 882786895388639244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1946296333) (lf 3359103) (lf 8707908139066776682552) (lf 1946296333)) (node (lf 1466419) (lf 837755300114546716) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 105012487553032) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 1062960569982205964) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 7516741696) (lf 1044943972986585158) (lf 5838921751)) (node (lf 31339772715033) (lf 981877083783888936) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 909832140437930040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 8707754996888236507156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826977) (lf 837748699823554576) (lf 1826977) (lf 1826977)) (node (lf 103916332482716) (lf 102258876825646) (lf 103916332482716) (lf 103916332482716)) (node (lf 12987084341976450695200) (lf 6789068426640514777096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 891820483057057828) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 111062620389426) (lf 2483134469)) (node (lf 1053944578930204834) (lf 117653516124184) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5033730061) (lf 117655261069376) (lf 5033730061) (lf 5033730061)) (node (lf 15906726091) (lf 114354578292748) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 13087146008) (lf 114361826410556) (lf 1140973581)) (node (lf 4094058533) (lf 1134992876326420508) (lf 4094058533) (lf 4094058533)) (node (lf 102158438020456222141603906) (lf 105015708942348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 129750157590540) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 702640708586242064) (lf 13959594064) (lf 1946378259)) (node (lf 16644513974) (lf 9298275998224501112872) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 1062957271447273535) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 9933062164) (lf 1007727) (lf 1007727))) (node (node (lf 4362346521) (lf 1008885488885170192) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 7516782638) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 9127100424) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 111058459639844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3424615) (lf 103366441533496) (lf 13355835527)) (node (lf 33538124849165) (lf 1135030259721961496) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285802479628) (lf 1117009263874179144) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104127590573) (lf 1044932977064558604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422724115) (lf 837764099630121004) (lf 111063828348996) (lf 3422724115)) (node (lf 11363716799950966112292) (lf 8264916056523206393896) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8929206034056095482002) (lf 93464864047140) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199416) (lf 8707628896098669903892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237020685) (lf 6346436645261274316816) (lf 15838642284) (lf 51129237020685)) (node (lf 102816351084699) (lf 9150404810258172526636) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1062972121565462608) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 936842186350477348) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 92363272028184) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1135030259721961518) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 101164197019656) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 6789203551122010554406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 7674755362948341383224) (lf 79174032212100)) (node (lf 3154452497) (lf 774704902646890524) (lf 3154452497) (lf 3154452497)) (node (lf 8781650092566125265038) (lf 1117005965339525198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211049) (lf 909834881834975244) (lf 7584211049) (lf 7584211049))) (node (node (lf 46731190542357) (lf 136350381572142) (lf 13154287684) (lf 46731190542357)) (node (lf 100617327796375) (lf 819747498674798632) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 12818743332) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 7674692292762348781588) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 774698308261478416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860061) (lf 1116987273641525292) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 129750157590623) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 891813885987192868) (lf 3187075) (lf 3187075))) (node (node (lf 2751782921) (lf 94565516541976) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 9150593966940080570422) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 114358336749576) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 945847188998209574) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 7453331380370105925682) (lf 1597575)) (node (lf 127555698237606) (lf 102262098051096) (lf 127555698237606) (lf 127555698237606)) (node (lf 129206509461643) (lf 123151745351744) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835899561) (lf 9932275724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 80999653353768227677749252) (lf 89619861717008) (lf 7453367414664683094076) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 954848888547180572) (lf 133603213631667) (lf 133603213631667)) (node (lf 101553901350691461298454544) (lf 891817738707189768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121131093) (lf 990906273405468684) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642887) (lf 138549404860480) (lf 8707800062571324244042) (lf 14429642887)) (node (lf 4362543129) (lf 8265069178910537269288) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961290) (lf 14966784056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653501) (lf 909808496374530068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826971) (lf 963849490866372624) (lf 1826971) (lf 1826971)) (node (lf 532543) (lf 4832362542) (lf 532543) (lf 532543)) (node (lf 123709890896033) (lf 81372987424776) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 1044942872669356068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 945853786067976242) (lf 13221568645)) (node (lf 3020251173) (lf 138546787188760) (lf 3020251173) (lf 3020251173)) (node (lf 6241787973) (lf 119854284357696) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 129749620129804) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957261) (lf 89620667023388) (lf 120958896275516) (lf 5435957261)) (node (lf 7852154917) (lf 9298113862040845713436) (lf 7852154917) (lf 7852154917)) (node (lf 102158438020456222074355730) (lf 115455096930316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 846758097832935444) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 79169132363792) (lf 8707908152260916215888) (lf 6107389979)) (node (lf 1531963) (lf 94562832203820) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 936857586962661446) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1062930883705405460) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 756690501989793816) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 113257214492718) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 1062963868517138468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7453367412465659838520) (lf 7305658333200028598407)) (node (lf 129754989961386) (lf 6715371533333206204444) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644900102929465358) (lf 119854284357704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817644) (lf 909828284765110284) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10403094675) (lf 107213926957100) (lf 114362363281476) (lf 10403094675)) (node (lf 1499191) (lf 837761893560336424) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 103360468844580) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315186360) (lf 7231925398996240449556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127537679366701088780) (lf 756683907067609104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 9297996777246626889772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 14764728412) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 828760191729549348) (lf 8658067521) (lf 8658067521))) (node (node (lf 127005875314855) (lf 963862685005709336) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990151) (lf 100060390490166) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 103363220307976) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 8560118003799113007142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3473785) (lf 909828287583830072) (lf 1138699)) (node (lf 7583686673) (lf 85766202310684) (lf 7583686673) (lf 7583686673)) (node (lf 6510223439) (lf 1008922872280514644) (lf 6510223439) (lf 6510223439)) (node (lf 7584161873) (lf 990899676335603724) (lf 7584161873) (lf 7584161873))) (node (node (lf 117108525670547) (lf 107214866481210) (lf 1044942873474957380) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 837761897184313384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 860288695306485802) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846250171) (lf 7305793440084505690132) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282853224596) (lf 79169132544016) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 35738221912093) (lf 8265096202707324796972) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232471708) (lf 765686706262343688) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293443) (lf 990893079265738788) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 4832215064) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 963872580610555962) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 101166478721066) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 846774594265645106) (lf 1335443)) (node (lf 1400875) (lf 116553870213144) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 1008919572671742016) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355080093864) (lf 91262015537164) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5301723143) (lf 107212047908880) (lf 8707746011679214305340) (lf 5301723143)) (node (lf 1089973376620322978) (lf 85769423683612) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123159329751184) (lf 9127583752) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147507) (lf 14764703756) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759285257) (lf 13087146056) (lf 13556940874) (lf 31337759285257)) (node (lf 8120639513) (lf 963862686750916648) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 1044940129527726140) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606910140) (lf 936830094138802196) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1826959) (lf 1116971880478670864) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 119852807749678) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 747672307484622856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440927) (lf 936857579513495588) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 11946328114) (lf 2617319431)) (node (lf 59926403964965) (lf 116555749425176) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241787917) (lf 1135030259721961536) (lf 6241787917) (lf 6241787917)) (node (lf 7584194667) (lf 936842186350477324) (lf 7584194667) (lf 7584194667))) (node (node (lf 114909770817673) (lf 107213658374184) (lf 990895279899902012) (lf 114909770817673)) (node (lf 7852236857) (lf 9150593952646429409308) (lf 7852236857) (lf 7852236857)) (node (lf 133605361361107) (lf 105013292859412) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393833) (lf 936830091722522644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 79172353589264) (lf 14093811794) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 981879282806931500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 1062958370958917695) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 909818389160312868) (lf 2056439) (lf 2056439))) (node (node (lf 303139) (lf 85766739034136) (lf 303139) (lf 303139)) (node (lf 4899512325) (lf 116555749425198) (lf 4899512325) (lf 4899512325)) (node (lf 1990891) (lf 765686711228645384) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 15838576676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 8560172056890246201400) (lf 40133852274697)) (node (lf 3154468903) (lf 7895963154052764991516) (lf 3154468903) (lf 3154468903)) (node (lf 131405666967755) (lf 136347495825480) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211051) (lf 1044936275599491084) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 102265520603182) (lf 936856482417868868) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 954855485616799784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327672045637) (lf 108858027065380) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200363192) (lf 8707664924895688933396) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 85837127663781805736230924) (lf 756683909751963664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 963864884029161516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 15571083368) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 909824986230177828) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322021408760414342) (lf 1134999473395925016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393151111) (lf 1116992771199598646) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 107763280150566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476787339) (lf 3219847) (lf 8707800052675719594040) (lf 11476787339)) (node (lf 7583834157) (lf 85769423536156) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192783) (lf 1008923971792142422) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 13288128524) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558232961156) (lf 13086818368) (lf 8707773038774536716358) (lf 116558232961156)) (node (lf 1515577) (lf 963862685005905960) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 891817741525762098) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084845) (lf 107762072190996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 981863889644142608) (lf 221207) (lf 221207)) (node (lf 8389107757) (lf 981879284283686956) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 9126903816) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 882808885621522468) (lf 3211529) (lf 3211529))) (node (node (lf 31338833158153) (lf 7516569624) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532530700077023300) (lf 1135009369000771642) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 8707908112678497615880) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 7453367404769078444074) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p34725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f43e040cb8c8e190c5c140c58196062c06251e784e20a144bb40c3814e030a8f2c0e5099d0b861cd82e0a3c71dbc3f251e1804645e414c82f8a3bf435c2238e948f7b22443de51dd8af216440ab91db907647564428794a22f1bac37485c8a1bb18cc33641dd838e077274dce9b21ba47548654e9ba22e10bc2168e9aa22f445c2238e84a3b318dc20e841900361bc42e451d7826a146a8eac435085a39c28e9c6f1097e14b28e8d1d121ba111474d51d18886112473851cd9d2e44cc22390d8a38b176c3178654a37b1f74420c843108146e63738137067d46be2c085690b3d46a62c1839f0df21d321e4c039079105de34780e5054105d60ba818702ed467604185bd0b7616dc1198141004521fe0f487eda01a1dfe03287798f4e1dbe43f877e839b073484385dd20b6176c8e246df8ce2192a0e6c1cd1b9e1de436f85df21121dbc3dad19d20e11b7e0e68dcf20b61de43b791ca8db71b7c39b86da8ef300ac7ba476f8ef216cc2d7876f07520eac1d7905b20ce420c2ef9089083e107428e845d210a10f483c476f8ef207346e785cb0b6616bc3da905b0bbe3dd4844841d1cb6080c128900d0f4a1dbc3f691a92357110483c51a9a37a11741fa9066a34b209c44887868fc710dc83c47b5a1161de40e68dcf07f61ed43f1876f0fda16cc2d7841d237a41e421d8e5a8f6b172c2d985af0782137c26c91b9083d1de60e68dcf2116172c00c8e5b004e1ed482d83a907f61de41e091cd235642123bcc1cd1b9e396c01380871fee46bc2e587e90ef21eac7ba885b840640323dac1cd1b9e396c01380871fee46bc0e180190022422c2e585b30b5a177c7ba90890406189c80687a50ede211c2209079089242143da9083075e19fc2d585e523491ed62d985b109d646a20e6c1cd0f6a42242ef905b239a421442d8ff7010e472a8e6c4451cb5216e2e587b52112216c7ba91a10f561de43f485df20b60ea40e680190022422c2d985ad239a41c48d58e5b078210ec1f691a520f147363da90890bbe416c8dbc42f1cb546ae2d985b109a213648d551a38e36195a8d0c1fd046e40323dac7b51ee9467e2d985ad07c91ed631e86030bc2467c3da48598b56216443e88468f6b180c31e85e12342396c01791a30f6a1dbc3d291b6a347073483880871fee189c8d081bf00ee089419b91a2839b422c0e691cd1ee9473e0fe8f74a39b16d42d982cd056e3ba4808803501b2008a8e5ce5b239310bc83841cd839a3dd40178e5a90b7177c7ba803320b51dce164908a839b1dcc0e68f748f5f21b442d41cd80923f540e080132116172c2da85b103d6073416482b7209e40441518343046e3fda3b9cf75007a012c83387a50ede1ebc0248fd5038217940f581d10ee6214e12f8ff68ee7012c83385e50f4a1dbc01e87ed07561dcc84485df20b6396c1f683db08a210bc8c590708ee716bc2da804b20ce17940248fd50f4a1dbc3d7803d038207ac11981d305ae211c1d58047008a180c2e585b31a26345c3b983f120f2214c2d5862520e2107c0a481a1017e085c03948538026422c2da85b10d020a8480847738f4e1dcc429804b20ce17948e3c6710c2147168df9088a38707f480651c1a0b646fe2238e5aa37b114422e90670bca01041ed51bb885a41c28dcd0850a3a420a8dbc5dd210e172c2da85ad201a078c10181eb1b9e3f5402481dca36b3dd48d9c2b7211546c635c811905f146be11e8f74a35b0fdc84351aba10646a628e84cca34f02cc6e751a5a0ce11741f251a38b62006c00c908b1eea0adc1519010a343094472d519f8bbe42248cec4351cb5466e008800900dd466600e80090791465e34686f90545465635c81190a1d464e08686a302521b348c8c78f108621e2081c6ed0a5903f6081800b01f901d603a8247048a360a03acd75049a36ca039c075000e01ca2d1c5810b45462e1da918aa31f17d410782eb00a2077a8c6c72701f5462e31d808708391c9e06b80d503411c9639287350e4d1ece2c3846c8ef71dec3d947fd90fa1ff28c4c76f0fd9461e3f6887d10a1206643e87b48eeb1dd440c51858bca0f6a8c1c77310a546062ee917e8fdf1dcc3f747b190fe1ec28bfc3b107911ede3d8887f0f6d45f643e87aea2f7179c3094785907e21943c2465b8226045c01146578cb616bc32b5179822a044401151778dda04fc29651758f962244440517381b20a828b8c06900d6008a8b7d16f22e20c7c1838a04a2e345bc5ef8305145145be18c8301062e283a722c247048a08dc722516d9f7e0934718508f8cee19cc847516b831206440b95073a2d641742179072a2d710cc2229056a2d304ec09f841ea2cf1cec39c83b3076a11c283ad16720ea111c82b5167886a10bc8305165888e425a8b1c18b032605ca8b0c3ed07f6378a829c2e5065d40360df81cc9ed3071c2dc829703c1228e15388a3201939267248e27056e39b2451c8a31f1a0aa480f42a7a0a60afc15382bb1ed1228e15682c31eb1226644c8911113e09dc4714899913223b413988a2a01b4034829d05305660b247ab50539efa0abc809497584ea0a244ba500d9ed6403415b9052a18319cc33b90c0a2bf316424589a491630c5c18c88b0988f12142448479188d226613a82891131457602680510341456e13a8289130945668ac8ea3088a451a8acc44708863a7a8abc1b70749) (ReplayFast.packedGroup 6 0x1240ee51e1a3c2164292ac5f503b9494e2ef83c4a4a30434094524f837615ac2d0524d827e14ba925c66308ad49262ff83e6a48f1b8c28d45178e12145c922c7fb1115490e0a486f90a5d49063a28510a47f1f744208592a47b15ac918523ba37a164291cc66307a2116291bc1bd0b3d48d60de85a2a4671e3c3ee52318376167a900c3d1080547de2538518a3e317741e247e78eea1f9a8f3c42f1f25478638491dd909620ea8ecc5330b3d475e3dd87a2a39b011402381a08f4300143d051a1802201b28c2c6e3109d455e3aa8551245543ce3e5833e9fbb039434782a29127212c386489188e60312447c3a123c10b760e082dc910b06ac8ee487f805621fa2c7c75b0b1d220e8e891cc90fb16047ee48758af643ca436c43523ed0c46016920086130c441844865850e479a431c39723e1213e2bd91d690870eac8c24837876a476241ac7650e41088e2e991a08387070c1114411875a10422c8c5790b210f661d583d887bb0eac1ee42e387360b8a0e9c1c103a507460e081d085bf0e6c16f433d87320cf2131c39d04c50a4e0e282928fc30e5c8ab43a5872e0e92259c3af09650f6e1d583da895f0ebc25744b7875e12da258c3af0961146e2bd851a88af15fc22b45178af6145a3cfc7e10f3d1f7e3f087de8f231f843c8418590860612411c84310451e664218798901b210c40647fb908620d23e9c8430ff51e3e421878e8f5b1f4c3d64005906e00123c1c8370f05206e41b881a909b2194431480b90ca202a3fcc8650ff117b643a85ec904321d441047c390ea1f0a414c87510511fde43a87f6909722144414831910a20c240fc885103d200e442880290932244424477791221dda417c891105d209e4488826900b224440247cb91221f2a3e2c8910f89204643688108fff21b43ff47d190da1f423dfc86d0f7d211e43e88468edb21f43b6481390fa204a399c8930e65212644787328bdb213c2f645ab909216aa423c8470b551e8e42685aa8f43212c2d541858f4206123cfc7a303091e763cf81848eef1e740c240058eee00123b8c77100091db63b680048f2b06ac2bc8591107622143ca813302b2220c3728707107248be44887cb05720cfa916c03909e20f3219dc39906750cfe1cc833e86830e641a045198af6146227fc57d09fd14062be850088b715fc22d44558afe115222cc57f08b112d61d784b4a45715e42c7458b8af2162a2c6c5790b19488e0db92229fdf0e7c7f743cb87620f2a081c58302052bc60e48af0a4230e7c9085219876e48628f6c5dd23d947d631491f4a3cb1a3c8f251af837646ba8cfc04b233d465e0e59196a3730e648dc43c987620f228e9c58323a545de2b2917688e3161c238422d839208b2118c1c9046108be0e4822e8a53160c29443c787620f1a1e6c3b107990f161d883c488430ed4210441b876a106a20cc3b5083145ce0e5917288d7161c23544698b0e11a2237c58708dd0bde1d082f685f70e8417d42fd87420bf2263c3b7098d0d7e1cf835e86b30e7c1ac4357873e0d5a0efc1c703bd076e0e381da83c3071c0f0429d83960a72150c1cb0541133e1db84ce89930edc26441d9838e07621f3c3b307cd144e2c285128a231614288450f8b0a143a17ac3a105e90be61d082f8854b072c152429f83960a7a151c1cb054508ce0e4823287d30ecc1f443e587660f921f0c3b307c10f8e1d983e2883b0ed420e441f876a107a266c3b70999142e2c2850a8a1b1614286459f8b02167a298c5830a6114b62c1852c8a57160c295452f8b0614ba8b4c3b522d116762c0859c8b3716042cd45a18b0216828cac585232905de0e58176a3630e848d8518f838e463a914c125244f20f43c5c8750f15489606d8100905b210c41647c790ea1f1a763c13d02d921ae3f4886a97bf3b1c5ef43c187520f02911c5790ec6163a7eec5670b3d3c8626884cb1d933b2426e84d91dfd3b2679084e521c1132e1db84ca9d8f3b1c76484e51fb93b1e26e84d91d8d48860d48367243f04cc0ac50e389ba438a872c4e509ba439290ec0a30341486e3ad854b139a45060d5884502b21e6e3f0879aa1e704dc37384a70a313fbe37783588b2715e42c943cb806e0f2a7f0c83d10e721d443949cd8af206ac2a5858e86230c447f089cf061a27327f0c32506262baa188c32706220c8c5024ecb8bea186a507cf3321e6136c8a044cb8d1e132a184ca0f06112f7e7658fef09b63f82265c0e509952bc61da863b0b910d6e1cf835a8f771f4c3dd4a0f941e0c841858af0941f2c1c1878bde8613283c4ee83091451486606d84cca42f17f42fc874ca42b09dc5d25213876e036c26552118dde0d6a907c3b709951e0642a8683906e1e022f4c1c70bea076a16ec5e90d060b74906c5ab03a61dec426435d873e0d72905c39f0dde0d72904c13d02e5481e3a886950e0d48160dc80c6a40717443094225838601e411251ffa3fe43ac1fa90c6a3ff0fec1f79106a3fb47f48ff8e77085a3a9a8ffd1fd23fe10ac73d520187f617441e051ff886247f67478e8b088639ba8fdc43f087610a486851f98e7e1cd436e51f7886610bc87851f5838601f411247e9906e1fa28f9c0f502b111b62c08499014e11b242fc883110a217a8f8c757074947be40c87a4a3db176c7cc51eba22e1d943a651e98766161c2c283e897071b44369874c8f83)) (q (ReplayFast.packedGroup 6 0x4de41d082b7006633fc68383ed194607640f18cab2731334666c8c9d856e33f22d5c7a72306480a0e2c1c51ada16ac9bc839f074235146998c9919a2341c0198c9d0b6e328c0ec81e31956403411a823f26fd32ae0f185e5238d328e64e85b700660e7c00880490466324c67a8203272e08fc8064c9d80660e7c1d081db03c2078c008804919264e5c8068235047e4e0264cc39f0742324614f829d0b72178e00981e08b5734cc9bc83ed1a8907166ad8cab19da349c6b0842d0bc64e540e2862719224d4c10682a919ed071621685e3038a1a142d545e38066178c9bc8c991a6a091c9a983ed03c64e3a2d5c3a10b56078c0ec81db26a600442db8c9d083e14742218ca28b5700cc2f19379048e40343d391830ce218441f68d38838b10b401983a90bc607142d587a30fde1eb49c381e32733091c8065387a6f20e840ec81db26a600f400885b7192e326420e83ed08a2210a2f1d3790742178c2f281e10092325a655ccab040633b666c939919d932ae9c38cab19c54e662238ca6a72316dc0f04cab9a4e00ac1fa93911ac2111c9cb900d047e32aa9cbc5e507ea471a9c8c5e527224e546a5842f19794e561cf93938c76021c1195391888e10b49c8808719614e461cf822d046a4e3e80691c78f4e460c8e34733905a1cca9c5ccf127160e842d681e1073e16c400982a519c6359c15b8d00a7174e2c678538d80160f329c5c39f07420f248bf8007001607842dc82a519c64e2666382b51a011fc62db841c8eeb1dd43f85387a6f234e29c2c0b3048a1fb23bcc77920194e0e49a830d126d4e061168cf4a6ff08bc67a537d88a202b424e537b8f4a46244214005800a1eaa9bcc3a126ef17fc02a81e0a6eb16dc00881e0a6e717741e4537188ba462a1ecc5e507b14dbe02583e6a6db18bc328536b96ce0c2c5a75369873e4a0a9b3c01901fd4d961d0832ea6c71c6c1c943dd87ea179402083dca4070fb42f29202a6c317cc1f3535f81b603fa9aec73d0e8e1b629add35506594d6601b917ea6af0e8419553558e7a1d1c36a535387424d4602481d8a69f0dd4431534d87321b94424534b8f8a1f523f5c7eb20194a3e346928ea6931b9438453479dce42041668f72a68b1a8c362534389321ce42d153418c621942949c0a125254cfe2238efea67b1a8c0868500a67721043fd859102f2146a99cc1490df214b299bc7650db147763aa91dca66b1da436c53338362017c248929ca663028c0528022a65f15a4996c769246104c6046813102b54cae35b82fca65314d4204847722294c9e08686a309fd4c96992820903f63de2992cdd103fa3692991c83d107e21cc42693218d9a1cc433c531186264c42171c31302161a94171531f849a091c71a531d9f8e0914755415382a2054c70b4b2f8c122cba8b6d16d2637091c1228ea2a633046428949c78a6e271a98bc6e323c14c560d88128a6271a8c3644b4b821604345a5531182164c0a868d1fd10da43442239120a61f038c06f81a0a61b4474751842f21d92aee2a6854f0a6a2aea985c03700e14c264f9864313dd4c1e324864714a54c1625c850aa2b345648744ab78a9a153c2a38ab6a6071d6c93bc1b124ed302637286e318114bfe0d792fea60306ec2b4859ca5ff0dd43ab831707494bf61cf813d03414bd609e835c90d74bd4643469b90d61a6a97dc1670e4d4be63188230a53f0e2c94f525f8dce497a97bc48925eb11dc63752f1a5e226c424489b2a5e704f490852f18916123464352ef8ad606ec9044621826a14fc8f9461f8c3e16b431040b18972143a057c1330732069c0588155015e02cc3cec79d0f160482058c7970f261e2c3bb80b102414bb601f81d2a5d705fc09052e981da06940ac52e78dc61c223e4c78f0f914986930815ea5cb00d403752e3901620fa970c13901ee05ba96fc29123714b76148833ea5b7036414e52d9823214428eed22b23ba1c1a8f0c75523c14b5e1db83b50a554b5600980faa5a71a6407a8f32a4f749ec40452d1828606823cac5510f294b361a092cd0a354b3e1cc87cb0eee0cfc082828f05f14b363fd87ce825f12e48ca40eb81d604ba965c72701fd4a461cf9290a59300d48e68022a58f42f477884e521354b168ee922aa58700dc1e352c18bf60f9a94dc1ab01de4a6c4e652bf827e157c0b952bd81b203fa95dc0a3018d4ae60de87670b454abe11392aea56f20a441e52b5906220ea959c7990fb9493e3b3924ea563209c41c8592a55f0a54011523d8ece48f2956c139027645c2955c05902514aa609c813b00454a9e1e78470a54b037417782a0a547073c17d52a19062201a94fc13d24154a762c9929ba44e04aa94cc7670b3d4a5e358874ca52b1024949c66708ad4a46379835b251f1a243a6528d8c264a2e8c187a6a51320f4943c7f708054a163a0835ca50718c41174e3f848a38fa940c1b70ec6164a93fc70924fb212c3eb47f98ff220fa93dc8290a0149e60da805f24ef164c91381288fd71eb43f552758aba167a939c6e70812146a938c06b018949be1d29233025149b68bc82faa4d7028422c52698df214c2097c12f02b1499e298852f097215da932c5b10541498e0bb835ea48b190c3a98559026a1b8c2048709248a146a930c7970f160492446c1490a5d1e6e3cd888ca4bf04dc28d525d852a0bd292dc23304b1496610f8258a4af) (ReplayFast.packedGroup 6 0x1b247f0922a8fe7071c10b47ef80aa49223ddcfe10d911ee64e089c713851dee1728f6905411dd602181d08a5317d40ef44b7896e0adc15c8d86896f36341668da287b719442db862d0c562e0c69c43c38be60f92001c003006e00e46cb42518e360902127c6ed0a51090631882530cb108fe3188654844b18bc20e400380060b3401b8dae811718ec20f4003806e37ea000c037007200940058009000e177c1e185dd0116000c26e8dfb000e00240058025000613740008ea4816b0e3412e4001800e00240058025000613747e080070012002c0128003000213748a74001800e00240058025000613748a682030b96094480687ab0d061e0c05980f301ea018c000809680073cac6cb85b10b5e172c2d68e17047e000c2d785cb1d823c4c20e820304a240343d2918908a212cc785844108ba3c62001cf371d863c5433f8203044a107c20e87a50f561454228918910261a0c2598f0f07ce117427e8f1d096e0ff405a800300c908fe21a8f2c844b080c12781f7856e3b7a045c5b10b5e172c2d680250016002400383af094a4dfc04581f7044a386c7028e1d037e19fc11f87a51032462440982c91c1a091c1208e130c4a211c2f28e1107ce0adc70483db1c0e47d48ca833705490f6e2d8800b068646541524241883e107428a8451095e12cc27e83e71c2108fe10185b10b960b2415b900d1c1a382411f82411c0d08961128f2c849f4034127823d1de63b3c120c343054508962d885af0b9616b41128ec10882080c128900d0f4a46241208f1f086a3c5c20e845d08a212cc78842418406094480687a723061e940df83af0cfe0f6c21a8241094a3c241f3919505410f6e33f820304a240343d288132312107c20e851508a212d4257800309fa0f9c9c08f0a844b16bc2e582250f4a0f6c1018cf087b7110475f8eb3086a3af420f841d08ba14542288ebb1a5a17941fa8041102a1fbc1ed42258b5e0892120c5e507ea211c31f8610844b3b744098d2d086a145420f8f1283ef0ebc6cd8d871b3a35cc33f81bf0b62172c15b82c9058636346c88d8f05420a8c1728337068636246c585e70c4e475c112408b80160024003808b03ee0b346d741f78b62172c6de81f7059a19fc0688fbf057211042d78f61048220543f784351ebe107422e84511eba12ce2f283f500820f6a120c4b50a2a107c21a8f5e83ef16b4166877b03c6082c0fb82411ef6077c7a342418cfe03442d885af0b5a0b2c93282a303ee082c3ba82410f72206c25984b509fa14541f3841f0f75090612082e526491dd61fa8041086a1fcc20f841d0a2a114425a877510851fce7b882e51e7d1dee2d685cb059a19fc06885b10b5e0ebc16582c505420a8c3bd87f3103a215c25984b509fa14541f3841f0f7617941fa804107b6184448d84090f4618fc7d647bb9f4a10d47ce477b866e0b5c3dd877b1bb209041728f7b1ed608941a18f4a84830cdc7a382251e7a0d0c79c42258c4e09041124dbd8cfe0ebc6df8dbc83bf0b940ef4dd98bce4bb26dfc2cd05960b1415082a31c6e389c71282d705ca0d0c70f8e210382179c0fb803f0c4e48326dec2b9059a388a045c08b1d49184e2f283f50c25022e8a785b10b960094005808b1b6a094415a82c71b9237647f482a31b7a0cdc1a181eb23de36fa7f4c2c105420b946ea408b88823f041288435225e009410185cb201a1eac34187a50b5a022c1fa911f26ea442a045c0d1040606fc0128007075e1294045803f0082442c1f283e708ba46540f08fe88117022c3b6538585ca0a82045c08b00c94e061fa8842a6ff3cac8a682cd1f7947be313900d23de089298cc6b926314dd62d785ad08ba0f949b4c01108391f463e887a8a5df0e2c977535b805e00ac6be5353844e05141ab51e383ca40323d8c7b10f4d471e28e92189adb1d741d28d6190f61b22653cce3194e4e2265ec42d197934b60698685096921ee3ef887a994f34b46534d45a2fa0742696cd2d198e0b346b34d398bb6186269bc019053934b61cf83a125b5349e2df829e99870b346614cf184a2403266ec5e519b933be03287810c2133761f88cbf8cee1842134c26904fa2e8a656c5e50c21326613b828913e9324e1cf8d34991f0fbc1fc8d36838b33c41d0938b038a17a41088d2d197e349c6498033005a323a649ccef074217d40f0803d0bd2078c10893790bb20aa464c8d4519260fbc9c28cac99a32f5c1898c1a997f34b41d085e903c608449bc8d391ac217541618cdd191e32fc1f7802d023e139466891e3078135861618cd89a7334b469383a10bea0784009803d000e17a40f1821126f234e42ea8d611ada356c16180b3194d35b61f782c319b935861618c8e9ab700b41e091e300c934e626880fe9a6b097412a8631046534b61d085e9041e344a683c313064a2d22682c3a122dd33fe2db865899fb0e7c1d08ceb845e4dd411641c5a716071467585d30ba23362675cd2d0bb233aa0e2d38b038a33c267dc5b70ca133d6086931319db46440924223851209dc5cd41c584460712668c04100cd088e64c822319a234ca111cce30446359a655c079012d328e003801301fd088e0198c9926f20adc1618cfb19fe34141f68ca303c6088c3d587a70fd2460c1e086972405088e8068223046a4da467a4ca387424d6a0e2c1c5193233446518ceb056e3412651cce31932))) (q (q (ReplayFast.packedGroup 6 0x2b42d785cb0b5a47b46d98fcb1e8e00fc5b783ef07f23e947db942788c619b25b7cb6f0d2e356aa12c46300aa0f92943cfbf0ce23ef2404d28710113e767c7842d1f394fce6da83ef1f4d4d2e6d78f9507de3e827cfc3ef1f3d0b8e171934b07493dbe1f78f6e93c70c344f14acda7e62b340e647f98ff2164a9ffc1bd0b5e16b49ff54238eb64fbaa10cb81283f06bc91f541d93920a144f24acd864a0c9c566541b8e961d24150829f068a03740d05419886a446aa0bd14d1e560ae481d541582d603f2a09c9e504ea2782a08c0ed281f48a42c9540d87a21402564d40d04ea0a14564540d959a09c459a540b8252041408582fb169950260828128a80f06dc91f5405863e27baa01c32713dd4f469e88876a7874f0ca00c19901814ffe0649223814e19b28ded223237a1f8291fc763247e1f823c0c78100c94ff65b293fb92de09cc5a153f98ace1c729fbcb5927eb09d459b4b4596ce09d45a253f396ce0a145695261834a49824b1c96304ee09d44b24963966a0a244b153f18e721d1436a424b84963efa9f7cecf0b254fb618f89e494e303cc53853eb88be462a9e1c5af0b5a1d2c9da91e50cd9092e3a087390e3e3e1412593c3170e1c047e053c38e821ce438f8f8504964f0c7e053e996d209d45a353e78d4a1b329f2c04b07854f0e38093c316d14f8e36a8b84a7c32b449efc26d16854f761ad80dd22e14f663ac93d8a7b7118c24d53d98d4a4f5e33c86cd27ab21cc43053d3907e4f464268678a79f4f3418c831714a14f36620831f144d4f2e621869518814f265828b2b064a276a9e3c375170d4f1613f826b17494f0639c87410e3e4f049e1c27506ea2d1a9e0c7410e721c7c5b48b67277f1a549d94b57a77e0dd41b18b56a77f2d4c1b58b68a77b2d9c9ddc31713e1399e733842d1cc94ec69d893b99f2210d471453b1888e10b47164e6b8872110471445e3885e39aa1acc5b10b5e16b41ac82e50bc60a825aad3b116a94ede535827514d94ed60c3819301814ece87c9125085e3aba9d8c36316c94ebe7d6842f1c6d4eb60dc816ca7570a5417e53a980960f929d3c463233d4c7e0dc80c086b31d041ac835b010608c294ec1b12539223e2e2888ea62f14dc98b531da63e4c72969c55725a549e624892788f2b0dac3ca52b18bde4ac27d9c1ab1f65357e29c8d5ea52b028494a5273826e49ca91cc47d2471163e2bc858ea41b0454906485b8056216a9adc03326b54afe0dd92bea2ef1d9c43e431187520c423f0c7630fc1160e2c19176a74b061c0c980c69fc717942f38fe2a7470fc41fb8f8ea7430e441ca813d06bd4c9699281f9040e36c29cfc51d083d04063938100a5b31ae496c539d8bde17c43a6539b8bba4d629cbc563272d4e6635282e0a72f12e49c7c13f0a594e360dd859ca7170b041628db4a71316ec2d98618a70f014c1f15381a7020fe41f990c6a703378c1f58ddca6ff06440c4816ea5a318cc21052b18c56176c2e4527d8bee0f92932c04f034149262418487090a26ba906c1d505f547be102932488b70284333845a85630ac476e82af1d810ac616382b11ec544e60dc80a5034140b681683ed07d644e2816d10f07ee440a76dcedb056a0b3481a4edb9e3e0adc76d4ed99db20adc15a8f109db33b64166902ca3d34a3c15151e58b0e029c0d051d7835e049289ac1c7076617fc88b4fb38a7248aa497c1a9036606bc4974f3f8a963ca254bca9701ea03b450f4a97937a03cc54b4f1b9e363ecc16691349e2719a42e44f09810a149420f4dd98e721d0438e4dbd8eca1b526c8c13306d21d6c0d58539245620f441c883b10e61f2c8ea86cf23720ae40ac4d718b064b426afc13502b535560d5815882b706ac0ad4d53861a0c2c5264d4f8eb606c495893269a8711e458b4d3d81b20402666d17d0ef93316172829e997f174c0fe8cbe8c4b1894423487f85420d7a3d7c3170f4704943a1d23307490ebe1d78ce68e771a5c63e46df80320402256c01901f50f5e01f887e875f12b467884ad0b02161c1d78ccd0882126c66243af9abe1b7c6c882591fd21e94122802f037e16142c185871bb2106c20c80770022188c2db91e9075e19c45be8b7f16ea23742248d5307ae34f21d7c7ad0ba606fc6aa8d43075e17943d1867f1ae11b7e6af86df09e23c2236fcfe90f521ebc3d58783048a00bc2e985810b06161c20d85710ade106403b814b0dfa188c04b80ad016e127c36f8d4e895b3c4c66591d7095a3cfc3a1873b0e3e36f279fc5810b063cfa256c4f10959475e70384aca387036407d4fe9805e174c12291c29ebf2fec13b8b8e9e7f05ac2b8485b8ba6216a79cc5d3201912b6695842f1a910f5e25683d70ed93c761228ce69e2f01240384f139ab210cc6a44f0f81b20a8a784cd65088e34aa76fc1b10eb648ac767cfe10d993af608681b10eaa387e914922a9c2316c49c64e0d8b0a161c4e04cff8b5a33fa703c5df245937662c285830b0e106c20c80191b7f16fc2674c2b985631f413a8bc29b7b16042c1856e9b23160c2c38d8d810e18ec210409f891228ea04ec09d013e1db2522c2fd065d1ee63dc8d8d148a15445244d8d8a7215145274d8b871a1c8a6c4d27d0e0d35ce06d84ce9a5b0edc8f24cf18b06161c4e3c62f0831270602583e292371d5438648438a020fd4366481b8df205241ae48158a9a) (ReplayFast.packedGroup 6 0x78c015900d0f561a0c06582ff290e11cc05685b10e82083c9e193b503721ff419481e1000e00f4008801301f6018c11882a128f60d7c13a8b53071e29b45a480ed06d20a4476a47fda90e1e14125815f019611cc9e185cb03c600ac8068b450c12452c145c6090eb21e140d185af0b5a19b432587a90f7e1e9417f80ad02be078c12581bf0b9618fc3fe827505151ff646a8b6328da4fba065d3f7290e032c0af821d0bba16bc2d6866d08be1ff46be8ddf086a376a3fec5ed075337ac2178d828197092c0af821d0bba1e149e181bd037206242d69487042a509430b873908e602b42d787410e8a19b4228845f0d820ea411782310022078417c83430e3e032c9e0909e8197032c7a386430a9e2da49dc87f586e646f21d4c21d0c2e085430185dd07511b061f78e7f088e10bc87f467d84ea2d022f6c42d1bcd0ea65a28759039e078c0df85cb0cba00ac80687a510321ff43fa867910c221741d48d3120c243e469790d320061b0403e862923ea2124373841087530ea41f78d3f200a41ac6a0911121fe1b0431485ed0cfa21223fac5cb03c600ac80687ab0d061e945a287590cba18fca3f87f50082018c18f81cc8feb1ff440c9055218a3ff469190c91a421fd2a3fc3ef28fd521e06287848cfb19f442347f58d8201f48fa83ff08221fd43738848a90b44041f790d6a9072d0413a8b6285171d0439c8b410516190ca038b4729030d8438f547f885a43eaa3ec2cd0d9d51ee5a08a6b166a06dc91f836106ce0d7459954798056216c1fa80410efd51de09491910d91390e5a1827316c938f608c82fa9aef35dc71e83f51c8551d62d785ad0cd951ce3c581269a8b35143d25471802601ba3e9c7d310cd3a067558e7b07da3a02a37c02b005e360aa36c69f0d42211a9feceab1b060fd4740478584d24ff205dc1b50b261e1405d47758bd61dd29fec96327f951ae4068458a8d3038466a546783520dec4315465a2963a8422390ea859f030416780c4a8c30eec876483190621f5a9efc2c7253936766fc8ac9a1da0fbc884415f84ca057a25bc4b71b3a0ad46e4417b837a1ce42cf415f82f62b249ef415d82ba05e40af4ad18d2a1d4c3cb879910e6222c903870d0e5a51820bdcac915a104ae36788790f1e049e095817b024d518e0bf81589ca30adc72854618ce21b1a3cac7550f29517e2d785ad244551760a09170a8b745bc0e65459840e07b47a254578eba3e9a9c1d457063e4e0aa2bc98d060a25025f8cbf1063e0c1c5064bf197e20c1452853c5a8ae09fc13593c4a8af4f34133831917a14f169e29455863e27d2847d08f20fe19c483e5453963211dc5935451864e289aa27c20903de3f5a7e3c9db160a0c2c5774f999f8e36cc1fd8f98a447488c063526f94860f4451d4fa7835e49ba7aec2b91d610a067d38ebb05723d7213ec27d04fe0a044c9544d9fba0bf2a25c03700dd4ebe9d78f98a893011c289424d849a38a2a23c9d101da296a735ce6b1f3210ec71b543da87a511613f826b172d510e6d78fb107f23e5213dcc6118323164555855123790996132827f04d609ec56c424ba2da092aa20cc3b08ee3082a1fc3f51c5550f65d78267183150ee0a4835ea8731924630426584ca2c141338ae4a86f01540ee51ed9b3e07c46d84e21a3da36ba134ce2104d108ee11d8fbe9c4309ac140827f12ed08ee126823b1c41502e25b8db485c71d740d782e29f3f502c1d24dad9b5a3e7c7c9540b90f61b329ffca27237a292a9fcc7410e724fe29f0c69701e63cba8b0c6950f76164a39dc6950e753dee6fb91611bb938066f28e0107da378266ac34505452dbe325866c84fb269413e8c18959b30ec1338bca84f306c4352810b0eb62b32134c269133a099c4c1426584f209945d14acd8b2620f446cc78b0f8e21cc9cc812505721b223bec77d00c9216614893988dff47fc6fb46bfa25619c4896464b89324ffa313c1b909360322302c0f30d2e0b52167c1bd0935092e1258acd059e2d945b693e116de01641b08745286e2e14302821113de1d740d78325074a1f643c5940a8c0b2dbc9f09437170a016410b89ef039e1d741cb88d911ba0d842e5865d035e0c941d28f7b19aa3de43ec87d50c0a1e2c3de812903062d0c13186271efa1afc42486ff0cfa216432554378e7250d63a294038c2e1b5a9f0cad1250e2e14a0181cca50f1ce43a286d89edf1ce43a286dc96df16b45b7821d042a185c2ee8b8516da50146d28f6d1ede0fe4a128f72859f2b3412593e1059e4a1aa18c7510d2a1b22167c36116ca50c45c2820d00b227bc3ae82ff0e821ce43a281af074a1f643c587c3025204ac082810b169a0bf414780f301da0b3c5bc8a730d2a2e1ca19c56d0e3950c610993f0a85f00240088070a85b3ef40f88f42a7bf4f7c5b2542b836e11ec91f54298092011c17e54218eb650760d88592a7c3092c5668b6505fe0d842d785ad13de19b45a1827312de0314239849928414a1e5668b6fa7c22d92566cb6f250e2b3430b93b91ee92b36a0e87390e8a1b645664f6f9eda3dbc6d24fa59f8e3e941f68f98a773504c18f8b44a3db07bc7a14f9d821649da7a3c64314e91ede231934a83a31edc0e84dab8ace126a5b8c64316e12dbe94385dd12c616bc2d68ac904262dbc9fb80c50cda117c2318f9d27720fbc2168daa96df083c30b821303c6)) (q (ReplayFast.packedGroup 6 0x1d6c0df8069036230645a78059007a177c2d6906b1ef630bc1f3810d232649dc1fb83f1218d3dee6208059200a16bc2d6866d014e31043ad80591ef64b6461393a72536481454f506ba78a2d3a802cbdd09064c427bdc5af0b5a19b40538c410eb601642ed8f7b274e4814801ca9f01da120c94e4f7b82322e8c2d785ad0cda1d6c02c85b50b661d2c32e8745263212f48b88483253a3dec10682fd1fba03b40a28a9f1ffb06e48f24f7b842e073c3ad81b100b24c0c2c9818310721ef41318237047238925a7c06316ca06fc01e8b4f27f53d1e0868d811e2346940944dff82563c1c1f68f10969f176c39c874527c627bc5b680590bbe16bc39c8dff170206f43608b750cae167c2b3855d16f22dfc20c8b4e9bff0c943ae8483253a37fc0798b789db315441bd91bc9bff0c943ae81af0e821ce42c9941f108a0d843ef92ff07522e1c5398deb8ada1c826f3c56709f5018e031815e8fa711f43ac86090cf21f4c9004d8383621c02690c32f042d018e031896384d2258a031c0cf00c52d3e1dd8409219d018e031803d1b0618f45a0cb4f1a41018e0df803d0c7a176c02c806304ea379c2448b409bcf00f42ed87390e8a1b546f34de9a05a437a6f3c03d0c7a176c0df805900c619749fb94831bbe2d12031c7390cba1d145b18b5913ca1d7c24781b10e0218245b386d706520bfc0314d81821a3602442c17f11091dc608593988edf01943b787709bbf18240db87009bb70dc4a034d9b8a9e366a6e9c7631b3748ec3f04d838bb64fc26c0c3d10d4614026bec84b10e135063af859285033b641404d318eb24f5a3fec55d0a5d1ede8ff8f7a837f057c3c287fd037e16b401e85af0cda177c3db8d309a7f0fec1fa8f8e9a6300f40df85df28852d3e135827f11262d3c5d041bf837e1ff6a1e864ba7ee2db20dfc1bf048a090c01e85db043a0bfc2d785ad0cda192c31e824b0ffa2b340d880c5278611cc0dc9407153e153c2c6883b23aa2d56076815c8ffb0bfc32e826b04fe2e840d887fd0e02224c1948b54837f16bc2d6866d0c9603142398463037d34be4f286ff93c209d44f741bf807a176c10c821d05fe1bfc5b281bf17011bfe2ed85df0e721d1436a8b450c121bfa0dfc1bf280d348e30487008497092c690c26b04fe27d2125ca2704ce27fa01ec24b263600f25b7c72702352d560d8875f04fe09aca1e8b890216164c2f6883d00b21e2c3e38219024a073c15a82de969f06c432e87fd0e012b2624c923491bb1a9418986cc912709fc135943d0c122e923fec48f28891c063af93d30b251a0e2a9870c80c749dc0858b48807b057c39c8745007a1a0c10986d500c50a2e3b1927680c7018c3c28b6d0e720a2c2398483246a2e021d4c1af01da0dcc3a181268517018c01e805913de1a0c5b28b8504960ea41458b808d8306f49a143a98eba0bfc1d4468380c61b043418b848d831ce4a1a815e8d07018c4f78b65064a0732312c0e10341018e03193f500c62d62065c8930fad018e0658785049600f403180cf0ec209d417f805928262d0424783a9a7be501a065c03d02be018c17f805901960ca44f28b4902160ea42f6c75f091e49da065c03d0196018a1d6c75f24ed032e02c824b13ca2d9c06583a985162d8a065c6090eb20bfc24781b10b264a7441e887328f9018e0af87390e8a500c9fb81cd00c61ce43c2803d00b216bc2d680cb075206f433684990b450ea64f28b6316ce06c43af848f0c12164c41e87f7080a0ee42f0406380c64fda1acd0751cc239542168e5680c7092c0af803d00c60a2e3c280cf837a16bc2d6866d0932517a031c21100b21d14031827516821d8413a82110c0601643a2848f0196033c4f89277020a042c17d8b4e819f06dc24787610e821ce432e8593247e20f441f836110e6213438f86cf0cf21c045a340cba7760c94a09406393ca2d8c5b381b10ebe123c9888593169220f417d878b020a048c1609302807b1e140af85af0b5a00f403182ff0196033c30b8329043227bc5b281bf169a042c1458b6f17010a2e3b18fa6819f018c01e8b6d0496057c5c2828b019e2e02145c7850b5e16b45b740cf85fe120c5b281b7280e033c3018219037f0d841ac8b54819f1d6c2c9883d10e60bfc16486ce819700f43c285af0b5a057c0f180ad0496172c015900d0f521efc336864b17022db4146806305fe120ca0393c303720dcc5394063807a1e145b2815f0496087430b8b850eba180c5b685af0b5a19b43258b81036e120c0318593107a1fdc20280cb08be17b4a028dd280c7172c0f1802b201a1eac34187a5043a185c5c28b6d0b5e16b4336864b17022d9410a85dd0c06237405681bf0906032ca12845f0d8206dc3ae8593107a1fdc1ff804100c60c949f7905720c21a7c35086248197120c4f7832521020b24a0f403da7ee1ff4065948702be078c12581bf0f0a16c42d785cb0b5a19b4231845f0516185c194821903c24f0c5648007007a004c0dc8671054203eca3793fd1bd6366c6e3900d075a01ec06780048517521c2d785ad0cda117c3c287fd019611cc0af81e30496172c9e18b450c122b242ee935b201a0a2c1d48dde959337fc6f484351b011ff612585cb02be078c015900d0196521c23987850b5e16b433684630ffa08642ee861727862d141458ac88ffb1e142d785ad0cda192c12585cb02be) (q (ReplayFast.packedGroup 6 0x6c40af87c909120cf441e887312c606e43ac817b0b7216fc33680a70b8e17143a58745293e3e8c59e811923ca04ec09c91710192118c28847c9a9662d12364c0ed052204943e4939882f705ec5a28d07297e5304a418eed247a1ce45a2817b1a0e52fca6094831dda46bc5a2817b1a0e52fca6094831dda4fa4321803d1e261a941cd87590cba527c34985530d9235bc8a9886f1092157c3718b3f967e09d45b04eed807a2d140bd8d07297e5304a4193b729764fa478980ed065e4fe477654bb8cba52ec9fb54c1891209e2415c1b102161d6413c80ed0cee20ac09254bf966209d45a454bb8c8612147a354b98aa252aaa5ac62b0ca5224602c889082f71ce40bd94b9235e52d259cc275167152d6a4181b1168a1d64a5c84890b2620f4439817b27be52ec2b694b4a97b3c4c38e54b5836252d46ec54bb968a4fa434a86cb0ce252d48a754b9807a1ce40bd896329723c4c0de887d276e2d141ca93e90d2a0e0432190c2a9732d14a599482a96f071c0e582f6a96b1974a5a4fe19fc21b2aa5ac63d1a464fdaa59c759276e06949ef8fed27d203b401e94af06c252c62a794aaa95f1d0439c946a9fdb0e047f654ad9fba4652a55c1a5245620f441d878b23aa52a6a3181249fdb154434a8fec905b06c4076815902fe4b120bdc74102f62d14a4f8b3d0eb24f7c0798697262633d443c81af036206944168b63276e4c9c25284a716c2157c9c74b3d967a09d45af54a18bde186a599cb5304ea2cca0bdd4a12906527ca5480fd02f6157c90c919482f705ec4b154a9a7c22d12a52c5ef0c3152864b180ad02be078c5a2949f091252848d8828f2949529e3af86930a921b24365872d0ce21c0aa52c1b10ebe164c41e88730f864f7c0798697253a503c36582d329470424304877ea943057ca4f8b4501e61a5ca504a6b84ea29aaa50c96305fe078c0d8875f015a00f42c9929d281e20f408488730d961824338877f1e263f2a3bfc02b0efe216a776d49f168a4f7c07e8eeca93f2cec13a8b5ca8d71c7c789c62b0ca919ae3358f129ddb1a5c7765227a8d61f72364c7510d261b22855c4070ffa2dfa84fd2270245178e85585e3213d527677f8f0b07de365aa4dc3170f45475e1c08a6ca3233cb43388f2a93e746448eb49eb93d627caa4cc0f5011e38728e0d1c1211127ae92289ea8f4706bc3d1549781e61a5c9d1549581da1b3aa08c10b03620c14a0847a381da0dcc3d154938a1e142c08b83e4a6d70edc1d9850a9a0f341c9b5549183960edc34785c8a85b0b2c7e0533f86561b62914c2b91ec5473e0d880ef245227327f8d1cf210d3e8e0868d4f26261374a074f978dce04dc28c4a719f460fbc7cb49e99fe250b24dcca7113d203d44dc4ff183fa07947f846cf9e5a4cfc70b46cb8d9e1cac36553258d461b328f7d1ef26492cde1e890c692cf2cdc1398966a91f001c0f0548d8eaa5232a45c54d0d2a1d6ca4547bb8eb61a5c2a387ba9b3706dc1b98d9aa91b15342c5548b8b1620f441d887310961b24a44c72d240d357e0d58d5ea90f303c94a8c149abf163441d809523aa357aa3fc4491ce951f603f8230a8f7483c298546f98c61a5c628546da256435c1f69100a4e749cc9509294a86b06c408592c480c702840878062a83f1a5434c8bc0a74f1d449d386cea8170de419288628d4f21cc42586a69047154c1dd80f30d3250142748823111550162a986990e193dee192941e85bb0b741314b55812a2d52353c6951ef5018e1e886a700c54f062a983bb01e61a649e08124a8071f1c17053fd86ea46f29fdc23100fe03029fac1fd03ca36ea9f6c75524ed032e3a892ff06ea1a5406553e38d8644aa832d07d20ca0fb482c53df86324fb29ead42527520862816d02d21ee0fc486447bb8f76162a7dad3d51f694f660fd8fbca7af1d442a681b11fdb477439688149f6b3ed40f28feca7ab07f40f88f409c8b08240f781fb1e891a0e3a886930d0508ee722823aa78703cc2a983bb024e4f06274881f0f1148ee3b181af0a9a48ec97f53bb8aca49329dcc75b0d2a1534364872d0e0527864f0827313c94e9e6be870ca74733b4364531b812a03b498d52cf8dca4b3a9a1c0ed06fa1d4434a931b8c9215640ae879b0e190cf63ad859285bf1f143e582df04be0cf2962d2290b192216076831f0eb62214a07527b82320bf2900d2c5123547fea0b828107ea43fa8fac0ed01e62ad2057c10d015d29c60768a70a34b06c42c9883b23aa03b4a07929d02fe02cc0aa5141a282164276dcedb1f723afc15c8f60a1ff12dca054859931626440858858a0eb1a54835c7510f121e3c42588791ef71c1439686c89e8f18249ec4d818cf24f543674d23891e348a5a7c10b0eb24c4498a867710571e3c43c93e68493123c6c14243821617b201ec03d02bd06fe0c3852c80c749ec22c403d969e092c01e85db0e721d1436a8b4f00c609a2067c243049238c2031c1bf00d2033c0d78b4f04ce018c02c803d0bbe16bc2d6866d175e2f44360875d064a2b3441583e7178a04348c994570516090c9d1482b864a1d742d785ad0cda029c133805910562e3496c93a7240a0ea453f482b864a042c988945708e60ddc9028a7e819f2d3c13480cf1ef505f61e88d811e8e20ac0be880b08b13dee5a78269007a176c39c87450daa3dea802c0bf23c93dee0318c3b1882) (ReplayFast.packedGroup 6 0xddc53f8bd101921ce45e98649174606bc1bc940b0fba1f5c420884b0d062efc9a191af15994d0e3a8854d24550dde3228bd1255603249a18bd327d21ce45d18377259e2b3443ec1bd10f94b3e19292cea96b049ca22c05901894fa63228bd101922efc5d1875d064a4fa29a1c64517a2032404a93429ddb062477653f7864a210a9e8c32527ed4aae13480c8968303b40d287510d2a4f423cdc6e30a8a04d43cd48938e961d2411880a30342030408292aa8c8b1914449803d1e264fe45a04d81890a36025a0c0c904d609fc323803d1e2651145cd48938192191c5a04645819209ac13f8ba70c8a00f4a5a94a51126452aa22d445294a0f1444983bb21e952ee31a822e973311fc5cc53e986ee03bc2aa93e8a9730434351831f292d52ce0e7832f043533b6351810d19da1b32a57c60928c91a4e34993d09f4706947d1521b8c1203b434a812aa39f1a546c050ab8a660562767c609210d28b623f8a2c9c87473c0bf8e429c3f1d043a28e1f1a9d390e077921a91b3042c35288d89687152ca554b3f867a1a8c76746278ada20d2310c3730c4103260648b43007a1ce44f78e4316da2cfc31394b916ca120c18b8763035e164c42287df25fe501c5c38361295d189e5b2873916ea189c5c081bd0b3e168c2b3855b08e62e1c5bf92ff252a20343ee462796ea02842bf81af16da0e7432e87450b1211ec3b192e30b262df441c880524d60f3c28892d90a1604140cc8b4d09721ddc1858b7f051604d402c862714e5390e06489ef16861d0439c8b3f16ca2db472190ab296652e65648b80a9672d34185810b16f206bc3b18483296542ae5a6830b02162de45b68b7529722e04050857f035e0e7407981250f0e1e2c40287770fb204b497f8b8708ea4a548559292a9732dd45a6830b02162de45b681af0ec611eca59c0f3281d390e0af94b31c8550962fb9424a9670ca494352e388f60f449718592a95317bc30e52e3a5c649aaa41cedb21fe0fcc140502d83520dcc1d2496792ce2d626f4d02d1bd151860e38214a7fb07ec6dc52a38a924ff23fac3190fe9390e72180c913dd390e72180c91709390e95187391c8646bca3047338dca1ccaa30c31f2546390c064803d16ca1ce47898b790e82504c5c3856b0e3950ce2dc85bf0cd9504e0d7875d269e154c1ba8d610fae481e396884b240d390e95193df1c854766076837327d1390e064873916ca390c539875d12de06f48ec4843821a1a8c0d7875d06f6218c7d387d9105221cc42151d981da0dcc8ec93e9834a4fa41d253fb835e0dcc3d183a502fe1f743cc91f2a7ef03bc0d7837b0aae218c9f4c7d90fba1e2c3cc94a88f3705643cd9206a7a3042c35293a2a54703244f780c9170a03249518b80a77315848e953b782b2055421f843325254a8e9db92a327be4ee4064803d0e821ce47898d6f16f2151ca4091bca77303245b253b7a7be03245b28a7306e64b3e2a791bca54703245c093df01924a8a08ac2f905ee04540ee52a396ca2e1c772c3751dc93fb63aa80ed29713e8e0768cec9ddb06640634ee58d2a4f5a6b0c32525fe1a546b04e1f894a1a4259fc0c912de03247214b3980b2048225dc4bb0a1d04763a8811c81930324a0949638eb21a5432193d10d8d246e0c88102823b06ac7f640c992c61ce4064811d037a246c997859f0b464edc2b3855b09324fa459c8381248a2cfa48dc11d123648f49fb803d078a527c9db80fd167b03bc1dd8efe923700f4a5a93e9293e246c9fb4b3996722d6a08eceed007a1d0439c811d167a15b4a5e4b3da7d2520c24480c90e7219743a286431b062cce30186d492370f14321946082731704336411da93e520c0d8815f1dda12243af8593107220f43c58963037215e432e80f30272246c17f8317060a2cd4a5f811d0246016410e86030bde360c31e840107162ccc59e80a701812cf659a839d0e822d6c86e80a127761ddc09b8b6088031d0439c871e823b0bfc3a2948303623bb4244875f0b2620e43de883d0fee19740c18105021a047417c82fb167a073c13193f7043e4a7c7ee9319079e0eec200491b8272527c07994830362057c77684890ebe164c41e878b019200f43a08739024a042ca5f832927ee3c4c1e2854707763b9482e816b0e3d04e6a4f80f3290606c477684890ebe164c42287df1076212c41e88210f1620e44b181b90e824fa42a4869925fe139c46988d7094a04e417f8305297e3e8c091805912360d845ab8e1f25e9246e2a4864312353e8e9f481b10af21d140c1817f1f462ccc5ab92ce8273527c079948327d215240d884890ebe164c41e88210d32139c252874502723af4082850f16793bb6a4193b70ebe057c06487451dda1224a0894bf06524cda776d3b701da06c43af89630cba1d149f483950aa20e0491594ab107a20e441d82ff062e0c143c587bd23aa2cd4a5f8d55030204d40998b611666206c776821f03124a8c1314fa382be1d14906803d0e961d043a48739020a043417c82fb167a0a5c90b93190b9219a493e4eed83621d046aa817f025a048c1ae80591c3f18d49fd47c982660da48f9417b81fa3bc209cc1b101e6152470f40c992c61ce40bd85b90b7e19b45648b4527be2d14a4181b10f92122419e883b109620f4439803d1e2603246b7813927d135be3a08739286504e632193b881932d14a4194c1297e))))) (q (q (q (ReplayFast.packedGroup 6 0x42cc33890b0a9af0b9410c4ec3979a3b0c9e64f05885e3c12542c0ed150953369e680ed15013d9e61f8bcf84ea2f3a761c1b1188a30e4321931697e73b0c15c8f6697db4abca7494f095132f745f98a891db22fb2a5dca8329e550661da813927b7029c2354a8f951e2fec1b48a9ea7ab1d6c3ae8c3a9f3f1d747cf5261814a015a262c4c50d213f9618c93d49bc701043f6c02b0fd92916020803f1fc9088611080c4823b0c7c08e427b84f631841bd8c189087210c52283fd07e2378a522cdf707e6441a421cdef22020fd489546bf8d7e19dc339914a8f7306dc0d581b113791b3e36782750c862f3a367c643187d088601e822109324f6a110cdab007a4ed452291db08e61b3c3a087450936029c231845f263e1444a5d852f043a097417f83610442535c3dc941910862f34a0394cc90871824930940718fe2af44218c88a97715dc2b984eb0a614f6ea5d9440948b1b3c01e93db2816118c52254e5a1de0adc8124a45a816029c98f94a527121d146d5825904ba0e4c1a194e5148a085417c8892948b083c52254e580ae5394107945aa9db1d2c3a4918ca7b74f6c01e93b529da06e40b9931f070e028ca788258a9db36ac39c93db246e11cc367874529ea118c28894ed15531edc110c221155153d639c93db29c108861108a49292a1544a038c1ca9e7310c1c08a9ea9ab42e484d83fb1bad0886524949504414f6e9ed849929aa00f2a78c635046553563a587410e921ce410c9217297952565248a8307023072a42d1e509354f6e9ed87451b5614443db93b50a661b3c3a0849b014e117c98f85770ae62924a768531044213b4541949484432aa4a6a822101da53aa367c6cf01894e069c094851bdd520653e8a9ca8f737bc86b83fb225520b68298218823f047c78c46cf8e821ce438e86cf014e4c7ca4091db29da20b28edc5dd294920b636780a7263e520422f8463093219a4239931f0e821d149da8dab018214440d1882d078e0f142b8800b0b6251ea416c533007a1d0439c84f10e3e0d841c494ef22fe073410c905323fe2924554858d23b620b2a0ccea12832452aa77c00924b552063678669007a1d0439c874529020bfc8b794ed294a16c438f83891b56096417c94e9046553b617f821ca9031b3c2318499014e19a4239803d0e821ce43a28dab018214440d194810f6e52942d881cd0e3e0964107832f071208cc17e94e980320a8aa40c5330e821ce45248aa90b1a20ec8ea9481105b53a44168a1895532aa460b54eb8ebe52aaa74d31b183231643ad8d9a8d9f1ce436794e1a46e126aa00c5f707c136ae0c494008d9f51d43678dab07894f5618b93cda9c22942968d3cd062e2862367c13928164f5493e849b037a157491e85670182028c96880fd0f6e2924a32930d0d9e19c407a8c4ca9cf501c5d653d5814a4f54a72832f0439539600a8011000e07548bc8056a7ab17dc9ea53cda79a0c6462f54d598c23064a6a8a3297172f5c13a8b8aa9c730a413a8bc095032a0455054e1945209d45004a49a9862a4a50cca1b04ea27da508ca1114324b7c52454df943652bc51354dd937a0e0451554db835206bc4e28275137527f65258a2504ea27f2a6ccfa11b5e0fd47de54d7a20a45141fa8df497c704340858be2916322c448a831f115553563ab91d895230d8c1b9837515210dde1bb8a28844328d41108a36a9a7096412e8387046553460d781a9036e270a629ca25034a2a72554ca3118b62aa4629875d299f04343d154cd95423fb462254959436525454954cb83920962a20c66d28165102a64c7410e721584391548ba916306aa63cbad182d19263248c3a975b2eb462c54c58eba1d8462f54c3955609d453c54bf989a09d45d454bd8cda52ee31a8258a96317bca20c5f90431307ea20848908f2307a5d8cbb104ea317aa45c275176151ae2ed94a495032a0413a8ac294fb29f455e540b8e961d043a48739273a52942d7866c94fb09d453e53e99526307408e8c16958b46f42998dd882ab06a41b9902d25660552547c37306c62a3a09cc5bb02712a0e562827506e60dd45414ac586e60dd456248938e961d043a4873911254f166228c290c861a649d9531b990e501c62052ab8c661072930cc3b2916310a805c0a709352f366438c3d04ea2f325d6c275175930ce619811d1531013e02783e49adf183c5824b558c6a08c2566c0830341224e90b81e08c93310c08e8a9e849714dc5cf403d819200f412546458b8e13321bbca2b023a26f2110c11d137d00f60af86491126088401e8f131add0886324803d0e821ce4a3586450c92224c064837704ce31046138697071652ec5fd82212015224e064837704ce19144498c41278a2a7c61d80ed06fa1d6ca58489391261924955873910f9224e32291f501920ddc133865d18824f1454f8c2706fa1a5c04a855516aa49843cb879303061e2c3e188730f7a049c30286cb00b208dc3018219039e098a324c0c906ee099c3228739188631049e293cb06fe224c32491af27ae30ea324cc4306fe31043a88c270c92208ca1e489398860dfc620875127964c6c54f4683a92213da2c7c32f041a4c6408c949105f90dde32292ab019200f45e8837714fe3c4c341858f159a15ac6ec458f8b1e35bc5df458f97460c940d781b90a8e163c8de883d06ca1e2c5ca929f027a18d444946838c8a) (ReplayFast.packedGroup 6 0x1e2c082812301d20af4079937f29c615b42b18ec28d9f08843678a8928ea4d64562925927992b16110803d06761b3c544940b28ea4d645628c2317aa0164082875904ba0d847d38259231651943048671277e3072562c221007a2b143674c238e821ce42b58d8a97ab0414110805917aa08843678a8928ea0cec9ac806924fa00f460d940b188a190c74082591db23e948c5832f05ce4f149d98569056e21b48184bd58ec209d47d3837517a91b3e3678221007a0cec0dc84010d9e126c7764b3d84ea4bfc5ea46cf8676029c90284730d9e27f49e68a190c12308c59e8a2b0d2a3f84a464b3d84ea501c1ba8a028d9f00f4110833b072e0414053920508e6016432e8b3d2606308c3674397814e06e43a58749072d1b3ea6386090d9d308e01e838d18651b3e3ac8f670d9e473a59ec03d0676029c90284730372088402c874b0e922f343af9277020a0e5e8f292fd18590cee61193cf18460cec544822100d249f401e806b072e2b1654481bd080301ac12c825d158a48721cbcb3d151251d409c81bd007a532c02c865d020a06440cc8eed29da11cc9ac84011466289c4e289ff0f1e28ec1cb94db206a15fc05087dd030a2034099929324d6285c203926f0cb630361138088880300f4606840106c20e24a2b8bfb17462a7c610839902660694076857f27b93036a5d945718322a7c62193cb01da1d446ff4b3d9512016401e93cd150253346378c4117a206941b983a9024e1d5c3c38789191a20148ea840107124edc0998c0c8f3b0dcc1cb8a8918de02842bf81a518be06f402c8741020a06440cc8eed02421e74a7684730f0e1e2c09a9359100a1f646428b3d2526218c63d8407191a159c2974c2386762a2401e900306762a24a3a822126b2308c8ee8d912816537a6c8c03d1b220cec2008389037a4f9c12c921d8e961d24a78887924394f9e110833b020a477401e8d91151251d4200838926b2308ca0580591db20cbc08c94af1492304c5fa8b97181e069409980ed0afa0e649eec0a10f39477619d8a8928ea08849ac8c2323ba496650c8609281651928eec33b1b2210041b08c2329b640d43ec878b007a0e240de822100b200f43a5874904b253c443c80a32812068254aca49152a05f454c50ab828a517280cc22727b9308e19d8a89044201a493e8059007a4f3454094cd1b2210041b08389200629e60d287390e8a29e45d28c2317fa0e742bf80a102661e74082810d0a2230c2801c2ff1db3096431a87f89b23088419d8a8900d600f412e8393158b04e4a65874504b218d41138343150a1fe2544c1bd014e12640634a85841a0cbc8bc82fc94f306941a087d90fba1e2c3cc9237024214cca3143418ec20e9219dc03d044201643a2950306764f3c1a08a79150a27f44e2854f27fd2a169ea8a851876400c60c4a85a7aa1d0439c8a7d237a14cc38e4a79807a0d8412e478f944e0dcc4e2437781da51cc41e4341a79e52ec32483411db227f21a0c64900b2515c082810b1512096412e83930686486a19dd503007a1d641bb8fe50f1e27f450c89bd0f7218242478593107a20e443987cb14f209741b08389142604cc92c834106761cb415686c494f31ee44de8a2b29ba1a542a886c50e5a47723c7c377063e540a1bbd5030eb200f43c789fd14321ee4304848f0b2620f442288730fbe1b2c34b8377186637641b08389158a26f45098a1f1b22158451143778f720ddc54190348f1f0884a81875900b200f453c8c3306c20e243c78eed04b2087ca7880a3018e068c5428a7d153a2fe40768133024e1e248ea90ab1bb129f61d48a7c950b1d643a28ac50912016494e859324ee2a1441c817f0f96406419d828f24370be48c9c20d05f940660768a8a8f1f01643a5874908e602f405f878f034230b612c8879810653c23c7c759020a4c0ca2b94c7153a18240d29193025230b43c7811910f24f9c5ed4c3384ba00f253cc2212a0600f4a658059243640649d28c331dda096412e83610726089c1a18a7922e130ce3ac94c71ece182434a812b01da520253cc75914f230cc24793e898674a7493b80e9152e043407384bd186529e67bd8275237a123c5d9855114f1486e110950300b200f423980bd017e486a542ca8501da09e454e521b8eb21d2c3a4825904ba0d841c98349034204149819457298e3d9c90d8a9caa07088402c8bcd279a2a04a6687b92a0654169e78c410ec60ea2a81c221279a2f3402c803d0cba1d143af950105fe45bc7f28c1b174a123c2c9883d10721e2c3de81230306041417d81cf24b2098aa80c75f253a0ea42478c1aa9ff11cca7d89fd280e289aa7ed3d528ae30ec2419276a9f74f5402c874b0e9211cc05f81a1020a49dca2b8c3a8ff3502c33685f9042d100e3fc8402a9f3224c10b54f7839603848b848ef9256244c13a88eea88316f42e1866ca153465419750358eba0e9280cc3b32831387e81a82af1f712aa67c19019056e42d2110c221018a18ac55484992881315673490a9085e426a554c221018a51ac2398dab276a18ac01e874b0e8a510410e8219014e118c8f282ff038e4c7c28881a31552193c82994f7298e2924a7c891f18aa317c5198e1f0cd553e63af8d411432211407687df281e40b40868c12a9ef1edc1e491fe9db3271476c8a5295530bfc32885df155153d613a8bbca9e7153c07694aaa167)) (q (ReplayFast.packedGroup 6 0xe5c66a413b867618ac01e822102460a6410686c128ea1944a2081390cda50cc1bb863d00d601a402c87410cba1d1412a8bed233a462c9958a8526a61ff40828eed023211cc09d94db034a2a5209dc1290276515c13d413b827609ec09443778532048c110833b28d618ac035803d150223bca6683770ff206f4053849929da10021bbc0690d8249f4a1981390d9e0dda3c6d33127560e4a367c36128ea18ac02c8651071229e21bbc06924fa01ac02c874504aa2fb4542935306ed19261b48bf48b1f03b477444019dd619dc773437794f20da41b98bfc84f71d643c3878d100a213433c8609290e2e5a09dc75929b609d4094878d109a19e43048a4906ce2e42091c221067651ac3158059024609ec0dc93cf053210043f9837727aa04ec082819103323bb408c886918fe30ec35194fb035e3584a4b8361191231dc2b68172827706e403580690e961d243a282f90ff2029c8f292fd072e04ec44782a286ef06e402c874b190e24b462092ad0ec621a41bb440185320884091803d04f64f3c19d806b00b210049ea858f0322066477682e710d2249c4948c3b29f645e41b0836326a6302a2c7c20d0c5601ac034874b0e8a2f5417e825503960e342c794750ca1163e0dc91e50ca216cc9564401841a06e4035806900b21d2c4958c87125a3104956876310d22f548f2825525ee0d8498d429984420ceca358069065e53e213dc4010442048c19d946b00d601a402c803d0e8a4f549e7827b0d9e19242c7879111622a3ca7e8105021a0be414c83b324822492458d46b0fe618ac035806900b21d2c3a48745071221a417c87f904aa029c957834f03420ecc05f94188f2301a4a7c464994fa30ea2c7c32f041a193c9ea862b00d601a402c87450c922a3ca7e8869021a0bf414c83b30b76163c49246cf94920ea460c42999fba01649ea8869151e1d14a7e810d053249f42898c2f285631a214cc059151e53f40868fdd0396193c9ac80a70cd60a6407d86cf0e3613e48fa91951e5e3c8463846cf951e06c49ea87410e72095439088790a6653ec91591bd107a2a7c3c580ed29691926035806900b21d2c3a2838904aa21a40e482fd255e0d3c1d98139200a506213dc22102464f3c20093d500b252ec324827b14fa120c7bd427b84f62922200c12304422b0c64380592a09048e110833b28d618f401e87410d9e1fcc09188b108021e441c689211d9e531a490c759007a06e419d862b044201643a488690ff2095405392fd24391e4611086cf0e8200f419d863d28d61fcc09188b108021e44a638f670c121a5484847918eb200f419d862b0c7a0884035806900b219743a281b11a462d3c4348b8b05f20a3c3fc8791014e0d841c3920508e62482200c059179a522c3af848f08024a741c680e901e605d42b694e29163048c0dc8221067651ac36787f30c561d2c4588ac5255a0dde8f287f882470ddc18f82210d9e0ddc7f2916f00b200f432e874515022f34a66948b174a06943af848f0b2620f441c883b0f161ef48ea8123030604140bf854f05f635540e7836104c6087c12a46cf86760884035806900b200f417f820d06ee06e419786cf167a0e3412a8bd503220444619916a97ab07240dc874b0e8a0bf490e813d255e479409c4b3d8eb218f432e8b3d298e3d9c30486951b012cf63ac81b90c5618f432e87450362348c43482fd051e1e441b08387124211cca2f8650924306c493b8f7b067a05fc60e8bf510721b94879479183721d0412a8791243921a60828eed08e649da3c8c1c9241204f41ad92af0a6623fc06589208d9f00f417f83770372088419d863d00b21d045e688ef0ebe522c2f6848f0802041494e838d01d209549d6813d243910063af81b1037201642f6848f021a4a742c980e901e62114a7187df167a24546228c31255a4e5c0b68c3906c24c5a1bbc33b0442016432e86cf0eb218f41bb94c714fa2a74304848501da19e4093879110d10dde3dc8d2308020ddc52446cf979a2a04a6695008803122419e43978e961d2406e8624867700f4a65822100d601a43a58749067606e436793cf080222bc9e68a33255a0e5c5448c23281649f4a19947526b2294c34a8de9017a068462f8387142e2f5408c926f1d064324223911097ab0cbc506941b0522404a1cbc221007a532c19d86cf080222bc9568a2714664f349e78a4b17aa0e5c51d8c2d28560dd45294bd5944e22bca65874103323bb4a7f836106c6096c80c8a1688030884367803d06764f3c0dc94cb00d601643a587410e921ce42008a89184604e49568bd518de0684642c0bd246931be39c81b9020a317c1b094571832310c9e593c3235e309a62fc1990e961d248b5816d0ad24b2a5eacc4118be2f446378c8d08ea4bfc3ee880d25264a542038c850abe14ba200c221007a0cec0dc8bd5072e1002616c7410e720e3438f4bd584421b3c01e93cf299601643a0810503220664776847317aa4c0c4948c3b29fe0d841b1825b2032302a5eacbcd05163102367c03d067606e4a65822100d61d0439c865d0d9e45bc7f282ff11624ab45ea81991dda45e408881191db2126422f8ac5011227f49e68a191442089c2bc875b0c12284c6168a2b071a1c8c619c16d0ada03fa616c6a30d2a4d344379344958b3bb42398059063e3f945624bd58e9647942004ac5979a1d7c0d88593107a) (q (ReplayFast.packedGroup 6 0x1e3445884ff04c20d8401e82e307122d3c08583130ef2251c364898e85c722c449282e3111d032e3218275019615644a242e38d4a0c4c6b08b41128d098609186cd09fe1e34458832f04c20b8c3c68313171a03f44d2858e85c71b3409184ff0f1a22c4197826105c62cfc42cc7510d4a0c4c6b08b4112650b8e0d6810b0d4a0c4c3a0873905121d64499949704460b8c5c5892c85c70c4c1c0808f1ca5098609188b1021613fc189839b0e8224945a788d90f2226744a489830fb21f541b987c705c634243b8885904c21ddc147812d06b5236609184ff11622d3c18986a502162494a4b87410e7223643ec899b128e26545a08b8b111d1de635283131f3e180c3bc482b950a26523bcc10b0626515c171805929651b368b781230d82048c3c68a170d9a048c458848b04f11b3609186c102464e0c3bc875b0f1a1ee4458882b0d4a042c13c88d90fb21e4433b86cc8ef3048c3bc89b3136226344a5875f124d22c647788b098470da41b58aa298430e043cd4c0b843a0bac10c4bed8ab2251a5eac999026a251a5e9d14d07da43ba5e8c3cf26312f36a449430978b18243ce4b9d858e3c7a43bc6950d9621dc42686430cf12e46a588a2c90cf0c7c3ae8866971b1d0439c8b8b8ace1c825c4c223167b2cf46134b4f835e06944a3458f8b1e24ca59fc92d04e62f4a59ec273177d2a5654a8994958b41e49f1912e952b26a4542c27512f52a06315865094fb2e9c1b58b8e94f3087c1314a49851e0a444c7813d070e0d6a447c88f1341290e1b58bfa94770a24139923f06c62e52516c62b1443193c2e4492ba47e0d8c4ba8990902b06c43ad892b133a268434a93430c86153440a883b0e5a212c381492b9dca223a433c28904e6219c53f48ef92560a244774a1d8912267250cc7631b35285e09184fe935f0c7c3c649ab8eb62cfa4d2c28904e629fc1b980ed1dc5267e1448273177e504c5e9499ba05a265e13a894493170c7c50d498781ca13324c0c55d0e3925f66ea83ef20c525ce4b9899f063e24da4b9c317063225024a6d0df22060fbc6f8492b92562f72499ca9f04ee29da496cc4304ee2e9a434c27710d102ee05d822091632624458898a925709dc5c4492986ea0dcc4a64927a5e25042492c75d0eb22672490c8a104ea226a477c273171922c613a897287bf0f7c02b40bb8eb6017c2489279030602ea457c90d04ee2382456c4891305223e4c38275136910061f7910a8443100411048698c862e9a367c1a90d9d219e07687a302fe05523fcc8610ff21a8c08686cd133a25243ae87a28d9b09d43ac89471f461b32430c977130625144be8761299d1e764c9879d134920ae4c18945105625ca3fec7d30f1f1fe44be46c18f1e1b023e9c7fd04ee09cc617478f8fa60a243c747fd973a0a245e246c18d8226ba3fcc99704ea26aa3e9cc3b04e62f2a3cec27512f113fe27f879d188209cc5e8479da2b6485227fc4ff13651de65288a0104ee2502033c77900cd1e363c68c99126e09d44994791933a40b44a4478f84ee2e823c6ca27127e09cc4ff46cf86e63e7a360c98104ea266a27fd15b133d10166d783f31f4110061448277172d0e5e06d84f2867738ec12f8e40823f37bc08f907885333ec478c827b859a44ba110cbaf04e630620bec3ed195904ee1f682808273419c84383ed20b5048e110806900b200f432e833b0c7a18ac091827b03720a641cb927d286604e4a3a9441255a05f49e689fd0eb604ec51989ff1476289c9e781b728564b8c1b08375148605cc0b68a53263213b42b2921882774f344fe8a190276377c50e87d325b228821cbc221024609ec19d946b0c7a016432e80a715124814239845f072e4f3c9e689fd0eb62864304867910c2219c3fb8841080a162c21584451d190e5e1108123007a09ec9e68a8913fa1d6c2bc80a7240a117c2398299037201ac3a587410cba0e5c45689ff115e289ca03839d255a06dc1b091e50b26041408c9179107a20e4521808910521a8c27f90191092129450b85310dce291a1cbc27b014e4814239822102462a244fe8299279a06e419d863d0e96197450c86091bbe34c445588a90d464ab4510811923c909ee0918221067651ac315806b00d200f432e840105324f3436094330272510433685f9072e0bfc13d932b1dda046423986cf138a28cc4ff8a3b144e49bc050875d244e40b2367ca190c121b3a13dc1bd0e720b9c5f6825504f602f499885a1052a4d8a367c5f9037a4cac0cc94ed282d1006091833b0c7a19744fe93cd0f72100451993cf144e120c3c794068803348c50c413b827628b4518413b891e11f451c4123867618ac110803d024606f409d8a89027251d4a2092ad02fb19442b5838d02e504ee09181bd0676088403580690e721d1414c839705fe083409d86c1286604e4a3a944108021b3c0be85a11dda031c38d878c82fb0d84a1980590cba11cc05e827b020a04640be46cf844201a4035833b02460a6401e839705fe083409d86c1286604e4a3a9441080218ac33680590cba1d1412a8bed26562a149a981051dda0464547847302fb515c60c8c2102fa30ba200c1bd00b200f439c8745150253345e88c410f3a0bf45f683a904aa1d5c13d8c8d017a1c6c2d043978c561b043fc413b8676048c36094750e7218ac328813b06ef1c6c91b427b8e961d243a282fd0342) (ReplayFast.packedGroup 6 0x157c604899f0e0e2fec4878ba31216309c61b888711160e6404d80f30af604dc3c587c310e61fec0c2812705aa1b2c28d81070212016c42d840d0009098e27f828904ee29f439c9231051224b43ac8569044621a4411822084c306ec01e874b0e821d2409e838725ea089c1ad816d03920364964825d1502176c13140cb824602bc3c680bb09fe1b040658b3f279e1a5413093d708170dd45214261824600f4057878d01761b0427f80cb279e1d6c1c3826102ea03a416ed3330441098e416821c84c3048c01e80af0f1a02ec36084ff01962cfc9e783870d2a1d6c0d68533245620f441d8873109650c43968703049718f412e40cb8eb606b43a0828904ee1254496833d107a20ec439884b063e1a54a1894a726261b2c39682230fa619c43819397049502ee05781230176032c0c1d23d0d81032e01e80af01760e34091873912e61e343a080cb133a060c4c88363237a14cc3904183807a260c1c6873909fe249411a87410cba04f497a835b043e0a3c39081b10a6615b491589a9107a20e434b80f30f161f0c41088730f7a1b2c09382d3024a13a42e9818307f60f5c13140cb82461ce401e80af09fe25cc05d853d0b1e1e3449281b1071a08d40f187410cba12244958977113a1c840d88489067a20e441787bd107a21cc41085330ada1594130882b01961a5c07984e90f7604dc37386cb281e18142e8851b0306042419c840b05b914f639c878d124a5304458838d113208d40f18741027a4bd41ad81c9051e0a5c244826102ea1c8c0748a2d253a0164a58426183620cf441e887310421f0c299856d10561a5c07984e90d964a74a0782d307f604243bf40bb82461ce401e80af12e613fc492878d111e1a5413086c101760d841c3853d133a264497f86e50fae212c38391af0aa626a229ec4ff111e1a54492865d0b1e1b9429e87050ce219cc43b453d8d2a221c439881e81771ce409180af09fe1e344b982610d82223c34a8925257e02ec4ce89ad25fe0dd437187d710961c1c8d7853d135102ee057812309fe25cc13086c1257e223c05d858f06d6223c06586950c8615045e293a6817702bc091803d09fe25cc13086c1257e06ec3c680bb1162223c34a88990e961d043a4813d25ea089c904835b02da072431a8569052a0a5c96480ff083e00e432193b325620864172821c8197032c4cc4261902a1e32065c27512fd02ee44789250e821a946b0943110de1f145248770815f048c3c680cb0f2202bc07e893301da1e3a057c0cb007a098409187790f1a1e4449980bb09fe1b34091878d01da22bc27f831f007a2e343c4836107121ff40578bfa8d9b24cc07688af063e226436093d50f2e30dc366848b23491b361b086cd151d1e5e0d68539026a3ecc41e883b0f16475409380b302ad1e4605d81230f1a13fc065831f0eba09cc53f83a90166219a3c4c56710e102ee091878d019609843bc828904ee24cc07680bb0f1203f43c7c08f1c2d1e26091878d01da22bc27f831f007a2e342b38361071221c45c787fd015f15f405740bb81da13fc3ac831f0d82125494e80b301751de6091878d019606b427f8261063e1de459f94bb0ea21a543c4893301da1e6c67a8c370fa604bc07e9499184d1e263a8831f035a09cc53f80ed299e4f443cd87d3177e04bc5e447798f1a13fc18f81ad05121d6413b892d12661a541c080ed19ea1e6c3e98b9f025e03f4a4c82228197048c3c684ff04c2249406589730ef21e444ce89490fba1e643c4885913511e2609184ff0f1a24944b9899d299e1e3c07688a1007a1e244c892210a661e5c43886c08f2f26741b992ce8f1322844ce889907121b345c689ad0d8214e43fa4779824600f413080cb12e61e345a784ff046a078c36480ed0f121de42c781330f461fe44ca86050f2e15548f946058d2e1e2c3e18873024a049c44686048ff3048c130878d019625cc36480ed0f121e8c40d889b09fe159c4388bc50ff1206e360854f29d51e8e0918261019600f40f187890ef2163c364878d01da25cc27f8925046a266c13a881b0fb21f7444b87c310e61e64910853310c221c44bd86970c0a1e8c1d4888da9461b2a438c1190246226401e87390e8a4b6425d859b0bee118c51694bc8ef31b243c680ed12e600f41c488710ef22e340bd4779807a0e2436484ff124a1b047218779132921c601e838909fe249413a881b171a25ec42cc55527f5206e13a86c1115a501a3c4c6c90f1a03b44b98b4f09fe24941b083730f122e344ca869729721e3c40d8871103f2f14365481b932a155440f84e7094a46523c4c6c906e60da44c7836101da13fc492803d0d821de44ca929b0a96273434b883d104221cc27486cb07f61e723bcc89b0d922d3c49288990d9a2f544cc85391f6620e441d882f23aa055c4cc8539124a197450e879d1a4618249f784350e5a213a366c7412992158440d81490c9e22348e9866b2315032e091878d169e13fc4928261111e25cc34a80cb133a2524a5d93d101da26a43cd8cf5135a04bc3c740cb8d2a2d3c49286c901da0e040658bed15a205640bf81252746481c3c446c9932e251a2c7c975131d0b8e321934884c309841b08123007a13fc3c688b105c6163c1c481ad02160c4c3bc893301da04943c387c50ee20a447af458f85c6048c3c684ff116209841b081ad10b21de449642e38246)))) (q (q (ReplayFast.packedGroup 6 0x12c03840b799ca02dc65c47e78b9617746ae44978abe4e3205bc57f0af219dc7f480b7092d172e69485cb086e355a2e5cce51ad2345c2d885cb00661f9c21d8423059a32dc6528d311965354e26f8d569a8713b490c4d3189da471a3f3c4d907821f9c257c57b0afa19fc2574d179a2e34a41fb8d5c9a2f34a42ed84391ac50f662bf857d07b1204606d802287bb46241ee4497892e20443d44d138026075414e4d098bb2478a683c45d0bfd33be6a092b70a0133563af8590993306dc6e94c7f87421abc3a6408b810e022a2ffc0550bfd31ce35686d698e345740f04c5398a60b3415b8ed698df39d473f83ed1d4131a671982b71c9929c66348d3f14e117fe2ff83e498d336c46d383ed1b51317e35a851098a73ae415c8f5a989f4a3c14f4c49a8de1a6434a8c4e988f1a2c343874c9867177c8bf4c3189d6494a616c6ef06bd302668b8d1303412fbe35586a90b9128863268a2097db420c84584d920b52f562b3859a97931ab436a4bc58eca1c725d7ce050572388a5cfcf5d1e912e660dc93ad0e3605ba5c8d1b520212e36282805307cd2e26356851087530c5c1d4495192a22b944af827316092a565c48a94884318bc2104b4f87c250045a0c5fb0e992cfe9ce861895a32b4430f479d8bea0852200d0ef080237ea110c2210f3925f64be906c92a32cfc144827512a12cfe56c827712a92cf63b4859e95ef07940fc8fd695a735f43824ad1842a17d430c4967a70217cc30c427d84fa259a463c8c721ed2b3e01c83c695970dd43ab8d8925fd2a3e31b8418950b15b43924a83a95a46c253ec11925b246544d6944c94ab1cd439f86d494931cfc6de4a438ed2168a51dc5f30c39173602086710b9a08242f283f519dd28b60c08456943b2954532827514b1285e8a683f5221527d62ef865093e31d7c3aa8c42904309c45cc481b9042206a3c7d0650f1e417c1f5906893c72b9c13a8b068bf318d42fc47c38ece1f0a4e6c1ad169d12ee35884ba8ee30c4c3b849c98cce49aa4dfc6ed277526c635c8e3c935b17fca1b49a587164bca1edc5db07b5267e025944893373bb417d497788c649f2213ce9b12ee10e422084271cdd265e4cb899b0872110472a499b9cb2111c82c4997a0fe418421d8e60932b43a474f842f223126360de85a0930f06c484f497f8016004c038497b8bde177430e497792ee10a421d90d292ef39ec2118e8e9297435c4a4c4451d290056006801500e1251674a9113085e435a499c1b101d24b122f6c5db0ca90a2e2f6828b16091fe63fc8933175e09b460c493384e20a145cb492d87d60fdc853492b890a120c23a8c6a924f177c9ac49258bee119c9d4485980922162487c1910a59242e2158e8491df150c2a78c7291b3137473948cb9c5e108c71648c7a286136c79a486790ce389a45fd4530912350a457c26d050a2efa456c26d176d030e0de8499018507c684381f11fa92086410826d050a2f2a40dc81b160522864ed89cf04ea272a44ecaeb15aa09d4577489b8ebe4f4c2c8481f903e2c122fcc5f90cd922365658acf13924c44569487b8882109c7444879a0f2373c1fe908690ef17dca13487183624b12436c3fb07de443a434ce691f0a08f47fd48679efe10bc7c048619c8a4fd48f6485195be2bf413a8b1a84173b247e042018baa3f220fac20b040236c46cf81f51b490806428820103ce36ea428c8511ba1082ea27820b03e607fc7a248598bf20772428c1eb1b6d1a0633f86811b8520b62f7882b8bb61872411c27113e9208661d82711741207e57b836714c9206e593827515c5205640a881b122209c4471481b850a09b44764815919622fc13a88c68ff32b6c57c827516251fd6589847916151f4e6e78f7503d23f523e8c47718911f0e2b385a08f77119c86e47b9a1da453c26c913c8f471a3c4c34789a9a21e223cdcd0713c91a5e34b8489090a305a3cbcd0713c627c23c8c47925291e3e83283f707e241523c4c7b918a51dfe98784c88ef31d142fb949328011d266238c588c0b354c302832514151c8e0d781a9137d1b3679184d91e011b2e17b811a8d9303bc79f46979832120c61d467381ca13da308c0b10ae518166a98bee8b1f15cc27d453d897e15da273c42f20dd10363ad916087330fbc73a43858c66117c20c433d85a62a0c1c0893285bb1d2c3a48635046621e403f81a085ab4e640bf833e85a72cfc144892c85a3158438e428f8d922522131cea5086a447a130d1fd21a221b4224844521a5088e2af9230830b1f7c97f41238d2a048c97f4183952e3ba2091c87b0d95032e43d94308177072412a40af8702268202dc04303a50016091803d015e13fc3c680bb000a060c1c681ad1132078c3ad848b067a20f441c882110e620bc18f82791162032c0c28a3b0446243c4858c270d2e03cc3dd85470d964ccca07929d0e5a1a8427484e702fe041c084805b0ba21294308858310a230dc3b6840d0a35088e18f875b044603cc16e4185871a122c06586fd029608d43a08337027a4bd41ad81c9051e0a5c0c28b3d063e1d6c079929d00b22e4412e4185863e06b419e883d10e61f0c3ad828904461a5c07986cb05a20b4c94e83850fa2216a065c7410e7237aa002c0bb024600f4057878d113213fc11a80cb04c2098c39c80052461026e02f8126800b2cfc20586950ea20c7c0d685330ad2) (ReplayFast.packedGroup 6 0x1fac1e04f67837a031a7afc301144d2ffe1c08bfe97bb43048594aff963e2b8413a8afe86631ab435c8330941b283418b8bdc845b08c41168eab8c720d6a73cc5fb0d5a0fa265fccbf25163fa25b7cb6f1d562dbc73c8e989b7736ec3c64e7996de10e473c48af915e2e6c1388c269ebb15dc2b98ba38a3a13da4c1c25325f12196432898304de09b44ce498393060a0c5d14f49814e028c20e485390a63f5272fd07d0876397a7a3ce2508763dca57bc1fd15ed38f671e8f46929310dc4a44e3d884638f27a3d11308763a2220bc4170f653d1610381f91f793c460868f1126793cfe3b48c7294931d94524871e80030f1c00083c49e6b1ab42874f23891e4a246a04f218ed22b226b7c6091add3bae35c927a9d073a0c7cd4ee784523b9637b835e8b9b009c2e645238c6e148c20f4ee18102118420d4ed98b7216c430c4ed78a462a3a761c447204a11247618edd159e13c481c4ed589e22b3a3f8d37508ba45fc00380090fe20f92767c45d07c93b0e7b182cd207d3a9e15b82c9059a3b5274dce9b056a0b1c80f4e9b9dea0abc7704e8f86263d1a746d12b042641e24b0c20328f10a1e143896105122c22742d1450ce2451a143c285050e26826b3ca9118462a2a663ccc71acd34062ed865099c70e7c1c94cc799c60e7c1d082cd056e331c96d8d009d03161494b4ccd8a9a478251cc5b10ca1204627d939f09ed07be1a282a480cb01040f785eb00ca3334976479f806a20421cdc39b02161e7a04fc09f149611e451c409f88ee027a6adc33505f5146e2c892b50a350cfe396833e85c71d4c17145d1807e17441fd8d5a85ab0dac16a4acd845a01fc5664e598d5e1b72705d36f1a2d377e21f843d1cf5348669091e71f513486214843b1f212dbe5b7843b088e44da5b7d0f50882436a4cfc74510b20bea3cdc62f083d1e5e84e909907e24252322c6150c2e17222e3c73f06b514465b781a089cf139c72a8e590846395a273c4e720b210a482b44e78876139a24bc5bd0b6a1862236c4391bbd038e071846c83d71e5c3cd41db8836109a071c497271a15a40dd85a30e6e076c0f5873d1486267c2e38eed26d6143c28887a300963484071864525513486288816d23ca0e1c9f28d212362464c53e4d21a6ee3484196916f1cc6382c15c8e469c8b38b4a6545c7892e4e340dd85a30e6e076c0f5873d0b02058c776850f1c8a171c6a14e45a6d6143c0d080db2661267e4cf8e811c89267e740938d0ad206ec24b85a30e6e076c0f592c31d0a267c776850f0f4610ec76d4e8582d609724cfd36b1d06072c3d1899f0a1e46546998113070e0a72740d38d0ad2493c0dd84970b461cdc0ed81eb25864dac7168e811dda031c28793310f46036c76d843b1d07314c81482b51e0d3a069c6856925863e5421d8fb09ce717642e9905e840317441004e538876111c7db4e459f6211047df4e438be634e230dc5db0c361942702d1df088210e473a4df186465142528ca5106423102365c6cb034121ee6f8887b222610d474a4df1a25a3a8c214911c8c3716dc2d7861a83d7076c0dd924f03d637fc7168df112fe4cc40634df1a49e4e340f581bb0b461ce42b48497148601a45448df113823812716c5c30b6a1942702d2c31c0a38b44a24e3d885e3a52716ce2d1c6739d421490ce9c5b0fac21d8e7e9c0b312475290ef087644ba6ffc5c10b6619426f8c9c726da029c2378d9f8b5a0f9a0f5d38d0ad2125c6cf808b03d5367e12c846d8376125c2368a892576106a4cdc5b70b5e1862236d38d249e195c2b481eba586109a0edca890376125c9c685690b461cdc0ed81eb00164ea42dc84cd1b3d07ae776851083b701ac0dd8a430c3e00dc00480070b461ce439b8497249e11b468b841b1bfe37c44cd81db06123f5483c8f75210e04e40f587f49bff01ac19a499b80d600dc0038df103ba266a6f8c5b70b5a1944213446d87c60f9c23685b7083d18961d081110c4a37ae35782f893e71d7408689f3264934ce954816c99b311749f24cc3969a0c2c4f74c9d99b234cc661839f07424b6c64e4de9833a06340634ddf8772220c21d84371d4d374e393803501fd06ce0d781b31279018e33380629b87288438f4dbb860a22c22e6c0b30b992dce2448b729a8b097c2d2486389123352353c7570632218c3ec86a70fad21be3aa920089bb034426e867f096916a62ef936c8b4b01e40e8c5a90b4e16940e881c28b53403418387a50b5220640e146138ba6080c42d928b0c250c1e6a2900c85ab0c1c14886a50dca0b54437943085ab1f143e582d49b6f04fc0dd855f02e13616356850a9af306e40b941479af2361415b8d748287051c0a14db18422187a2cec1bd0b39367e776850e9b371bc42e484130a5d36460a486f906b5362e2f9936e8287050c01144ad801212b26c4d27f0749360695983a497ab1d9c5ea4d7da6b20312698c6ed0a611bd60a492688de31bc437a85c89a2f029c23743cd80720f32672d4a50c3217cc2374cb7810a107a64fc0a724091b7e00486de8c5317c435885c8816f18a405b83c91ad21f9e65b8ce48c5334a421d8cb880fb15fc2bd807d0c5210422e5c5b70ca902de6b485cb0bbe02dc6b185dd1aba0ff468b8c9f1aa213ac3f34c9fa586327a68bc001078e33943f384f1196f0b3466447e7887a355a05bc0b70fcd32ce3b48bc8994b)) (q (ReplayFast.packedGroup 6 0x11cc23f93db12010b8e17188bb08a615a437e89111bfe190c48183b1076e1ee2229c6fd08a624446ff864305c622ec4e089070a820ed489084091202126444c445385c622ec4e089070a8206ec37e83b3076a168439c89111bfe11a4321910d120244cc229912089530ed41db86e515610b8e37e8dff12220b8c48481ab0eaa15640a586fd11c60ec41d983b5076e1994321848910c6226c41d884b11fe2b6c47b86f50ae644341f690f085c7238c1d983b5076e0b8c1b788f70dea12ac480891104ee12a444f44ab920e15644718409230a20cc405929508f22442171c91111c60ecc1da8277113e0b8c48084a989324f6a171c8e30c8619943a9855907620ed41db924508f2241c37a88f705c6222c444880d109a272433c88ff07da43b21eac3b1076a23fc1dd90ce87a7157412743a7912a0e9c1d883b3076a0edc58585670aba240c48383bb0812431486990cd1cde0f541e9863f0c8212a42558093011a1e823e4c7c9120530360d8886296170ec41da826095ff3a9c74d4af79f8a3d941568f7695cf31a4754424f876a0edc1274ae39d5202cc6fe484fa4964a8442746a587660edc35286a311e64c6448249c18abe270253eca7d12092b6e1b79348956323dc37186f5120d29f6356936a93c744ec87484d92291270609f92d691930b247b1489d959e05ba193d3b1275d0c8e1938323145520268408fb9057642d23e2cef31f160b3486146118e2a1c3c3a644e78c2215da094c12900e5100e22e82248693311c266428b95f209cc56d41d3870e3b1a094c129009601c401b942f03a626b402c834910120a2c4e0833513620c2420188a10c724c4444e440388e60894273428b8252074c1a489ad00b20f3c3fc88a10c7206c43ad88c908e6100c98887c51ade22741d18771051604146ad48c98252074c1a486390eb622840d887f900b20f3c64f8a1d0906100c3e283731add202609481d302be0d2402c83cf04ba0d843fc88a10c72120c3e2c75b0362100c7bd8d6e8ee317ec35c936e854f1c4467f4129809625fc0e989ad00b20f3c09483490f8a27041f283350b7226c418488a10c7222743fc82a715f61dc458242a782161d747d382a1054d1f16544881a8ee3182423e8809139104a60e989ad00b20d245718ae713962b64544875d064a06bc4e0833513622b54352810b28ee04a47d387870f8a0acc3b843498692074c4d6833503e11ec60a28c0c8d9711fc585463993c62caa22dc5350a9e151c55843498c3e074e464867503a617cc9f28a3b19b24dbc24c85af0bb6177422d815f04ba096413086d90e6a1d941a4942f04650d261c3834924ce15ca22dc1d31476176c2d788c9009625dc706815f04ba0964038942f29de19bc1cf8b8288ab111c2178d4a83a7115417f81d3203219d4464804b12ee11cc4d68e0d00b21fe40af845b00e225fc98580350c72096412a86cb0e9a252c38886510b5a16c48cf936f09323a0c40d4639809601c401a930b0c721b2e653842f1939116e33a88c9017a02fc23989ad1c1a0164450876910361cf43a7815f05fe49dc082810d0216068457f889d14fa3bac1a7834504a9115680c8675119211cc4d68059079e1fe44508455138226c444e810b0dba1d3c3b4881b03620a2c809859283a740640e98675119211cc4d68059079e1fe44508455138226c444e845b10361da436e445b821606c41458fc70616350456c8afb1072201422d4455a03222840af87f912fe012c03888c908e626b402c8499103611544d8889d02160c1414544558cea02f405f8e0d00960f9c2d685b71f66194412e94ef04b20e7c1a483430d95074e82b81d320ae3a220e9d0192236115417f88c908e626b40258059285e4c2c57b86390ed21fe4450881b1fce0a2c2f3810b02123eac0e987b11fd12bde1cf8c9d02be34d412984471a9518e6a1781c90cea232405e80bf009625dc2398e0d00b21d3431c866f046208cc12e83551fca1fe445081a1020a0a2c40d8499233e194233ac5fb0d5a4dba337c639069608ca22ac8c9135a0f3c17f815f114209541b084551fce097c803445588e62b9456c866f0cea06bc1a087dd108220342c9845515c6126456e41f195ee51640f850579192012c22e83e50b6e407ea17841ca03326b44f446fb8a3e1bea809c839061620147afcad913922bea741c8a102be0bfc145810b113a31fc1958eeb05460d441a382549193230c4d6804b00b21fe40af881b1192068c03880371ebe180c2f98a3b26de16bc2ed86ad29de096412e83431dd60cac36c874f1d0647448094e83891e28340e64c5398a63a0a809c3cf251216427afc04b119201c401b803503721fe446189ad1036120c7da8a1d0a9e3d7c74a8f19128a44a40a690af0e363d72464c04b018e029c9f28e7907ca16b42db8f4926b2109c6de8650918706f452148bd919222f413a88c2a00b0a1c5965003862e0c145754ffb95d22cb413a8b08929718ac316874c929325244a5843f1ce93f9637783b325221d342fd8a2099f716b467d47eb8bb21faa437c69910dd3f5e7978edd9d820adc76e4c4385860aec85e49b5936a0a0c621486f8a9221ba4e2d1f501ea27127e4c6af266d3ede3578fb38eca1b727d4cf85048a39a27afce052259283650683051ebd3e968ca93769f4712f47c8c1131e69105e05484169f0304649bb47eb8066) (q (ReplayFast.packedGroup 6 0x205640a8e45109e212446f484f839607241c48fee909323841b981a911d61d8441983a50fba1e64910854f11d223841b981a911d61d8441983a50fba1e64910813302aa052c00f85b50036170c006808f088a10cc44b8a89083a45fc07d8ef8907f1bb4390483391c20c5c45248278512225a19fd23d11d1095e716825685c30cfc170481581da2292401c1491005202e0de9176900f0e340ba470d837615a40b7470b8d5e0caa22cc70d0e521c2a1e8c3d1100a209c22c873128191a1614a835e8c031aac30046818d0237243428df29007072c0e486f906bd1f3643289508f9317541e047778ebe17123aac3f520a904ee629813b282d16ee6e683ed1ba1093e1f783fb20d1003e12785bb001d1c1e3a087208d4b1abc17d4667887613647484627a0e639722e2c1b1281d17067588ecd056e3b422ddc26704fe23b2204c80d0ff611e42048a2d248d1696192946686df0dbc90f44a9a8061f32227c49b09460f560538470876b10bc85643b386f64ba495992fe876310248c24159835204d40ac42f78dc61d5c38342d98d5e4cd2016c237048a3902010c1970e99007635782f6802f04f41ab400f87aa007400788150042005c1098e5a802f0ec41d98c6e801f12a400e8021002e003c1da8071089e084c8e4401d89520ecc2d2801d085e39fa00ec01d0b76169200ec021002e003c038844f0422078c254801d0b8238c471d85d900660e9c02185eb0f4a0c1c8be833b00b608cc16c8e4b068600b473445bb885e12a2227c3d509520ed42dd83ed089d16ee25483b307aa0ec41da90fb085e31ba2d9d46d07d60fdc88345a5876a3eac161911e89530ec487783b109520adc7ca44a987623e542d290ef059a3bfc164909b02d612a22d2c3b1076a0f4a2c5c71b0ca1112e71e8e3312890b1e16482c71e5d0ede98683b70895144e2b986f507250f4e4ca83d3219e10cc73a44aba3664042254c3b1001e40948e18efe876f10b41db444fa23610bc750444d805e1692010c3b307620f5401083b5219e11341d983b107aa0ed401090cf1bfe113c9a5909b08ff0b24877444f8e3639d421990e88897112c867444d9b3a112e21a8e7487ab239448f8275049d0086010824e87a710ac2228e88804300844728275123d0ede2238e88805b0e8c127402187a60ecc1d885b30b824d2c01683d5076e00841f78db900b645f43d28d09046a091c32a8d9c80430ec41d9934b089a0084225444d87660ec49c487b680430ec41d9934b0f6e171401085b30b76442c15b902b05420ca430e43d587620ecc3db85b30b760f54107861c87ab0ec41d9934b07aa0fbc225d0670586442a1eac3b107664d2c6e782c31bf50f4e1d983b10b8a0b5c01082a126960f4c6e282b71bf50f4e1d983ef0b8a0b5c01082a120560adc885402d805a00cc6d743b79c4207949fe43a78bb2403219cc73f0e6a1b6202dc5eb00b50b8e76490ef1e5e136c89f42db8dae0a9639f871e849f0ce448482db117606ac152847311c6153c2c68839100a093c483929512020b8c1d98899014e0ed4238800510290b8e1d382e312320edc47b838911320ecc19c890905b622ec0d582a508e6153c2c68839100a238c1278907252a240405383b508e224443af87410cba1d148b3883f109a1c7c31e8b330cf10ede19c890905b622ec0d582a508e6153c2c6824f120e04d441d91d506d24ba4455424f8672242416d88bb03560a94239854f0b1a20ec8ea82e312320ed41db86f5049e15843e488f6874f235c471826b12210b6e471891108fe238c1ce83b311320e9c48089110cca0ce4484875f076a0b8c48c89bf120e0a9429a84730b1620e42bc80a708e20b6c47b86e710921a9448a8741071a189c1718919071a22641d38901014e0ecc1da847105b623dc4df890706722424152853508e624443af858b107220bc3a28021001e0edc4818875120a144c0c880ff27590b6e0dc8021003a1704007929f05b608c42b680ff03a50e9e152833908a2126a16dc38b027a35e2152c8ff0672242444c82e312320ec41d983b527b6240423d82a5117626fc48384092652432c2b683bb12050a9619c890911fe0ecc44c83b527b6240423d88e30142199c2bc82e312320e742e28021002e0ec42dd83b70356153c2c68839100a116494a83d1120e241437a824f0ac212a498c82a5120604b40f088f307761ddc7ed82db20450ce647f82e312320f4c4838899037a0ecc1da83d505c624641e989071132238c1d983b508e6126448889010cca02842049295100e2014401885d089a0ce445d8543074e213c31e8729089619e41dd83ed1206159c87e433985c624641e9890711c616cc00e85c10ad64bbc585823311ee1954939838d06711136171891907a6241c3b3844f089a14ec8d78902889f0b8c48c83d3120e22ec2a188ff089b0b8c48c83d3120e22640de83b3076a11341ead3db0f862404481840907a91136171891907a6241c44c88e308e6126448092950812201c401844f089a18f41dd8b0b0ace240a19cc8f70b8a00841d883b5086611147ff909706720a8c81044a9876a0edc698445382d613da171c2e30c862442171c91105c6242425585331132114c47186650eaa15e4254839d115606c466a91e1107220ec424884b0d4a1c0c48a82cb057e3af453e44ab8dfa37fc585447f84d6235a229c3b3076a) (ReplayFast.packedGroup 6 0x375c1f790a49ab7176c9b64d598bbe35f26a6c11101cd2c5e34c854922912bfe2479280894302a405184a0922b06e466546cb95fe245475b447d9a9a11f44ab8b111a2e1b2a23ec48f08fa257468b8b169a9b2c4c593895f08f6345c58c4b4381e60c5c3b183731685352e2ed8a3a9a930d0c7ee4d3b8ece49d2699c5030a3e1484698c74d031e25da026c051009a06822e7c5cf22f534ae9958111099d2dce23c8b728bcf179c65f4d1d806a24d2366c6cd1a3a3c9c26f8efc9a3b134c26a8f068d9b1b347994b7181060682323c64716e22db2323c6472871247e0d088f91269063e0c7891e920b063c4824467831e119a627c18f189d252e0c7894a8693063c1a44611831e1842288c18f0a212b360c78acc9a13063c6e94625831e18923bfc18f0efd340e0c791e8967f063c59f4c47831e311a5a7c18f169d31c60c78c7098ff063c63f4101831e0402679c18f227133c60c7939c87b7063c1ed4ce7831e4a3a66ec18f25f5332e0c792fc9977063c98748e7831e239a65ac18f252132860c791cc97e7063c90b4b83831e2e0a472c18f11c924d60c7918c8e4f063c393474d831e1d320d0c18f034116160d483671b0248822c0c8f70db114a60c7891f07c908be3188253045e245c92143e98092084492a43af8b7216c430e41e98f4e460c656419b89e250520c7c9351a0632d466585850b0235640b58cdd1942339c0c79415194e13442788cbb1a560ebc1f485291a7633cc5f981e9033533762c289350b02356465a8d03199603640b58a66996b35ac1668ce68337066c3f545859ad634741648ce6878300c41e04529841e14a2147c0b3051d063e2c2818e994f001c96a493599ce0adc6b54587926a0c0449b45859ad60b0c67343e98b0a161c2f983e898d3097412c8229072530b61828bda9847308c18d83151435308e4e8831715f12fce65083ef1a55299e01a80fa93e317d430e419f8c121834533419b9e3a32ea0cbc1af13e1063e0cf819b031e065c6044bef821a17125a0c5bf0b6219522c0c581168235222c0c5810b0e1094219849b19692d066788b40975f177c32a4b419aca112465d4b33873e16043b386ef1209048e18f8122961714d44314adb8aba26320fbcbf3059a07da558c009234129f60d880ed0aa24bac974450d8a9a3262285c9ad25b1044e28581130a19270619f81cb038e270412f8f3b1fb20adc7e74379863e0c1418b8378945b389473182b71c8d22a61668ed2914f22a418088a694431ab436c49f1821a1eba4e0c1cb03923fcc7a582b71ff1151609a8544932b2f2439a939692a312e42864921802e0e347224195832a06340b7491f80a6499248dc54d10c5246647c816e922f021c31d8230922b3e3415c8f58906302ac011478189122862358c4b90162158448d46299062519a28dc1350356146a2dec1fd0ba600ac02080b90f023372233c62f0bbe17cc8bf800700120f941f3841f08ce18a4378874d0c321d942d4450b8a164b6435882a0896b034425a40578b7a17d42f9805700450d361a6839292271bb438f49118ea6190c973490d89da484a484c55b0b3e062405844ef8072036c27780fe920f17d4108861c920b17dc5a040cb8632032c9a7400f801e28823cfc00f0f3d191600786449207003c6e14901801e366a378c00f0de118a600786288287003c0a148ff801e34ca47cc00f255123de0078bee91eb003c93648f3801e4aba478c00f215523be00792ac91db003ca7b466b801e19aa475c00f256123a6007933091cf003c96448e5801e47aa471c00f222d238600791788cb7003c32d47c7801e45c2011c00f0045172600785c88813150420446c58c12121433c87310d89102633186430ea61b8c204888b0e050dae1b592de85c31f643ea87c70f960b8246fc8df046e38fa46fcf4f047238ba46dcbaf1c71091e12282471cf522f608183928043065401046838b621a0a1d8c54107610e0e1c188bc88db11cc23642d18dda0b4245cc75d11711a160a08684874f00cc1d341ef81c207ba100c5d9040106ce0db81b291af1aa46de48cf8ec627c220bc669082d02de05b8d4c919b06ac8a046838b721a0a45dc5351abd22160d888848e9324ac3a448b9864a533a367c3190d9d22de3ab8d6091570c7ca0948a5862e476244ac3811fd9205619294568c431554477436586c6308a13cc1a90c4102ee18f8278802f005c05d836c802f005c40a426b867e09ac139889484d7248419f40178176072c0e480171fde22941b2826b067d0d9605d81cb0392005c7f78364914b233c1b188d2913f029c3d948998aca35e244ac277121921d62da85bd0c390e0e19f826d10e90de6489889711e10db619f82579132234a00bc017102a095a00bc89504ae08d40e581c906f20e0c1b680171171225612b833f04ce245a2a2c54525d1095e44a8257067e226613a88da912f072c0e383290039225605d88d284af072412b487584e22432434c88125cd07ce0f98f4290bb30b41c7436d91a6245c1b688f486cb236c486836511f12126997833490671cd4918433f867e2334475827f11c120560e488688b8716d42e18654867f205445b88eb1c8a213c46f838d067e20cc4708363109215ac4748489193121260e58827a17e3e1c15b901c867f391440a88b7067e391440a88b7071a14cc47588e10a6a239c09f8d79104d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ef278fd08720ce073409c83f526b2373a78ec3e91362362a786c0bf017a0682537cb5914de3c3235ac6b50e9929d653a91d716d132ae0d786a786ea1a9a018c0311955264e47b8dbc810b021420d41ed83da264a0eec04d03b9082610481fd1b5d24561ca891507213c566e781fb1ee929be1b98a6e94eb0dd41b98a749baf375c85c83fd215d36e68578dd707e6429242ec85d072907fe1f98f8e83cf07fc0f38db897e707145f94f0d96b2501c5b54237920a08da285c50b1dd53c1686c91fb1ced3bde58a8b110aa2296a737c01702e605d401a88f89c53050c2954d21832202244704d1f8a6a153c53045b38a9a16ca265c4cb05c52f861d088e10046068407082fc9197050c65b470b9a42232c714430f96120c3c5f044378e161b52212c43f084a10dc73741ef83de347a290c4fb09ee059429085729ccf153c2a38a5c994b490c26645b38ab2298a1f8d46d0b66431c1f890ea863b0c6c18a831d145115be01b8ca488a715cc229856e9197348446547e38fc641ec21d8e5c902b043440a4cd1873e0682639c727197613da202c4051f612f9e32d88e106f92a3e5478e66954747e46398b4e951f10d48b24a35819e2a3a1aac3a102321ae40d083550e990dfe4e7831913b90df62f886ba861b2f9c51a8a07061a286a1b8c37106fa0dfc551411b8d5a046a5f3ccd106160c945f342a7839e07140f082a71c813a6e474931e9bfb3a6c6fe82c31e3d3ad635982f89d3b04cc4664e8b9c7e085229ec53d0ae53a06663874c937703cc07a89ba9c270d7c3798e129c7f17d46384cff988e13da1cccd7f073239fa01ec5db19fd00b68b68235007a176c11f802c99ff34e467f87170e222cfa6bac5db1c8d1bde37986f70c89317e2f98c5e99d71bcc1af42659f2a0fac7d0403d807a099262dc8f70da930862118e8a807b08d401e878480eb468c91b403da2da00f403a8235287a01ac6198f1d0cea3b4201ec03d22d9033e37c943a807b08d43c28075124e30840678e3f0e2e50f4388807500d2085c0e781c5046a00f43a68075042e2fcc0f087711e3930860678e3f0e221c5c03a8235007a50f419783a10e9a1dc44938f1c98031aac0f04be5998e3a024a9c141034203741af493192a60c144984bcba91e08624e2c0ed184109a68d887ee84cf311c9074247983a1a5460d42459802316c5f24241831a06740604239a3ea271451f4237831e0f9a03ac075047250f41328219043a091411b916d019e177c6ba8240848b08d41328239043a0ca401e821905da0bfc03a83a104d2031423993b5287a033c1b087f10bfe029c544931f072a0e3c6ba87130dde4c74297824704ce09fc5e54075847250f413282350432087403a8d750cad08e6134943d04ca033c11a8219043a073c9bb81c5046e08e41228ceb0dde0d0c197876517e6078465391fe848b09a411a8265043250f49bb8245046d38d60dc816e9aeb033c11a8d749b4316bc8bf4d758e221c5c6ba4d938e7e0d1c17e4bcba80e2f2a6bac1cf038a33f61768329007a1d32389c7131b2509160678395047333f49da931f037251f42db8c70846f08dc12282391c6a35d41fa8da09d031acc3a64e2b9efa3d5c15c8eb49c3b16e49074d778eca31fa666c1b119992bce1858af2822705dc0894d759c5608e47a64c6389c21b32616c6cd09ca283a11bcd77046e38d4a1f8d7481cf039c0114be9985a289251bc62d0de6172205dcc5d0176318a35ace810d6a172205dca3701762fa26b7cfd71ade48a47e0486f836221ba284cbdb0a1230f262dc2d518b5386e28281a09c2b06c449b4e138dee1722707c6991e5d136e26d84e51d39366665d920e9b2b383c70e84d91c29364e38c874c958f3c1478a4abf9c1e386c2168e128a932b1c2a48abe9873139427190e8986f24141f24bb7976e3c0c6cc83ef1e192ede5db83fb07da36525dbcd9307ea3bda35bd43517ad1ace35b86b30b91261e0a1852e8c6f18dc3a648ed8e1a0e5245dc987283909364768bb6848f30dc3048aa1187222ec61e4075a63a01d41fd8247049a3e6278ecc6f048a3c1e7de8f9507da3e8277ecdaf1f7a0fec7ca4ef398a643fc1fd94169ddf18c42e44e359ea608e471a402d805a38c411c8f509da703cc0934ed19b7a195a766c7110e2e1d326afcd5f21353b265eb83051435347e6ff81a08a130c4c512405380a6142264ac7c711d20222496cc9d192a0fec68f47978f2e24b485883ed214519664a586110cb13b1e9da93ac9d7b462c2134eb1a3160eda329ce890ca530de61d8a9f117630da754c1cf038a06844708c709d4f1d9438f4e9b9bfa3afa748c29b0b91374e6e990b49d1323dc4724e8385ca4dda73dd43311d5398e1628f8c9c8f172c30c498b9316306a720cbf303c138fe11a8656819f033c7d44e3b81b2008a719c1b9027a05ba710c085034114b60a1852c9c1b0b041628fc091db020c4764dff81ba046a6fec2c1058a3ee223ec6a505f617c430c447b88f611f2453d33927250de61bc88a6976f03740d04ba7850a09c45d349939ee607947e941ed83da07e47a0497992f2264c136895688f7307c40d826d050a1fe423d8bb69ba70b347774dd1859a42f26e6cce70541370e16482af206d149e29380209b371bc42974d7d84b2057a6b7cfd71ad70b346b2c2b5207d35860a281410045142628492c09abf) (ReplayFast.packedGroup 6 0x18745c184210bea2232036c06d00b61f3470288210f1e15bc9cd87cd1dda4e946f4832123ca345c40d81b90e8a1ce442c848904e21b740f889db160a0dcc9678b2a864320843c7856f273624ac53a406d90421e3c01b806d1bd24e94240856f27360c8468b8f6f063912060de8ca100e101b63c788210ade4e6c01b806d009207c40228047063a37c47b786a508de274c24089308f1f208402d878f0252356c4e387cd1dda057c12c8ebd151239c24e3c05b10421e3c6ad862f1a02271c5d18072938f0c8411289c715b62ac26adc129087e265c6ad85db238a1c6c12a918b0f9a345c94394a08f1f016c3e6878f1c0b2a247b3918b014608946be478f8f1e04a43e68eed10423814738cd171036267c2448a0c9c0b0c843c7c12910421e3c7a38e050cee07f45894ba38bb620b451d8d16917f18ec6be482180b601cc19a88210ade4e6c9ac85af117e407a410c073066a230c4108be90252345c4168bfe8c6f2e8c27d46338c6618da6c6c4cb1add2c1e1f4905495db08d457648bfa7e2345a446d19705f9186e076812688f739c421990ca83a706e40e9437f85660b247b0431d863a0dfc18b831f160d016e3e68de9274a016c0de8ca108f6186c9cd84268c3704a4985888c88f71f3402d92350ece230c30d87cd00b648d439b8eed0252230c19a8767111a27d481082fb06123e6202dc87b08f6177c9cd805b0706057c45f87650c9a316a45fc7cd08f615bc9cd85df02be363445f89e9a682095245fc15f27b6094c4f488bf1fd63ec474a910120123f8e021825f0479363623d85df2042194223dc42717d21f3409493db015a20b423d894497d304a4446c3f10ff107964728ecd002d070647994e91a69025e06d8a6680b71f34056812927b607949cd8be913d222fc094802d00b244ac7f58fb11d2a44048898fe31fd2174c0e0804300f600bc1d587a50f560c1c8be876d0f06097c02d80cd012e402416b887b0296223453382531b192fa60f280371e2d07963e6812927b62fa40f2894497d32fa476585db084d2fa609483f1066a308c5f4467381b219ca264c4c905c5079645f8e3d03c9415663182fca06f3e1c1515033862a0c6c50f502387421abc4a550218b6e495a68dccaf088e346a80ed0731ca92b5e57a827515ad31062428475163129fe7f98d008c1f183c53f8c40a02729fc5825011989a2ea413a8c10a00f252c3284fff831611c24e5c9cb1f8d29de3b28580943b235c00748ad8c9e264a0a6ce9f029a3ca2138ca7704e20a1450e4821903622fc60f882108ee22b27fcd20f05c52a1e95585230e990c3e543830e9be3011c02486a503e23f1a528d3c91be229427f9c5b70b5e1872190c09f183e0c8445f4ff18aa22a4a7f6c66f0e9922be45788509fcf126c04594f108e12bee57d93929fcb126c2388d91811636449c94d8d9e323a540a690ae94ef29dc54f4afb9b223632576c91704752b563b591a889a7134c89f49cb84ea2b5418589ca93a7274c576830b15f52ba6584827515d13f6e2ed861d0b6e17b27ecd18724052b0e8a290e907da44120cfc19f1586183c5324f459e8a3fc27ebc5b9099d3f4e26784f29f9f1bbc69a4a7f8c1a18245834a77943a09b453f4271943a09c453b45cb8b5a172a65fc6110b3929d684390670bca32fa51cc6b311e914e62df8a388a3713ec27b855b099d132e26884ca889b14e428d43138ea20c4a11ec23d089923fe00b88fe884b11cc212437186e229d2769c31f1da524462a089108b7b0ff42de49f3864a27ca341c5bf0d050a36016828c97e706ac8ab41118222497256dc76715b51a4e0e78bf28ccf108c333431386261a4a7d4c75926453e9e31788108f5f06bc3d74821850a2082479c1cb11e5032601680c8949f2adc5278ab29f3341e472d8e5f885241c2702ce5f20bd2ffe70290ed1d4610ec8964adf804605060a08bfe92f343a487784e31dfd07967ca81e51fbd0a0e1418afc92b337f49a3428392b209cc56f426f92f209bc1418b96938b06944e24f8fa8522f827b2c13325d13ad616482b31ec90be617c94b711c13a5e9ec8df685eb3ad40e382f49843109488a8e97085e4362212c42518413e2e50d80ed1525318e12c8f870465135e26b8c6321cd3e1e12c834304b93d1e7a38f6c997f41e48438e5b197e3dd26cdcd3501464c7a131c263229d2436298890d1b353df617a82fb03961aca47ad4b711e930a618f8c28955b0c6418b8a40887f1f8c556843f1ca9181647883928a1318142844be99cb6416c21d907894172fa418b830114153d661808317140d3d5e5278ac10aa62aca7a9ccc711c93d469ae8e889def0e241194bff802e2ffc1ae4d8981c2068263ccef71622326457c426584ca3ec4154903284cb0994154902b07d6409243fca5b162a0dec57c41458032051443f4af3839a4d62556c7e320b90c3e1878a2a950f2bcc4ef4a4f8aaa156463c49c3950e2ab2365c6cb138528f63ab8d888d97293c9698a3c85630ac43654f4f91e230b27a6ce31086a3eaa4a4c9491d3e44a421d90e892271c94489857098bb1d4434a86c6848b091462e4e918de21a425ffc2291d220d6a1b2c36517fd3d2e32d850e955f45147dd910512c237d2543ca8d155e0b545434f41834230b60418232941f283c61690e30d993cce65d83489e0b19bc12c4c219e0a47ec6104f27a7be)) (q (ReplayFast.packedGroup 6 0x26867188f95085e3eaa26acc4d189630443c08aa488f71354870446d88f611b246cc17705c511ee23d8fb905963afa463d455174921b646390e51e4a136478145319c0221b486483f521ed136e3788530846f365426d88d91cf906760c9819d046d21fe43f8c78928f26842a8894699a3004c9b0471f91c61c7a623c18f034214a4054802296e301fc5b841ff988e07fc6d34c4787d60fe46d44c4381b2340a520ca410632287a61ec0950f6d30861f083e30b6e4da23aad1a71cb516ee10d815e849f1d5412785ba9253373c494905a981300b47934a0f8d56283a5f4cf591d911ece23081a081571ecc42480ab07cd0f7e08b83de97470fac6f2498ba5a2262a494c3ef20cd0f7e05583de815f24a405789468eab417c3aa8dca973f06646904a4d81020682512cb9f149a28925cfc31f062e30f25bacb75173e1114223908c973f39842218e5c949b0c645264b9d8e3613ea4bfc4f70a0a25fa5bad06120ba112472a4b2b8d4a01b2137c26f05152c1e6ea82cd1b1d2bce62384c695b73d6c1568f9a958f2b1c16182ad1b452b1e6e482a91b692afe11485c891eb015447a43cd819e15ca18dc5dd079901b6036831a956744b474a844922512ac62ef83c892af3b84042841b00221442145c28b12ad077634981dc8a0f141c6cc40958bfe0252456c05b0541220e3f5904a83e707cc807477391061dca029c05308e11f4e2f98470840b3c5445682051e29079e0f387d2812b26c41f093870bf60bea048c0950122250a53ac33918fd283e35683e693ff51ec4ff8df707ee37724ffc3fd07f243aa4e9cdaf07ea3e824bfc4f709f6140c2734931801645fa08ac1150bd1242e164904c91cf0aa4161903e83e7420415b8f7283cf079c0f948bf809a4952456c1f91b5d07ce0f98dae914303841ae488398863e1415f8fc08ee73dd43b9904e90b3016c15147e3854205dc7c8443f887e1f8c82c48498cd611a22e0c5c112620ad41668ff486074ce4181460b9836182c60c437b982231441bd8aa488f70b245ce446d9ba63e0a212c88308da377c87884411ced07c62128c2103e211ea366c94b1a011886a728f948a4f43e415b902689cb3abc7288e3689c7188455944778f62008a214c2e7068a06821e5c2c9055e40a21d7c64d11590c3e735830e869f425c84c84291cc907c6222890a82cb05a40b281a08287050c29841ed914213944ff826d144d037623b8b7480e3008c02dc0dd1b11005600a805b070601c4493930b00e650bc4bf8ca702be02fc12e8161198e239a038c015006a016c0f68f1700e2011c30f83830f9a02f405f942f075e25fc5338ccb1e1e07c407f8ff3265e149c24d41f186561b447c741ed83da005401a897f01fe299c997831d109204a478f87f883db07b41a78015006a3c5c03880470d4a04a40f8434f8252005401a8071008e016c3e680bd017e25fc5338ccb02be50bc19583a11e1a058409f8fe704a907b602d87cd017e02f400a8035066a0c740f680ff01ae035460441ed89a20cd442c401583da4e6c27183cb0b621b3402d930b02be011c4bf942f002a01cc01b8f17124e0cd41a7832a89c707b49cd84e30d9b1b6c18e8af289c7016c0f6892700e64c2c0af825d017e0114023897f285e005401b8f1727360cd49ab832b19421abc1a78dbd1f1e1a3c45f84f489af283c36684e309ad271e3b48e58911b0cd44e3832a90471abc36a44e5850a208a0f6c1ed09ca0ebc4bf865d854235ba272c1ed09ca132e19586da83db07b409492d91ade132c45744e58c3e0cd418e865d2116416c2728ee883db274c0f6897f14ea0ebc44687690a361ab499f4a7593a604a49a881f186561fe40f8813906370c6c45049d383da25fc09492d913a60ebc28d49d3911a07b44e3c6af10431da436a41ed83da13dc36bc1771add18963a3873d0dad07b602d81290f9a02f44468821017e1894a1781ec8ac704fc2b141eda5b24a1c0f6849a933f0d6419382c1102124c65cf8f54917f0d140b2839283db07b4238482180b604a43e6832b07424b6427b88211add189e8398627203a10ac72b460f8c1e404a2b1c5631c69223619a861f09a2216618e865d825204e432e482185ce3f7469681491e190c6e18d90028cbb421c7ba865d20b5204655f8ac7086a111c77c45ab9fd207f42d5478f8ba64a34806465d805a07f43f5456f8c661062293c04b250e4d7423891691941120666387268843149c799434f817e02f41d086af1f1e3c34a3482a3069e096a1d9c13507650c8627b84fb102214746df431581c20374668829e86074e3c1c941ed902213dc2df8413099d01b618d83150606281202dc05b064201b40438d7c80db016c0f683210f9a22fc77693a51bd215bc9cd806d083a2a248f28d17103606e43a28739019221641388c630a9e09747da82fd06c20cac36e831d211e32645824321924e07b2187cf931ca638ba0f6c12900da016c19082ff08422fa430191d10f9a057c77688bf04b209747a48ebd1ece031c68b83e910364e4c4cf81a30cba07b41c48a0d061e190c44d442186422fa42ed87cd1dda0c7417f812912fe308c30e85b90bea099435282a086430c844cb832117d2016c19a832b0da61b441d086330f9a3bb40af8259010e2c1a190cbe900da187c83c805b0f9a18bc77685db070623dc19583a10bb650bc4bf882d1746) (ReplayFast.packedGroup 6 0x266c6804065802e4e4c0438ade80af1fe411089a3073e03146d593b50b1e268c1c4804d041e078c11080ad046a03146d593b504aa4844113849b014e11fc51e946b1a7216e42f9847101164ce40728c5f241e015c19084d1004a45cc16b806488ff08844d1839f1b56031424d804d0712095411384730dde213c10781e30c9a1bf42ed823505fe14cc38a8b3f19e21af436883290c8a2e0c0a087c90cf6117c930868f196e008c26880e9004a1adca7389a10baa11fa4d1c22113460e346cd4397872e13ea51ec6d30c2a31e24d1c9a3009a08842ed8241018a126c51e86d10c2a0794554c45f07a528f6a358d390be617c4766807e9347013411085db0e361c3c38a89a28d1f404407e82e30d1e0ac24d1c24104aa2cfc1948b8329e2002400c829d01f60ac249dcbe5065d019649d87eb1fbe431c0328ddc92773d0c7d080651b5d01fe12a8d35272601fa2abccc71d9901fe03f84708a9713cc7ee88c8835706ac2c945498a92152c2ab8c8a8e4723cc11946e1a76a31c223dd15f091a12244d14409a3160952040d2111a690136026825308f638b404082210ff22a240de80c10146089467d93b5048218f410c816915520bfc54482e5276a10246b78c61127510261b08393019e0d7c3708735246e14cc3918c1d1832303c123840918291c8e3918a3d165d24eea0a83d28fa328fc49d8289143d0cf63188254809b1f440268218815f0cf40574aa9837a073c0e28aa8991303f41584c818ed2316a026c1cf038a11ec0408221037a4ed40268cfb03c20b944644aa9a76a2aa21aac1190b2a165c1aa8f4098a31654803447b88f61f46446808089ab16e46968d2a897703fc06b817288f702043b3847b0e3648dc110447b8102005c10c83af039e07143b3864f065e075c17688e307950ed623d8a9486f7206c3e881ec81031fe4040822109760dec0e48253184a08641da832919f6135465381e0984b4ed463093ac876b12ec0408221043203141299053292a001424d80a7076a341c7f244d5a92a14e426a437b85fe02041298221018a11cc25d849b014e4c7c1bd8577292a309225dc081043208840628dab276a072462883af0936029c12981c9065e414c0eb9211001e4e4c25d87ef000a11c2628c08103920ebc1108081018a126c053931f0432094c07e8c4ba0a60ac2579c21906524dda3e8c10d10e11d263a484890fa10dee6288c4b18220dec2864ad785ca324226ac2ff258e0ac426a86732709138e9f8800488b73e943f7436788b62bcc271428580824dea136c27106ce0a1440f826d17290a161428ad6979f2f3c64446b7982e1adc50d4c0b816638e256ec5391e1d1f962b688068d93064c0c5816c81030204110868b84824ed46d580c50b1f06e4a42452188f640421a9c1cf038905a610c832918e102061a9853919f605a412a808101fa0e4c52a852104320ca411093b506be078400993848a4315dc457881b03da1b24138416982d2086419a416981020cbc07e82e51add020612a83530ff20864040858f0d160ca412a81cf038a33ec27d852102d231c2345c38704320cbc176876b039e07144a584fb09ee1a2c1e5458f81021fe412a83530b1e0ca41c9852115b9163e04087f9043209541a9832f05ca0e4c067858e81031fe410c81cf038a09541a9808106521f940b3816115511f963fc808106a6329c194821919f60782040c2550ff208640e781c506a638b41979053181607543f2816701ee03e40b0816b0342008c4748081094607c23f2c2550726033c11080c50ae613cc06d80fb0fca002496c840307a5318607b80f91d352b7627b8a5524c52aa667d8c70952329541af47e58a7215cc7e945cf92be03fc47080d905f90f2e002874c86a7095438b864d0c9e0d4c1e58219038e316c19743cb865a0e0c62d435384aa1c5c388864d0c9e0d4c1e58219038e00145f243cb8e221c5c19a8353a7e231fa010c2e705d20d4c01081a0840331841e582011f123cf47c687e52306173a546cd4b27010d966b38a9106c9219e1c08b08876b219c7248c61085e0ed415b9016925b1a3c27948318f6e24b43e446fb8df61d32054c0a910611f264a588770e990d8e1b18a8c86ff11b4787837e8f6719ac24e43cb8fd60f2c63047078e721c1a1e5c7eb07951c2e71387eb1cc91a6ea70849c8ccf19943318adc884714c41648a70869f3c243d942af86fe1c2c211834f05920aba211c43b084632022eac7eb0baa34821dac3b51cd917563e485d50d350dfe1bf8aa8855f0abc6e186672051257e00493668df71a4c336468b8e1e1a2c37d4487890a121c4af4d7d8be218426adcb83167d196e044865a9a43348471c4c818cce3a1a612cc25216d108621087450a06099a210c94b10ee099c2108e1a98f3005c32788e30e4131867bf9015056e4282346d2db22e61a3497a435383420d4c42c4bb3983a2cbe5d9827518c1077e00981de93c72cbc59644d38aaa154c534447b93c6134c26f847a89a7134c87744e388b6138a612d0bd09be426a5e3cc8104ea2f1a579c53b0aaa2ae2413cc2529ea31da263cc79104d0f06263943315e5080610083c09a4310bc7d74cb789ee05dc158437f86fe387a63cceb51f8a0abc82248c998f20ace65b82b3119132de81f82af1f8131e685e901b056e3e125d2c73f0e8a1d1c35a4aa58c5e32da18ac3150541))) (q (q (ReplayFast.packedGroup 6 0x12c037803500160054106919b0946006c67d8539093a100c1f38465031a0cbc1d087711dd60464a3482a30342364c2cc87c8831b09546498d350c620cbc1aa919509f6329200dc01b02af4fc4418401b8036055c0268015041a01ac3668601143a007c0e5892101f635ba03fc32f2386486a00dc15700361d9c32692370e36005c327870f1275006e0ab83b5009a0054035801b07e2331c05f80bd00fe24840e589351add006e026801b198e055c19787711d9a135200dc04d09361174211801b031a0f4a211c49b08ba055c02680bd017e0054034806b009a0054106864d198e0cbc3b88be11d9a1ec412a8c2d03420b9c46442eb9f9e1c820c6c64d0c9e168a0abc04d002a138c1da804d02ae1d9c135864d0c9e0ebc3b682eb031a0fc2175d19b19261d9c135864d0c9e127469a86ef0d6a1c845c5855d05d6107c2388a95008a1324037415784d6193432784a3198e0fc44c9842302ae25221dac04d002a19ec10683b527e2219a43bc255231607c2433c24d0c022872430cd0902d913260058035099120c60268005002919ee0268015000a19ea3b6c64d0c9e1c4449d467b8cf61d9c326864f044248dc38d870f002e24ea33dc3b504420934026823505fe00540f1820d198e01fc68b874922023a347d890d71fd6179401985d300860c1c12f90092316251203fc04d093602fc05e807e849b0cfc48e827511f901fe238801500d201ac326864f119619ec03f82550dde089c1ad824d0f8d0ed602683b50d9b19d46de45a38e36324c0ab418d8ece166c2d1818d02af1c6c00b81568cf71c4438b893a8c37083400a43b5809a0ed4211822126ca1d9c025861b0e222a2461b461b8ece1934327801702ae48da1dac04d076a108c11084d50e221c5c6f4832f0ee21d3226ac0170c9a193c6f481571291108e0028128876b0134025864d0c9e0bfc239897709360ed41b087110e2e539c19788fd17c90ed622e864d0c9e005c66383d305d7012c4bb81578e1e1c5435a890526dd0136175804d0189033e14e8d6e809f1d9c4c6404d85d6013c026824107b60bac2ed82410c9a1c6c3888717167e33c45c18aa90cd9013602785d5009e055c02680cf002e176c17585f311c61b4436982410f91055e0268157009d0e0e6e2902507de40aa1bdc767246d055e2ed86190be6033e6af934b05921002027c0cf05d609049da804f02ae06f467d81691119055e0ab804f85d6013c12080cf009a1d943888389071a0dec0de849922ee32cc5a780fd14e214c41668bb686f70d8423982ff0706206c13881ed143203b42a7837b29d62f24617438384320ca43498ad703c2329c77942b384ea2a5a02ec56b22c5013e175804d00ba0acc0de8499018233ec02787b6856701740abc0cf05660bac02682ff02ae2184196c9ad0f6d055e40d88cf0936029c98f827103da0e0ca79405d819e0acc12a863105d64ed41208017009a193c3b288f700ba06f406080a304661bbc69884231061017631880cf0c9e23dc3b282eb276a36ac1208473009a18f417f849b014e479498f81a303da206c13880ed1432153c438858d02fe041c084883d10761e2c8ea861b25d2055c030805d06d2023456c8b05118a230457a86650eda1bbc6c187a50f923fa469f42b3809a2bcc3db40cf809a1edc19a832d04a60bac159821920a617fc6838a89014e4c7c1c980cf0ae60f4a1c1c37310cd0cb619a82b3009a1edc1758255065e36ac9b882190bfe1fbc1768a89014e4c7c27383d28643001476642b385661edc02642b38c9a193c15987110e2e0cb40e3821907050ace19a804d29aa086474182b285d70bac26a8321076a223c38d8948876b013417584d50bb60c844cd861928d617cc2f883b51d9a340226ac2eb0cf61b44369832110ee1f3419486d309461b34997932d282a135243bc71b094612742cf818d15523b3233dc2eb1336340417585db0c320c842f8946b0e361c5c766867b0945213e10789f085d701344ff804d05d61eda27cc4ff0d2a0b4a175c7cd109e127423284a30b5e21dc9ba84f9064208649bb937905d60bb41e985970b2a05941a6c1a1069a1d32427c7cd09f24db4251821926ee4de41768c5107a513e6190826b009a193c32687110e2e128c640826b0f6e0cb643b84f917ca08641964321909e0c8456f888f8da6293a190c84f009a0c845468933249e259c1948bd5111d0ed664e83b507d60fe464b4933809a4924190884f05fe2b7c1948a3d0f1a22c43608533021624cc2364adf909e013419089678bb6259a1dacc9d191e326a190c7cd0946213c1da83210ed2293e36889a39a022366663894a86430ed4190884e899f13cc1cb84ce876b213c25183b5065228f491e8567111f03f426aca9511b235ba1dac84f0946176c30c85f10be651ac10786b7065e0e8496c84d50c2213cc1da484f909e1f32169c2d3111d213e026884f0f6d12ee25d8174909f086474188c889f321dc9bb913517c9015e27c8a94809b013402b85d59a0218b42ed8a810ba91b363688ce30d9902be05792c68d973bec16690de8d6f1d9c69d86ed031a33c2347ccc70c2119ee0c6859e80af013402b8767044206f41208a890182028c1bb85db002e34d473d86ef1ab5015e02685db00ae3404540862d0bab266c2c7ccc7170515262a18c8288ff15dc07e8ab7149e15249f086ca8643) (ReplayFast.packedGroup 6 0x4ae026812b012e1f3419485df19f64d648bf888f179504ae0958057009a177c1c4871b078a13d47ee8d6e825701342ef89e90256013404b87650bbe45fc00482ea825701342ef89e9009a177c0958567078904ae095805701ae11b209dc32911260862095c04d0bbe0f1425182550ace4d0206dd4171db60ff487f4097809a025c02b85df078a036c30c85f113363404a358bd501ae331c766846c81b7025c4cd8d01009a177c8bf800928d60f1413584a30ace1d9c3b682ea812f0cd404b804d124e086206bd24908f502be14389b51659025e02b90531add01fe50b8dfa80af2ac4026c04d0036011e109801480633b3467d401b80360054026401b809a011c0358031012e01fc00d920507e2093447480570ce635ba02bd0111ade0394171401b8062025c1f8801b00ae0e4c03f8253009a011c0358031041a025c05786bd065205c40bb84f717664044436820b08a608dc34c86cb0b56440a057c24d07263bb49d28de9065e364c342835f11d20ba47b3876b079501fe018809707e20134023803100fe481402b816b00d201ac051824d11d21e7c07b852080ff011c0188057274a094c026806b041a006c1c991c306be0ed452a832e80af00c404b83f1002e0134023806b0062015c9028c9f04aa23a436480d901ee036c57d82af2021015e026804700d201ac018801b00ae01fc29c81c080ff0ca403580fb01fa470c00c80d700fe171c69a4057841a0cbca4a8057056205dc236801704aa114c09586732021015e35e806b03c608d407e91c309a2080438540478062025c1f882208063013402380970036015c05783870062052c0c6834505ce04ea1a2c3a11e1a38b4477418d874209344778f0d05ce35ba0a5c32907420d8405e80bf05fe03a40b581611a123c34082811905ce052c0c68f06829701640a5923109e61d3c2528345172e286c60e8c191836304c5fa839d0cca15f43518733264d0d1616f81af0e86048216fc9f704ea28ca0a5c47300b2539c5d98a1b27da305a018c057015e0e1c00d80310a720a7a018c047065e1af4057825300ae052c05681e3012e08d416f85c1282e0a04629920310aa215c3c187ad074e00c446d42df865e4d54026801b012e011c02b80af06c2094c1c38161065e02f405f806908e60bfc3938d090a223c3499786ad260a2f240828d850e9e38b4252806b00b218f464a8407068a0d345d08bf9186a2f6c61f82910dca0b7c2a08868869b49dc2648a13140a288c2a6836b0dca4cec3e74345868a2f1c5e785410dc6145a1a2c50d24ee13220c6cc6f15861114a7240af80ae013402380bd017e01a403580970036095473788ff0a72063400c895f044e15a41518fe5015e00120c6c01708fe1f1a057c95f0ad24fc47f24057809a011c05e80bf00d6025c00d8057015e0e4c1cf834d031a0d1409d418d869a006c0578393073e0134023806b017e02f402b8097031a04ea1a6c01b015e0e4c1cf8047009a0d34205834585ce0d14786440b80360134023806b017e02f402b8d6e869b006c0578393073e094c0268047017e02f41978171031b14e44564171849a23c454840af80360134023801704aa18c47a7806b017e02f402b80af04aa005c158812b0032324c02d412b8f8e089c14e40af87423c3417382b080af03ec06a893529da00643a3873d069a324a023c221015e013404b801b09aa011c02b832902560e1c14e813a825714e415082b080af0cbc1d08047009a135411080af012e006c02c863d05fe001427c82d30f1a13fc09d82e902560d841c3906b1a063f74769876b0b2a015a095c3a109aa168c09e818d0ed616542cc8170808f013426a8221015e006c31e803501fe011c99784a2808f4b94022804701d211cc02c82ff09f20b4c3c684ff0ea24a74093812b0d8241d430481bb1996102a1a8c16702c232820c6c74d06a20952057c473009a025c00d805905fe138c0c6832909aa08840578393073e4fc445882d30f1a04ec0858dcd27da1da436040af809a138c00d80ae831b088402680970036016417f832f25b213e45e9818c815f02bc65b8a948b4714e415144e3994e4b9226ac00b28e113265158a0304ea294a23fcc930e4d01fe06a80f700fd114e11b820b17be179c436442385d20d1c3a640a9815211ba1daca670726035c06a8d9306bd0d566c88254831b1ff427f83b50f19055e1cf829c812f055c0268015031a006c1aa84230652012c67d83e507ce327c7768f35012e1b5a211c18d009a0d54025801b19f60f941f38c9f014e3d9c211897f012e42a2211c47f0aee45248a290e9084644a21aac04d002a006c1aa832926aa114c05f8539017a22b46b74453809a00541aa8329017e006c29c80bd26aa22b40258cfb07ca12641f38e2d00d6342448f8d1d0a0a2654279845311910d56026804b003633ec1f2845d09320f9c71680bd017e00540358355099225fc27b88ef275a12f41298c9489930134025801b19f60f9c71680bd017e0054035832f0742046448f4355809a012c67d83e7198e0cbc3b583552329108636f92251e950d5665d8420831b013400d8015031a0ca4025806f006a002c29c865c831b0134025806f006a466c0c683551f4e112a211c3f718910ed64e68f1086ab2a543c693e109fd070612a81c105610d361c9839f06990636026818d0cea2084251418d809a)) (q (ReplayFast.packedGroup 6 0x1a14174892f00760f7c6c683b70e66117c38984fa87bf031424d87b103164ed41ef80230112117496c492fa3b61c4c481893b01da385c79684491e510f6e9da81bd01861d9c06080a307b60e3c377871d0ace157449743db8ad605ba067c1d300620e241ed85db009a1c5c3889181167e002c19480ce87b7074c1c48031018a36ac10794cb04b24e4c1ed849b12da185430b83290da22394a788019019d25b612c8ed913360cbc1198011003240dc77582fd26c21d141ea43db84b20e246d581bd0ece030416e80a30c9208cc5c185af167d074e01883db1b564ed40e98915072a062c05180a702de1ec42af8569125f106c8f883b683a700c41ed8dab04b224bc0dc931f03a6028c324823305ba2e0c4cd492f80620f6c1c9892b9f0e35ba3ddc4291add19ee42c8d6e806300c406245f79b3e45fa229cb6d09122daa19ecd59009904ee2ef804c810317dc3dd4075890612145c04031806201d4194867a80eb0864040807526ee24aa040c075006204ec2ef8baf168208fc316808129ae114a040c031056101d6018813b009a086403a832120a630cc9da800901010c8632685df002e264a03ac04d067a27d2018c13b00ea086432b8321027601d45a091a3276a38d410c80310022004c4c1938510b90c8617680c91d9901d609d82530432071c9da8dab009a1ebc0eb85df05ca384c176832900ea1ec40dc832107251ebe0e3804d0bbe094c018801319e60cbc1d786510a720e4c9c28ee48063224c0f085fd006101d609d80750f5e172c0de82190dc20b9415846e18dc208623d7c04d1866494c12a80090c6208cc4fa86fb8dde170203ac13b09321bec32b871700e91bee0de804d276a08642ef92530e1a071c37d81690b6e320237dc1c7009a177c129832f20a6075c1768e1307261c5c388864d0df51dde3d7877716c51ebe3b087ae8227044c6ff4855968e2da413a8b86827704ec0a5467b989608622b1d4c729ce3fc45d941c18ae6080433d413b843235bc829813b15e600b435e892f127602b442a81c101da240c98f85631dc2098c1668f4c925f24ec47e80f3038104ee10c9053125e3e1c1c98d13198a1d9409d8ce692cf4e4c045838915a924be12c8dab276a08640dc931f1c6a0e340e980a30c920b7449785b718e205a417685310e99240e016890314d9256e5e78c3e928b0b8c47e44d789ae23f249dc02d1a5d18de31b808a8edf279464c89ec87570eac020876e821f2f8c517810f140d24cea7394c715263e2c50d88cf295523f601688fc8d771edc6248647229d18ce3198f488bf7140c2fd86870d7521d630f8ff310ea176c4168a7f11ee1842497c1d324b524ae01687b70c95082e1a1820a8d8f1cb43634921a8fa3aac5664905920a0f9a324c0a31e090d8e324837306c524763778ea6921b494c026490b9d160872481ca6b14e523f6a4f8b7883ef07dc8248fcb056a3cda1abc85d06ad236ea3a94a8918b176c24d91c51e2611c2460c01711c620d245ec24717661a545d846498c922a4a456c9ff26c24e02094c12907e114c62ca876a8a4b093c53882c30a610216292808491430d942f14899809a0962152c7370549178e54785e2911f00b45374883a76a21723d8c7b1018921b699c88bc8413082474b48699b8e36cc15b8e02907f20fc6d4482180fe21a44108fbc90d3274c15b8dc507ea40aa433d155056e411a42bd1251f5a0adc8184855a29637e47df8961221120fe6e082b71bc920c68a68821856e40ea404cfc322a20adc82047e5a072452415b8fba8f9f1124219911c8f933e1c6938c628f63402c060460b8c1e182a29acb130c862c5206ecb7301ba2e020dac5890a9e14d20d9c1b303690f36276816b079a462c289479f845608a407b8392897b006425e8f4a82274b640894783882a26fa3b6c67302ad06d60da8e1482af055c6e64749a352022a3a3c16101f51cce5ae940716ed1c2e49789bc8de3252c37d43cd879a0e4a36fcdfb1b8a0adc6d746d79d4a392c15b8e308cf719ec55746cd88f62e22365c95b16460a2458046c9831645da362c69303c1050600c8141046519863a8870285d70bac7b581fd20a1039e47c80e68b6716cc3308a688403080455d8ac10a822ae233dcdf501663a7a330c54f165114f62b9853d1d21197e3268e888cb718bc7a8936c8a6b2a7429a8a9a8c4b421472d844520b518065cf86a483ff07fc6d645e792561d22100c54f0401171e09f88988b831d9c5c545ab8c6a51f22d1c1cb1c7516660e48eee8a931bc4486452180d6325228bc38114f914363ac86c489f3189455144c9838e3aa2246c0171205122e32f8661108d11fe14391c3114509de0168b4712e209dc5c3447b8322066432d446d91f205ca07bc0f901ee008a229c2a111420a7a205c1bb11fd0386150829f01c2482a1fec7670aba20fa1e5caa5149a1e6a1dac3b50912122c4b743b592da12345c042bd8e6e48c2157c277131d0a1e14382af057a398c75b42bd857e0af4762439d8e6e2e921a2c34510120afc1618f8286d747bc76581e6869b03ec00c82f8868b20244858f7285d7220c7b542af85820aec1618ef4850f422c82782cb1dd108de4d784fe8417016c14e414b82960b1ca168ec0840315642a441c19d823cac6cb86131e1506762ef83c90fc906360c5819c82e30a7c1d082e91295052e7788dd11f09) (q (ReplayFast.packedGroup 6 0x2d6c5ac8b351692018c5af41438d5a4cd2046c08d06161bfa046cb4d04ea2cc203bc0150222126412c86170ed21a6c12a871b00d64f949b68e450d9a005408882590ed2185c24c869b04aa1c6c32890230c5a188c29c8e4526da08d410893e5273602f410981bd00d201ac0f18cc7134207bc0468c730f8e01dc0a190c71cfe10bc87d414382863f7c73a8fe32001050e1d387a5103245f40a181c30eea3f320a1c853067610bc81782ad223d02366638d99028602340b58d6e8223230c7b3939b0222266c7a482dd0bda109a16ec25904aa176c328871b009d044600a81c905ba0bb4461811085db37a454480190392176c97c89831cf634d417685f1197e33ea176c6310032260c97c81c9146e0502088c61f092e0b7410982110032266c1198111273645bc4cb42dd80d623a47b342a7854e51fc87642a7888a110c751422d8bb63a2469c41bf8be63b3a0b4c55b097224242cf873f037d05363a682e9189d00be017900c80cf00ac03340cf99fe146a046c57507a500f65c0940716c900c60188025007a0534046816903720ca406785cb0dc105a60128031194e00f40a6808d019e172c19481e10431033e026813b04aa18c41908650811b00c4012803d029a0ca404680cf0b9606e437041638dae1f942228620829b185c36886d326e6252c0268654819f00c401e8025011a0ca432b8717194e0a9c10c408d804a0ca49da8dab0f5e086201ec0c5006200940a6861707921b4c3688615065200f400b871f276a36ac016825d019e06e498f80a3011a2b3411685ab196a45ca067c4ad06e2033c24d864b1abe11742f140cf86e2030c91b8a870bc500f6012803105da00940a6803d072a0e3c3778684807b009401884ad029a1b4c36882591fda00f41c494f0807b009401880fd029a1b4425686d304b23fb4a6586350c8a18543a093b50c2e00f40678f8701861a4429e84bf04021f920a6c0c500620094194816905ba0e64229868b029a32cc06192bf0372255c3b48a55265a1b540b186a922e60d6c2f1802d16ad114e1cc816900623b540dc93b502e50f7e52a8bc4873305a4012803105db05ac996868a85bb05a40dc87b104ba05a4012803102d64cb20b4c031004a05a419482dd05da295452483710732535432390ba8733005c65380fd09de00e427891c30a5a080426342ed80620094194816905ba03f46538395071e1d943778bc90e3a0b4427893f10eda126c48283d50116220a16ec0fd037a030c3b48cb322ee1a6c1ca837109e2156c4ab85e282d309740b4847304320d8401282350062329c256832905fe0964337937703c239042d6876507920b7429987b712650b763db80ad0ac62aba0b4c025276a06f43b486d50d5605a202bc75b05b90096018805726e600942ed804d1c8d023634688c8804b00c402b9373004a06e41cc87b0804b0cbc018805726e6083c17f82ed073212b4062937308e636ac9da8603133608c411d8a6f011a009465382fd1dd60a949b083711abd023642e8025a386009404643999b564ed40de81a113363d241db42ed8062329c256832f00ae4dcc10782ff05da09741b08259018a11cc4cd8c6304663bac1c493610732158c49943999b3a4d2c1cc840107b70adc76142ed80ae00c412c937302a7030c758405780ae031202ec1bd0f85015e02b805d0cae0cbc0a983db03724ed46d5821902e6479417687150e1e1bc21edc03100ae017419781530cae4ed410c82ed07b6032430843db956212b497c86572416152c07e4153865e015c02e86570e221c5c67e821880bb00c40a980fd03721ec40188153159e03f402b83db01864c7c10c805d0bfe1aea1edc15300ae030c10c803101fa4c7ca0a8acf0bc20cbc82982ed03ae09848c58633106e1d9c9d0415382a6086482988c883831b5c3e787e482a736ac9da80310432071c0e0821900ae00c4256815307b62d541ef832f05da245c389826087bf12b411885af07910f6e02b8219276a0cbc172885c82a70e5402bc03100ae09740188153159e03f41c3941504b20d2e9c9826082a7532c6d593b50062054c0e0ccf3263e028c07b415384b208640a98031095a07041c4832f29e20bb44b382330e2616bc1e482608383096410c815300621dac0e084ed0ae60cbc1c9851305da4fac8d441c182a600c412c94cb07b617843b58031194e08649da8235065e1e7c1c982ed03ae0d2c2e4874d23a650940e043db89de08649da823510da116c0e0415380624ed46d581bd0342028ca6580a501ee030c10c82590c9217e42ff918b02a60f6c3b3853104c10f6e3a682ed1c81054e0de93b509de00e476a852b0b4645dc4108bb3117a054c5739153086a448a0a9c5590a822a9a0a7cb790c122dea0a6c56b0e4901d603a84528213240c076893a820f041c0a9814c820f3bc4734814f216d02363c481d31276240c2a780ed14322d9446888d516ce1d7c66a88851dbe17147d4808d0d3e1a8408481070c8218fc3d042dd8ebe2e12018c0310295074e0168b630cfa2e02067c2591f0e089c773866d1fd900f612c8dab072606e498f82dd0c922e0a018c1d30062033c1ed85db007a1c447898b8287b7033c0e98031041e0f6c3d881b9071e1bbc1ef868581922e0a1efc99b07be08c448b800923020eda1efc32f092e1ec40dc838f0dde031424d8473276a0d8417f823b10ba) (ReplayFast.packedGroup 6 0x23617681950b6202fc05e8015011a34740838329062a35ba083c32f020e1eec1c742ed8bb6083636d82ec832b195c1aa8785037216c4106819502de38cc0c9867a841b1e142da834f247a0d543c281b90bbe176c2da85b102e60e2c38b8f0f011a0e641d18823066a0094035820d017a3c3424d88e11dd634243c184ce87470cbc1958dbd0d5a00c403480bd0a210e663c28355037205cc046838b0b623c3c91e85df0bb64a0c36d85b50b62516c8d881b902e60a6c05e8f0d194200d466e8b9f01fe008c24d8415099d02362ef85db074232749aa916f065e02321aac7850bb6331c1aa80bd053600c40af43558cae1e142b6835517320de666381b91a1203021aac785037216d40c9830d01810d3e9da830d91de0052176c02d1e4e0732010c0210629077e2d885ad03be4e1214dc21d02bd041e0ba810712050a6609a91f6823731fc08d42658a3e3cca12fc015018908f6006801f01fd07ce3bb803c83df249c02641e58e4e1d1c288407789da4d7a031c01500d601dc30b917f03ca07cc00a80770c2e18540318213093608f422f81ef26da18bc12f8f5083df018c0f7825903a60054108806303e6126c11e8aed03de096422f81e508e601dc30b86150426016449d82650742225c35286af020a23944678e0d1175099649d8317060a2d2211ec1ef002a018c0f9849b03ca084c3018059047a096411d80c903a624ec32583d503620f3c78e8f2319862d9211ec1ef002a018c0f9849b00ee185c034806b047a09947168a810cae0f5412a8d8b08f63c3447c860484cb08f400a806303e6079405e80770c2e1854109876504be0bb42f688c50cea252a12fc89706f108f600a807704264d720f7c01500ee185c30a8213039207bc64e9395047a166431885390e963d4211ec455197a32c20f7c01500c607cc03b8617042607bc0e4849b0cd21ce42c041ef802a01ac03480770c2a185c0f98063093608f40e4829b0cea239414c83b683cb07cc00a80770c2e1854034806b042609940f281ef047b06fc9f5829a83df07bc0e483590b321aa429c928711c907be64e8caf272a10bc68741e583e60054034821303c607940e28c9d195e334c67b825f085e08f46878043037e34320f2c015042647040f281ef03e6099405e801500ee185c031806b04262a049b68e2d0cae0f5431382551b1611ec0b284e683df099400a821300ee185c3a2867507aa4db48e041e583e6099400a821300ee185430b81e50e8a1abc33a83d5238207bc32d41e583ca0d645ba845f0e26005c47241e58eca252c0f285ed08be095438d8626853707241ea80870c762bc49c9808b004623dc379829b09890a6629c859884cb07cc031849a83e70054109821100c601dc18682991dda1a949f2806b069e179c4ac81f3257a09921a7cbe90bce07ce4ac92bd03e50a6603b80150426084477686a503de0054109806300ee0c346f493a50c2e18541a783551cf60a641cc865f26da0e5c2904399a38a07c214cc30d00c6179c00a8213069e0a6432b871b06890a6618680150426018c03b834f0c2a185c2f383551cf637a49d282550cbe4db42908673079a0a621aac5990d524cdc29c434f8bce44bc7d882c3132d0cee016836c861b005403b8213250e005403b830d003e018c0358d171b1619d47d1833b09863e4219dcde90c2e1854472889f014e031c0dc864515e218bc2098259047615dc100807508423c6a186c015042601dc30a861704223bb435281ef0f8e0c345ff432184b209741138392861b105c6f485ed0ca20bb6943865e83df0de44e0411191fa24ec077890280ef125c76c899b00c60054108806b0426078c9cd8077046a044405e80bf09360bb418685db1a7251ac32885f10be60f540f782531d9a071464e8cf7195e3434669804300663512186c01500c6044424d80bf017a01dc24b8ed900d201ac12e8259061a0c8422f808701164e540118d7117ce259a186c01502220bb49cd821319b20d62176c0150422018c088849b017e02f403b849700d201ac10982ed04b20c341908f1d22dd0c8600283d4861b021c0459395004645bc4708d7085db125c76c899b0bb634e4a3586510be217cc1ea81ef1a0a3b320f7c35504aa021c51c8314822301dc9cd899b00c6005410981110bb634e4a3586510be217cc68b85e703de0bb4682861085db194468b8cc71d9a21da0f7cd1120b23b34308840920f610ac8374111a73600541098997002a044405381ef05bb001423741ef8222327c00a80630426180c02c83cf1e3a1e2418685091e462fc2088c07727363af412c407793364e6c2f68bff00c600b400a849b017e266c2f6939b042601640e9893b02220a9c7938473036214cc2c6883d0f160d6498a8105069d018e00a82132736018c03b802d03dd0a9e153915883df266c2f68f27238104461d08c9d03d6346a03bc0631336044424c80770bb634e4a3586510be21d9c347869a811b32bc2228d1880ef044424c807704b1018e088939b002a084c30b80630392023431881c391ee4cd2046c4991d6101de8c5939b076d018e00a86170c2a044424c93e5273602f42398213042201ac03b802d011a018c1b686cc80c711cc24c87690d36070c469860100c5070e0de83b7198e468c32b8b4118aa45dc1d18d9917da23f2046c769238a20dc86e8c7f0286018c04691c080c7))))) (q (q (q (ReplayFast.packedGroup 6 0x9e40f287930e5220bc28c8001894a0004171423f8dda26020f3c76104ea079409a8d3b175507960d78373062e36048f941a781e20884016864b0b120714a61854f034d07161c68064834f088416f8589035e0dcc18b80ed092a32643ec87dd08e61e2c3cc80c51aaa0164975410f80b206840828120820f23bc9da40f1844203c4a638bb305be48ec18b92ff08e6122421b87d90fba2aac3c58799288a145a032c25d00ca0952078c107044203c403187f90c2a08540e781c500c606f49da82d918e1041e11080f100c603443fc40f184421fe4016864b034e079c5d982df25fe1f643c5832905fe1da40de86bd035e078c1768cb300b201a4035810f047e178436a8a431592041c9f886a90d5639e405e825d0042048412c81e5050203c457894170bca1e3c193423f85da1da40de88c327e2167c08380bd004208be76a8d6e83cf07bc17641a784421fe410e8069042e1da436e89c7180102460488903011e253a0a0c1a5034e06a449b4101847e18c412981410ca204ec143810100ca18c40a086510276340436d91ef043a2a240de80c1014a33ec1f289f50a72094c11a81c903ce458c612822f1a860c745f6885083cf1b6c07e84d1063a114c09c82ea828318c40808065037a09046d58b71046603049da8253247a193c69d91770dde48441e2804d028203f401d41418f460f1405281bd039223a44798d3d0282242c17181e710a1040603281bd00c608fc129801500d6249c026852b039e071416e923d257245dc05e8101050d0b76031823f124e14ac026806504a606f43188cfb05ba02f400a81cf038a01a40e48f4f03c2068417788a285bb0054034806b037a48d40638eed0e6e07840518723243508fe03286570ad64ae2106c0630731040e018832a80cb18c408184c500c6249c1068253067a14ac36d80650ca233eca2d834500c6005493885e7014e012436d82dd26de116c8d888f31fb9019600a927100923bb412986310392193c11f81d705ea0d14471814100ca52442f388e908b611aa11fc049068a179c44993771a2d08363188103098a083448b85cb124e08fc0168074847f51f406381b905fe018c11f93a90192227a11fc3f1111d083611f84c500c60832262c0c5020715ac12986310206194409d8772820715ac08185a104a61c1c32786310392171441684c50ee517163a585b5294a130a2d0c74500c6005416dcdbd0009040e2b5864f04a618c40e485a10b8a018c034935903de126c29581cf038a040c2e883d5226a0b6a2e8c0bd017e01a403580711145040e0e781c5017a02fc034806b0c62072438a85d108e2021c04588cb0f8e32ec08145d183921fbc7c08f4f06a517160e486310b4209042618031042a17d411645b58eca23dc62d86d90b57018c06845a18ad6193c31881c9002a09042d0876513263a2447b8cf10be61844376869b01160f522d0c3350ad6094c3b9456b811a08fa229c45316120dcc5344563827619422a5cf690b92075c150422f8abe08bc95f453d83924ce49c98e288a63308c43f452b809a0e6228fc66b113d12561a087e118b10f7625685a2840728c449c8495146507f62688ff883d3097477b825882fb1d9c30885a080cf474c480402b87ea00aa019c0330ba600b40fe8f39251605f2015c203008200ac033900d0fda184c0f481ad0f4a1d6467a83dc899b078c00a43498c5e14749cf8385003213341a485b10e2a4db228dc5db28d618646be8cfa8a23022c12a4509a94a1f4c30c41b383661b02283d39104650d4e03183531e1904de09b92cc86a70d4c1cc44cf9b560bf2264c049073109960de8265246d0f5e1eb8da51ef23db42e88f3a87af39cc3f58dcb07ae3f42263c0310669130e018821c813f027c60f83250985131638a834e8987307c13f886a896b005c02d82a300423584942402199ce0082038c1cb272a021c0384477838e016c25a847710b112d60e3805b05de388401144979ac2482a245c61f1bed079e7a285f503cd11ee01681fb0fd902e601680b908f507a62e9820310b60fd40f4447b87e61fb2237c51d0115115e016867716d911566fd90ef07f64532229c38106ea296216dc6b512090aee00d82bb033a470215dc01b079a0e3415d916f0eca0b6a215c4c9042d0aee00d838d150a0aea18cc8c706320c5c50042bb879a3edc21082bb0776262a15dc19d071a0aea210ca41155a30a215dd09b05763e5200dc38d002e48f4210842b0036126c25180a7037223bc0348e6f275a15b46638d08803748f421b819d079a006c1c68344886f11cc2f38c9f01ad10ae00a8421879a067400d821d247a108425180d7033a0f3400d907913fe308a210d23d0d1506760ce80b4881f005c3b286150c2e1c7a204cfe128410f3605a923d079a06e403187b0879b0e3491e84a301ae06740268344833b067492943a38bba27c21d0cf2716e90e6610b801481a30904018409d81a200a42f291891026122c42384b3096a103c04e845680a7066402943558a0e0682046c08d0f090bb60188353043106560189379043102360ca83550bb60bb404691a3020e02fc05e801500d624d40a5435585da023432b87150bb60d3e0838031086e0cd2176c08d234606542ed829b017e02f400a8217039e071468e8286811b176c176808d020f0e849aa832e811b023417685db00620cd419586af1da1) (ReplayFast.packedGroup 6 0x2ea430489f917360c9424d88fd04fe421c0d3890d2295069e5cd88fd177e1d844fc86431856069c1bd8a7b0a662292125cbc1177e2ea430489f917360a1c47e832504fe44ac24c8bbd28423dec7d4836104950a1e5d48485177d09fe5cd8bbf0ec227e418b82870b5609fc5de846b11fa0f3453d427f973627e418b80630c062efc3b080c3247a2ed453d80fd0cc60dcc076902d1dc609fc23c87db167621341c4867902aa2e4a143c06301a227e45cd8bc325fe1f74406884100c62efc3b0828717522bfc5de80c302862ed45dc810d2472526c04c931f14f50a1e4fc8b9b17864bfc3eb884b0fb221cc1ba83170c062efc3b08bc1283e190c143468d8e7631ea33fc06301a2187a303c3691ec902763778e80805306c408686a30eb235046779277107a20e40208873100a043435181b119de353c3ac931313562fbc93b867f0c0e00a404e877c8d0b38ac3428d651e5d1a1615b88a88207331c08144b5998e12d2132ccc704c90d2666383488cfb331c7fe44c3998e130a23bccc708ed131e66384c682fb331c0be451b998e146a1a8ccc706a10d5666383548cf7331c5b84025998e0092116ccc704590536663814c8043331c0104429998e10a2067ccc7019d19de66389208cdb331c43a420b998e082a1e0ccc7078119ae663890a8847331c211465f998e197a1e5ccc7079519a666388608cb7331c6214659998e311a0eeccc703b9194e66388be84cf331c133464b998e216202dccc700b5059666381648adf331c2b74649998e3cca323ccc71e19190666387128c7f331c71f4633998e30da313ccc71a65188e6638e888c27331c3294611998e247a307ccc71a3914a66638528831f331c0c74467998e119a305ccc7189d18166638acc8c03331c3bf45f9998e340a2f2ccc7169d17466638c708b9f331c6b845c7998e33c22e2ccc719cd16866638cba8ad7331c650453f998e24d20d0ccc70341138605884b9121d0dae270836a8a5f0b0c797452b805a017c4f04517998e2dc411944df81c23fba26dc211270113165d38ae8897b182c3078af8894b0e345424497864a40d224ac6dd0c2e1602236c0bd01c511ae1b983a91122501a204c6090811118697f92331da500c63b28cc70d5a2f2436c806300611166005829505f1114e2998b3c87cb331c678869304350eae22e8c20873f064c23084da86d7137c797434f87de378a19ec5dd14750c9e03180c485fb18bc0618f49059d0bb691e849a850f0a1c38242eb98821fd216fc7b7000105060a089cd0e1504562fa811484831d9416f86170da2103c30a88c1048201346638f130cb10b7e3b28bc900020ca417582df0ace15b41768a49124e1e5c9b7804d0b950bb629982ff08e6128c087802d12061dbc0768b4b03e50bae000876505be159c6eb834f09450b7e3b28a550e4109063b2861727361b44207861511820904068812a84833c4c32c82410f090b764f18b1485ab25e461c84e122910a663b882fc82ab04cc2c2844902a90a1e39486c68503446c21a8ea084f34c1c984424d89e203f209bc6e7026d091e00b8496847f14fc14c423d873e254a110c00b0979079e3b3823e80a71d1402941e5865200520e2c38d0b8d02ae33580aa82ff078c1b54171847a173a0aecaf3043904d600b846c826316fc0b8410783923d3a049c3291f9100061108001005a043c32540658442000401680650c950006078802d0442192c000838d183a0e1c5fa86e518321d4c3fc824d020e0d845cb86650c86024c0988a89181e15fc23c81350a82154c60a8c11265e306c12382d50e0a2f5c440812f269a1a8c60941358dca1c24939888b182a20349498407106614ba098c0f1183200b43258001071a3074321838717ea1b941b08a1b298e1a5c6664093844203c460c802d0c9600041c68c1d0c860e1c5fa86e50ea60d8450d8b970a661c244458841101a024c60694c681273064544855f181e1e4460a400186c203c450d8c19005a192c54981a5012630741c48bf5026604d4974879323aa20bc41d8863298e04c42b3855d182203f460a80011f2d04d60788a930126307409a854f298d04d6299813186f60882049c0f11526156411080f118321d4c37e8a1b152606941b08b970cca1fe432183931f16024c488940508b23054608824701d6531c34b891b119a226c41e817f0c061e2c36d812185fe2ce406840eb837a156c59e409381e2088450d81a518322e5c33288fb0ff2078c0568887111622243c588410f322034426886302624ba4075815d298e05fc09a80931512305460786f908f2272433c83ab0c06048417f898b17d23dbc3b48c7e821f079412e40f1838a2ecc16f80f117620c941ba810f298e0474a0384372985043e0e28bb301e22ec413c810f0aa652fa087c22101e22ec40e28bb304f206f416f81e725fe1f643c58325035e09343fc92370e7a1564a6181071c6a4b8407480f911d2043c98f427985be4bfc3eb884b0fb221cc1ba83251799079e97f87d710961f644398375064a14cc5e641e5820209520e2c1c5044200b432581a7298603c4a6288a505bd07162998221005a192c0d394c30a9e0dec5d641a7a47a0712078c22101e2069c5d6880b0eca0934016864b03ca193c326925311ee013436c41e5844203c40d38bad247a530c40594bf0aaa06f43b282df01fa079c11f8c57026a)) (q (ReplayFast.packedGroup 6 0x1da432b84a31b56043c98f80b10a1e05941008f28812717748bf800d08be23ac1e2800726b20f24264809313ea17542d486571336025c9b083c308ca1ab499a84a31b56043c98f80b10a1e0594100837d058a3f1204bc00b089e4cd4357865c804b17749ac84dd0c3e266c012809689bb17748bf800d08be23ac00487650da2163c46c85570dde34d42f644d98bba4d6456844c98bba0f2404985d5095f0b34160908a812717748bf800d08be23ac1e280090126003c2f88557021e34d437d84a2812717748bf800d08be23ac003935902be2ebc6ba862d01261d942c786c50429117e2ee917f001a16e42df8ed90d522d0429c86230692128c09593348823128c99a87690d5e1b121f6c5b126b1025e04b85ec87b30c747db806c87af3a041a385f8879706e448c41eb805a07aa1d0c5db04390e760888f2887371fbc10a438da5b2465431387a30a150e2e27592c280df00dc264806e86fb3ddc71284331ee10bd6a4882f486f3123c6a0432386460b0458343239b4a4e2c6c342ed85da0fe45d141758646277c1928b08826b06e40ba80f902690db61b680050c3d0dde54b827f04ea26ea1b6c06306920d2c2f7928701a220ac24d845f076d0dae1bc80fc8693018c4bd91db0e721d141a4434b89321ce43a2806311b6502c1a4c0d10db10cfe22f849a8637004447a4165897214140b28572808b0114238430d82960bf60df8d6e85f3097412c838702d60d2a0dfc3931f0e0e5208bc3ab037e11740038013022e126c04285970cb10bb686f90c907e6378216ac08b04c10b06160852e8397072c32380bd017e23c432542a580320a541194257805a0e82125c2e905e20852103c32f28b507d649882a283e707d41eb403d8d7e00f20edc6ad1ea5031e10b80c7043900be017839a818f012436240b5816a031a0cec5a305f102d605a82ba82c309743c240b582c202d4063c0c70f0905860638161033a1e120b0c0c7009a1e12063c161033a031c2b691f125860b52063c161033a06e4063931f276a0294051816f03b603dc18d82d483b705840ce833a818f05840ce833b018e02f400a806900d605840ce81db037248f448c8611020a11cc074805906c207ca0edc1b9002e081c0b0819d0ada47c49618ec71c0e0a6c1528dbd098d05860dc923d0f62076c0b0816b002e15b40638015017a092a0b0c1b902c2005c103d16302e60c3498f416183b603a40638473037248f41b0838d02c2081c33e87b1020a01640f9c02d03a624ec0f988bb062e1d7c5b2420785da031a0edc1db1c6a201c9da833b0619076e2b68565018e06e491e87b1002a01ac03480bd11fe0e3438c80c911fa192417140c783724e9406380a701460bf4103816f173215940ed420785fa06e406380a3014e081c2b2841b0895081e0dc80c70146097c062806b274a15ac2d189a505fa3bb41039163071a181412b935f0b060f2a12bc0f7067e237c12b42fd8372031c051825f018a01ac9d2856b1dda081c0ce82fd22c638d41c5860511be2b3c1b680f685fb15b41e342d58986057a128c3f10001081e0dc923d018e029c2f341fb92f20b541b58f2883f309a49bb418f82d21cdc39a84e0816f1174025863280fb157c09f81bb02dd00be0178cb880f711740df80850936165c0c7402f805e111c6b4807b1aae1124017407b9a523b543f3402f9ac601ec694802f085e32e2017c02f1a8d01ee5588cc91ad200bc03d807d059a33842198ce880fb0b34654407b805e30c42ef8d691aa201ec1668ce080f715ec26e88170ffe0b2c166807d19ae0944667402f816e18bc017808d0ca900be0fc80b7005e18bc3f88c330012089422f879b001a494c2ef93590afa15e403d839d0ff901ee31782fd1b564ed4087936d12a21c4438b881b2772155c5f285b506fa130a017ccb91a8e07e46b48c33000610cc558925309a200bc6a884eb1aad00be03d82350afe15ec257881d102e1eb43ff807d0822169c1038cc103f600ba103c2cb059a335c1298cce83f302dc0268d1503f235741bb8cb9085e11140fc804d069235a42bf8579040e1b0c1ec82c319c233a466f862f08ba106436d8c670ab631b21bbc04d1ad2342c1618cda83f332e40fc851b09b234a20fcc1f90bb60134328857d0af21d9451086d911ee005c1358377124507e665c804d046a35a4317863107da342c6928cf900fa20043d681f919b50fb63178cb9085e351a1cec39d26090f661f68fd907b113662228d56869335a41a48d2883f3175c0fc802e8693354c65c84d9016e13442178d4706923542319c49b1dae165431946638be6018c2518d4b1a72084c33a9334806719c401940b980da37ac18e4041808202e22d5d3f31f350f2e21283cb03e11616632929518e90f8e0c783e28983069c54a4479809a0972229c18f0785069e0d388ae868314cc1bd430180461304296427f862e0c04504424b837223bc33441c581a2085202dc05b0045069e0d381c5177a06f41258b9b11fa2efc3b089f9062e09fc53d80fd01da3bc41438c2b07122e4c2298584850f1564452427f834e2e6c0e28bbd04962efc4fc81af062e0d043eb884b0ed248f45e1891104462eea0e2c24b173623f44fc81af177e0c5c1a087dd1082122450c891b161629ec0e28c2a84970d8408788fc838b07145dd41a784962f045df8ba90c120a1c13f912b177e) (q (ReplayFast.packedGroup 6 0xe44098836b25860f2c03e8595016e14845cf823d23f245bc1ac40b7816e05cc2b782f3022504c607281bd002a018c3f988ef01c602f40a283911512013c034806b0ad24cbc38681310a4205cc1a3817d0a5a13bc12b417d809e005403584191b42095a0b9c391146a4e820a2c6690ad205ca098c56925c1039600a806b016a1d9c098806310161b6c0724139805a26e440840e5805a26e47938ee8809f0054034806300d62d0432b80b5027203943f98217009e11fa088c1111de1013e080838f0e3635840278353254a2172072c01500d6195c05a81390ece04c4072871b06f504c60de8c850a7d03965a086570b9604e4072832f05620054034810100d6091c3b381bd096a0ba409880bd244605f2072c139037a195c05a8b4103ca45dc07241398cae051405e80bf0272249c5a080b50c1e04045ce80b50c1e0054034806b048e192c15841458cae04045a0801500d201ac0a28247005a01d41bf4145802a249c9d281010272195c05a806b10ba470c5ce41398b96005403480630272085c0a281e1039b3edc32b41458272249c60480328273195c05a80fd028a04e41b38571073905165a08657016a0794072c0e5053e0e3c64440e58cae02d407e892702022d0400a806900d6137c37781450e360cec6b087c706ae039426b41398202195c37680b50b960054034806b065e04e40a4880306ba0d7c14a871b0e2e1f1c4c38423082a437209cc0fd071e052a08bc4c7004d01e66f586af08b21f1c6d5404385fe239c57b403f84fe08ec1828bd8804f07340138dcf26b200ce0e680271b9e010c7ba803f20b6241c8438079211200cc8338d07237501e672d905b0082073432a862f2391010e0138dcf041a01043c2403f804e373c01f908720f201040e6804308ad01060138dcf039a4d640e6905b1cb64704312842f20e218bc020858b021d010e08b80788083009c6e781cd00024d6482d8117093a010409c845d2395010602081cd004e373c000935920b646fc84483bf077a0eec08b8235120e198c7ea9067008617ac54a88651eea0c1c42993410ace189208bd079007e46b203cd35920b5010625180d720f100fe0138dcf007e4e6c82d403f804e373c01f908920f2018c02090670be6362c06b81431a7101061f58000807f10e483c4027807e421c112802d1eea01643aa8205004e20aca30804120f2009482d85d9069e045c833404180b200fc8438225004e20aca308e5b0876416c020906708ce397a020cf7500b2081402085d72115009e72d826f1fee01e402c8205005a3dd4013803f210e17cc2fa8a451faa214c0e8426f807e421c112805904de05860b08d3884df0894080803f210e016413e861504ee09ba13ec225250e073431881c91ea24d02112ce5b007e421c844827d2381045e2f9905b1cb61894217811720e100fe01f9089044a41e42208e5a844b00041fd905b007e422472d843505a241c201fc22520f200fc7ea860300b23dd410e85bd135a419a112c63d0c0601641428e5b043a0892142c60300b20a6c82d8f75007e3f5411a885b0f4a46248db90711a0e419c4b0937d096500fe0e7860300b2086c13b8f7500b200fc2e9875508f50896843827702be08d46e781cd211245fc17680091eea41c4201822510b6419c228828485db3dd40e68433210a48b417642d18fe21734833427d804a46aa13bcdcf04ee0b4413e907907e60cf483342d184ee0b448448ab11eea0bb62578ee885a3421c43c82771b9e0fd483387f10f6909f601282779b9e416c0e683ef07f6419c51d9086847708ec51f8275143d08ee0d387d083cf004c0c7c5f503c101460288211231e06240c8818f05de19aa0e1c9290001063e8c78b9080a3014492a417b8ab6063a0b2c2ed1299025e8fa817a812706c43ad8593107a20a499e878b0d4649441fa9422804b059404b80250ed21774049917f001a4d642c085bf03ce070c11d81bd276a29d431f423b8bba45fc04980970386001c19c8410846309643c241e78bba45fc00683490f65070e04985dd26b208520b2c0930bba025c012917f001a3fcc0e14025812600942ee81651fe6128c8bf800926b20f240af8dab18c602e434241db8eca0b420b2c0970946185424d80a7012600942ee917f000e4d641e48215263e07847e4830c82c31e7430f40b18eba1d5c646409789b2024e04b85dd004a18642db917f0012024c63183c91add024e04b80250bba18648bf80090b6e08c411d80b1012616e433f84a3078a4d641e4816104ee09f40fb90ff0c8614ac4b74161a8d223b2058c097004a19fc0b04097816217749ac80968163024c01285dd078a45fc00483c904ba0964337858f0692128c99782fc812f057c0688784812717748bf800d000e024c2f9897726c2076c30c4093812e17741e2917f0012009404986190cfe02c425185b7083e127436485088163079c25140938eca163c04982d10dd6107a04bc0250bba0f141a493f90945024e227880b22ee3ffc24e4025812600942ea4093812e17748bf800d08be23ac1e2800b0126136419c93371f921d9405a85c711ee1664007862f0542113c2e09177030e2172049c0930bba0f2404b8f2f22fe003422f88eb001627d42d4899b089e4cd435782a11db9025e2ee83c50792024c8bf800d08be23ac00393590be64d841e184650c32172435688d91ea6) (ReplayFast.packedGroup 6 0x19bc10e8039001a044c3b4861718fe18d42c04113842a000412c821d133607a463191b10fde054c27f82d30d2a25f447385aa817713fc3c687fd02820b4c11b875119d9026e01a80070272044c19780350272026c10c8039029d026e08e809b0272023c01c800d0c2e1854368804d01ee03f405d93f91ea502ee07e811d011e00e409c889908f20134368800d072606fc63486f70c8a1a4427684bf05a902de4e18245016e02ea0a7d37705bd026e08e832f023a026c17f808f006a00e400480e90366053c36986d1009a11e444c80f70cde0004458878d0d821f24740810b0c6a049436f86210dae07a43c5828f07f2233c41e81aa829f00d409c803902ba0b7a04dc09b0271052e4738ac70166302c0a2c2ad1c45047608e8138827b17641a74139865601b409ac039006503de09a81450272023c01c80f7009a0be207bc00d0012001c04780350072002c10e82150bea0be41d08d390d5e03dc12a8d350c6204f451b854b06b503de047800d0012001c07b8a95016a0b4c01c82f90c7a1e341b0886f0d821da44d14145827202d404780350072043c6d5838705f201341d0821d15a22b746f54139811e00d401c87cd1b564ed433e81b905f2000402680950a4a194c2ed847c826b023c09a832b00da010209ac08f00720be40478039009a0472098c1130f9904760038035022708740c7821482231abc30b8f5281cb00b442a408f8f0a023c0af809b806a0342047c15f019200b401a800d000e087410a85f51276078401380011812185c3578f5300ea0c5c5b4407d9b561a9203ac0e5005a023c03e8b8100ea508442287df25fe2d9203ec0e5063e1a54016808f0c12048c03e8b62811f039434a86fd011e0e541b890bc811f026c0dd930101ca1a54047802d1e4e009c197815f0dfa04440d783751ada048c85e86a30c120e445be811919961e1405e80d082232d94304914d008e19fc0898dfa8137023c07281110d2a00b47938027065e452404d855316b9044e02f89648137023c34a802702be00b40d7837525fe35b409187d90d46180c304814f0f162df423080f301364b6402c819512dd039604780e4822300b437e86950222195c8a7864316ca22ac5bc41118ea214cc2b4855b120627144528b6081cb00b45a28b84811f023c072932f005a1bf447e86570d3203cc1dd855309d220943ef92ff16ca190c8a740e5811e074c0728111037200843d84111805a259418b8375076a501a072c0ad0f09023e016890301da0e040d2808f02be1bf40e9833b072a22542a88ef117e60bfc1828317194e12b441c883b16ca2d2459a87bd23aa1abc0ce866506de4ba401a8b53030204b410a821d0dee0d740e78a78811f00b448180ed07021bf43b483951de212b407e808f01ca03ac91b8ac90cae106c27885e281cb03b41c08965062e519c3ab87dd0f3215144b58169032e25a2047cca70dfa0e5448180ad00be4b940478d7a81c712043e380c081c345bc01340dd8c861d4c34a80e112c619e439680dc81c31a54398872f15a6317206ec85f0e0902ee50a8c05023a300a05bc5890f2a02ea04fc13325b901f6247840880cb019449390b7217611247344065a58613c40a540458096011202ec1ff0586059200bc70f0e2a005c36d802700ca4a1c63f86d90d52180c080871b01c22fa450680b50e3618f464485670f12282c247875f0e0219940168903127650445984017804e02d438d871500fa236400b856707fa2b24929916f01fa108435c83c105c5005e03e862f13361c5446c862b0b7e16bc2db8065004e1c6c0f586b9002e113c9b787ef0b75005e00b851f0bce017415f912e80fb0194013871b00fa023495c898b144a120c1a2407d8caa0196013871b002e1c54326864f0b02146c032868f000a0f62032c6b322dd0176857809f01b9015e07e8182807b0db42514021805a008401e804f80c61b6a01ec0211e4e009a010c0211276074c02e802d00ae0bfc010807506760054032804f00c6016494e80e901da240c0dc88ef02da0d8401e406580420174016807505fe005419d81d31276015c02c9277253a0414076864711de240a02ec02d03ca0bfc010805900ea01940e9805d00fa02d450c890280fb2d244f2824316c9017602c81d31276233ca0e8f9d108a2d240c28b508043013c03181bd016e01f402e92c301c600840f28111017a2cf446b831501c9044695c80e28043038c02780b700fa01741bd832f0ece4b0c0de8a8925720084072ca8901fa04e48c5808510ba0ac2010c0bd002a0b9c01094330395038e02e807d01fa0dc41ca811080bb06f48bb807d037a017405e860f01c5017603e804f00c601744618371072a2f742ce855b151200b44818113170e2e144e28b7e80fb02d40de801500d201ac23680e506d64b0c03e840b122a04c408c8601128904c605b832f06d600540348063196637fc6b740e5802a01a42b48135265e11b405a80b7037a013c19783910852167c39a93a1122e070205bc0b715120054072804f00d63ac41e3932f1812009a072c0e5072a0dc400a806b037a02dc0a28ef10262240a0a2d1c30a7e03ec06a81930ced04c607480e5072a0dc402780ed04f21f12089c9ef13d6279a071c39506e2042477840b781ca02dc1ca801500d611fa05bca8901ca005403187f3037a013c034806b11de038c05e8647028a)))) (q (q (ReplayFast.packedGroup 6 0x1b40134093944e03b454f408d8be234e2040c927098501ce35c80bb01c1019e0648067170202044f78b6500e62df435c8093029e02343b38e810dde1e141c7880b012d024e0398b7d01022d944f78093170a02d45c392ff06ea1a543eb884b11562de40978b7f0a820bda039cb6513de06bc0498b850d4622e406580728127057c04089ef06522d94048c317004d02060338b8102be0204046923d01222d9404989ef029e090404b4093865e0202048cb6506c2019c5c0808d247a240c3b3808105fe03240d4838f0dde3a0404885330ace15745bc8b7f01ea05643c991d5105e1f5c1d290350e522e1411f86ad16f902460338b81011a1d9c91b8784811b2e1c4f7807516d902065b28b4d13de0c2c013406793de2d9418b80670102153c4814081816a15345c3407380e6240a033d1bd00ce4f1a039c0b5170d019e8de80b5029d017e34280f1058603da014cab71ead003e00780b50052017c2a980ae80bf22bc014805f0a9a01cc0338b0280e7003c039932f012501ce997831c80bf4014014cffb0052153440d40298052017c040807305b90206299800f03722cf202fc533001e06e402f8b3d0c71017e014805f00e7154c457405f805214cc0078b1d02ea14ec592813f162a1af40dc83bb0c3e227419a905e80533fec007932f0c7214cc2a08029010212f402f817b027e01cc04685351955023609c87d91052182458f881507ea4cf202fc05f161d00a69978639005227640918b0080534cbc31c817b027e01cc046802913a20c744ed848501b900a63a88139064a00a43ec87db161a2c7c439884d090a190c990408d80e62be458284850c720c7406e407386c235e2014c6a3035e0c944f98f9f01d20d846db400f801e16cc0398029011a15042ac8a6114ca26dc52c80eb0c8606bc3538638811b003c2d98073005229a459689df1612150c3b081a5164a060407586390d4605d416e8f9f02a233b2039c00f09a629742ac8b1c8053060c00785592009003e014800f1035019e4ae8289164d003e1a0800e80bf1824591400f830a15541418533030a150c365805f17aa05ec4eb89cf04d61274007863901021a8c367405f830a14cc2a186cb17aa017c135849d0322003e37681db22ee20d40a5818f030e12fc3558067001e023202fc0730dda09ac4aa8af900be064c0ed80911069064e57c895500be01cc25e848a832318e41928092830b00a453187670a6648dc0c1ca6514b20a244a14091831e1d143558d7f023a0242049c335004d00a6299854f1a3e151c73386ed136e06c40c88bc50c721d6c53284891a8220f43fb88730326060c014819f030a024c46e844314be295c1ff84b917a100a631c89b7116622d40148a5f0d620cc4013419394ca0a2452c41918c7a26dc0d886ed14ca122452d8379030a20d40c786ab0d5e20ac265418f8aae20b46de418594ca18e40cf8fa903070c9452c4181964a05ec590417d893619f42bb4173a5be45d4488416d86120ccc0134169863a009a0b2cb2b06390576453808a82a744bc7d882c9215d053e1b989028297159c5ea84f309ea009455883de8293239c255409f86d2027a0a2c0630945037e2b186568137037c04d40b18ec202c20a0c007063504e60d78496803f007c110413588ee0c5208dc11b1d0104a609489fe823b193c32f41158d0e0d52089c15705e20f5a07bc2ad058a3aca078cf2f207e0aac34240bb81a20cca04dc5051c3a2e32047ca2d11ce051471c408193b6277430489d080bb329c00483dc80a303c4146403d84d2007201ac4e71291002607b803d011e00e4026809b006a002c004800701d2020402e805124aa26b416f4051807a026c0748009006a023c01c804d01ee002c040805d0002014410780fd01761edc8ca8d0709da098205dc7ef05bd0176775805d099e1abc2634081a06e16fc631405d8f9a0ca410c8603133607a405d4051811e014401c804d0079014601a803d0136023c01c8009000e09640288f8700ba00044ff88ad041e3baa02ec0010a1622b2028c051046500f601a805d018a00f43e6405d80ba020407b80fd01361abc047825d0072044c13084ed266a3f24289411380ba020407b809b0d5e023c12c825d007a00d401c93711f9206fc16f81150039020601e808080bb00f402e8081863a04d202ec03d013600d402e85db13e201f43e6405d8136271c07b803d0f9a00d48f7809b0d5e11cc01e80391b561a947d9832d0a61014631d8426807b00d410e82150bea026c00680511a721abc01e87692046125201ec08f000e0024005800d013600d410a821d00a20e842fa8d39023a095407b803d0b7e1934317839300ba15cc2bb8149025e152202ec051007a18bc01c83d2807b023c00380090016003404d8035042a087402883a10bea34e408e825501ee00e43228113043a08542fa8d3900020e4c088871b007a10fc0f8808100b9044e006800b000e152c0898cea823b094c3188d350dee152c1ad8113832237aa028c035043a03dc04d8215011e00e4004811300a2266c63191b10fde0004020807991ce4d2a028c08f04b2097401a821d042a17d404d800d00a218d411481110725014601a821d01361abc047825d042a002412c866f001a07a41198c630c8a01e46f580fd0f1a1b0402883170296239c348894709da2bda089c08f04ba026c01a800904b2) (ReplayFast.packedGroup 6 0x1ff207ac0b505a603cc70784d10f0a00240dd80b505a61a6425d838701ea1b942a98acb0f0a00240dd84bb070e03d495e87cd207e0a4445882bd01fe03544af92bd194606740b8921b000e083c5719153101219c44ce412f80124d7a07ac0f5171e0abc07a8bfa825b40cc4ea831715f904ae7b182ad1f81049608f878c81f3118c3bc40c3804e030c3b2806d0d5e1b62077c37701fa5272061c0010eca185451080470eca1b6435786a901de0a7c02280c2813b17d430c85db013a0002077c6ef0712123204ec12507d203e401283cd013a083c4d6925503be4d2c1c18ca7056a527204ec09d07d203e4012876501de04ac3f791b11f0e2a0a095c92926960b0c200409d824a0fa407c802502560274077d37722de24a204ec1250256187c1f480f9004a0f340ea812d01de1fbc4bb809d150503be0028e810dde03bc32d8009069903be0778928825b187c1f4824b0d721fbc061412b8c2e1b6435785e8824b0fa40e385f501f2009430e884f0c321d942078389250e2884088860b0fde042e9a58383056e100207cc5f5038e03e42ee83a30c320844207838904b20f240858111233253c2085d3771922520a07cc10b0fde03e4107937704ba0e24541410b89b603e602289ad2701037e0038026813f027c61389a904e6130204fc09f18fa28fc61392ff0fba1d5c06f82871569037e406884101be027c63e80f918ee10dca4640f9834e1da44618f21044611cc2c240df947e31ec61380df013e31f40d3868d25fe22dc655837527ae1f743968c77101a2b2c21e843125262a2463240df947e0c5c613409f947e309c18b8c4d184e02d455a837301fa08e477880df000e28fc45788fd0712301c04f8beb065231ec3ae81551e59037e06f923d057631dc03384831bb5037e07e82391dd1027e099831703520dcc085829105c20e94394872b0952027a032c2651d010136921924d071d00361b28064800f001c0958784800f001c06881ef0041001e003812b02bd001e19a815f027601348bf800d024a001c12f849b004a4fc41ea83af0b51001e096833502be04ec026917f001a001c1e49253024a0cf45078dbd19f6037c1f3862d09c203e41008f291f760b348a4412d866a057c09d804d22fe00340038125002a30c433693f1075e33ec9b6812d07ce36ac79a412d889e0312092c1bd024a2cf419a41258cda2232091c4fb03f6069a077c2ff06460b042d582c51d760fbc75c40eb8dd61ba432291f8819f0e2490840c3a69624a41548382808f362c1cd404581860114031825d008e466c26a80bb019e16fc81b805e819f318c02f40c380c61e12022c0c300c6084c06780450f09033e2ed92872949011607580c30426176c031826b008a19343b3822d0b021adc2f8851b0aae167c2cd85110316142424e404581de03ac06182130bb64e6c0318d0119f64db44cd93350cea01140c58471093a112a022d3350cea050c3b48b3d14861274022847104d6135497280cf0aea099c1cf40ef81d6030c10985db2736018c91e81bb1a0214e49a084d51336095459e932f028605ac0fe8a9481d70514075806304d6005410980ef0c2e048c0a2939b0895048e3178a7726d903be0a2939b01de146c4a440ef828a03aa061d39b018601347ed40eba7362ffa061c61f1fe6340441587650d561b6204cc7cd160a03ac58d8099101603ba04cc12514ca276c596875701322c9c2a888a4813300540928a6501d62c6c4ed8099018618e45898b190b4a4fdc3ee8b1f0ff605ec09140f983724b8400a93b5263e05bc07c88e8824b049404c8638824b04b44ed832506ea4bfc3ec87d710e6212c0078bcc81d7276c09c8b27013218e4075923d11562cb2075c9db013218e43ae8a65001e229204cc1250ed203ac04c4125964e0494075812f1635026658d8099164e04e6092812f93b62d0c9518a65025b02d45964125862e276a04ccb1b0132230c0de923715922c4c58c86db077647c40138fc7071a025459b8b1e81d72c14092876901d5049658280ef93b62c9c3b18317002a11ac3458a6481d7276c997880b01d648dc5328b2d164614cc1d94099802a0bfc4ed81af018604bc58c8b1f013204b458d40999626276c0868b1905d604e453280ef024a1e1c1e88099059d04e64ed80b527822cb2097c01501862c643b481bd05fe230c34d812d071a0caa096c769265e21f40968a650c522cb2096c769265e21f40758a65165a048e1d88b2281ef16bc2df862f109103d64ba8b9504e62642078d0d5088e3a4a063c7370e7e1ae406340dd8b7e0a5c11940cb819612442498a4a819724fc247893c81771354972835114cd02be338802d00cd02860f680ed04e100be2ad80c30835006e2398d4b079e02bc4ed8b0515ca06bc05d8499037a025458c8aef0142272440787df005e04b41f185291e7e33ec31c801b1666207c09c40bb815e2c144ed8473135a2c9c3b1941d107a20a405d8fc7004d02ee4ed8d4b079e26c458f810d0a024cf434e863902823ecc67d83e6815f005423989ad079e18f40f680bb15b219940578b030ebe50746c18839097a20147af80a7012e032c35240af83da1264057809515d502ee1e781ed035e005423989ad04ea02ec04a89b1014e1264570881b021a33bc34e82fb0197062406040bb9396009a057c4731a9618f424c86671d1e18e43b484f8812f)) (q (ReplayFast.packedGroup 6 0x6c03685db0052003c27d84f31aea2d042e585c3238a00c40758d73009a230203ec657004701b4003800d28c2006c2ed836d00520404007801115a2013c0878615276a022408e839326da1bdc1af807f0ce60174089803b0d061cdc011920d054101b600d85db000e003430f89f1013e01f4036409f8036352c007800d000e070a00dc007001e00346d580bd0036308c05c8165011201744d680a1176d006e05f80bd0036027c11a802909a2001c007800d015a07ca05fc0bd0036001c0088473011202fc04c89d11622511c3af8ee917de002465391c3161a46c40ec40bf800e3d1200dc09f000e003c006824f2032006a05ec00d000e087204fc0df005a3c9c49d8007062e0c140e68b488037001c007800d0036093a014c007001a02fc10e8007017a02fc19c8029000e0034a30861507420304309862f0022195c2278d7726ee0852014c0bd017e185430180c1000e0034a30863d001e0044239811d1b564ed424d87b102fa029c33e81a306d600a409181fb013e199444d88268183001c1b68f6e817f001c008800d0936029c1b5931f017e028477440bf8022126c053836b001e04b461183bb01423bfa05ec0070022009c31e800f001a11cc4c593cf0842289418c80bd017e06c40db8a2b0d322c5c28d8454817f1994691870104ea180c622869908a902f6003800f016a005c07e81fa813730ec6438325149502560dc80110f6102260dc8011001a1ec2042cd910bc501fe2508088805f0a9481b400f805e009400680d1000e004424d80a700fe026498f800f049a02848c8407f804a0034104400f801e3a12017c0250db60034012821d02d100460008085037a126400682cf276a028c04a834b004a114c05e8769004e2cf403f8011005e3b5c2af8c7f01de283203fc1bd017a01fc042800d012a4ed4012876901360edc811866a817b003424c8095004a0b3c042899b1e92026e1db80bf1a010256006807f010a087203fc0bd00da01fc30f8499037a00943b4834b18fe187c59e866d1dae0eda03fc0bd0002021424c800d013603048f7816d14a2003c04a80e3228a3ef476a807f059a3caa04dc0bd0002021424c800d013630f418440e38c12183431c409b8002021424c800d0ed23cfc04d87b68183021436d40bf802e0dea05ec027010b003406880bc80233b5c042841b070a3b840d080110032046a05ec1bd001a02f405180c0817b001c24c888d1fe6009420e83b6813747e42f2408f8102054a041c6db158a085c31c4081a25e435c040802705863ec2040c00703362aca03ac0dd157e0a8a038c0090b45019614c832e809f018c0e24043804a34e49298bd519f500360068043000e03ca021c04f0085016e000893b00ea0392029c0070731010e0318053000e0e6400a802100a60014034810f0086078467d85fd0aad010e010810f002a014c0318005000e1fcc021864f0c9a1acc2ab40438086014e010800d04b1010e00a8063000e0084034806b017a02fc29c8043026a0e62021c01500c60204010800d017a02fc06f825511ce001c02f808f0c1e05ac021844515b50036010805303920054034806b017a02fc239806300b2003452a86db27e20ca4087820b06c2016c8bf85af020e191c082806500e203a424080e309de3b5408d822706061d3c17f813724ee04844ad8bdb17f230ec0b98c3480e3003400a80630db6043c05e80bf0652082c6b74065817e08bc59e405b802a018c00686db021e02f405f8329041635bc08080bd017e0be4307400d83920054034806b017a02fc032917f0b5e003403880870116232c01180e300b614746a68206801b0194087801500d645fc2d680530202072405e80bf00c6020c04d8393001a23c4215409ba2fe16bca69408380ca0054035917f0b62040400c90371ade3b5408081c080cb04040e48015017a02fc032812f01c5019608083b703920054034806b017a02fc23980592316021c04586371512008c09c85cf104e08ec04f8421020a0eb2006c0530202072400a806b00420cbc07a800c80b702f40e4801500d601a401180bf0b4214f2029c05b017a02fc05a80150202008430781c900d6018c9c980530b421f1c041867b045605042f089930276026c08a8005089e1d9c032413b9bce13ec2b0813b000a113a0a0d17f25860e2c2d691771bb22e34227405380b64e4c05e80bf016a005408080210c1e01ac031813f22fe4b0c2d7917709ea043c28b849b00a60b6c320413f89ee0b8c04f81a70566204202dc02103920054034806b017a02fc47880cf044e016a09dcb8d0a0a3f5a090c2ff035e1d0c09041378202087c4fe813719321f843ea87cb142214dc523827513f504de5158a13144628141488537026e393421a90428273072401180e30b420b8a097c087076d03d619088f111c2191a079c259004100361c9800c81ab134400480fd01fe4af405a80d505a603cc07a812f0ffa043409c93c1000104e617f8deb1b7504be07984d1001203fc06a812f1e6903d607984d101fa02d41698699001203fc06a812f02f206cc0d781ad133a03d43a985330abe266432186e30e06222c3fd8519094e3cd43fe40f389a203f405a82d30d3213fc07981b3035e06b44ce80f50a66157c4cc86e30c8619844438889000221cc426850c81e7134407e80b505a613fc3a8812f01e60c4ca5c88b1232a) (q (ReplayFast.packedGroup 6 0x1b600284d480d7001406b4069807e02a2033c03f01550196002878480c700143e64061800a2a5202dc00512e50166002878c80af00143604053800a466a028c005134d013e0028984809b00144a0404b800a2622021c00513650106002849e807f0014135403ba702000201bc005046d00d60258031800a4b92006c00d094500a623980290062035a019c0cb040500c65ea92528053195c2ef8c3315024d0401480370016035c0038255006229fc02182150ed2044a018c21d23de121c1454029800e2ac402f402385421f8c668402192f64fc2008c7c904b2089c69b40058042004400680c5064e00042428483000a001c029892707e217fc54486970122292a002c02129960044000847509061214002800d04be0314034806b064e09640118425118629549f88c6b086e2f1468b889f064217dc180808a80470084008800108ea120c2428005001a097c062806b1dda0c9c0068bff118645fc1e384eb18d616b49f88f351c150016006825f000a031419380010046227c0148053124e17fc1f840238002008400884830062008c00680330c5e3d247b3809b004d00ce0108259000200840088483004600340628059274a021c8c593930c76318ca698a89019e2af461d8a4b01620ea2018c00d04be001401080c51dda001c30d82590052021c8c5863b18c6019468b4029801a21ea011c021002212140004021801a0084062401b80120672008c00d288a00440068fb1001a023c78c800d04f5004600883b9001a006c0038bfe8037003403183b904a2018c00a83990036043c0068eed077217fc3f789251512327c0118e9916de1114063855709ce44c2011c0630732005400d89250046018c1cc87ef09fa0034266801500361fcc1dc80ad046a0c3c12c8425074e021c045846f0f521f1c28a87bf019a00a41dd80510ce21ee2014c3a70f4a204c1dc84b101e2449a011c00d0bfe327c54487ef021e3bb41dc80c70aae00d200dc00d1c79005e0038160802300346f7400f823e07b2006c01b0022008c35685f100621cfc39b8017001e0034014818d07ce0f8498f845d194e04fa014c01b0022008c36880270036008c35786a9005245cc006800f00f22fa2014c01b0022008c36886af0062003c27b82e3007e009a011c00d098e003c019801b0022003426380410046011c007916f049601e40004023801a01cc00d4011801a130c008803100361d1439f87370046005c007800d03724c7c6d593b52996043c12c80a3014a07741c3939300ae05ac01d80e7029a05941ac40118036003402780110f12005c00785e100361a74014800d08e60cd418e817f013218e440d840d098900c602d803100830c740204031802e003402d84c7009a008ca6593b500361a1c39f8737001e086c1f285e10b92018435c803080c300a4011800f0022003423985fb02ee45bc2e88ee7049e06e405b405b809a003400d804f8d5e040c36d404d8036013435786d1012e006c02686af02ee005c01194cb001a4ed43438029001e1914773808907260d94042825a809b00342638169003617c4007804122de1ae4027824b03aa0f9c08580008083003408b401b801a02540268029001e00440208f5d003501060268023001201dc02e84ad00b6148c3488011005215cc6538017299600346d5849b0082104c03082ff0172191436d4061804e00242568ca701fa03ec026801f0082016c1d58011067e148c007800d0b1e0b7a02dc04d001201dc00880170052003c02d4041804600342638041033a45ba02dc5730a261bd44504057802e003c130404d802e003c153403180821fbc3db898a8053008c01482ff00620c74006821d013a0852018c02905fe008c00780c30db500a600b800f00220034239802900ce00c405a80fd009a0d8402b8103098e1abc02d8bc50dda0d9c64c8a971e623c042238e1880b70d8407e800f001a11cc299864119320db42318a97176e0002026c0b50062005c008800d12261d9408b40318046005c2528023002e0034018804d022d00c603e802908e600c45498bf518320d8c7c5854f00d900c603e8029002e016c050803100c2453a02dc00d0d7a045a018c07d00221e240338029002e003c00684730142018405380310b1a024c076883d10721fdc417809f080e01fc02d860d01a22962053c0110f12005c2398a29144e26f450981db0ebe218c1b48133144620ec37391d5089a10d40ad406180221e2400b847300c228a451389bd1426076c3af886306d204cc5118839119a1b9c917406180221e2400b84730b1a20e43e58031059603b415c8aa1151646e40ed8a9a806311cc00887890b1a20ec8ea883d0f1621c4093810d00c2029c3038aa1153200c452c40a797fa2fdc0188af4814306d42a781db1541027e5508a8b03b6497c54d407f814e11cc203842d05020ffc1b692a680fb01f40118041002e008c00680d1098e0134136407d8052003c2398c990a6613ec1cb800901f5015ea03805680db1d7c74e40678022126a02dd09320c610b483b40298052009a026c389123900a600680d10022206a011c05b002e003c008800d08e600b40af80c900ce24ec05a81d30362240c084875f0a9e164441d91d50c0e008c5a986ef005252ac1b093b52416245c068835880533c9c1828d771691008e18b87808037005c00783b6802f001c03e80170046) (ReplayFast.packedGroup 6 0x32806300760024001800d0002001c03f8004800f001c0058db100550026001800d0012002c000807f00550026006807f0431000e0018001000e0024006807f006613bc22d4003801a000403f8219001600b400385f30c32000c9ba83b6801b001c006800f002e266c76c80111ade004c00c8c628023003400380090429003e022800d801a003c0088001002a086442180db0fde015400d4015801a0074007400d8022003400040118022000400a80210432001402a87ef1ade006e00182e51f0e00a414f801b0d12007a010c015002200760368d6f07da004a00ac00304b200040179371076d004610e806f042e000c000802f1a0e267a006c01500220fdc012400780c6000400e800d0da61b4400580070071003601093f1004600bc002803100da0224651932f0019008e00e8021006a2bca010c01d0652008400582130da600b40158d6f004605dc07c85c480430084002802115e60072010c01d000e01b412e8007004235ba00ec027007600dc00e8215007e00f49bb403f801600aa01ec037008e00f408c803f1a923cd201fc00304b1007630b861500da014c10880770006007401f8258806f00dc01dc00304b900de001821d04b201fc01b804900a601bc036803b008206fc02f40418006096410e8049070e534c28385b70b5e00fc0fc802e80770e247db8506807322645ff83b727d61d249c94037842e018a002c00529b100ce0028efc805f0014783402d800a510a015c005269500960028f94802b00147d840119f7a00160318011000a0522008c0051192001c00a8011005a078c0028025005600bc2728869016600cc09e8037085e215c5ff807b221100de00a800502c500ce0028526805f0054002802f088e1b5a017c0050c4100560038011001600540028866802b00540cd801100160014404800b005e0adc2248eac805f00147618e4e8057001441840158022002c00294168023004400a80648023001401286df0056078c0088025005a4d6c79c87ab0fd2001402c809306221882015c037002200140178000802300cc27780250c0608642e9800703c6001400882b70056051c340914f1be63fa433880af01a61e943d382590f82460c21a8ded27260cdc14982d726ee2084656883e805700cc07485d3005a0bfc00882b70056001c01c8007229d00e6752910b04c611043f8912e802301940038259000e00cc277819b02ba0042019c007000a00ca01bc005004a12da008c005205e1b5c21a903c800b018c03280050016009410e821905ca001c008401b853a384414f400d80720ee400680690bce023a002c0050006006a002c065000a000c008400580c600dc020816b0086019406c803b125a0012021c0370082059c012824b0006085490682ef00ca01c433d82588083017401bc041000e02146a484f705c60182012c003004a006a019c1f71ad63cbc15b83db1c110096012807f1add0096001807f008200940368053065e02141a180dd05450096001807f008201b4010c1e5053a0d0c042400b80ca0ee40108025001600dc0138033062e1a5a005c04300424a1c19c937300be1da48c08c7f0016055a010c0430da21b4c003800126e600841948d6f1f0e012a010c02526e64e6c19e8d6f080a0b1c0108db88097177402540218bba008449883d6809724c414e40438bba4e6c0218ad0801f003c01340439db24dcc2ee804303ea35ba021c00726e624aa020c2c1004d00ee0038f871e1d00de1a2808112b100be1fd8c528013084400b899b1db2083c01b8065001200bc12c40379db200dc1078008806f079c150401b84ba019200ac00704b9004e00390368007000c0038009804e052409540038006002400982a1000e1a2499a800701c1004e003806d0026002403c400f9c1a0b0476040098006001c00489c7000e00dc0134009800e0b640038d39011a266c2fa82fb0312340428d92988007000c0324005801203fa001c00d000e018c00a821500d60054002800f00c61854003928700e6176c680936d0a72000c045841700ce01549bb86ad00360242001c00f0bb6001c03580150bfe00ec8bf8e95000602cc0208026802b0114007c0070db6001600380e10086001c00285df1e8a01ac0068083000204a44ff802703aa00c46fe400580860004002800f002a0034421400f800e00140008043042e075400683f1010e210a002c0010086001c002821703ae116c3f78b8d0a060bd446c864d0ed500160038015001a27fc1dc8005011e003a021c0070bb634e430f808d1c86266ca3585f5241a3df404c80270332012c021898a809711cc67285e68087001c0228075004a0242020c60300ae18f402d8041009a014402182490cca013a020c041012a0c5c182804a8083018c35785db000e18549068041007a0f9c4d883e9012e01c4035800d0121010600392870c2a01f4357920d0132026c2f3804100b2011408f409b800e4a1c2ed800d26da11a204cc007001200c40ce8019013201a600680688133179c020808f077200ea04bc5ff08b65244006841680b71af402d4075801a4e02014c77b15ad0016002802880df00140374033800a00ca01fc03f00e9025600285868127001406a4091800a0492045c03f01ed022600284e2810f0014a254085800a08c203fc005017501f601f811080f300140984077800a36ea039c03f0239)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34725 : (runProg 6 (evenMask 217) (s34725,get4 s34725 0) p34725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34725 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R (R Z7448 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z985,(R (R Z4964 u76 76) u87 87),Z985,Z985⟩,⟨(R Z1840 u44 44),(R Z5668 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2645,(R Z6882 u122 122),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7672 u122 122),(R u65 Z233 65)⟩,⟨(R u24 Z1198 24),(R Z5100 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2040,(R Z5863 u120 120),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R Z7007 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4524 u96 96),(R (R Z7777 u44 44) u108 108),(R Z510 u90 90)⟩,⟨(R u26 Z1395 26),(R Z5263 u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2214 u44 44),(R (R Z6430 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,Z7133,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),(R Z4809 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1519 26),(R Z5412 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6728 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R Z7240 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7589,(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5006 u76 76) u96 96),Z1025,Z1025⟩,⟨Z1923,(R (R Z5729 u96 96) u120 120),Z1923,Z1923⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z6902 u70 70) u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4038 u120 120),(R Z7696 u122 122),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z5146 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6012 u44 44) u108 108),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z3023 63),(R (R (R Z7028 u44 44) u70 70) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z586,(R Z4588 u100 100),Z7813,Z586⟩,⟨Z1411,Z5302,Z1411,Z1411⟩,⟨Z2328,Z6533,Z2328,Z2328⟩,⟨(R Z3226 u122 122),(R (R Z7158 u44 44) u108 108),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4858 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5460 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2504,(R Z6749 u82 82),Z2504,Z2504⟩,⟨Z3465,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7627,(R u1 Z92 1)⟩,⟨Z1086,(R Z5040 u76 76),Z1086,Z1086⟩,⟨(R u38 Z1940 38),(R (R Z5750 u96 96) u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2765 38),(R (R (R Z6941 u44 44) u70 70) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4209 u96 96),Z7730,(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1302 26),Z5189,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2122,(R Z6103 u82 82),Z2122,Z2122⟩,⟨Z3075,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z656 79),(R Z4749 u76 76),(R Z7839 u122 122),(R u79 Z656 79)⟩,⟨Z1471,(R Z5323 u87 87),Z1471,Z1471⟩,⟨(R u38 Z2356 38),Z6595,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3254 127),(R Z7181 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1736,(R Z5492 u87 87),Z1736,Z1736⟩,⟨(R u113 Z2535 113),Z6809,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R (R (R (R Z7286 u44 44) u82 82) u108 108) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z7650,Z161⟩,⟨(R u24 Z1135 24),Z5068,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2007,(R (R Z5787 u100 100) u120 120),Z2007,Z2007⟩,⟨(R u63 Z2811 63),(R Z6980 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4326 u87 87) u96 96),(R (R Z7754 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1364,(R Z5216 u87 87),Z1364,Z1364⟩,⟨Z2154,(R Z6203 u82 82),Z2154,Z2154⟩,⟨Z3124,(R Z7106 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z703,Z4783,Z703,Z703⟩,⟨Z1500,(R Z5368 u96 96),Z1500,Z1500⟩,⟨Z2380,(R (R Z6682 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u63 Z3273 63),(R Z7220 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4937 u76 76) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1812 u100 100),(R Z5607 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6847 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3620,(R Z7361 u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R Z7469 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z989 24),(R Z4984 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1873 38),(R Z5699 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2664,(R Z6888 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z244 u70 70),Z3877,(R (R Z7680 u44 44) u108 108),(R Z244 u70 70)⟩,⟨(R u24 Z1202 24),(R Z5124 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u38 Z2044 38),(R Z5870 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4540 u96 96),(R (R Z7789 u44 44) u108 108),(R u15 Z517 15)⟩,⟨Z1399,(R Z5267 u96 96),Z1399,Z1399⟩,⟨Z2235,Z6451,Z2235,Z2235⟩,⟨Z3201,Z7137,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),(R Z4827 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1535,(R (R Z5432 u87 87) u96 96),Z1535,Z1535⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨Z3433,(R Z7245 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7596 u122 122),(R u1 Z37 1)⟩,⟨Z1058,(R (R Z5010 u76 76) u96 96),Z1058,Z1058⟩,⟨(R u38 Z1928 38),(R Z5736 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2719 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4078 u76 76) u96 96),(R (R Z7707 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),(R Z5153 u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2089,(R (R Z6035 u70 70) u82 82),Z2089,Z2089⟩,⟨(R u127 Z3045 127),(R (R Z7033 u70 70) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4712 u120 120),(R (R Z7823 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1429,Z5309,Z1429,Z1429⟩,⟨Z2342,(R (R Z6551 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4886 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5466 u87 87) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6755 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R Z7265 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R Z7632 u122 122),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),(R Z5050 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z1944 38),(R (R Z5765 u100 100) u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2773 38),(R Z6960 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4242 u120 120),(R Z7740 u122 122),(R Z404 u88 88)⟩,⟨(R u26 Z1306 26),(R Z5193 u87 87),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2131,(R (R Z6151 u44 44) u108 108),Z2131,Z2131⟩,⟨(R Z3094 u44 44),Z7062,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4765 u120 120),(R (R (R Z7845 u44 44) u108 108) u122 122),(R u79 Z660 79)⟩,⟨Z1481,(R Z5341 u96 96),Z1481,Z1481⟩,⟨Z2360,(R (R Z6612 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z7189 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5500 u87 87) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R Z6817 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,(R (R Z7291 u82 82) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z173,Z3832,Z7657,Z173⟩,⟨(R u24 Z1185 24),Z5072,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2024,(R Z5825 u120 120),Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R (R (R Z6987 u44 44) u70 70) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,(R Z4354 u87 87),(R (R Z7759 u44 44) u108 108),Z459⟩,⟨Z1371,(R Z5221 u87 87),Z1371,Z1371⟩,⟨(R Z2162 u44 44),(R Z6219 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,Z4793,Z713,Z713⟩,⟨(R u26 Z1506 26),(R Z5372 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2387,(R (R (R Z6687 u44 44) u108 108) u122 122),Z2387,Z2387⟩,⟨(R u127 Z3296 127),(R (R Z7226 u82 82) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z973,(R Z4945 u76 76),Z973,Z973⟩,⟨Z1817,(R Z5616 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2609 49),Z6860,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3639,(R Z7376 u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R (R Z7573 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1006,(R Z4990 u76 76),Z1006,Z1006⟩,⟨Z1897,(R (R Z5710 u96 96) u100 100),Z1897,Z1897⟩,⟨Z2670,(R Z6892 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u38 Z263 38),Z3881,(R Z7686 u122 122),(R u38 Z263 38)⟩,⟨(R u26 Z1236 26),Z5137,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2048,Z5970,Z2048,Z2048⟩,⟨(R Z2961 u122 122),(R (R Z7015 u70 70) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4544 u96 96) u120 120),(R Z7796 u122 122),(R u79 Z550 79)⟩,⟨Z1403,(R Z5273 u100 100),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6466,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3212,(R Z7144 u122 122),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z747 79),(R Z4846 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5444 u87 87) u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2478,Z6737,Z2478,Z2478⟩,⟨Z3439,(R Z7249 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7610,(R u1 Z42 1)⟩,⟨(R Z1072 u87 87),(R (R Z5017 u76 76) u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u38 Z1932 38),(R Z5741 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2733 113),(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4116 u76 76),Z7715,(R u24 Z359 24)⟩,⟨(R u26 Z1294 26),Z5173,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2105,(R Z6070 u70 70),Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R Z7038 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4734 u76 76),Z7827,(R u15 Z620 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5314 u87 87),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2347,Z6563,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z7168,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4899,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5471 u87 87) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6761 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7640,(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5054 u76 76) u120 120),Z1095,Z1095⟩,⟨Z1977,(R Z5773 u100 100),Z1977,Z1977⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6969 u70 70),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4269 u96 96),Z7744,(R u1 Z415 1)⟩,⟨(R u26 Z1311 26),(R Z5205 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2136,(R Z6182 u82 82),Z2136,Z2136⟩,⟨Z3106,(R Z7081 u122 122),Z3106,Z3106⟩⟩,⟨⟨Z690,(R Z4769 u87 87),(R Z7850 u122 122),Z690⟩,⟨Z1491,Z5351,Z1491,Z1491⟩,⟨Z2364,(R (R Z6655 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z940,(R (R Z4927 u76 76) u100 100),Z940,Z940⟩,⟨Z1770,(R (R Z5506 u87 87) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z6826,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3601,Z7333,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3859,(R (R Z7662 u44 44) u108 108),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1189 24),Z5081,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2029,(R Z5840 u120 120),Z2029,Z2029⟩,⟨(R u24 Z2872 24),(R Z6994 u70 70),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4426 u96 96),Z7764,(R u26 Z473 26)⟩,⟨Z1382,Z5245,Z1382,Z1382⟩,⟨Z2180,(R (R Z6274 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z720,Z4798,Z720,Z720⟩,⟨(R u26 Z1511 26),(R Z5381 u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2396 u102 102),(R Z6712 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3319,(R Z7230 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z977 24),(R Z4950 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1824,(R Z5650 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2622 113),(R Z6868 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3647,(R (R Z7389 u44 44) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7581,(R u65 Z28 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5001 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1918 u102 102),(R (R (R Z5714 u96 96) u100 100) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6897 u70 70),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z300,(R Z3992 u87 87),Z7690,Z300⟩,⟨Z1277,(R Z5142 u96 96),Z1277,Z1277⟩,⟨Z2065,Z5998,Z2065,Z2065⟩,⟨(R u26 Z2984 26),(R Z7019 u70 70),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4552 u96 96),(R (R Z7808 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R u26 Z1407 26),(R Z5289 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2318,Z6478,Z2318,Z2318⟩,⟨Z3219,(R (R Z7153 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z751 79),(R Z4854 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5456 u87 87) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2500,Z6745,Z2500,Z2500⟩,⟨Z3456,(R Z7255 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7623 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u24 Z1079 24),(R Z5032 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z1936 38),(R Z5745 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2744 113),(R (R (R Z6916 u70 70) u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4146 u96 96),(R (R Z7724 u44 44) u108 108),(R u24 Z372 24)⟩,⟨(R u26 Z1298 26),Z5183,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2110,(R (R (R Z6083 u44 44) u70 70) u108 108),Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R Z7043 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4741 u76 76) u100 100),(R Z7831 u122 122),(R u79 Z645 79)⟩,⟨Z1452,(R Z5319 u87 87),Z1452,Z1452⟩,⟨Z2352,(R (R Z6582 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7173 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4905 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z5488 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7277 u82 82) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z7645,Z141⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5062 u96 96),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2002,(R (R Z5783 u100 100) u120 120),Z2002,Z2002⟩,⟨(R Z2804 u102 102),(R Z6975 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4301 u120 120),Z7750,(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5211 u87 87) u96 96),Z1343,Z1343⟩,⟨Z2144,(R Z6194 u82 82),Z2144,Z2144⟩,⟨(R (R Z3120 u108 108) u122 122),Z7098,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z694,Z4777,Z694,Z694⟩,⟨Z1495,(R (R Z5363 u96 96) u100 100),Z1495,Z1495⟩,⟨(R u38 Z2368 38),(R (R Z6676 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3269 63),(R Z7216 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z964 u87 87),(R Z4932 u76 76),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1786,(R Z5601 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2551 49),(R Z6838 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R Z7342 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R (R Z7668 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z1193 24),(R (R Z5092 u87 87) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u38 Z2033 38),Z5849,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2880,(R Z6998 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z503,(R Z4502 u120 120),(R Z7768 u122 122),Z503⟩,⟨Z1390,(R (R Z5258 u96 96) u100 100),Z1390,Z1390⟩,⟨(R Z2187 u122 122),Z6311,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3166 127),Z7129,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4803 u87 87) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,(R Z5400 u120 120),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6718 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R Z7235 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4959 u76 76) u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1831,(R Z5659 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3656,(R Z7433 u122 122),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,Z7451,(R u1 Z9 1)⟩,⟨Z986,(R (R Z4965 u76 76) u87 87),Z986,Z986⟩,⟨(R Z1843 u44 44),(R Z5670 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,(R Z6883 u122 122),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R (R Z7673 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u24 Z1199 24),(R Z5101 u87 87),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u38 Z2041 38),Z5865,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2927 49),(R (R Z7008 u70 70) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4528 u96 96),(R Z7781 u122 122),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),(R Z5264 u96 96),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2229,(R (R Z6432 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3198,Z7134,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4810 u87 87) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1520,Z5414,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6729 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z7241 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7590,(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5007 u76 76) u96 96),Z1046,Z1046⟩,⟨(R u38 Z1925 38),(R Z5730 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2700,(R (R Z6904 u70 70) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),(R Z4040 u120 120),Z7698,(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R Z5147 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6014,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3024 63),(R (R (R Z7029 u44 44) u70 70) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4678,(R Z7814 u122 122),(R Z587 u44 44)⟩,⟨Z1412,(R Z5304 u120 120),Z1412,Z1412⟩,⟨Z2329,Z6535,Z2329,Z2329⟩,⟨Z3227,Z7159,Z3227,Z3227⟩⟩,⟨⟨Z758,(R Z4864 u100 100),Z758,Z758⟩,⟨(R u24 Z1617 24),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2505 u108 108),(R Z6751 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3467,(R Z7262 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7628,(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),(R (R Z5044 u76 76) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z1941 38),(R (R Z5751 u96 96) u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2767 38),(R Z6943 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4210 u96 96),(R Z7732 u122 122),(R Z401 u70 70)⟩,⟨(R u26 Z1303 26),(R Z5190 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2125,Z6130,Z2125,Z2125⟩,⟨Z3086,(R Z7051 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4751,(R Z7841 u122 122),(R u79 Z657 79)⟩,⟨Z1478,(R (R Z5324 u87 87) u120 120),Z1478,Z1478⟩,⟨(R u38 Z2357 38),Z6596,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3255 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4917 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1758,(R Z5493 u87 87),Z1758,Z1758⟩,⟨(R u113 Z2536 113),Z6812,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3566,(R Z7287 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z162,Z3829,(R Z7651 u122 122),Z162⟩,⟨Z1155,Z5069,Z1155,Z1155⟩,⟨Z2009,(R Z5788 u100 100),Z2009,Z2009⟩,⟨(R u63 Z2814 63),(R (R Z6981 u70 70) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4328 u87 87) u96 96),Z7755,(R u65 Z450 65)⟩,⟨Z1366,(R Z5218 u87 87),Z1366,Z1366⟩,⟨Z2155,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z7107,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,(R Z4784 u87 87),Z704,Z704⟩,⟨(R u26 Z1501 26),(R Z5369 u96 96),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2381,(R (R Z6683 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u63 Z3274 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z970,(R Z4939 u76 76),Z970,Z970⟩,⟨(R Z1813 u100 100),(R Z5611 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,(R (R Z6851 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3632,Z7363,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R (R Z7482 u44 44) u108 108) u122 122),(R u65 Z21 65)⟩,⟨Z990,(R Z4987 u76 76),Z990,Z990⟩,⟨(R u38 Z1879 38),(R Z5702 u120 120),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2665,(R Z6889 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u38 Z251 38),Z3878,(R (R (R Z7681 u44 44) u108 108) u122 122),(R u38 Z251 38)⟩,⟨(R u24 Z1203 24),(R Z5127 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u38 Z2045 38),Z5871,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2955 113),(R Z7012 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4541 u96 96) u120 120),(R (R (R Z7790 u44 44) u108 108) u122 122),(R u15 Z518 15)⟩,⟨Z1400,(R Z5269 u100 100),Z1400,Z1400⟩,⟨(R Z2236 u108 108),Z6455,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3202,(R (R Z7140 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z744 79),(R Z4835 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1536,(R (R Z5433 u87 87) u100 100),Z1536,Z1536⟩,⟨(R Z2475 u44 44),Z6733,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3434,(R Z7246 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R (R Z7600 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1059,(R (R Z5011 u76 76) u96 96),Z1059,Z1059⟩,⟨(R u38 Z1929 38),(R Z5737 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2727 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4080 u76 76) u96 96),Z7710,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),(R (R Z5154 u100 100) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2090,(R Z6042 u70 70),Z2090,Z2090⟩,⟨(R u127 Z3049 127),(R Z7034 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4722 u120 120),(R (R Z7824 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5310 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2343,(R (R Z6552 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4891 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5468 u87 87) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6756 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z7633,(R u65 Z118 65)⟩,⟨(R u24 Z1091 24),(R (R Z5051 u76 76) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z1945 38),(R Z5770 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2775,(R (R (R Z6966 u44 44) u70 70) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4244 u120 120),Z7741,(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1307 26),Z5195,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2133,(R (R Z6152 u44 44) u108 108),Z2133,Z2133⟩,⟨(R Z3095 u44 44),(R Z7067 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z671,Z4766,(R (R Z7846 u44 44) u108 108),Z671⟩,⟨Z1482,Z5346,Z1482,Z1482⟩,⟨Z2361,Z6622,Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z7190 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4922 u76 76) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),(R (R Z5503 u87 87) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2541,Z6819,Z2541,Z2541⟩,⟨Z3589,(R (R Z7292 u82 82) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z179,Z3848,Z7658,Z179⟩,⟨(R u24 Z1186 24),(R Z5073 u87 87),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2025,(R Z5832 u120 120),Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R Z6990 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4358 u87 87) u120 120),(R (R Z7760 u44 44) u108 108),(R u26 Z465 26)⟩,⟨Z1375,(R Z5236 u96 96),Z1375,Z1375⟩,⟨Z2167,(R Z6222 u82 82),Z2167,Z2167⟩,⟨(R u127 Z3152 127),Z7115,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z716,Z4794,Z716,Z716⟩,⟨(R u26 Z1507 26),(R Z5378 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2390,(R (R (R Z6688 u44 44) u108 108) u122 122),Z2390,Z2390⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7227 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z974,(R Z4947 u76 76),Z974,Z974⟩,⟨Z1819,(R Z5635 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2610 49),Z6861,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,(R (R Z7378 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7577 u122 122),(R u65 Z25 65)⟩,⟨Z1016,(R (R Z4991 u76 76) u96 96),Z1016,Z1016⟩,⟨Z1911,(R (R Z5711 u96 96) u100 100),Z1911,Z1911⟩,⟨Z2671,(R Z6893 u70 70),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z265 38),Z3885,(R Z7687 u122 122),(R u38 Z265 38)⟩,⟨Z1261,(R (R Z5138 u96 96) u100 100),Z1261,Z1261⟩,⟨Z2049,Z5978,Z2049,Z2049⟩,⟨Z2977,(R Z7016 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),(R Z4546 u96 96),(R (R Z7798 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1404,(R (R Z5274 u100 100) u120 120),Z1404,Z1404⟩,⟨Z2241,(R (R Z6474 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3213,(R (R Z7147 u44 44) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4849 u96 96) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5447 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),Z6738,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3451,(R Z7250 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R (R Z7613 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z5018 u76 76) u100 100) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z1933 38),(R Z5742 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4121,Z7716,(R u24 Z365 24)⟩,⟨(R u26 Z1295 26),Z5174,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2107,(R Z6071 u70 70),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z7040 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4736 u76 76) u87 87),Z7828,(R u15 Z621 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5315 u87 87),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2348,(R Z6566 u122 122),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z7169 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4901 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5472 u87 87) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6762 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3506,(R Z7274 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7642 u122 122),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z5055 u76 76) u120 120),Z1111,Z1111⟩,⟨Z1978,(R Z5775 u100 100),Z1978,Z1978⟩,⟨(R Z2801 u120 120),(R Z6971 u70 70),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4270 u96 96),Z7746,(R u1 Z426 1)⟩,⟨(R u26 Z1312 26),Z5206,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2141,(R Z6186 u82 82),Z2141,Z2141⟩,⟨Z3115,Z7095,Z3115,Z3115⟩⟩,⟨⟨Z691,Z4771,(R Z7851 u122 122),Z691⟩,⟨Z1492,(R Z5352 u96 96),Z1492,Z1492⟩,⟨(R u38 Z2365 38),Z6660,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3266 63),(R Z7199 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z941,(R Z4929 u76 76),Z941,Z941⟩,⟨Z1771,(R (R Z5507 u87 87) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2545 49),Z6827,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,Z7336,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3860,Z7663,(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1190 24),(R Z5085 u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R u24 Z2875 24),(R Z6995 u70 70),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4428 u96 96),(R Z7765 u122 122),(R u26 Z475 26)⟩,⟨Z1383,Z5246,Z1383,Z1383⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6276 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),Z7126,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4800 u87 87),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u26 Z1512 26),Z5393,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2398 u102 102),(R Z6713 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,(R Z7231 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z978,(R Z4951 u76 76),Z978,Z978⟩,⟨Z1825,(R Z5651 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2623 113),(R Z6873 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3651,Z7411,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,(R (R Z7583 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5002 u76 76) u96 96) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1919 u102 102),(R (R Z5715 u96 96) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2695 u120 120),(R Z6899 u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4006 u96 96),(R (R Z7692 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1280,(R Z5143 u96 96),Z1280,Z1280⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6002,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2986,(R Z7020 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R Z562 u76 76),(R Z4561 u100 100),(R (R Z7809 u44 44) u108 108),(R Z562 u76 76)⟩,⟨(R u26 Z1408 26),(R Z5295 u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2319,Z6486,Z2319,Z2319⟩,⟨Z3223,Z7154,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z753 79),(R Z4855 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5457 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u108 108),Z6746,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3458,(R (R Z7256 u82 82) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3759,(R (R Z7624 u44 44) u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨(R u24 Z1080 24),(R (R Z5033 u76 76) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z1937 38),(R (R Z5747 u96 96) u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2745 113),(R (R (R Z6927 u44 44) u70 70) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z375,(R Z4148 u96 96),(R (R Z7725 u44 44) u108 108),Z375⟩,⟨(R u26 Z1299 26),Z5186,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2112,(R (R (R Z6084 u44 44) u70 70) u108 108),Z2112,Z2112⟩,⟨Z3068,(R Z7044 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4744 u76 76),(R (R Z7833 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1468,(R Z5320 u87 87),Z1468,Z1468⟩,⟨(R u38 Z2353 38),(R (R Z6584 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3251 127),(R Z7176 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4906 u76 76) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1723 38),(R Z5489 u87 87),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2532 113),Z6776,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z152,Z3813,(R (R Z7647 u44 44) u108 108),Z152⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z5063 u100 100),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2003,(R Z5784 u100 100),Z2003,Z2003⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R (R Z6977 u44 44) u70 70) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4302 u120 120),Z7751,(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5212 u87 87) u100 100),Z1355,Z1355⟩,⟨Z2145,(R Z6195 u82 82),Z2145,Z2145⟩,⟨(R (R Z3121 u108 108) u122 122),Z7100,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z695,Z4779,Z695,Z695⟩,⟨Z1496,(R Z5365 u96 96),Z1496,Z1496⟩,⟨Z2375,(R (R Z6678 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u63 Z3270 63),(R Z7217 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z965 u87 87),(R (R Z4934 u76 76) u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1788,(R Z5604 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2568 113),Z6840,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3617,Z7355,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,Z7669,(R u1 Z201 1)⟩,⟨(R u24 Z1195 24),(R Z5095 u87 87),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2035,(R Z5850 u120 120),Z2035,Z2035⟩,⟨Z2912,(R Z6999 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4513 u96 96) u100 100),(R (R Z7771 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R Z5260 u96 96),Z1392,Z1392⟩,⟨(R (R Z2188 u108 108) u122 122),Z6402,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3175,Z7130,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),(R Z4806 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,Z5401,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6720 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R Z7236 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4961 u76 76) u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1834,(R (R Z5660 u96 96) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2634 113),(R (R (R Z6877 u44 44) u108 108) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3658,(R (R Z7439 u44 44) u108 108),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7459,(R u1 Z18 1)⟩,⟨(R u24 Z987 24),(R (R Z4980 u76 76) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1844 u44 44),(R Z5671 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2655,(R (R Z6884 u70 70) u82 82),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R (R Z7678 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1200 24),(R Z5116 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u38 Z2042 38),(R Z5866 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2932 49),(R Z7009 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,(R Z4532 u96 96),(R (R Z7787 u44 44) u108 108),Z512⟩,⟨(R u26 Z1397 26),(R (R Z5265 u96 96) u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,⟨Z3199,Z7135,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),(R Z4811 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1524,(R Z5415 u120 120),Z1524,Z1524⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6730 u70 70) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R (R Z7592 u44 44) u108 108),Z35⟩,⟨Z1048,(R (R Z5008 u76 76) u96 96),Z1048,Z1048⟩,⟨(R u38 Z1926 38),(R Z5734 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2706 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4062 u76 76) u87 87),(R (R Z7700 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1287,(R Z5150 u100 100),Z1287,Z1287⟩,⟨Z2083,(R Z6031 u70 70),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7030 u44 44) u70 70) u108 108) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4684 u120 120),(R Z7817 u122 122),(R Z588 u44 44)⟩,⟨Z1413,Z5306,Z1413,Z1413⟩,⟨Z2330,Z6539,Z2330,Z2330⟩,⟨(R Z3228 u122 122),Z7160,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4865 u100 100) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,(R (R Z5462 u87 87) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R Z6752 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7263 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R Z7629 u122 122),(R u65 Z115 65)⟩,⟨(R u24 Z1088 24),(R Z5047 u76 76),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z1942 38),(R Z5752 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2768,(R Z6944 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4211 u96 96),Z7733,(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1304 26),(R Z5191 u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2128,Z6144,Z2128,Z2128⟩,⟨(R Z3092 u44 44),(R (R Z7052 u82 82) u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4753 u87 87),(R (R Z7843 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1479,(R Z5325 u87 87),Z1479,Z1479⟩,⟨Z2358,(R Z6598 u122 122),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7185 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4918 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5496 u87 87) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,(R (R Z7289 u82 82) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z7653,Z164⟩,⟨(R u24 Z1183 24),(R Z5070 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2010,(R Z5820 u120 120),Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R Z6982 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4332 u87 87) u100 100),Z7756,(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5219 u87 87) u120 120),Z1369,Z1369⟩,⟨Z2156,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z707,(R Z4788 u96 96),Z707,Z707⟩,⟨Z1502,(R (R Z5370 u96 96) u120 120),Z1502,Z1502⟩,⟨Z2384,(R (R Z6684 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z7223 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4941 u76 76) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1814 u100 100),(R Z5613 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6855 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3633,(R (R Z7365 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7567,(R u65 Z22 65)⟩,⟨Z1004,(R (R Z4988 u76 76) u120 120),Z1004,Z1004⟩,⟨(R u38 Z1880 38),(R Z5705 u120 120),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2666,(R Z6890 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u38 Z256 38),Z3879,Z7683,(R u38 Z256 38)⟩,⟨(R u24 Z1208 24),(R Z5128 u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u38 Z2046 38),(R Z5872 u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2956 113),(R Z7013 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4542 u96 96) u120 120),Z7792,(R u15 Z519 15)⟩,⟨Z1401,(R Z5271 u100 100),Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z6458,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3203,Z7142,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1546,(R (R Z5440 u87 87) u120 120),Z1546,Z1546⟩,⟨(R Z2476 u44 44),Z6735,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3436,(R (R Z7247 u82 82) u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7604 u122 122),(R u1 Z39 1)⟩,⟨(R Z1070 u87 87),(R (R Z5013 u76 76) u100 100),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u38 Z1930 38),(R Z5739 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2731 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z353,(R (R Z4110 u76 76) u120 120),(R Z7711 u122 122),Z353⟩,⟨(R u26 Z1292 26),(R Z5155 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2096,(R Z6050 u70 70),Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R (R Z7035 u70 70) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R Z4724 u120 120),(R (R Z7825 u44 44) u108 108),Z618⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5311 u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2344,Z6558,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4895 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5469 u87 87) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6757 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,(R Z7270 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7636,(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),(R Z5052 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z1946 38),(R (R Z5771 u100 100) u120 120),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2788,(R Z6967 u70 70),Z2788,Z2788⟩⟩,⟨⟨Z406,(R Z4254 u87 87),Z7742,Z406⟩,⟨(R u26 Z1308 26),(R Z5197 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2134,Z6164,Z2134,Z2134⟩,⟨(R Z3096 u44 44),Z7069,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z688,Z4767,(R (R (R Z7847 u44 44) u108 108) u122 122),Z688⟩,⟨Z1483,(R Z5349 u120 120),Z1483,Z1483⟩,⟨(R u38 Z2362 38),(R (R Z6635 u44 44) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3263 127),(R Z7193 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z887,(R Z4924 u76 76),Z887,Z887⟩,⟨(R Z1763 u102 102),(R Z5504 u87 87),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2542 49),Z6820,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3593,(R (R Z7302 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3854,(R Z7659 u122 122),(R Z188 u76 76)⟩,⟨(R u24 Z1187 24),(R Z5077 u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2027,Z5833,Z2027,Z2027⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6991 u70 70) u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4360 u87 87) u120 120),(R (R Z7761 u44 44) u108 108),(R u26 Z471 26)⟩,⟨Z1376,Z5239,Z1376,Z1376⟩,⟨Z2169,(R Z6226 u82 82),Z2169,Z2169⟩,⟨(R u127 Z3153 127),(R Z7117 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4795,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1509,(R (R Z5379 u100 100) u120 120),Z1509,Z1509⟩,⟨Z2393,(R Z6706 u122 122),Z2393,Z2393⟩,⟨Z3317,(R Z7228 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u24 Z975 24),(R Z4948 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1821,(R Z5647 u120 120),Z1821,Z1821⟩,⟨Z2619,(R Z6862 u122 122),Z2619,Z2619⟩,⟨Z3642,Z7380,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,Z7578,(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4992 u76 76) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1912,(R (R Z5712 u96 96) u100 100),Z1912,Z1912⟩,⟨Z2682,(R Z6895 u70 70),Z2682,Z2682⟩⟩,⟨⟨(R u38 Z267 38),(R Z3930 u96 96),Z7688,(R u38 Z267 38)⟩,⟨Z1273,(R Z5140 u96 96),Z1273,Z1273⟩,⟨Z2050,Z5986,Z2050,Z2050⟩,⟨(R u26 Z2978 26),(R (R (R Z7017 u44 44) u70 70) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4548 u96 96),Z7799,(R u79 Z555 79)⟩,⟨(R u26 Z1405 26),(R Z5276 u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2295,(R (R Z6475 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3217,Z7150,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z749 79),(R Z4852 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5451 u87 87) u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2494,Z6739,Z2494,Z2494⟩,⟨Z3452,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7617 u122 122),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5019 u76 76) u100 100),Z1076,Z1076⟩,⟨(R u38 Z1934 38),(R Z5743 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2739 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z4123,(R Z7717 u122 122),Z366⟩,⟨(R u26 Z1296 26),(R Z5175 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2108,(R Z6076 u70 70),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z7041 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4738 u76 76),(R Z7829 u122 122),(R u15 Z622 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5316 u87 87) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2350 38),Z6570,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3248 127),(R Z7171 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4902 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6763 u82 82) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R Z7275 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7643,(R u65 Z130 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5058 u87 87),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z1998,(R (R Z5776 u100 100) u120 120),Z1998,Z1998⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6972 u70 70),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4271 u96 96),Z7748,(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R Z5209 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2142,(R Z6187 u82 82),Z2142,Z2142⟩,⟨(R (R Z3118 u108 108) u122 122),Z7096,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z692,(R Z4773 u96 96),(R Z7852 u122 122),Z692⟩,⟨Z1493,(R Z5360 u120 120),Z1493,Z1493⟩,⟨(R u38 Z2366 38),Z6668,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3267 63),(R (R Z7201 u82 82) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z951,(R Z4930 u76 76),Z951,Z951⟩,⟨Z1772,(R Z5508 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2549 49),(R Z6828 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,(R (R Z7338 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3861,Z7665,(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1191 24),Z5087,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u38 Z2031 38),(R Z5844 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u24 Z2877 24),(R (R (R Z6996 u44 44) u70 70) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4470 u96 96),Z7766,(R u26 Z478 26)⟩,⟨Z1388,(R Z5247 u96 96),Z1388,Z1388⟩,⟨(R (R Z2185 u108 108) u122 122),Z6298,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R Z7127 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4801 u87 87),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u26 Z1513 26),(R Z5394 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2399 u102 102),(R (R Z6714 u70 70) u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3324,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z979,(R (R (R Z4955 u76 76) u87 87) u96 96),Z979,Z979⟩,⟨Z1828,(R (R Z5653 u96 96) u100 100),Z1828,Z1828⟩,⟨(R u113 Z2624 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3652,(R Z7422 u122 122),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3706,Z7584,(R u65 Z30 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5004 u76 76) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R (R Z5716 u96 96) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6900 u70 70) u122 122),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4007 u96 96),Z7694,(R u15 Z315 15)⟩,⟨(R Z1282 u90 90),(R Z5144 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6006,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3018,(R (R Z7026 u70 70) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z573,(R (R Z4578 u100 100) u120 120),(R (R Z7810 u44 44) u108 108),Z573⟩,⟨(R u26 Z1409 26),Z5297,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2326,(R (R Z6516 u44 44) u108 108),Z2326,Z2326⟩,⟨(R Z3224 u122 122),Z7156,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4856 u96 96) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5458 u87 87) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u108 108),(R Z6747 u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3460,(R Z7257 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z7625 u44 44) u108 108),Z88⟩,⟨Z1082,(R Z5038 u76 76),Z1082,Z1082⟩,⟨(R u38 Z1938 38),(R Z5748 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2753,(R Z6937 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z386,(R Z4194 u87 87),(R (R (R Z7726 u44 44) u108 108) u122 122),Z386⟩,⟨(R u26 Z1300 26),(R Z5187 u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2113,(R Z6094 u70 70),Z2113,Z2113⟩,⟨Z3071,(R Z7045 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4747 u76 76),(R (R Z7835 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1469,(R Z5321 u87 87),Z1469,Z1469⟩,⟨Z2354,Z6588,Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z7177 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4910 u76 76) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1724 38),(R Z5490 u87 87),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2533 113),(R Z6778 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z156,Z3826,Z7648,Z156⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5066,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2004,(R Z5785 u100 100),Z2004,Z2004⟩,⟨Z2806,(R Z6978 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),(R Z4303 u120 120),Z7752,(R u65 Z446 65)⟩,⟨Z1356,(R Z5214 u87 87),Z1356,Z1356⟩,⟨Z2146,(R Z6198 u82 82),Z2146,Z2146⟩,⟨(R Z3122 u108 108),(R (R Z7102 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z696,Z4780,Z696,Z696⟩,⟨Z1497,(R Z5366 u96 96),Z1497,Z1497⟩,⟨Z2377,(R (R Z6679 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R Z7218 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z966 u87 87),(R Z4935 u76 76),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1789,(R (R Z5605 u96 96) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2570 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3618,Z7356,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3866,Z7670,(R u1 Z213 1)⟩,⟨(R u24 Z1196 24),(R Z5098 u87 87),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2036,(R Z5851 u120 120),Z2036,Z2036⟩,⟨(R u49 Z2917 49),(R (R Z7000 u70 70) u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4514 u96 96) u100 100),Z7772,(R (R Z508 u76 76) u90 90)⟩,⟨Z1393,(R Z5261 u96 96),Z1393,Z1393⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3177,Z7131,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R Z4807 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1517 26),(R Z5405 u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R (R Z7237 u82 82) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4962 u76 76) u87 87),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1837,(R Z5661 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2635 113),(R Z6880 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,Z7444,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R Z7463 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z988 24),(R (R Z4981 u76 76) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1871,(R Z5690 u120 120),Z1871,Z1871⟩,⟨Z2658,(R Z6886 u70 70),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R (R Z7679 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z1201 24),(R Z5117 u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u38 Z2043 38),(R Z5869 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2952 113),(R Z7010 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4536 u96 96),(R (R Z7788 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u26 Z1398 26),(R Z5266 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2231,Z6442,Z2231,Z2231⟩,⟨Z3200,(R Z7136 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R Z4812 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1534,(R Z5416 u120 120),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6731 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7244 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7595,(R u1 Z36 1)⟩,⟨Z1057,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1057,Z1057⟩,⟨(R u38 Z1927 38),(R (R Z5735 u96 96) u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2707 49),(R (R Z6906 u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4070 u76 76),Z7702,(R u79 Z335 79)⟩,⟨(R u26 Z1289 26),(R Z5152 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2084,(R (R Z6034 u70 70) u82 82),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7032 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4710 u120 120),Z7821,(R Z589 u44 44)⟩,⟨Z1414,(R Z5307 u120 120),Z1414,Z1414⟩,⟨Z2340,(R (R Z6550 u44 44) u108 108),Z2340,Z2340⟩,⟨(R Z3229 u122 122),(R Z7162 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4866 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1659,(R (R Z5463 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2510 49),(R Z6754 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R Z7264 u82 82) u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7630,(R u65 Z116 65)⟩,⟨(R u24 Z1089 24),(R (R Z5048 u76 76) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z1943 38),(R Z5764 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2769 38),(R Z6959 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4212 u96 96),(R (R Z7736 u44 44) u108 108),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1305 26),Z5192,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2130,(R (R Z6150 u44 44) u108 108),Z2130,Z2130⟩,⟨Z3093,Z7058,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),(R Z4757 u96 96),(R (R Z7844 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1480,(R Z5326 u87 87),Z1480,Z1480⟩,⟨(R u38 Z2359 38),(R (R Z6611 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3259 127),(R Z7186 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5499 u87 87),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6816,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,(R Z7290 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z165,Z3831,(R (R Z7655 u44 44) u108 108),Z165⟩,⟨(R u24 Z1184 24),Z5071,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2015,Z5821,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6984 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,(R Z4350 u87 87),(R Z7758 u122 122),Z455⟩,⟨Z1370,(R Z5220 u87 87),Z1370,Z1370⟩,⟨(R Z2159 u44 44),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3140 63),Z7111,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z709,(R Z4789 u100 100),Z709,Z709⟩,⟨Z1503,(R Z5371 u96 96),Z1503,Z1503⟩,⟨Z2386,(R (R (R Z6686 u44 44) u108 108) u122 122),Z2386,Z2386⟩,⟨(R u127 Z3293 127),(R Z7225 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z972,(R Z4944 u76 76),Z972,Z972⟩,⟨(R Z1815 u100 100),(R Z5615 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6858 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,(R (R Z7372 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,Z7571,(R u65 Z23 65)⟩,⟨Z1005,(R Z4989 u76 76),Z1005,Z1005⟩,⟨Z1885,(R (R Z5709 u96 96) u100 100),Z1885,Z1885⟩,⟨Z2667,(R Z6891 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u38 Z262 38),Z3880,Z7685,(R u38 Z262 38)⟩,⟨Z1235,(R Z5135 u120 120),Z1235,Z1235⟩,⟨Z2047,(R Z5962 u82 82),Z2047,Z2047⟩,⟨(R u113 Z2958 113),(R Z7014 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4543 u96 96) u120 120),(R Z7795 u122 122),(R u15 Z531 15)⟩,⟨Z1402,(R Z5272 u100 100),Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z6462,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z746 79),(R Z4838 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5443 u87 87) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6736,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,(R Z7248 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7607 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z1071 u87 87),(R (R Z5015 u76 76) u100 100),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u38 Z1931 38),(R (R Z5740 u96 96) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2732 113),(R (R Z6910 u70 70) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4112 u76 76) u120 120),(R (R Z7713 u44 44) u108 108),(R u24 Z356 24)⟩,⟨(R u26 Z1293 26),(R Z5156 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2104,(R Z6054 u70 70),Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R Z7036 u70 70) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4733 u76 76),(R (R (R Z7826 u44 44) u108 108) u122 122),(R u15 Z619 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5312,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2345,Z6561,Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4898 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5470 u87 87) u100 100) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R (R Z7271 u82 82) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R (R Z7638 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1093,(R Z5053 u76 76),Z1093,Z1093⟩,⟨(R u38 Z1948 38),(R Z5772 u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2797,(R Z6968 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),Z4266,(R (R Z7743 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R u26 Z1310 26),Z5204,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2135,(R Z6175 u82 82),Z2135,Z2135⟩,⟨(R Z3097 u44 44),Z7080,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z689,Z4768,(R (R (R Z7848 u44 44) u108 108) u122 122),Z689⟩,⟨Z1490,Z5350,Z1490,Z1490⟩,⟨(R u38 Z2363 38),Z6648,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3264,(R Z7195 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z917,(R (R Z4926 u76 76) u96 96),Z917,Z917⟩,⟨Z1765,(R Z5505 u87 87),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3595,Z7320,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3858,Z7660,(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1188 24),(R Z5078 u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2028,(R Z5835 u120 120),Z2028,Z2028⟩,⟨(R u24 Z2866 24),(R Z6993 u70 70),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z472,(R Z4362 u87 87),(R (R (R Z7762 u44 44) u108 108) u122 122),Z472⟩,⟨Z1381,(R Z5244 u120 120),Z1381,Z1381⟩,⟨Z2171,(R (R Z6230 u82 82) u122 122),Z2171,Z2171⟩,⟨(R u127 Z3154 127),Z7121,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4796 u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1510,(R Z5380 u100 100),Z1510,Z1510⟩,⟨(R Z2395 u102 102),(R Z6711 u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,(R Z7229 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4949 u76 76) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1822,Z5648,Z1822,Z1822⟩,⟨(R u113 Z2621 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,(R Z7387 u122 122),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,Z7580,(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4999 u76 76) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1913,(R (R Z5713 u96 96) u100 100),Z1913,Z1913⟩,⟨Z2688,(R (R (R Z6896 u44 44) u70 70) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z268,(R Z3990 u87 87),Z7689,Z268⟩,⟨Z1274,(R Z5141 u96 96),Z1274,Z1274⟩,⟨Z2055,Z5994,Z2055,Z2055⟩,⟨(R u26 Z2981 26),(R Z7018 u70 70),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4550 u96 96),Z7801,(R u79 Z556 79)⟩,⟨(R u26 Z1406 26),Z5288,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2316,(R (R Z6476 u44 44) u108 108),Z2316,Z2316⟩,⟨Z3218,(R Z7151 u122 122),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z750 79),(R Z4853 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2495,(R (R Z6743 u44 44) u108 108),Z2495,Z2495⟩,⟨Z3454,(R Z7254 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7622 u122 122),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),(R (R Z5020 u76 76) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z1935 38),(R (R Z5744 u96 96) u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4130 u87 87),(R (R Z7723 u44 44) u108 108),(R u24 Z369 24)⟩,⟨(R u26 Z1297 26),Z5177,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2109,(R Z6079 u70 70),Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z7042 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4740 u76 76) u96 96),Z7830,(R u15 Z634 15)⟩,⟨Z1447,(R (R Z5317 u87 87) u100 100),Z1447,Z1447⟩,⟨Z2351,Z6574,Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z7172 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4904 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5485 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6767,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z7276 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z7644,Z139⟩,⟨(R (R Z1124 u82 82) u88 88),Z5060,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2001,(R (R Z5780 u100 100) u120 120),Z2001,Z2001⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6974 u70 70),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4272 u96 96),(R (R Z7749 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1341,(R Z5210 u87 87),Z1341,Z1341⟩,⟨Z2143,(R Z6191 u82 82),Z2143,Z2143⟩,⟨(R Z3119 u122 122),Z7097,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z693,(R Z4774 u100 100),Z693,Z693⟩,⟨Z1494,Z5362,Z1494,Z1494⟩,⟨Z2367,(R (R Z6675 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R Z7215 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z952,(R Z4931 u76 76),Z952,Z952⟩,⟨Z1783,(R (R Z5598 u96 96) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3862,(R Z7666 u122 122),Z194⟩,⟨(R u24 Z1192 24),(R (R Z5091 u87 87) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u38 Z2032 38),(R Z5847 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u24 Z2878 24),(R Z6997 u70 70),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z492,(R Z4472 u96 96),(R Z7767 u122 122),Z492⟩,⟨Z1389,(R Z5255 u120 120),Z1389,Z1389⟩,⟨(R (R Z2186 u108 108) u122 122),Z6302,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3165 127),Z7128,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4802 u87 87) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1514,Z5399,Z1514,Z1514⟩,⟨(R Z2400 u102 102),(R Z6716 u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3325,(R Z7234 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z980,(R (R (R Z4956 u76 76) u87 87) u100 100),Z980,Z980⟩,⟨Z1830,(R Z5657 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3654,(R (R Z7429 u44 44) u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7587 u122 122),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5005 u76 76) u96 96),Z1023,Z1023⟩,⟨(R Z1922 u102 102),(R Z5728 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6901 u70 70) u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u96 96),Z7695,(R u15 Z318 15)⟩,⟨(R Z1283 u90 90),(R (R Z5145 u96 96) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6011 u44 44) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u63 Z3019 63),(R (R (R Z7027 u44 44) u70 70) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z579,(R (R Z4580 u100 100) u120 120),(R (R (R Z7811 u44 44) u108 108) u122 122),Z579⟩,⟨(R u26 Z1410 26),(R Z5300 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2327,Z6522,Z2327,Z2327⟩,⟨(R Z3225 u122 122),(R Z7157 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4857 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5459 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),(R Z6748 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3463,(R Z7258 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R (R Z7626 u44 44) u108 108) u122 122),(R u1 Z91 1)⟩,⟨Z1083,(R (R Z5039 u76 76) u120 120),Z1083,Z1083⟩,⟨(R u38 Z1939 38),(R Z5749 u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2756 38),(R Z6939 u70 70),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z397,(R Z4196 u87 87),(R Z7729 u122 122),Z397⟩,⟨(R u26 Z1301 26),Z5188,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2115,(R Z6102 u82 82),Z2115,Z2115⟩,⟨Z3073,(R Z7046 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4748 u76 76) u120 120),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u79 Z648 79)⟩,⟨Z1470,(R Z5322 u87 87),Z1470,Z1470⟩,⟨Z2355,Z6593,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7180 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4911 u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1725 38),(R (R Z5491 u87 87) u120 120),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2534 113),(R Z6792 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3827,Z7649,Z159⟩,⟨(R u24 Z1130 24),Z5067,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2006,(R (R Z5786 u100 100) u120 120),Z2006,Z2006⟩,⟨(R u63 Z2808 63),(R Z6979 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4322 u87 87),(R Z7753 u122 122),(R u65 Z447 65)⟩,⟨Z1362,(R Z5215 u87 87),Z1362,Z1362⟩,⟨Z2153,(R Z6199 u82 82),Z2153,Z2153⟩,⟨(R (R Z3123 u108 108) u122 122),Z7105,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z697,(R Z4781 u120 120),Z697,Z697⟩,⟨Z1499,(R Z5367 u96 96),Z1499,Z1499⟩,⟨Z2378,(R (R Z6680 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z7219 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z967,(R Z4936 u76 76),Z967,Z967⟩,⟨Z1809,(R Z5606 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6846,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,(R (R Z7357 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3868,Z7671,(R u65 Z232 65)⟩,⟨(R u24 Z1197 24),(R (R Z5099 u87 87) u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2038,(R Z5857 u120 120),Z2038,Z2038⟩,⟨(R u49 Z2920 49),(R (R (R Z7004 u44 44) u70 70) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4516 u96 96) u100 100),Z7774,(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,(R Z5262 u96 96),Z1394,Z1394⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,(R (R Z7132 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),(R Z4808 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1518 26),(R Z5409 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6726 u44 44) u70 70) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z7238 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z984,(R (R (R Z4963 u76 76) u87 87) u120 120),Z984,Z984⟩,⟨(R Z1839 u44 44),(R Z5662 u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2636 113),Z6881,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,Z7445,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34725 ok34725)
