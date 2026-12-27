import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 129205167055019) (lf 113258019799064) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 860285396771553322) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 7231970447087142141994) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490069641) (lf 95668451377198) (lf 13490069641) (lf 13490069641)) (node (lf 499765) (lf 8265042163909842763828) (lf 499765) (lf 499765)) (node (lf 53332287348809) (lf 1044956072647655516) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 9003056046445689634876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 117660831416406) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 8855337980866691924032) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 7231871351402665394188) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 129757136912476) (lf 3326211) (lf 3326211))) (node (node (lf 990879889287708812) (lf 900815587817930776) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 57729259987013) (lf 1080977168320561230) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 9002857866071852417044) (lf 16577781959) (lf 16577781959)) (lf 3293511))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 131949449314328) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1062954527366152242) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153054011731837160) (lf 127554758180906) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 100066497888310) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 981883682867068980) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173128) (lf 7748299118475156291592) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727329235005) (lf 8560235113882099269700) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147925139) (lf 864770297587499024) (lf 12147925139) (lf 12147925139)) (node (lf 1564847) (lf 963875881427320896) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 8707664920497642422284) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 9003056061838852423768) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 98964099989528) (lf 1319063) (lf 1319063)) (node (lf 119310502109321) (lf 131949717815408) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 127553281785876) (lf 15638257865) (lf 15638257865)) (lf 3342675))) (node (node (node (lf 13221568645) (lf 113262784528408) (lf 13221568645) (lf 13221568645)) (node (lf 16174817455) (lf 864786791604420654) (lf 16174817455) (lf 16174817455)) (node (lf 48933972254741) (lf 1044942878508122180) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306159701) (lf 115460666966066) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 981891934036115520) (lf 9731956871) (lf 9731956871)) (node (lf 8120705079) (lf 864791192066850870) (lf 8120705079) (lf 8120705079)) (node (lf 121510733439131) (lf 103363220307976) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 120959567364166) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 7379508356586416799760) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734412161093) (lf 109959216529480) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 8117477196528920117260) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 6510092321) (lf 981886979388424216) (lf 6510092321) (lf 6510092321)) (node (lf 99740291179273090748661770) (lf 1062954524547579912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 6936741474914936373286) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 864786796906020910) (lf 13355901063) (lf 13355901063)) (node (lf 133603213615283) (lf 8264961099116549947444) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748119) (lf 14093639762) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 8117477222917199183932) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1224996691971768328) (lf 13087244364) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916399648923) (lf 8855337977568157040698) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767885) (lf 134149546344456) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034785) (lf 9002956974950468698186) (lf 8658034785) (lf 8658034785))) (node (node (lf 12684845205) (lf 864770301345923088) (lf 12684845205) (lf 12684845205)) (node (lf 98530627489893313900199942) (lf 131948912214092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 9003074034455920082956) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 15503581351) (lf 109956800512024) (lf 15503581351) (lf 15503581351)) (node (lf 59928551661581) (lf 1062926485121654796) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957302051044) (lf 9002893904764476096550) (lf 131957302051044) (lf 131957302051044)) (lf 3260777)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1053937981793255562) (lf 131948912214040) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033483997203) (lf 909832139498405930) (lf 50033483997203) (lf 50033483997203)) (node (lf 62129856946281) (lf 7305793452179133595690) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 1080962877555081268) (lf 5033271307) (lf 5033271307)) (node (lf 4094074901) (lf 1008905279020564532) (lf 4094074901) (lf 4094074901)) (node (lf 48934106505241) (lf 1099008064269221996) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943320) (lf 8707755023276515573828) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013756563) (lf 119859854671962) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187765) (lf 105558754033728) (lf 106115557187765) (lf 106115557187765)) (node (lf 12987084341976450695200) (lf 6936741460621285212172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 134156257230956) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853150860) (lf 1008901980485435416) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 57729259986953) (lf 1008926169741606996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7969876226739257507860) (lf 1908841) (lf 1908841)) (lf 3244363))) (node (node (node (lf 1089541) (lf 878307490117713936) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 810743596075876398) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610195) (lf 12617244732) (lf 64327403610195) (lf 64327403610195)) (node (lf 7718199347) (lf 9002956957358282653738) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797105876965343236) (lf 102265520750650) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135801968418983) (lf 1080962874669400116) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 91268592222216) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658288700) (lf 8560262135479863541828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 79170474541072) (lf 5838675991) (lf 5838675991)) (node (lf 17248559293) (lf 1080969472007602240) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 9002857861673805905932) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 1269903) (lf 900819985864507416) (lf 1269903) (lf 1269903)) (node (lf 972888033719779464) (lf 860285394489851912) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 8117513229723985657876) (lf 1925227) (lf 1925227)) (lf 3424599))) (node (node (node (lf 882786900221427845) (lf 119859854393368) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1974417) (lf 95663149383726) (lf 1974417) (lf 1974417)) (node (lf 64327672045589) (lf 909835989198389318) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 134152364916786) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706443) (lf 105564056027200) (lf 13892706443) (lf 13892706443)) (node (lf 8120606745) (lf 100061195894838) (lf 8120606745) (lf 8120606745)) (node (lf 9224371956933029675210) (lf 7748515291257270468616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 7969939304621831503942) (lf 2056439) (lf 2056439))) (node (node (lf 84628054144109948558278664) (lf 7896017190651223769104) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97926681115941660810297348) (lf 981894678251782216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 120955675049996) (lf 7852597349) (lf 7852597349)) (lf 3522863)) (node (node (lf 15100813457) (lf 900825483422728216) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 860285394758287372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722712141) (lf 97867675353126) (lf 62129722712141) (lf 62129722712141)) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 927837191689322542) (lf 13745036271623) (lf 13745036271623)) (node (lf 6863008549520194945170) (lf 8264979113515059462196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 14764728412) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 120958896275516) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520417976457) (lf 1008919579315667022) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816351084699) (lf 102262903504954) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983244) (lf 9002983960264349253640) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8657838145) (lf 8707908148962381332554) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832607387) (lf 900799098633388048) (lf 14832607387) (lf 14832607387)) (node (lf 118211393167559) (lf 117655797940300) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 7969741118750436147220) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 109959216431128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601103884) (lf 860285395295158292) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 111061815083046) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 352269) (lf 1080981565829988376) (lf 352269) (lf 352269)) (node (lf 102157552558725185994768402) (lf 1044940128319766570) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723048) (lf 9002893906963499352106) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476770955) (lf 107214598144054) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460787) (lf 927840484922605620) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332287332377) (lf 7305541231908302716936) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 115461874925636) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 131954482544752) (lf 1220629) (lf 1220629)) (node (lf 105565801365684) (lf 1080969471202000960) (lf 105565801365684) (lf 105565801365684)) (node (lf 1153045214564942040) (lf 7748398199865981878284) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408145) (lf 9002984000946279481426) (lf 3408145) (lf 3408145))) (node (node (lf 221207) (lf 819754091852234776) (lf 221207) (lf 221207)) (node (lf 57730333745161) (lf 123153624596564) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 9002893894868871446548) (lf 66528037642313) (lf 66528037642313)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 107212048400400) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 810743598760230958) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 1062954528037240892) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 8707908131370195288106) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 837769591886659638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034163400) (lf 93467615510536) (lf 15034163400) (lf 15034163400)) (node (lf 1056863) (lf 9003002007648207601732) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 79172890460176) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1008916274136842312) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7969876222341210996748) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 1564823) (lf 1008906378532012056) (lf 1564823) (lf 1564823)) (node (lf 1044953874296242312) (lf 891817738707189768) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 8560262109091584475156) (lf 16040960235) (lf 16040960235)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 13087211544) (lf 4765048839) (lf 4765048839)) (node (lf 11289668611578937106450) (lf 95665565368366) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 102762974726248130400632852) (lf 990900782491205702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 107764756545596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7600842263877932630150) (lf 109964250021960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405189058061565976) (lf 100063611879478) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 9224371956382669815962) (lf 108860778528776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 9003002008747719229510) (lf 2023615) (lf 2023615))) (node (node (lf 1269907) (lf 810727106085814288) (lf 1269907) (lf 1269907)) (node (lf 109964384813188) (lf 1080973869785677896) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315693637) (lf 7969939272735994298380) (lf 7315693637) (lf 7315693637)) (lf 3326259)) (node (node (lf 1466531) (lf 963875879145439256) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 909832137485139980) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742797) (lf 7748479278952925855782) (lf 7315742797) (lf 7315742797)) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 963877534318641198) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273685835922) (lf 7379562419573154644020) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 15839256684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 8707809062073997606972) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 119859854393428) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150620029082) (lf 981886981401952314) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 6272559594774731063308) (lf 794719) (lf 794719)) (node (lf 141303352131776) (lf 127557442535506) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12684894349) (lf 1080943082922999824) (lf 12684894349) (lf 12684894349)) (node (lf 118211393151111) (lf 123153356161100) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 7969759133148945661972) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 15570616456) (lf 119852807847960) (lf 15570616456) (lf 15570616456)) (node (lf 12322920488879339913230) (lf 12819005460) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 129753513033766) (lf 7584210991) (lf 7584210991)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 499725) (lf 1080983764853276696) (lf 499725) (lf 499725)) (node (lf 120410953375891) (lf 882810542271004722) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194345) (lf 111062083518506) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 981891933365026870) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538034) (lf 1008905279020630068) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526963769417) (lf 8707493781512778776584) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 129755526299716) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645284720658) (lf 783705503086870544) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 516143) (lf 1008911876090396736) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 6936777489418304241676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178773) (lf 9003056058540317540434) (lf 3178773) (lf 3178773))) (node (node (lf 516111) (lf 927840484519739416) (lf 516111) (lf 516111)) (node (lf 110514274869385) (lf 1008926171620704346) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044872) (lf 8707773011286746021908) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3539279))) (node (node (node (lf 4630683653) (lf 107214866432024) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 837765193840148526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 13154115652) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 107764085456946) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 107215269232704) (lf 5301739535) (lf 5301739535)) (node (lf 4362526773) (lf 7600923349557583544374) (lf 4362526773) (lf 4362526773)) (node (lf 104576584825608357357961242) (lf 8707628889501600137224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 111063962566726) (lf 974959) (lf 974959))) (node (node (lf 963870385950048390) (lf 783705508053106704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 927851482454802504) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 4362346521) (lf 864793387331960856) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 945860934235734024) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 9003001981259928535060) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 95665834098734) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 13556768842) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187076642734132) (lf 8707746011679214305340) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035172900632860393480) (lf 119859854393420) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94902964506261946789871642) (lf 7379562422871689527354) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 118756383326216) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 118760812511306) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 7379562399781945344016) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 113257751363660) (lf 1630279) (lf 1630279)) (node (lf 827461) (lf 9002983962463372509196) (lf 827461) (lf 827461)) (lf 3359035)) (node (node (lf 1324114369164197927) (lf 105561169854488) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 51132458688525) (lf 945860934504169484) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 107763280150566) (lf 8389501005) (lf 8389501005)) (lf 3309923))) (node (node (node (lf 9731907719) (lf 1080971124630487086) (lf 9731907719) (lf 9731907719)) (node (lf 7852171315) (lf 8855301945472603127860) (lf 7852171315) (lf 7852171315)) (node (lf 53332287348821) (lf 16375513183) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 9002983988851651575868) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 13087244372) (lf 5570256915) (lf 5570256915)) (node (lf 4362575931) (lf 7600959383852160712768) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 7969660049559096819724) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 127557845188696) (lf 3219847) (lf 3219847))) (node (node (lf 14832279693) (lf 810743593928343576) (lf 14832279693) (lf 14832279693)) (node (lf 8486466154191170060422) (lf 963883575726997582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 7453331363877431509012) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 3959775243) (lf 8322121752) (lf 3959775243) (lf 3959775243)) (node (lf 999912930287337614) (lf 1044940126843371540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 9002983976757023670310) (lf 16175194319) (lf 16175194319)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 129204361715851) (lf 117653516222488) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 860290894329774122) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 103365502009386) (lf 16040714415) (lf 16040714415))) (node (node (lf 900799099506311300) (lf 107214061666350) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 434197) (lf 8855337974269622157364) (lf 434197) (lf 434197)) (node (lf 66526963769431) (lf 1098999268176199772) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131113) (lf 9003074060844199149628) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161191059) (lf 1008926176385433690) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 900825486644019264) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450695256) (lf 91268860657676) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3350935) (lf 134155183489116) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853200020) (lf 95662612267032) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 40136939708425) (lf 113258020143182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7453367392674450538516) (lf 16577781927) (lf 16577781927)) (lf 3342663))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 131949717749784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 882810542942093372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 129753781469226) (lf 1990771) (lf 1990771))) (node (node (lf 1140957195) (lf 107214598537270) (lf 1140957195) (lf 1140957195)) (node (lf 3691405351) (lf 8855446060660679245876) (lf 3691405351) (lf 3691405351)) (node (lf 103971162662587912732344344) (lf 7969660047360073564168) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68726792364093) (lf 8707809066472044118084) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147925125) (lf 900799095143333904) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 1008911877701107776) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 103363488743436) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 9003074076237361938520) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 98964368424984) (lf 1319055) (lf 1319055)) (node (lf 128106595131529) (lf 860264503768612872) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 129752305074196) (lf 15638241481) (lf 15638241481)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 13086916632) (lf 10000375941) (lf 10000375941)) (node (lf 16174669969) (lf 864786794020339758) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610133) (lf 1062957271447273535) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 118759201898546) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745239183) (lf 1008913531800387648) (lf 11745239183) (lf 11745239183)) (node (lf 8120623129) (lf 864791192335286326) (lf 8120623129) (lf 8120623129)) (node (lf 138003542139083) (lf 8707709954294892953608) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 127556637229126) (lf 2105591) (lf 2105591))) (node (node (lf 5972893717) (lf 810727102864588816) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 109959484964936) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 8707773006888699510796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 1319057) (lf 1008908577555300376) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 1098983321566609416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 7305676356389798494246) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 819754096281436212) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 14497079384) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 9002920938456868274236) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 79724190736521) (lf 113262784577614) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393267) (lf 900822188109135930) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 8707809033486695284744) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034753) (lf 9002983996548232970314) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832328853) (lf 900799095412162576) (lf 14832328853) (lf 14832328853)) (node (lf 98531217785703672605851654) (lf 8053751884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7231871355800711905300) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 12282290311) (lf 963880277192015896) (lf 12282290311) (lf 12282290311)) (node (lf 59929625468941) (lf 1062954524816015372) (lf 59929625468941) (lf 59929625468941)) (node (lf 16108069098) (lf 108862791794726) (lf 16108069098) (lf 16108069098)) (lf 3309929)))) (node (node (node (node (lf 9518817189505810874372) (lf 3187075) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1053944578863022218) (lf 8053751832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227623530515) (lf 12819185706) (lf 63227623530515) (lf 63227623530515)) (node (lf 13577380161132323242088) (lf 107763548586026) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 107214464319540) (lf 5033517067) (lf 5033517067)) (node (lf 7852236853) (lf 1080962874132234292) (lf 7852236853) (lf 7852236853)) (node (lf 66526426882073) (lf 6272523563778688778248) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 111063828348996) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1080987068958376032) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 963875879145537600) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450662432) (lf 7231889365801174908940) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326217) (lf 8117540285406610391122) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 1080959575597105176) (lf 270363) (lf 270363)) (node (lf 57730333745221) (lf 119855089664084) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 8117450179329202356244) (lf 66528037642343) (lf 66528037642343)) (lf 3293515))) (node (node (node (lf 872488965) (lf 107212048072720) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 8264952088618760306734) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369429) (lf 945860937725395004) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 8707836073776157229098) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 107214866579514) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418967) (lf 1080962874937835572) (lf 135801968418967) (lf 135801968418967)) (node (lf 15034163414) (lf 6936741458422261956616) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672121417788) (lf 8707836088069808390212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838659603) (lf 963849490866044944) (lf 5838659603) (lf 5838659603)) (node (lf 1153027620231151776) (lf 105561438748736) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 7453367388276404027404) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 1564827) (lf 100060658843672) (lf 1564827) (lf 1564827)) (node (lf 1044945627757707400) (lf 801715506838388744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 8560235087493820203028) (lf 7315742795) (lf 7315742795)) (lf 3473751))) (node (node (node (lf 1105927) (lf 123151745310744) (lf 1105927) (lf 1105927)) (node (lf 16174817425) (lf 95665565302830) (lf 16174817425) (lf 16174817425)) (node (lf 64327135043605) (lf 13289119814) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 8707836078174203740210) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 107215269625920) (lf 11745222791) (lf 11745222791)) (node (lf 8120705049) (lf 100063611813942) (lf 8120705049) (lf 8120705049)) (node (lf 8191345281055680184474) (lf 7969876220142187741192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 8707809067571555745862) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 8264952072126085890064) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115943859833552900) (lf 8855446071655795523656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 15101075617) (lf 105558217064472) (lf 15101075617) (lf 15101075617)) (node (lf 981897982089117834) (lf 860290892316508172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 7231970444888118886438) (lf 7584194667) (lf 7584194667)) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 95668451049518) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273753084066) (lf 8855274923874838855732) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 15570821224) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 127555966140476) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 113262784872526) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109995) (lf 1008908577555513402) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406669900) (lf 8707854069482969071624) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17248952545) (lf 9003074068540780544074) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805747853) (lf 927820693310636048) (lf 10805747853) (lf 10805747853)) (node (lf 127007486189767) (lf 1008926169741606988) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944167) (lf 9002758786880050085908) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 1368201) (lf 109959484866584) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 860290892853379092) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 118758396592166) (lf 7584211051) (lf 7584211051)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 892971) (lf 117655797940248) (lf 892971) (lf 892971)) (node (lf 102158438002440724053245970) (lf 1062954526829281322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200706664) (lf 108863060230186) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624254603) (lf 927848737836482614) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 927840487338524724) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426865737) (lf 7453115184498247565320) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315739) (lf 118760409858116) (lf 16846315739) (lf 16846315739))) (node (node (lf 46732801155093) (lf 131954482577520) (lf 46732801155093) (lf 46732801155093)) (node (lf 532543) (lf 105561169952832) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 7969759128750899150860) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457297) (lf 8707854110164899299410) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 864790088797028376) (lf 221199) (lf 221199)) (node (lf 12101532535098123534344) (lf 131949449314388) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282196226605860044900) (lf 108861583835156) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359055))) (node (node (node (lf 106501) (lf 95668450738200) (lf 106501) (lf 106501)) (node (lf 16040452239) (lf 7084369475098456277038) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158341) (lf 891820491177246788) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 7231970451485188653106) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 107214866939962) (lf 1140973579) (lf 1140973579)) (node (lf 1107989974220161174) (lf 837769594302578742) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 7748398197666958622728) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 8707908145663846449220) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 79173158895632) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 109959216463944) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8117450174931155845132) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 1564815) (lf 1080963973643681816) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8707836061681529323540) (lf 16846266603) (lf 16846266603)) (lf 3277145))) (node (node (node (lf 9597689991) (lf 10939760664) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357227335731) (lf 95665833803822) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1761367) (lf 1044943978019749958) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582258228) (lf 7748515319844572790844) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1187857) (lf 113262784528460) (lf 1187857) (lf 1187857)) (node (lf 1405189058732654616) (lf 1008906380142968886) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1810525) (lf 8707754990291166740488) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 8707908146763358076998) (lf 1958079) (lf 1958079))) (node (node (lf 1269899) (lf 7084369458605781860368) (lf 1269899) (lf 1269899)) (node (lf 1026930679425286276) (lf 1080973870054113352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893029) (lf 9002956940865608237068) (lf 893029) (lf 893029)) (lf 3178809)) (node (node (lf 160535408967684) (lf 981890277923356696) (lf 160535408967684) (lf 160535408967684)) (node (lf 59928551710789) (lf 9395757068) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 7969840207837843128358) (lf 68727060930637) (lf 68727060930637)) (lf 3195235))) (node (node (node (lf 9740205143286557491204) (lf 981891932828155950) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 864790089602433076) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 15838576735) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 9002956967253887303740) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 123158389325908) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 1080966173204283450) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 7231790286609372577804) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 129756465823826) (lf 3162371) (lf 3162371))) (node (node (lf 14832377997) (lf 1008885489422041104) (lf 14832377997) (lf 14832377997)) (node (lf 8486466157489772093634) (lf 123153624596556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927719) (lf 8707628896098669903892) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 1400875) (lf 123151745384472) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 9932890132) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 134151559610406) (lf 7449960527) (lf 7449960527)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 892989) (lf 1080987063388209176) (lf 892989) (lf 892989)) (node (lf 1089990970954113218) (lf 891817741525762098) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175177961) (lf 8707773023381373927466) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 1008913531129298998) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675319574676) (lf 1080962874132299828) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287234073) (lf 6272559592575707807752) (lf 53332287234073) (lf 53332287234073)) (node (lf 1130536563082215610) (lf 134153572876356) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 83418980840614172431630340) (lf 810727101253746704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581247) (lf 1080969471202066496) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 7231925394598193938444) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 9003074072938827055186) (lf 3277077) (lf 3277077))) (node (node (lf 778255) (lf 98961684070424) (lf 778255) (lf 778255)) (node (lf 128107668906183) (lf 1080987063925211232) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860028488) (lf 115458653700116) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162451))) (node (node (node (lf 565253) (lf 107215269134360) (lf 565253) (lf 565253)) (node (lf 1581231) (lf 837765196256067630) (lf 1581231) (lf 1581231)) (node (lf 64327672078421) (lf 945863686705791044) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 8707746006181656166450) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 927848738507571264) (lf 3154239495) (lf 3154239495)) (node (lf 3691421721) (lf 864791189650931766) (lf 3691421721) (lf 3691421721)) (node (lf 104576584825608357357895706) (lf 97865662087176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 8707773038774536716358) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 6715425569931664982032) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 963880277192114248) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 8560181039900245147660) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 6509830169) (lf 900822184887795736) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 990896930509520904) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 8707908119275567382548) (lf 16040943787) (lf 16040943787)) (lf 3440987))) (node (node (node (lf 11208351879) (lf 878301994572759086) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 6863008549512073887796) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038389123694614) (lf 1044946177043005514) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443654372) (lf 9002893916859104002108) (lf 16443654372) (lf 16443654372))) (node (node (lf 1224988445433233416) (lf 123158389325900) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 864793388137316410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 120955406614536) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067553) (lf 120959835799626) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 864770298393133072) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 117653516222540) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 8707854071681992327180) (lf 15906709733) (lf 15906709733)) (lf 3391803)) (node (node (lf 1324114368627269638) (lf 105561438289944) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 59928551710733) (lf 972882532268441612) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 7748515307749944885286) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342691))) (node (node (node (lf 13490004103) (lf 95668451344430) (lf 13490004103) (lf 13490004103)) (node (lf 4094074931) (lf 864790092555223092) (lf 4094074931) (lf 4094074931)) (node (lf 48934106603593) (lf 990907379560972370) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 8707854098070271393852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570453523) (lf 981902379597906006) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 900825484228100160) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 8707529812508821061644) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 129756868477016) (lf 3285391) (lf 3285391))) (node (node (lf 14832607381) (lf 819750793317302296) (lf 14832607381) (lf 14832607381)) (node (lf 8486466157489704943750) (lf 981897974504915022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 103364025614356) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 32438747488267) (lf 1008919572671741976) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 1062954525352886292) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 9003001991155533185062) (lf 16040943823) (lf 16040943823)) (lf 3195253))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 837765199679471754) (lf 119852807913496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834460741651) (lf 882810541734133802) (lf 47834460741651) (lf 47834460741651)) (node (lf 8855513644349823500462) (lf 7969840210036866383914) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 837768497676632116) (lf 1138699) (lf 1138699)) (node (lf 958517) (lf 900818889842688052) (lf 958517) (lf 958517)) (node (lf 53332287348761) (lf 1062977068226936936) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121131097) (lf 108864805060676) (lf 8121131097) (lf 8121131097))) (node (node (lf 12013723795) (lf 1080983770423492698) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 900825486912454720) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517664) (lf 7969741114352389636108) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 129757942218856) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200012) (lf 95663149137944) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 57730333745223) (lf 1008923970718318676) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959)) (lf 3375433))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 8322482200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 891816086688284732) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 134151828045866) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957189) (lf 864793393975787578) (lf 1140957189) (lf 1140957189)) (node (lf 7986405415) (lf 1008905280631341108) (lf 7986405415) (lf 7986405415)) (node (lf 103972048137830297584074776) (lf 8707529810309797806088) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 114852675792889672658419804) (lf 9002956971651933814852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 98966046916740) (lf 79169937670160) (lf 98966046916740) (lf 98966046916740)) (node (lf 11806492703664705601568) (lf 1008911877969543232) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13060808272824844976194) (lf 7969840193544191967244) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3522847) (lf 9003074078436385194076) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 837769590141796376) (lf 1564833) (lf 1564833)) (node (lf 128107668906121) (lf 666607518017028104) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145161) (lf 134150351650836) (lf 16175145161) (lf 16175145161)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 117658683621400) (lf 13221601413) (lf 13221601413)) (node (lf 1581201) (lf 900815591039369262) (lf 1581201) (lf 1581201)) (node (lf 64327672045637) (lf 1062957277017636932) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 127555295051826) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 1080971125838446656) (lf 13892722831) (lf 13892722831)) (node (lf 4362510361) (lf 8855337975369133785142) (lf 4362510361) (lf 4362510361)) (node (lf 138003407855819) (lf 7305793433487435923464) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 129755660517446) (lf 2105583) (lf 2105583))) (node (node (lf 2214797321) (lf 7600869285471334072336) (lf 2214797321) (lf 2214797321)) (node (lf 46734412128261) (lf 8265105225299742343240) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 115458116829196) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 1581217) (lf 102262634922008) (lf 1581217) (lf 1581217)) (node (lf 120410416439435) (lf 860268902083624972) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 93469628776486) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 95668450983982) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 7084387492795500675124) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 14496292952) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443539636) (lf 115461338054716) (lf 16443539636) (lf 16443539636))) (node (node (lf 9731956877) (lf 963883583041880142) (lf 9731956877) (lf 9731956877)) (node (lf 103916399583387) (lf 900822188377571386) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 9002956938666584981512) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 8707854105766852788298) (lf 8657969249) (lf 8657969249))) (node (node (lf 12684845197) (lf 900799095949033488) (lf 12684845197) (lf 12684845197)) (node (lf 98531217821732469624815622) (lf 8322187340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 15503646887) (lf 1008916274136809496) (lf 15503646887) (lf 15503646887)) (node (lf 12249124496039062568972) (lf 1098983321835044876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906717924) (lf 8707755006783841157158) (lf 15906717924) (lf 15906717924)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 8322187288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 11409285162) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657386792662171752) (lf 8560172049193664806954) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9597722763) (lf 878304194132918326) (lf 9597722763) (lf 9597722763)) (node (lf 7852171285) (lf 98964100186164) (lf 7852171285) (lf 7852171285)) (node (lf 53332287332425) (lf 6936606350433440595976) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389615707) (lf 8117477227315245695044) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 123158389522528) (lf 14161436819) (lf 14161436819)) (node (lf 12685107381) (lf 981890277923455040) (lf 12685107381) (lf 12685107381)) (node (lf 141302345474265) (lf 7305676342096147333132) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326221) (lf 8560262143176444936274) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 95665565057048) (lf 270351) (lf 270351)) (node (lf 48933166948361) (lf 1080987063388209236) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 8560172037099036901396) (lf 66527500755017) (lf 66527500755017)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 8855247898978539700270) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 990895278490615868) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 8707854088174666743850) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 107214866645050) (lf 9731940485) (lf 9731940485)) (node (lf 135801968320663) (lf 98964368982068) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376776) (lf 7231889363602151653384) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792886373586534460) (lf 9002983993249698086980) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 1008885487810838544) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 927851479636213832) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 1826971) (lf 927841584031383576) (lf 1826971) (lf 1826971)) (node (lf 8560262138234951729288) (lf 860290892048072712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 8707809040083765051412) (lf 7315742763) (lf 7315742763)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 123158389325848) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 1008901980485746734) (lf 131954281660560) (lf 131954281660560)) (node (lf 102762974726248130400632900) (lf 13288333382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 9003001997752602951730) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706439) (lf 109959216431171) (lf 13892706439) (lf 13892706439)) (node (lf 1405158271735988248) (lf 927841586850152502) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9224371956933029675162) (lf 8707745983091911983112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 9002983994349209714758) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 8855247882485865283600) (lf 6107127827) (lf 6107127827)) (node (lf 125907571875973) (lf 1008916275747618888) (lf 125907571875973) (lf 125907571875973)) (node (lf 860261) (lf 129751768203276) (lf 860261) (lf 860261)) (lf 3195187)) (node (node (lf 1368227) (lf 927847081589604376) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 882810539720867852) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792478797) (lf 7305757421183091310630) (lf 68726792478797) (lf 68726792478797)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 107214061338670) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929043885775664726162) (lf 837768494790950964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 15570108511) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 129754989428796) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 113262784905294) (lf 10805715085) (lf 10805715085)) (node (lf 7010609527555859234970) (lf 1080966172667183162) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305051) (lf 8707908112678497615880) (lf 15101305051) (lf 15101305051)) (node (lf 17248952513) (lf 118761349382226) (lf 17248952513) (lf 17248952513))) (node (node (lf 12684894357) (lf 927820696129224720) (lf 12684894357) (lf 12684894357)) (node (lf 113812943986823) (lf 119855089664076) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986815079) (lf 7231889370199221420052) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 1908903) (lf 5637767192) (lf 1908903) (lf 1908903)) (node (lf 61028197556295) (lf 882810540257738772) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 120957419880486) (lf 7584211047) (lf 7584211047)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 4093992973) (lf 117656066375704) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020455122562727954) (lf 1098983323848310826) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 8560181056392919564330) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 107214598209590) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 963869282075836468) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972287513) (lf 76974940848136) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315707) (lf 120959433146436) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836929063844724740) (lf 10939760760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516155) (lf 105561438388288) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 8560054939110678544396) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490065) (lf 9003002015344788996178) (lf 3490065) (lf 3490065))) (node (node (lf 516123) (lf 900818886352863256) (lf 516123) (lf 516123)) (node (lf 119310502125765) (lf 131949717749844) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 111060607123476) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408207))) (node (node (node (lf 4630618117) (lf 95662008287256) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 819750795330633774) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 13153894463) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 103366038880306) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 107214866972730) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220062870) (lf 7379562420672666271798) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398278219) (lf 7969759126551875895304) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 9003056050843736145988) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 6641611572038928285712) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 109959484899400) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8707745985290935238668) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 8191210140627507527822) (lf 100063611633688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 12818907144) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 9002983966861419020308) (lf 15906726091) (lf 15906726091)) (lf 3293529))) (node (node (node (lf 10134560903) (lf 13087244312) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158069854226) (lf 1008901982096457774) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 1062958376529264710) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 7969876248729490063420) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9346855575561) (lf 13086916684) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 1080963974181027894) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 111059801817096) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 9003074066341757288518) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1532059) (lf 819734302656217104) (lf 1532059) (lf 1532059)) (node (lf 1026930679425286276) (lf 109959485259848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 8560262104693537964044) (lf 7852564549) (lf 7852564549)) (lf 3211577)) (node (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 12818939916) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 8707709970787567370278) (lf 8389533805) (lf 8389533805)) (lf 3228003))) (node (node (node (lf 9740205143287027277830) (lf 1008901984982138926) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 434227) (lf 864790090139303988) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 16375513151) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8560262131081817030716) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 131954482479188) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 102262903865402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 81373255860236) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 134154512400466) (lf 3187075) (lf 3187075))) (node (node (lf 14832607393) (lf 1080943083460100112) (lf 14832607393) (lf 14832607393)) (node (lf 7896134315035445444742) (lf 131949449314380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 97866467393556) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 3959808043) (lf 131948912148504) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 945860935041040404) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 9002956955159259398182) (lf 7449731119) (lf 7449731119)) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 892941) (lf 123153356161048) (lf 892941) (lf 892941)) (node (lf 981902380672499858) (lf 12819251250) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248952557) (lf 118758665027626) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 1080971125167358006) (lf 13624500363) (lf 13624500363)) (node (lf 134152566751380) (lf 98964100251700) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769369) (lf 7231790284410349322248) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 7969939303522319876164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981059645083369476) (lf 819734300642705424) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564859) (lf 105561170018368) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 97865930522636) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 9003002018643323879512) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 1008905279020367896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502125705) (lf 1080987064193646688) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 118757188632596) (lf 132506789404873) (lf 132506789404873)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 10939367448) (lf 9463472261) (lf 9463472261)) (node (lf 1433745) (lf 7379562416274619760686) (lf 1433745) (lf 1433745)) (node (lf 51133264076821) (lf 972885284470063172) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 108863597101106) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 107215269298240) (lf 5301985295) (lf 5301985295)) (node (lf 8120623157) (lf 8265006136212335362102) (lf 8120623157) (lf 8120623157)) (node (lf 121510733439179) (lf 8707664918298619166728) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 115462009143366) (lf 909407) (lf 909407))) (node (node (lf 1677910025) (lf 6862999522521609830416) (lf 1677910025) (lf 1677910025)) (node (lf 1728707) (lf 981894675970031688) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 8707754992490189996044) (lf 1925283) (lf 1925283)) (lf 3162411)) (node (node (lf 4362346513) (lf 102259682131992) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385855918146) (lf 1044940126038065160) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 9003056024455457079316) (lf 16846250187) (lf 16846250187)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 837765199141748782) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 7084369478396991160372) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748167) (lf 1062960575552520266) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 108864268189756) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1224996691971784716) (lf 131954482479180) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 864793391090106426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 127552476479496) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 129755928952906) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 864770298930003984) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 119852807913548) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 1324114369164140550) (lf 109956263641112) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59929625468997) (lf 990896930777956364) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957302051044) (lf 7969876236634862157862) (lf 131957302051044) (lf 131957302051044)) (lf 3178857))) (node (node (node (lf 9731907717) (lf 95665565229102) (lf 9731907717) (lf 9731907717)) (node (lf 3557187605) (lf 864790092823658548) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882133) (lf 1062964973599031378) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393833) (lf 9003002003250161090620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 1080981571400237142) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 7896107289032050409536) (lf 4094124085) (lf 4094124085)) (node (lf 1827031) (lf 9002677717688710758412) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 134154915053656) (lf 3293443) (lf 3293443))) (node (node (lf 14832607373) (lf 837765192095219736) (lf 14832607373) (lf 14832607373)) (node (lf 1646665) (lf 1008919572671791182) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 7748479269057321205780) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 10994736881380318601226) (lf 1080977167783411736) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1071978770998018190) (lf 1098983322371915796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 9003074048749571244070) (lf 16040943791) (lf 16040943791)) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 1053944579064422562) (lf 123151745450008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026200147) (lf 891806191083634730) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974385) (lf 8117414162626811232298) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 107214463991860) (lf 1812045835) (lf 1812045835)) (node (lf 7852171285) (lf 98961684267060) (lf 7852171285) (lf 7852171285)) (node (lf 66526426882121) (lf 1099005865245966440) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121032793) (lf 7969885260326791331908) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161207443) (lf 119859854639194) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 927847081589702720) (lf 8389107765) (lf 8389107765)) (node (lf 106390194929471084095537184) (lf 8707610877302113878028) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211529) (lf 134155988795496) (lf 3211529) (lf 3211529))) (node (node (lf 990895282450497676) (lf 981880382318559256) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 48933166964745) (lf 117655797940308) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 7748515297854340235284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 95668450910254) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 7379508373079091216430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369477) (lf 12819333180) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 8707809052178392956970) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 878307492936286266) (lf 5167521805) (lf 5167521805)) (node (lf 100617327796375) (lf 1008905280899776564) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 9002677715489687502856) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792889672658419772) (lf 8117540277710028996676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 927820693310210064) (lf 1237015) (lf 1237015)) (node (lf 12953559201) (lf 1080969471739166784) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 8560136003903971360780) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9003074085033454960744) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 864791188308672536) (lf 1269911) (lf 1269911)) (node (lf 1044953874296258756) (lf 860280996443275272) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992019110461640) (lf 7969939277134040809492) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 117660831105048) (lf 13221666949) (lf 13221666949)) (node (lf 1974465) (lf 900815591307804718) (lf 1974465) (lf 1974465)) (node (lf 51132995510293) (lf 1098986074036666436) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 129754318340146) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 107215269593152) (lf 11745222795) (lf 11745222795)) (node (lf 8120705077) (lf 900819989085880374) (lf 8120705077) (lf 8120705077)) (node (lf 138003407855771) (lf 107761266884616) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 134153707094086) (lf 2105535) (lf 2105535))) (node (node (lf 5972893705) (lf 810727103401459728) (lf 5972893705) (lf 5972893705)) (node (lf 97926681079912863791333380) (lf 963880279473832008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 118756651761676) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 1843361) (lf 102262903357464) (lf 1843361) (lf 1843361)) (node (lf 129206509461643) (lf 860280996711710732) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 8707628905994274553894) (lf 68727060930667) (lf 68727060930667)) (lf 3440993))) (node (node (node (lf 1122313) (lf 107214061273134) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 837768492375031860) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 14967046232) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 118759872987196) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 981897981551394894) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393259) (lf 102260219150394) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556749) (lf 8707836055084459556872) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969217) (lf 9003002010946742485066) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832328845) (lf 900799098364952592) (lf 14832328845) (lf 14832328845)) (node (lf 98531217821735768159698950) (lf 1008923970718318668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611204) (lf 7748380189865518874644) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506497)) (node (node (lf 127005875364007) (lf 1080973869248479256) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153036) (lf 860280997248581652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16108069092) (lf 9002902911963730853926) (lf 16108069092) (lf 16108069092)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 499755) (lf 1008923970718318616) (lf 499755) (lf 499755)) (node (lf 102158438020456222141603906) (lf 990896932791222314) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723052) (lf 8707746001783609655338) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403029131) (lf 878307492667850806) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 98964368621620) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769429) (lf 7231754255613330292744) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 8707773037675025088580) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 123158389555296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 1008911876090331200) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961569) (lf 93467883945996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375377) (lf 8707836095766389784658) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 95665833492504) (lf 778273) (lf 778273)) (node (lf 57729259970569) (lf 123153356161108) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 8707745989688981749780) (lf 66528037642341) (lf 66528037642341)) (lf 3391821))) (node (node (node (lf 73733) (lf 107212048367632) (lf 73733) (lf 73733)) (node (lf 11745419407) (lf 810743598491795502) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 1044940129527726140) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 9003001993354556440618) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174300680324) (lf 1008913531397734458) (lf 79174300680324) (lf 79174300680324)) (node (lf 855784546461073558) (lf 7084387493895012302902) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866687688) (lf 7305676339897124077576) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056879) (lf 8707854102468317904964) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1080943082922508304) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 109956800544840) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7748515293456293724172) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 1237135) (lf 100061195714584) (lf 1237135) (lf 1237135)) (node (lf 1044953874296258696) (lf 882810539452432392) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7181262891) (lf 9002956945263654748180) (lf 7181262891) (lf 7181262891)) (lf 3178841))) (node (node (node (lf 4764803079) (lf 131954482479128) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1080959575597416494) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 945864786217418822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389332) (lf 7453367414664683094076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 109964249989192) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058732671028) (lf 1008906378532257846) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 9224371956933029609626) (lf 9002893888271801679880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 8707854103567829532742) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 810727105817378832) (lf 6107389979) (lf 6107389979)) (node (lf 125357748953282) (lf 1008916276016054344) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 1400995) (lf 105558753935384) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 891817738975625228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501035) (lf 103365233573926) (lf 8389501035) (lf 8389501035)) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 963865988708352046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061900174174208146) (lf 837768495059386420) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191327264458147414166) (lf 15838576703) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 134153036005436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 117660831105108) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 102262635135034) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15034196186) (lf 9003074032256896827400) (lf 15034196186) (lf 15034196186)) (node (lf 17248821441) (lf 120960372670546) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832378005) (lf 1008885487811330064) (lf 14832378005) (lf 14832378005)) (node (lf 127008023060679) (lf 1080987063388209228) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 93468420816916) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 1908873) (lf 117653516156952) (lf 1908873) (lf 1908873)) (node (lf 12322920488879339945998) (lf 891817739512496148) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 127554489745446) (lf 7584211023) (lf 7584211023)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 7315218445) (lf 1008926169741606936) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020456222074355730) (lf 860290894866645042) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194349) (lf 8707755008982864412714) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 963877534855512118) (lf 13624270987) (lf 13624270987)) (node (lf 103366241173652) (lf 981883680853753908) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526426865689) (lf 8559919828922833928200) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250203) (lf 127556503011396) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981044251920580612) (lf 13087244408) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 927847084408291392) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 9002776796880513089548) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522833) (lf 8707908153360427843666) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 98961147199512) (lf 188431) (lf 188431)) (node (lf 128106595147973) (lf 1008923972329013334) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 8117477200926966628372) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490127))) (node (node (node (lf 172037) (lf 107214597963800) (lf 172037) (lf 172037)) (node (lf 131403384971407) (lf 819750797746552878) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 13154902084) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 9002857882564526833714) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 900827140743299136) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 864791189114060854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 8560054936911655288840) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007711) (lf 9003074065242245660740) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 783705505637187600) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 927851480038883400) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9002893890470824935436) (lf 1892515) (lf 1892515)) (lf 3260711)) (node (node (lf 2214797329) (lf 100063880069144) (lf 2214797329) (lf 2214797329)) (node (lf 58829174317131) (lf 9127583752) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726059) (lf 8707854076080038838292) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 810743601377476654) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357093109778) (lf 1080959576134516782) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215151126) (lf 1098987173548294214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676543674628493180980) (lf 8117450201319434911804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143082815497) (lf 117660831105100) (lf 18143082815497) (lf 18143082815497)) (node (lf 33539064487979) (lf 100063880609846) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817037) (lf 115457848393736) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067577) (lf 115462277578826) (lf 8658067577) (lf 8658067577))) (node (node (lf 1794203) (lf 819734305072136208) (lf 1794203) (lf 1794203)) (node (lf 125357547602052) (lf 113255335444556) (lf 125357547602052) (lf 125357547602052)) (node (lf 958565) (lf 8707836057283482812428) (lf 958565) (lf 958565)) (lf 3277113)) (node (node (lf 1324087980348203014) (lf 1080969471201902616) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 59929625469003) (lf 9396019212) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194637) (lf 9002857875967457067046) (lf 7584194637) (lf 7584194637)) (lf 3260771))) (node (node (node (lf 9740205143287027277828) (lf 1080959579020197934) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3557187605) (lf 8265006135112823734324) (lf 3557187605) (lf 3557187605)) (node (lf 1777753) (lf 16376127604) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8707836083671761879100) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 13087211604) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 900825483691229248) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7748299120674179547148) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 120960775323736) (lf 3195139) (lf 3195139))) (node (node (lf 12684796045) (lf 79173159682064) (lf 12684796045) (lf 12684796045)) (node (lf 8486430125394151096454) (lf 8322482252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8707664924895688933396) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 7181033515) (lf 8053686296) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998051014) (lf 990896931314827284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 8707836071577133973542) (lf 16175194343) (lf 16175194343)) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 1351139265865924620) (lf 123153624596504) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1089988771729391762) (lf 990896933328093234) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952553) (lf 120957688315946) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 107214598504502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036538004) (lf 98964368687156) (lf 134153036538004) (lf 134153036538004)) (node (lf 66526426767385) (lf 81372987424776) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366077) (lf 8117513256112264724548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182981059645284720644) (lf 837748699420622864) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564855) (lf 105561438453824) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 7969795157547918180364) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 8707908156658962727000) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 1080962874132037656) (lf 1319067) (lf 1319067)) (node (lf 128107668906181) (lf 123153624793184) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 120956211920916) (lf 16175145191) (lf 16175145191)) (lf 3277139))) (node (node (node (lf 10000343173) (lf 13086851096) (lf 10000343173) (lf 10000343173)) (node (lf 1974447) (lf 864786791067549742) (lf 1974447) (lf 1974447)) (node (lf 64327403610181) (lf 990899682979577924) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867123) (lf 8707755013380910923826) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 963877535526600768) (lf 9731956875) (lf 9731956875)) (node (lf 4362526745) (lf 8855301946572114755638) (lf 4362526745) (lf 4362526745)) (node (lf 138003542139091) (lf 9002812823478508863496) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 118760544075846) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677893641) (lf 7084360451406527102992) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 1008916274136907848) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 111060070252556) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 6509830161) (lf 102260219002904) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 1044909887320743944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 9003074038853966594068) (lf 16846250155) (lf 16846250155)) (lf 3277149))) (node (node (node (lf 11208417415) (lf 878304193596047406) (lf 11208417415) (lf 11208417415)) (node (lf 102816485367955) (lf 7379517383576880857140) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 14094426194) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443654324) (lf 111063291478076) (lf 16443654324) (lf 16443654324))) (node (node (lf 1224996691971784712) (lf 13087211596) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 864793391358541882) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 129751499767816) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 134153975529546) (lf 8658034801) (lf 8658034801))) (node (node (lf 10403094669) (lf 8265006115321614434320) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821735768226848834) (lf 123151745450060) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 12282355879) (lf 927851479636181016) (lf 12282355879) (lf 12282355879)) (node (lf 51132458639373) (lf 1044940126306500620) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 8707745999584586399782) (lf 131957302051044) (lf 131957302051044)) (lf 3211625))) (node (node (node (lf 13490004101) (lf 107214061633582) (lf 13490004101) (lf 13490004101)) (node (lf 7852171315) (lf 900818887158333492) (lf 7852171315) (lf 7852171315)) (node (lf 48934106603545) (lf 1098993770618060882) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147497) (lf 8707908141265799938108) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403094675) (lf 117660831383638) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 8265042170506912530496) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 6272640659568023879692) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 127558113624156) (lf 3318163) (lf 3318163))) (node (node (lf 846764701211852940) (lf 864786790262095896) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 48933166964805) (lf 113257751412814) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 8117414150532183326740) (lf 16040911015) (lf 16040911015)) (lf 3260743)) (node (node (lf 102816082649227) (lf 113257751363608) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 12819152934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 97867943788586) (lf 16040911055) (lf 16040911055)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p28218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ee27ccc33b1f313dc61978f709f0b0cec7d04f6f86623e127b0c0451edd0d4e19b835289f7157c7b04239864208e21ffc4ff07fd08160e782048413073c1044207839e081a264c4fb09910d3e19b834e87970cec1e543c986760f221fcc4ff07f10fde27f83f687fb13fc1fe42b1863e0ac215ac31f05690ade18f82b688370cf420d42f5863a0bd2177c31d05dd0bb618e82ec83d307340f4420b839e082a11ac095046909a60e8826884db07441364423867a108a20ec33d08390de619c837888eb13f423a447389fa11ca238c4fd08e10abe18f82ae85670c7c159427183a209c2135c1d104d509be0e8826e841b073c106437b86720dea1bbc33906ed0dce19c837286eb0ce41ba43cd86760f321e7c33b079d108619e842088db13f4236446f89fa11ba195c31b0655145627c851489a313ec26844cd89f61332265c4fb0995133e27d84ce9e670cec799451389f2144a288c4f90a21145e27c85169bbb0ce46ee4feb867a3faa6adc1cf1ab53da627e8f68831307440c44f73863e3dca6f0c0470f1535ae2ae865c8e431f1c40487209ad335a46b58df908823782801c039069139ce7ea83488f5b1f343d64d679ace39ca800c22b012a08227ffc71d0ffd0d5e2b183569bbb018c2c2837a8197032c063802686930cbc1a44ddb89e21ba42834da79b4e10a4221843f1b0d369e6d38437086636226d3cda708963a7220fc33d083d35a66ed8ddd089635a26edc443087e358a6b3cfff1ace112c6ed4fff886e10cc6b14ffd886e3a7a750c44b086e3a827f8c1c11fe13fee0a78691080612e2285c4f10a150d5602083549ff3125c247847d141d201e40488069fef08a41034ff59b223ab42158ea49fe736e475884351e29107e31d841e9ce735ac6fa84351bc136066c08e73086a396a20fc10d083d3fc627886e90a0e3e3403e42f1863a0bc27f7c10308413fb627e84f909553fae27d84fd083515fe2c1857f0da93fa619e8103083d3f9e19e841e9fcb15bc02785971fc701cc7a9c7e30e131f0438447419ea61d027f0c0b7044d0bce18e82f29fbf05540c24d5b8b8202741054d438a96165a300c6010bfa150a28cc6eb0a312d1624f8b449a67122c2428489169934ae0a3813f19f1298e5318d2b1a660f4c6ad4d2b94c634ac1e88d349a830e3c2a583489a570f5c531cd431a820f746954991958226447ef8a5d0596298a7efc2bf058629ea4c8cac11342264416089929fbb0f641ea8eae9fb700d47ecc55106951dd63e087748e3b1f0438e4fd78ac219727eac7770e3f1d7c38f4fd38a5214ac34d4fd1891e141a1fdc4f9018a0fea7e7c31b0dde072c1954fcd8dde145a7e5c5f1063202dc1124fc98db21a342e984df0d56183c7e3c81110261fb2192c6db0626070418283249f8b17c42ea860e9f8713c437285089f7f1bbc7df474b90161d2a7e0c5d50bae2dca7dfc4f9039614627dec0c501e13eee7dd8e990aaa3c227ddc54f0aa23a6a7dcc10d08453ede383876e9f6b00c40158d2c9f6700c41a34fb19d260f7477b4267804e3cf413382b29f5f3a4c1f08d469f5b055c0a983ca96f710645bd4fab89fa179c013815103693ea640e8740836706940d980f09f4f1b9427885ef07e23e963088fa39ea61e4a7d0c09307993e6e7cf8e991f363a2a7cfcf9f07aa0f4c6a64f9f9dba0f8469f4f9d998e337c1e98cd49f370f6c1e98d2c9eb713fc0678f5a9f33024c1e74f97998e337c1f08c949f2b3e5474c83df1a993e561ee83e31a593e4e6a48f0107c23a527c8c55b1f1f16d42f04f8d8ece1f2e3e687ca9f17010c07f80269f1313ec18e86990da9062631d810d04d9061e0c3819f03113e1e2a681d29f0b15d402883649f0701c47c0c7290e0f20343834f7f8e4e1db43ee81d30692192c2cb4f7d8dea1db27bdc69d0892195a7bcc03d01d602ba7bbc15f02d606d23f3c8030fcd3dd6145869f0cad3dce33c813705651e1e3c3880b0ed93dc62aa803908960d2a7b7c53f0a560d5a7b6c4371ed703dc08e4f698cf204dc2384f678e5a1c6e3f4871a86a701141a94f6589f214627b1c33b0b8202741e64f61866e0e7c1aa4f5f80063d5a7aec0910452082207fc0ff01fa06d23cfc46b0cf51cce2b88f4f0b2e1e7c3994f5b8c060fea7acc4ff0c060ffa1a8c33706a13cde0e882931e6d3d5e31382548e7713fc1fd47038e061cea7aac7390f031f043c04f53903a1faa7a8c80b0f0d1de619b83568deb1bd43bc4f4f80023d362b881da8f3f202c3ee478b866e1e2a39ec80b0e791bee37d879e8fbf15bc1b146f98df21f7a327c5970a42193a3a7c6fb0e9d1dee37c877a9e970cdc1aa47358e6a20343a64f498db218427a3c80d0e691e2e2b283568dff1bfc3c54f4590161cca7a1c5710b2d3d060708f3f8f921c4e3f987128bcf04c409a80268bc7179c29485e29e7b04cc09780269e7702dc06f46658bb2029c1f341998332064c34782dd0d561d6440e880e80fb0c4c192407980f201f4013465f8cca14ac32f4ac19e762b0416482bd134d2b0679d8ac10576276279dc2c705720b144da4235839a08d410244798922123c23c8a129e730f7466d4f37820218c41364f358342069c0c24f3382a6055c1e74f31834606a40c24e37850238da797c28104ea38d271bc28504ea38da796c8d90806235a795c05b00be06d2794c04506ad) (q (ReplayFast.packedGroup 6 0x41fe37c876ea0fb071c82e4357808a0d5a829c03f1fb2009a7e2c0bd03e641ba556c04106a12aa62e0873a94f716041bc4a2f82021fde01f81248ccb19943fb824915511fde5568fc514f60c143fb8607145d40ee0ab84ed0309408e29490058a7219827e2c2450cc92a9612485e2953b1ea43e34a93a00a0fba546c36d07f9253e0f982f28ccb253c3fb8aad153a29ec0de830520462a940e386650a2e1bac5548a2f8baa178c7364665955a2a7453d894f037a0c1436e8fc5014240e405c8a93207628bc7ad83b300fa1d9c3c884d30cca2a327e2caad153a29ec182894f0fee348c0538a8c953b2ab40e290951f8a2a943778fbf0a2e05e42768a8d153a197c2ec907d1b463c2422584371d323bcc0228f6106a2129c20d4fc5a12a0284556894f20a62aa41208a2f1f8a41fa829d05315594256556894f151a029c2ec8d4d20fb091c2f15053929e41f48295093833e0caa848cf3f20c1423e05c80dca11b41341a4508b8bde02e47e850898ba6418a843c7a50f86142a7d5c7cb0a11054e0568faa82a305440a98026a10b18bc7f4508383aa0ad23cac7b90f2942063f5860ea0ff06fc05b80dd0e261f2428486db155941f637281bf20da3f147dc506d8be202dc3e187c91f521c4c3f88fcb20da037283dc6dd060a415a83cc6dd05f640e283bc6710da941d61da90738bea0fba838c6350da941be2fa8224a0db085c307506b8b2e41a637c8728a0cf1d9c3e5850aa0cb1b242385063816e17c47e85005a00a0372830c0b701b9417e0f98fcaa0bb1bac28b505b8b6e081a550c3411d1526862b28f4a8fef1fdc12489a094db1b7482c49a1929e1fdc17b8a6d0dd6071c4d08a7b037a145c26984ed155a2a3455086dd0d1a176482cc07d0d561ff43b15057837a029c81c4a6d929e2a945368aaca01f07d416e4a6d934229ec0df82f72045268612387f7934229ec536894f0fee2ab2536ca8d15520bdc55686d90ba6268453d81bd201d26865548a6d15591fde11e8a2f15520bdc41187f70ed240840dc89a0a0ab01b406f50178382405a808d0110c1d29b617b830b14da402c829c23b145d41460228350a09f074c826c7310eed412e036849b01c2412679f850aa08f3ea438744bb8d220ed425d50459e7a0ad2821c0bd07e141062ea8fd0a07f1a64268503d81720fc41c48610a07702dc81cc07d203a037281bc21d1a1d344e689821d1c5540d60a784baa067098c1574fe59fca1422818c563069d40be0ab84cea05b17bc1f7502b8b0a0de2814c1a901e1409e34684baa01f01f43b187650ffa1fc430786b5201e1aaa812c1c90a2d408e7e29016a03f1b6480f8fb8a0171a3c41185f103ea1fac7d48759201608920ccc68f0d5606644078fa904491abe0ae8699099d184e1b483f88c1b184c357860ca03f1f143e487fd0fe2407a810c6e700f9407e35586b50c1d407638a8766a0371ba403e50198f961d1a80bc6e900fa3e3428450158e26037a809c7690fed4046803850aa01f139c54e500d82fa145a805c19305b9402628490078f961fd238bc71701bd40163c9870e9ff717d41134ff78df61dca7fac68d09713f963558fe18ffa1f127eecf3f01bd3f6e04a809d0e753d060df80a71e8214227ecc05300aa06d237ec6fd0e453f4606e860f0e2f1c5c3fb4fcd8bf20ff27e2c4e315393ece2fc86209f2b0da42394f938172037a7bfc1f305b93dee086863b04dd3dd62aa8f7e84cf0c7c133464f8a92193a7aec3891fc935066d38ff4904b1b847e848238db23f12410c54f1ef5207e2ab8f74903b3e547c9481389e63fea408c3db1fb920361f08fda901700c46a04809839a3fda401c3191fc11fce27c8fcc8fbf0cbc7ec47cd865e3eca3e0c3310fbd1ef60e78f5c844b0c6411243c386660f0a3b5c1bd1e751426278850886bf0cc41af436586620d92113c319044d0f0619983c084470c641114347865e0d1a1a5c32f0695104e19a841286c30cc41b0436386620d8a1b3c33106cd103e19a840e882f0cd420b4411866a104225dc4f309750fbe27b83ee8e031dac38047698ed61da23aec76b0eb91d263b587488e2f1dac38b419d8f9a06723c8c7cd0f211e5e3e687968ebf1f343de47158f9a1c52005c75f00151cc63af87308e1b1d7c386470b8ebe1c2a3a8c75f0ea11bf63e086fc8f6b1f043da47f18fe61fc23d1c8090f451ea640487a88ffb204c40847b990261ee23c7c8130f1d1d6e409875a8e7f204c39f47d7903a1f5a3dbc81d0f6d1e9640e87a48f2720743c94759903a1d623f4c7e90ff91efe3f487be8f671fa43d947578fd21d5a3c4c8030f111ec640687b08eab20343aa47d190161f42379c80b0de51e6e405879a8d7f209435f481b903e1afa3edc8230d7d1f6641086be8faf206c35f45258fae14923eac7d50a491f4e3e985248fa31f4429247258fb61492391c7d90a490676391819c8e031c940ce400b8e02002a37ec6fd00151bde37b800a8de71bcc0055001808e1de216cc31505b10b6e18a82da85bb0c5416e44b989e612e222bc4f508ad116e27a845a88b313d422c43f189ee0fc21dfc333077d0ef619983bc882b0cd420a450789e2141a281c4f10a05141627885049fdf073c8004357866e0d5a6edc1c11bb50d5619b83548a3313e428c4f29866e3ca27e1c33d1fdd3ee60df8fc29f5b0cec7d64fa18c76) (ReplayFast.packedGroup 6 0x313c312843303a61c9c397872d0eea1fa440587df0cae45cc2e687d08b930e045d4913b0b9231f401d8433152742340e945c980760e042b7832f03a63dd439787290eea1be41a48347223a165432085c90fa11b368ad831d063e1b346358c1322ba09cc5d48c210032015c1388631188e315c5e18c8900622a4c0e94c21a2ba09cc5d48c53063a0c7c19081e90a6609c4080913b04e6456c8af8c21189e31745f7515f98fa2fec62ec03b1f0e10d48464c21863e0c840f4853104e600ec7c38a9318b92ea68ad8c191836308401d8ba91f0d457618e8321225630848af8531042645725d4ca9303d62ea28afc31d063e0c840f480170426457a895c31d063e0c8413582690a6600640f44c85863a0c7c623912b1831314e18e831f188e311460c821b0c6209ac1488c229827456c5e0cbc118660e245d94bc1a2b60e041c791708d9b1b346208bbd990a07ac5de915b18a60e0c01d8bc118b60f4c3e687770e6209d40e94c11812208325e0d16704263042366cc130d992ece0f58bae8d9b1b340f58bc08d9b1b348b781eb176545be8b381eb22dd1b361d986cca2e7456c18f83210ad215bc0f4805717611b36366831d0da60c7c1908c5d0a62170c0f48017040945c60f58bb098bb0c741908213040e07ac5d34c139826312e8ad8c4a952700c41c4872f0eea1f341f083d31525304e61b8c5d0712304c3e64c5d805e15bc1c4804f06420c6c3bb876f0e161be4038859501a6181c1264c13805e304c63883e107a62a4c7c3827d04f6084c5f38c0302ee2f1a549c56f0712013c393872f0e521bd438486f90f8201cc0388595036e02e43048a929827304c8b38c5d07aa44bc5f15167863a0c8460ac5c1013a0832609c3e107a6304c048809d17a1304e18e8321040930265ff915b063a0c7c19091670a4e1514294852b0abe15942b181e90096005c00c8057041a45c48ba8c091912084c60a4c09863a0c7c1388321041a30246008213184130266258c6b0662189c1be831d064208342b791770dea1f448b987c118260fac2d583cd181145de393802f04fe3e1a8b9c56f066245ca8bacbff22ce0c8418f852703d200341a851738dea1f443e085af0b5a0fac1e68c5ca2e32f048b7c213174d425e84b8596a2db41a42ca516b8b5a1f42835c54d050641aa8b4c9f722cb4594565516797fe0c7418f832106361de40068011008e07a429982711322196c14e5165857e0b0c58951638a9a41ae8358f86a2c3155c13f81d2923b24741608920a2bf0814600515d840e30028adc31f064245662c2806303d1449601b8283027e44928abc531002e07a28aac5b51f31454e39881d2a2a3051c039435f8ade0d7a8a7c4bd1f31453622e914b80b20de28a4c681088619528a3c5651e51451639687e90ca1450e18f8321063628ce51982c312fd4506317865aa27f0e7c89ec55f069d44ee18e831f2273043431d8270a26f157c1cf8352a26b157c79444fb808e13ea899c2c313b544c659382c3157d1d263a486bea25f0c741909126a25b0c74190905a9fff046c7ff8654a25718c413551298c5e198a893c0910409449608d8f671f0d448e1c4856f06cb013c1b251218aca0d5288fc03702363d9c0e9511d870215bc6a1511b8c424466190831b0499445e22e8fe8a22b11741cd91138af20de2888c03f221f040c092510d8aca442e1d08354a20f19543f4872c87470e8c88351098c4e1952883c55f06a944163178fc2a20717c430750eb891643aa880c3150d1e1f5a838c6e7207306f481c4d6d807600dc6b646398c7241c2355c68f0d5540963759024a13719b42438688875b162484d83aca0e702f483950ff805e155c14290fd80e643ee7c081d2a1f3057434c84cca1431b6c85050f7817e030401347f383961fca87ac4d721e70ed476d50f183923d92877c1bf211d43b60df850aa1d704a43368456a1c315641a44fc19e7a009c12d82b29f1717bc3074ee58122073c7c54b6f9f822e742ec8b6e9a671a1c3428f26968b122c24b8b84941f2d1450e89e5090e283a5a2cd33168a2e5a246d0e1141612344f444819dca126c24050e9826e11d2772cee5168e12744f14ee5890612144f44481893212045094e8d94c6204474683e11dc9439e0858107036943962eb8a22a1c7126c2488b40a1c3126424789e0a1bf0554186817ea0b31b7434684df20b1437618e81550369436e2768516951b03342fc8a8ca1b3055417950d789c612447f850d58dca175434684d90d55434e0ef8238a1a30afc50e4aa9841217ec55450cf8c06033c1fe50cd82da03fa865c0470249432616e90c900f9406e0e081f505f21a440a7901b05ba43263ad8762a18f02448625095a12a0d1a862c5b70411430e0e0901aa18318c433050bf83523fbc17950998d224262840c7d7210142f679f80dca1171b940df908aa16742cc0ac8268a17701340ee50b3831242cc13550b98b7e082a85bc68d0d5542d636486730cf23fa426650b38c721332858c03f010542be09782aea15b02dc38b8822a147138c0dd90a2a157040413450a9826e11ca853c7fd0e854296271901ea1471244850c5071fc21aa20ccc1f503313f9636d8fe4a13f0cf419d84caa13307d47e5909905b942760fa8fca8f331c043cc509b80ce037a578c68f0d1a2bc284cc75b0e85407e2ea901ea12f1be43e950958b2e))) (q (q (ReplayFast.packedGroup 6 0x2f645ee8bdb17ca18bc02b82a303a61c9c7a2874b1ea2095412885230a4207640ee81fb009601340288ba3179e0e7422e837508360fac25984bd07862f425efcc0b17be2fa4223817d183d2f7e6058be7181e2f7c2238445085a2fe45fe8c1d17e92f7e6058be7181e2f7c21a844b02fa320c6408c7b183b15748a04c0f80ae15c42ac803b054609d40e987271e8a1d2c0ec81dd001207d41284be7a25e2f9c223817d181d302e8978c0b1562307263bc5590076413a558c05705460c7418f8321156207d451a4a5b984e09ac52d4c5f85460b42617c14100e5296e14b8a5a98571584611c5b50bc9296e60e8057063a0c7c18d827b0546296a3a8c2570ea21c9252ec3dd0fbd296e52d82f914b9301629485390cb52eee0de90788e071c0c3bb4bb983b2148412a47198de61c622b9c7f90ca109ae127826b0ab2155c2a98bcd190a311c622829122de459a135d13b063a0c7c8b88573186e00ec5dd826b17b22f1407b843517722f9431882710506004400c81d30e5e1c743ba811b069204fc1be808317452ee661b857322e22eec1358bc522762f6421a80f700760a3431281d30e5e1cb438e87e9180909ae5dc826a982300445f8c01f015d2ee689d8bb9086a317a5dcc03b22762fc414681d30e5e1c743ba834906fa3db408f813f1772302601e8bfb81062fde00b80ae97e300ec604828317d7074c397871d023909ae5fc826b17d62afc10d8bfa84d744ec18e831f17e218c4148826a97e32fd401d8bfd050a10cc0e9872f0eea0d2c55f8bfb07ba2f7e0be8bf6977715cc5f8805701a630dc01d917122760a0c0e9872f0e122eec5ef8c11086a03ac5dc4c1180ae00ec069828303a61cbc3848bbb0e3a3042604c0f318113046141803b01d644ec7b58bb8980b046c32a831f06362aee16182cb15752f7e02b803b01a60a0c0e9872f0e122eec5ef81ef17452eee026813f00dd2afe190831b0c36093255ac35907f915ce8b8831d063e457c8558539051e15cc5e68c23157e083c6024573863e0c748558273007615cc40fd153100115ce18f831d21560a3c8af852b0a72188c79b913b0ae62f645f28bcb0866207c2f28be28ae70c7c18e90ab051e09cc8af85390c463cdc89d8573156a2afc5dd86571822300c3508179181d304610781ef185d25ee16082cb12f52f0e2958c88977707bc6434abf863a0c846084ab5957e10cc222817918f515ce18f831d21560a3c139915f0a5614e43118f37227615cc55a8bbb08661944615869f0bca31f25ddcab5157f31fc216817919052ad632a8c768ae700ec18f831d21560a3c139915f0a56188c2998f372276015c18d81d30e4e1cbc7a287090eea2eec2b9917b22f20d241a38bc3009a01c403981b705860b2c0eb8ab5016e169455f8ac30dbe174c7e8517b80ae07540f85179a2f245f25ddc31f063a42ac139803b03a61cbc3ba87090e4e3d14147915f0a56188c2998f37177645ec8bec37d00ae07540f885a70c3631dc613881f18e145ee18f8f37227645e662f843318ed2eee18f8f372276015c1a48bbb178645ce026807297872ee42198bc29777015c16181dd02f201345dd842d177145c689d831d063e30dc01d91711e6e457c855862304e63e1c39687e918be31dc2199174a2e32fc461b917122e545de31291758d0619528b9c03b1f0e44ec62f872f0e3a03dc21a811ca2e30c7418f8273051a09ac3188c76a2df0c7419085b71821456e3988f86a2af0844605511b8d0e165a635c6d30d8e446a62bc56f0b29313e3178fe69883051c87f4bff83a641341a3405797fe07b402b4c1b956a0b0c5814c0981ee0c7418f913b04e218c463f4bef850a074a5e0c03106923edc0384bb38a6217925d8c20722ae0812366c7091895015e60480570b9315342ac8c4080af31ac5ff8c09184217243668bc117660cbc01d81d30e5e1ca43ba86f900ae202c2258445086618f48ad8bb10ade2fbc6288c4f227605ec14c4bb1871e1a0c6a140578b921b3401d81d30e521be418f832122e62ec402b81e90a4e14c48b786070bc12ec631e915b1762306c2e64bb397fe302462b8bb303a5315e5ff915b181230cc2b787290df2315c8b7c6830b25315e39486f917fe456c6048c330ade0c7c19086070d06165c1c48baf00ae44ac0f44bc197fe30248ad8bc117fe302461085c90d9a315c3f2873103a600ec01b8c4717da44b414a9167980a083c6114c5797fe30248ad8c57186615bc2ca8bff1812172462386072287158432d85390bb92ece0178bb298af2ffc60485c922b6450c8028c56a28715bc8a18594a257149c895514397fe30242e486cd0b9a15bc01d81d30e5e1c2439386f50b8a450c0f58bb4a2bf0c7418f915d820209c28a1c6df009e312c03883630bde45741659142a2bb440c3a08802a25714c42ee508d8b6a3e12802c5611eeb196c644c5390bc931763178c558ac2196a629c4bd0835173601d85cd03a5312e027807298430c7c18d899098371a0c5e14c178d061992609c037027e43f2600d0050bb91b3613982750d992ef6006801902491b36895831d063644b4600820f0622305a2e4c6cd050a1b348ad85c9186631042b781eb175e0e2401781d30e521be43418596975341a42c945c98d9a17246258bbd0076074c34185cd8e521be488e45c98d9a31ac197915b0b92306c62a803b2276) (ReplayFast.packedGroup 6 0x6847b251f1870e3b0a6f2cddf070637928f7c2df053947b640786a6a3d7277457b82cb166547a64eb82c9164d15161488544a3cf121c2498a02a3cb010404151e380aa11d28f0cb610baa2d928efc5d516293fb62018feca3bb276459184911639476e7db8076a3b301842328378891b438c24651d78dc206ec24e850aa3ab0f4c3e651d38e721e047b751bf801e46fa3c2c7a50f094746172820aa39f0d6c22c51cd820209b28e5c389071e3a228e4c6831e45471e0ef82b4a38b00c403891c39f6e1f328e0c15505e11c6604880ae823b1c6408e51bf802e020a8dec03d015d46be0e1817ea2eb01641bb4c7d98fa0d1a649c099041131ee6498c7aa09706dc82542678a7e099a5dcc54922e92a4e2a58a9284ff09fc5dc45cd8a961732609c2831825428e36d90a2a0170c04805500d838e40327fcc43f235d2e5e7fc8b969fdb120c7f6518b806e462a827c035209d40a601a9028a1c712748715075817a41d225dc14f097546ee0de9060904b13c441251b98ab246e272bc1331cad2f3601d8bcca1b7071c86d503b838e40ea406c32f1019202e197880a9f9b03147e651b980760d1a8dbc56f0ae2378a8dac1d1039e46ce188815505e946c61c68441069146be2aa838d069146b625e83cea35700fc2b283991e9509462a58250a15319e48544c5f84ea317a8d4c4ed20f9469e0ab84cca34b071c28951a380c20dd28d0c1a7034206028cfc57d06ed398602e81b49caf078c15a40c1838603040da4cc5998a395c73083891d2d395e72b8cc6998b467c72b8cc4a33f3984742519d9d8e0e04783519b97da32521e0c3c104fa0a3472443c187823692730c38f07063b0a72bccdd07023342423c63904dd13fe27f80c50369211642288470a85393e72783dd07a63982727ce5707ae393a5cbc479143a11e423f8b96a07b17bc05c87670eca1c543cb87f1207a037a8ccc5fb0a85465e2ea86d90c1d465605c85ef07e1464e318865aa323024410550d1838a0caa843c2c121a13fb637081bb210e43aa633cfed18cd463e07b911e97d700dc5f5518d8ac244ea8c5c28303a530062b08c00a31302441148204a30f1ffc3c0872ea30b153414191250012304a8c1d16d03a5322601b8c888fcf10dc32a47718ee2176e3f385da952700ec1c58a92a3033d14382517f820245f60218124a2f300ec5495177812208223dec5b70f7945c63858782981f10b41e88c0ea1fb00bc02690fca2df158c1a9516b8a8e45aa8b3c6250ca9457e2b090c0a2b70a1433247998ae21652379c5b704151036379840d0fa10fbe3cc83eea2a702e40df904901bd4526080826ea27716dc2ef50e9a00e183a83cc63102020a4c137436380a215d41b14b45893a2d125d9c527176541be2b19000a09f0f541a5502b8c6209ba814c3df06953fae08081249fab0acc15a825d03ca150a7d0c0bd20dd3dae7ea81169dd3128c3d8876e9a77401c3084c978206108a649c62f1fd53246081841c991f0cf47d04c89851a074a643c5b50791321602c837499071a640ae82f298ff018c8154c7da0fe165263dd0e71fcd311e0cf9028988b15248a44c3f80a2076a61ec211197130ee2bc837698670b7c6ad411b82360dda60fc6cf0c41306616f820a981f12d45ae4c0b8b6e17925fec5b507992fc64f6849d16bd0d362e083ce8053011402080470aca158c1a6855f00522fc45fe84371a9d2ff65f8843717b9046e1f5811a81f33c9c10e8d5e810f0cd407c80870de52fe60ab84ee97eb13bc5ecc15709a100a65ec802917e333d43d0c21d1b45151616f826e878309fc6ba411b811216ac1e040298a5215142938029001e00345f3811b0c4a03dc19a828d17da32643d08413082a114c2598379079e3244649856f0b56149438d8f6c8f430a348ad87a097db087466f47ff8ade0e24027836282370a1c07b8bed0ffe1c7408d4bed8a8a45da08dc13f02352fa62b890ba97cf2f746a74be58ade0e242cb4bdd843a3c221edcf470ded0f061ed83c097b3149c014800d1b422f647838bdd17bf3c7c10e8d5497bb14a42a2852700522f946768d5d051a2f7c31280f70052003c0068413082a114c2598379079e3b4c774804f01122f725f2c21d1a952f7e8a987a097bb189407b833500161e845edc41308a612b25eccbd906f2114c5ee821d19da2f6c7934bdd9abe325c5edc14101ee189420987a10e3e0a3408d4bd997b234ec10e8ed297b32f6c1c38bd897b727840a08bd999da087464b4bd187c20d1a5e7c67921d12f36019802f191d2f2614990c0978f3d1c3944baf8c5e296e25e8fc28a471564128c03b03a507ee1358a5b03f630645e68bed006e09f407a8251187a148c5dc8c47175e1c9c0e985530b9231145e2c61b22852ebe02b8f450e96095429086230c52077461d804d00a22ebc619803d01d611745f88fe69773155c31381d304aa2e8e3a5872695632ac439381d30a3a146c12a873503b12ac67a2874b1771148e1358c190546015a128cbcd04d630641288bed087a05f461f425197da015c18f82a30a4507ee52d826b00ae0c7c01d855917be2f245e2827d01ea07ec5e382a303a61c9c7a2874b04aa1484311862903ba2f64025804d00a22e8c5e7825117b61104291c143135d094618e8321073a11741bc8fe70a62007c10641fb956203d413e8559007610d422384410896)) (q (ReplayFast.packedGroup 6 0x46608f80030231493e04c8184a3ff36141c08d92a36300b48d851e38dc24a3230ac61524e94706339924ea08719cc92a4ff98bea410a5cbc0311ff12e3e0178f868d2b1a548e04b458cf247fa206c33508190fbe27b83ee940701648f145078dc2141a0a4c1bb029112165cb8a03090a2e3a501cb45140540de81b92d704223532685c21d0426342a47ec8fd120a100c47a4d0984363422718ce311ab9342610e82131a114b7696e8e85070a3a5a96ec38b06fe3b0a8cfce9307be351a72acbff1ca9181602c919e8aef15dc30252db9a82369c22084271b5d4b461e88d3e9a234b4410c820f1a2210cc68b52d98422380a5ffc55900762ffa78cc4371a5d36f678c84351b794b4610782191a15344e68992d0a5af40dc71152d583923ef2874c6e521d24832804c6e52012183a81bc213206d4b4e2a68389009e3e0a645c21d19154b4671582111aad030e06180f0a027404c81052cf888a0d2a809d013254d4b3602886fc99cb15347934cc98a9a154c2ac8eb2994f014404586fc9943332464e8ca10866329a664ccc9089610d46724cc9999e10dc66452a98c4a195a599d2a91665489e9138cb0a5973304735838f1ca134ae6958c949917084c64549ad858226b2718c2111c6130f661e8c98a59301347c14d138426344a963c04d258b154c7c1c02f1f06074a961ce0f041e39628edc7cd0062476a960c20f1ced3c6e78d8eab1d6e10a47514f1ba582109c21f8f1aa5833c8c2198f0ea57f189432852998c764a6295ec03719394aee2a981d2a573153460952b7809e01346f149e3965e277424b8b3288f711ec4f152b3859627ca55cc2c315714a469598b70a4db175c95351dda3ba49b494852b393e6125c5af4d27843a349a10acd4d1cda0854711508788063bca6d4d20f0b2234ea5a3c5910c21284e0e480f093c7278c5098b4108fe2d1a59fd08715a60b2c4d8489fa4c6227a4f2cda90866362a246c48d167e2794503849314394a4695989d493570b0416589aaa4c74a441659262a00f401c30652b5839a07c2959c48f139d40460dd8f8d8dca40425c3c1c10dd2142c7c690c2890b2e1c2428a0aa56315c48b152afa0264082501ca03140d3f5692b8fd4a55b06840d780f0a55710fc54952a9893a2772953c6e70c1d428619c833707513f7e1f3878f0f892b4e8438ad29567271415f8ab2913f227c4284ad7944a0afc56b4e8f89ca1422746c4d31fbd298e322848f09c64282408ca631d1a20441f183df1d1d4a9602881dc8a2b068428a52a389da40ba946c6e325194a861448da4a53f3bf43418ef8a53b0704285529b8ffa1a9294ad29513914a660868420a4df49bc94c89610592248294cc2c5058e24c2937c665127e0b2c48d51f59d363b1c1c18ce092af096493782f092a747d47b2491d807a020a1b8c371123a0b2c161895286e3258449882bf12ad01961b88064a1c7071c7b24b3f891a438c24f8497167d4a5e1b68064a52b0b24538527fa4fe3362949c38118ad26964dc82c113494a4693182c1106d4a3e0198cf8a51b1b5c592489f918e0afc44f528b807600dc6c4528988ba0eaa943c57d06f54a161b484aaa26303141fc49b393660b044eb4ad595aa44c28f3ccd91d7e0e2477c4b3b96022d4416589e69427125c2458b3a93c727844f1847d13d111ee23d8489093e12545c3447ba3ce282c23d8a12a507336474983831d7d4a0666c8e93071e3be293fc13f1b3947a68f48a78a4fb15f41b9527b9b2a368c1e98d84a4f327941658b4ca4770b2c59c4a0fa47627ca240c481141d099e72b8266a49b494c926527785960b1c4ca52758ab64662047c08f011a06d2904c66d06b6482422c52738b760822938c0990369280e2418a02a4df069c15950e3a1c62e3c24a8b4ca4db127424b8b18a1471a3c18090a2a4d7005c1bb52698b76081a933c3b51db949962ea85d7151d470618682612381498e41d888f8586223a930c7970ecd497e00d8376a4bb14cc29c8604903713dc25d86911035496e162866499270bbc64982f0856f0adc0d382f4a4b30554186825905e1495e0e681d10561206e3dc881aa33315dc2d347218bfe46620a4c721029136b66d684271b1d49560ef825d0561494e19e833908d949460e8833d0c76150a927c25d056549362f38472a48b1b6c922524b85f61a3c924c6450d51491e06881b4a48b1394281524385be0f02920c095041148fe5bb864b151d48f677c8e9307023afa91dcb31093e2dc23cac4bb0f2a41d291cc6450c8e266a91ad23514a248de3268664a46b191c3228a288d5b1b5c32286aca4670d041f4523185be081a917c6e10a1548b600f801901a148ae2538518a45309647b952279c420e3c7055225826e0ada096c12d08ad488e1848271053948866a586831a9d487e64a8d4b071e34b290ed1d3187d486e201845695ab0b2c15f8ad4a433070c27f5217894e42a290ace130702382a8ced19d1d35484e1da83e68def01c438386f6a42319b422c520f8dca142a906c6e50a05482e6ee83aaa413065c1f850fba1f601ba903c56f22c5481601d834aa3ef47dc66f520385d206d2356c4e70d5948063ee8f45187d47fe09b82b4a3fb006404151fb99be3c141c48ec4a3f302446584ed3893643b2676cced1d660e0c76951f79d320e0c76240d99e7e036261fc575187d47d60d08472a3e7) (ReplayFast.packedGroup 6 0x26564ca849f093226724caca81093a26529e0c5810cf2452a408c5e110214efe7498efd089636729dece9b2777369421a8ef48d570bec35553b9897e1a6a302c5f90c0916c62d885b30da9491e0479246a76f0a141408e78a4070a9c90153b59cd239441ef8d22821b04347b453b3850611048bc51c98c5e10821e3c0c9078d3c7e8e48f1e9e47364421d8d8a9b7f3c8c6d9843f1b7d3c8e220844b1e454ec69b28d51086635629d7c209040a16fc1785371a6e2352a9d6cd8d08863ad29d5d193052d4ea62a5857118f948be1e98efa939f3a344e743c7878e1cea8bcc55922f100a61a88029069d3f1e0df922e8c173f1c3054e739ce60462912c67924494e9e25e9298a74b15c488d53a3828e312a8a8c04d22a14e862c28f7303d14e7e04e85c104114e763198420a73714cc29585a6a733130c6d453978aca198a366c6cd0e5d4e563179393897a108260ac205019230529c8c37d069d29be53782f914f94e3e2229028a0ef13f483b538d8c7209c27ffc62501ee3ffa9c5c0ff02490b861708270a7132b545105311807e4c42070c3992241036e06d818d01c148e60d382f0a14f134c3f9501f860e407a746ca0b1d1a0c3c50686d7038a4bdc7e786ed140e282411d93891309401e8038fb89d1b28344cd830724721b5c0e28245048e08ec4948a09130a429c4df830b1f9e3a3450350a78baa1a3c0fa86a7214e3f2a9c4d3891d1b17c42ea80b7037e402c7e8906d0a1226fc0508e8ca71309144944fab8dca3eaa938c205012a49c29c3c49b0a1534ee2f886e51a7643b29c2c6e520da43b29c1c4bf08354dce2ff914aa60f4dcc6a7523fa60e48dc91f5381a5322f3a9bfc3a1155920fe41f883d004d4df60f58b44a6f70a3c7b984ac932f265c92d89f6932f0b1c1658996a6f3100c87553778cf212b2727ce4f1cd94dd619b935f1f354c3607d930c974703ec5d1930ca6e73a6c1f08f08a6e33a5c1f08f04a6df16d41e7536d93962adc15d8a72a6d714f429785e4a6d31b2423a5367962a0c0456d4ae9860a0be45745365884e10fc6a953638bae17645ca53618bae17645d04ec99d924d845b4847f13ed4d8623e849713dd3b264f68b5b09162d8a743cec91d0d4d7e29d852d0bb9096e12d82aea6bb342c70782111a690f6e1ed81da9e1f03ac48e4dad9b5a36cc75584351e1d36b66d6844108563a8a9adc1b9037a24b212ac5710546165c3ee8f450e9607740048254903f155c40f92a89d9b156c30d85de9d933b342198ec8a6b303dc21b84158c4a10529abc6a70d6a182a9aac157038e13b40c1535389ba204a9a8c30f1f9d056e27691a482b3056c0ac534f83d60eaa9a6c8190d4d4d2e3499333099d40fe25884ab06d240fa289c1c90a254d261ca9342a07f40fc1fe53478c5a18bc8d3481990321da403e53458a5e150432d53438aca0d3a9a0c55d0cb54cce19d856126654cfe982862f0c5606c42384f958d8a1b0c7ca415982b2009a82fcfa920bd3ef60e18fbca67b0dac2ff83fca3330fdc1fc86cf207f06bc23a415d82ba40fa34bc61923311a4e34986970a854cee2fc873aa673011c7a5533788ba12f48d6853908354cd63df84ea96ff1a045bf53338b6a150a998c035077e1e1c1a3532f8c2e1b528a6c39d2299022e27b84f3011616bc1e1532d81d63022995c0931ef14ca61ce90b0a64f024c992c043015d4c8e04980aea6430a345c7531f894e3efa1dfc4f709e60efa274c4f309e213a298ec4f309ea1894207531b81d213fa7fbc0191fcd1f7e27984f5086618947fb87de89d31a742744ff79fee103a98cc4f509e2050421584a326261e6c3d7477f8f661dfa98bc08d01261cea1dec4f709e616ac1de435f89ee13d41af43bf81120efa98acff7262713cc27a80f708214c460818026a61f1bac2884fb38dd63eca986c62904a94c2e34383910b352a769078a9d08b13f6e2fc8fdb2189463e05e918e982b49a460a873a869b02741a6530980c64c22795c6eb0bf2145c0d183fc9c1b004c01080ae9c133cac0f44cad9c1238341c48caca61316141bb50b985ce42e26dbcdb711f2245c325888a9b6f48dc47b8647110d36666db8d8f07a2366291bc645246d18ce31b86330da94c1e5b28a870c8e2d8a982c62d0c561b52981c68d09ba1a92980c1bd25ff0c1403e52fd8242048c0654ffb817a3fea97dc55b0b4d4be62db91909f2b0da47ca81af07f94846094848b24214bae12680cf0c064baa97bc30f21a143b637290eca5eb0da486752f38dbe43b43e387c9100e1fc434486b90c2101de234806106f101d603b800100e94bc618690d8a5df157c7a552ed8b021b52904c5631e95121e2439208a5d73d6c974cd5b04714b9e02e8374a5cb06f403e503d837a1b9c81e807ca5c717c43078741044d2d1e36f8b46a31f17d4839918f044d4b8626e84031e291d2627b83190bea1d2411352098bde1b7c2c886110fde1fd43d49208a3ff47fc6d052df806e074c7b38114a4131e5c90452d78a66169a6decdbd1d69497e29b925ea51b4a34538830515094a361818307160949d62f79012a49f1a3c16e50c986e60de402e873aa043011c1a84da98b7a0f223add191249e082a3a1c6df1b510b7617c81f50dce17c416e8225031a064c86442dd8e863ea43ad876105ba062c81052559f4241cc8c7c7970e8d047e2ac8435231d)))) (q (q (q (ReplayFast.packedGroup 6 0x215243cc50506720cf443c48b39a5a42846a248678dbe0ce419e88670fb6223e336866f111e235a44ac5ef103521fe0df8fc7014e4242096c403025921e6336866f112920be2f785f510f11e5e19c833d0cda19bc4774505922e141c467890d11be141448888f709c248343e487f1118a1e5c73e45058a0a233c48688f711be1384283833b067a20bc483815d1166245c36d92450f8a1ff443f86ab1f5521fe48b85d911bd20be467890d11be0ce42828fcd11d623dc2708507049612cc6ed87c30f2641d48444505905e233c48688df11ee138428381bf0a0a1f2438980a720c221fc73d90ef11d5132619d833d09a22fe426448cf91be427c48588eb06760cf481288cf11fe3b5a812d09f121623ac19b833b1d1623fe1da80df120d233e84f88f70682233c81284a711fe100c8d48906a13f427c48b50a18866353a84fc8df122223dc29f852d066e0cf42e9865b26be3c2474c84331de53c4e7898eaf08663c92844c24310fd22e619c833d0cda22e2843c30b1e1920c61238913064601ac44185071f9e0914487883120e306fc9c2506783821b6c83383249f57092c25948fb89ea13cc47d483986760cf441c489386720cf44498bcf11c922e633788b891df23ec5e78898908b4a6c3e248439f561fd2283c507108614ec29a852d0a7e211447f849711dd409e1ad8ff890a30cec9ba484390862142812c337067216941d3484388fa122c4214e6387aa398a428c85108fe23da283d02508ee0ce419e846f24a621440d086c30a0e3d9448645078922141a812d025093a123c4215025a04a213424b88f2a04b11dc92986c306720cf48f9846ea0371a3436e86a8835b06b436a4f59a76234c278ec2a3261a1d347a388c09e1b05541764f0b81ee4b7a743c33706720cf474383811e1a10cc790441789ea13cc20b4ee392161772005c00b0f1a0f0a06cc1bf01b21412463c3370676231c7564db5824a22fa469c25905620abc3649238919715448ea48c79ab20f5477148678be217bc4338e7b11a523162f885ef11d639ec43f48c3a38601ca460c575254922fe19b833d1b4e3ab445dcdb5086a3c4245cc8a3179e2402431c3170632216a259c4b3119520ee23b92da905306fc06e44b38966176445c44b39076230c45c8829118a12cc40888c10676242c87a88ba896720ec43184b309dd22f60df88b7a17a1422431c8631181229e2f28f9a90c701ac431833b067a2f64365833907ee22ec2fa815d114e01ac41d88c31172139436d886303330c040cc48299076230c035886306720cec19e8607116e134c4149131117622e49af92671182057480588a6916f181c41d88c31022230426c935f1e0120a603588630be22124414483b9076037c46088b9116e23149af85d3117a231436c806b10c60cdc19c833b1f3644c40509089105122f69af88b90676499c45d48b7917a22e406f88c1038e14fc296833b067a242c45d83b5116e48ac45f88c70cb6100c3228ee09077037c46081c7031622e426f88bd1e16242c45d83b5204e22dc3dd922b0f5220ec45f9379118d3c2e45e88b901be230419c833b067a23149af85d324ce22ec8cc9087117d242e19c833b1af122de45c833706762a8445b406b847a01aa424c1bf201120e6424815d1071223e5e788908f2f1e5c48686e512211e5e36f86e112151d0e7808e95080b0f4c76d406b847601aa1edc5ef1f190eb612c829880d708fc03540df89da2042044c4990e8501ae4628e7b117620a406f806b1e3a231c46186e5037e17bc05c833706720cf441d91d70f921c4c3f88611075a12ac5e7888e80d7019c73d88bb118a17bc05c8221065a0cdc19c8f0b1e3a42841d58477094e162441d88c7117a22fc034806b0dbe04a433686110fde1fd43d488070e2a1e5c22c90eb0d120374816835d080a227c219808907b6077c6ec4f1d916e01b441d40df9cf622ec46285ef105202e44658f0b01be1c543fa91969e1706dc41d4e7d8ba6183a73dc60306720cec06783fe9c5b3c2c75384331e39381e6bf8e7b0426381a6bfc20f043638b2408c157213d1d6e27384db1211090612088f320fa1d6c40842418eb609040ab88f11afe20ac46a84d7014e35226bfc75b0482055c4788155115a35fc12288bc9aff406c4368243102314b429d83370676204446a4d798bf20fda443d0471f411d6e12081a90eb623cc0ab88f106720cec1fc88e321ea23523adc24102aa22b4296853b0eb6409446a85e1110e1fcc45e4887866e0cec17c8e4e8eb709040508155115a06a441587f3117a1d6c83e88f911ea0bec838475b86720cec05b80b91af1090612088f30eb63f3c45e475b91aa427c47888f909be35fa283c49d11ed090647b909f11e223e426c8843037612742838241059622f2120c7c50ffa0902331c0cf1eb109060e28663115a427c47888f909b214ec3ad830121aa381c47a81f5048221b2331c663110e39f445e93c7004614ec11d8208a78f0bcc36092f69cfb427c47888f909b235fe47c852d0a7623542f283050bb239ea44ac895179e23ba6bcc8e31eb221b2331c8f9060e09cc01280150cc623cc0e381250305198e29f82730a5a198c47c909f11e213646bc8e7c9afb08fc1044d7984e6009400a833b067a0a340928d791afe12d46be53c5838a0c3c0c151efa3de0a7a9e1c2811cdd2a0636a84c52739) (ReplayFast.packedGroup 6 0x4b444582c709660c2c418412d8256141425d833d0676083445a815d121214fc296865b067204b44518bcf0b5e2402096c2c109660c24418412b8a0a0ed425d820d0a0e0cec19e86450c9619243208db7116a22e40ae890909aa09043e387a904960ee409588a3025a24041a2850482570cf419d88b502ba2424283832d06722f3c12c890108063af422b8e4106ba04ac3a845038046083419d833d1156057446c41918806115c0c88ff48993466425543b58a0a0ed417dc4bb0046141417d864511c10bee25d853f0a5a196c011833d1dea0bec79644bb8046235217dc023041a0cec19e82fa876b0ce419d833d08a6466444982c310810d1619c833d11890bee0ae88aa84831b8428140238046090429f852d0676092c32d8ede84970cdc19d833d1d1610cc76b40df86763b7a011c24b01be092c011890b0482141429f852d0cb60ed432282fb20fa0cdc19e817927790bee19b834505f50ed648483b511d9092e282820d067a0cec125815d115e1b8428382410a7e14b419b865b099222d4345864509763a6a2d7c4031de9092e011820d1216092c42083b51071092e282802312161a4412085af04960ed47f68892849714140118507059601ac2598873049621fc416469192060ed447445af85861412011c20d0a0a0cec19e8023116205742d788fd06720cf45e7889d0586213a2d7c5050482008c348853f0a5a196c2d746918c8a244a2d7c33d1de90d161ea8e9a85f70cdc19e88b280470904282853f0a5a196c9af80230c8a090e2e98f08804714fc296865b048609041068023002a0ce419d833d116a0574484885102f20bec4769131015d0bee19d833d076a3b7c6ca84371dad090e120853f0a5a196c9af875b0bae0cdc19e8f12848323e419e833b041a22b40ae88f110f214140118337002a1b5c2ec8241068a090c259824b05f602bc7cd4243867a0cec10688ad02ba23c443c85050dae176412083451216238c121882b0a7702e483d42438626242c471833d0676057447884df0d1a13cc121886d0bea1f5c4078305216d0d169af885102fa0d141828e6c868b23d434684f300d621b418c85ae848314fc296865b067a0cec10688ad02ba23c426f8241068a0c346db420d8d221d742ec875d0d22083429d88790a0a1b5c06f88f109be1a3c35590350f6e203c18090b68d57037c47884f30d1e0c541da88e31cf6242c43688f50b5f17c4840453b841a1d7428286910dae14fc296865b0a0e23cc272853b1b6e17642d784b3061e090427784c90d8243422d7c6ab1fc2376a29dc8f3066e14ec2ec82fb1d6d14ee34785070976176419d82fb1dd512ee27283d3108a49121a2c52d0a760cdc19d84ba85f714b429d85e4841b1414348875d05f60b54012853f04e2139c322852d0cb60074011853b065a0cdc29a833906760cf43cb806b041a07a43dd8ee71e2a3ac47688e4d1c5e37ec31480fb06860d142ba85af194d1eee296853b066e0cec4538337067a05f40bc83011b011e5e191926285f70bec40882fb01be0ce419e8bcf0eba1a4428286450a7e14b432d84ab0a0e231c0bc88be85f70a843ae86910a0a191429f852d0cb60cdc17d866d0f2e3a6c19d8edf0a5a14ec1da83d311263b8c78442fb8eba1a4427385050c8a14fc296865b0a760cdc19d82fb09773b9c75883d30bca3c9217dc339067a2f3c34885050c8a1d7429f852d0cb6141c19b84ef097621440be8179117e360428682fb21a212ca25dc8fb09ce1b5c3478315121612ec47387bb0fae17d4439806b04860bec41680b920ad1eee32286d70d1e203c92586a909661e5617b8fce8977139c32286d7062a1e5447284bb103617d43db8871101e492c035479589ce1a3c19b833b067a100c9a98ea51dc21edc1e9880f0d491d7628286910dae1a3c29f852d0cb60c542838339067a1d7406f88d511b2191427984dd0f2a2f3c46b866d25c2100c9a98f110f761edc3af850d100e203c43387db0d121a9446e85e90b12171431047958a0a009400e8023002a2244161883e8ebb1a4428288d50c8a236c012801d00460054851883e8d7f226c161884c8d23238419c833d0d7e2f3c480850511f21d6c34889091026100c3dd87a921d62152348c8f90eb60ce419e86bf179e240427a86910a0a22e418a850701be1d7448788ed0dc2140c3e187d70bea220c03582cb10a91d6e26988110eb51afe47c86bf121e037c470875b0d7e243c06f89090a0a0c5447c869111461e5447688e1076a071c45c8507066e0cec25d87bb0f5204b44808825122648ac55088d0904b0c5436f88948f2b13cc45c850706720cec19e8e7b1216220c48988cf0dbe1f6c3d6812d2332240235fc6bf0d22141445c88f9062a0ce419d84f10dc2237c48484d5104a1f0c3eb85e90f2a0fdc47648df8a0a1b8427886bf0d2222e418a850710221d7426988ed0a061f0c3eb87958bea220c17c806a8d7f228c348850511720c5428386bf01be204448784d309e21b843ae88ed0a061f0c3eb85f511be220a3aec33b067a2f64365833907ed1afe45188f90a0a242435f84db11c11afe48486bf0dbe1b8c489806b1216220c470879511d91afe46f8883119e053c279869111720c5435f875d201d237e160806a904b20940dd88548d230cec19e868b0d222f6448448cf8bea17c4476890b122523165e788a30586)) (q (ReplayFast.packedGroup 6 0x207a42ec2a32619216e13a8bfe90b315e41bd48538ab20a0c42942bb85762af242bc0391ce5215622a8f6e90a731dc90248518a9600e41a5484f8a4615648269204909b02e42f79040908300dc8b1483f8b6e3b3241dc00f003e049241cc247062120de4cb8b1313960b2453944d989aa2dac5b984dd16bd135626c84e309aa2db226ccb6509b22d72419c7090eb520c60068bf68657205c3af88150f520642178c2f112ae0acc360832a905f1874997482d905a261424e8a50905b123c248898c9057040414981248ce30a1c09f8ffe88df19c4098846e904f1c9c95d482589ca405a40dc71501b9204e0bb82ee902316940f843ef839e38341f747bb80c239821fdd2d507f61eec89886c5073a43c23ddc0c525aa0fec9b983f88f2f19a40c04781819a009a3b8c1bf14c51d7605691ae8ce311b4854867104d90eee0498045015e158c2da83ba8e2f06dc0368717168d166e023910e8b33474c460451b8b36146c2cc475b805a30ba2bec57d25d91d567aa8c3e8ea307b411c4015802a4c4239bc01526951a4e00a869282b300540ac4153802a054a0a8c01502a11c8600a92fc8e03005482246bf802a3f52355c0150e411aa600a90f68d2300547e0466b802a3b92300c0150c0119a600a90528ccf005479e45e7802a179a03cc01500f1009e00a80268a8700542a1465d8b22426a324c213043a33fa320cdc70422341a0d6c1ab0359090621d82408be706ec9c345e180c64e822d7c3d52661150627e933e8a7f15345f742678a82099a29ec6e9253914d631b938285c30424170452d8aaa4e3a28fc54d2315141e0e0935a84b704bc12d43c78bf60f1a065c015044204ac06542678ce6099a282c62f18f5140e0669296897714f40e78ecd206d053e0a79098896f083c71143ed818a1cea1dbc0a70bae3f42096c6e502590bbe1f683b7096e0bbc2ec88a885df0bbc9b58e6c896f0bbc09581cf03ea380a1f6c1d1039e3c32177c3b705de07440e783051e1a0fb21dbc2ef11922454165885285df07441db8247096e12ec1778888897715040e8852f0cba38da177c12b03a2073c86886c105de402c44244b7897612dc45044bb83a2073415882af0d860cae0d0832a896f214c16189148967084c70144519e02084c70f444d8dba4c021f8c0a120710fb6464830111490d761d081f0862b02e45dd42ff835e08e20fcc1bd24e904ae0fc823d03f2383411f852f0a7a073c09541f987e222041ae817d02ee059417f83ed049a0c5443a886510ee175c29e852f0bc2209c0e881cd039e03ac80686c1236a0bd4139885d19be3c047238e231be2368c02684e7005e07e407a811c862b0bfc4308865062a405c270886a87db0fb41f8c1cf07df4dac81b43ed849238321ddc2490bc10ed696c8d2286bb4dac18a835d042639b21aec1cf1c060c5617f8861060a220217fc87b05fe2164161883285ff07440e6922510de0ac415786670d9e06bc440887b05fe0ed41ae885d0d1e1b5c1238877077220cc27a835d10ba0c5440a880f0f521f5c90885ef06b20ff443443b98db2175435342ff85ee074417f8857076f4d1414c42ff86ba217417f8880876b0ed442b88810c8e21ea1dac63d03a20c3c14c435d83a2073c843435b8bfa08e2178c6c90d860c2484982f0868b0d6c3c987a507e21ae48e742538616320a0a5c015188e02b40a841458c4e0e0c2ba855500620cbc02682790546230439c87371e8e1e0438487750e9e1f4c1b18c4b00e20d1c7ab82530be60edc05c8145027a052c1f7433d88ba31fa19dc2f105da16fc8bb43398a3e1dc219bc5710a9a165a196c0391ed60d2215ecda71a8220ec45d424ba5060af4125837f19a10c5e77a86291c910bee2ba92cc857b331c125c387071a3a12120c43f08523a7a106c43b08721094752414d8aaa0d22096c1bf20c504ae2ef903681bf322c61e406b8eaa1ca2012c38f1c29008e18590d0803b00c44614015802a008c4704015802a12ec26e8502802b005400e868d0a05007629f852d0cb612ec282864518ea037c1da801d07da1b5c27b802306720cf4354880f111e1f5a00ec3391d8d00562828015003a1afc17b80251f9e12ca012c01d0646227a00ec339067a2f3c17d40158a0a1b84095812d0976138c28382410f8a1ff400a86b30d52086c352401586720cf400e8bcf002a141c28284bb025a138c12087c7100e04ac37085010a7e14b432d8023066e1a242c484ab1d5a3a1c5ff401d8a0e141425d812d09c609043e487f1041a007444682c100d612cc42f8247104622c200ec5070a0a12ec09684e304821f243f887cb0dc20ed427b833b067a057400e83170cde0b0403584b3004a1f6c3468247232e2412012c247105d007619e833b02ba141c28284bb025a138c12087c50ffa04ac37088990d1a1aa400e830500d5007629f852d0cb604ac28286e1025a12ec28384e304821f143fe93030d1a1f0c3c987c70f461f2c3e783b509ee0074196853506720cf443181e910b617d405e90731ff21f6c1dd83b90cce19b4334866b112e11d441b812703761c0425b814d089a11446fa855100724b3200ac5070a0a12ec09684e304821f0c7d483b5041a14fc0128273058e01ac259801504da0af442d888d1f8a421a00ac2730a020ce419e8bcf097614fc296865b0a0e009400a84ab1b6904b61068505116a) (ReplayFast.packedGroup 6 0x4240da4f4385de1aa279ed19f1ded3cb62718b14964706ec4e548739fe62c8c7fe8896908b21cc44545098db621142844b1f89ca138458f4f1f99b604fc6cf493f927e1b52789c0ab015a009a0d6c157035933f60908123004d06b60d581ad02aa33f2729c44b086e394a786c28f055d15fe02b857e99a7059447a457d8afa334a775c6c10d9618820acc15909953b9e175905a980744b4601414b85de052c0c14ee5a596083c9134ee3883e0af2770c5610ce9300e5e5821118051d2605e87489da334b41088e0a9d7b005c1bd467590f6196a1b7c67506dd3a7e6a782111c493a1e01790fa9d031b1c36986209b83084c10d8dc09c7f38fc65c4e038426086c7014c1f8d86307a5f8cbf116c539f601d93a89a2b084c10e8d149cf712146894cab8426086c6554e799a9a086473648d191a2349273ac21b1a4539ce29385330cb539867628e9907023c12726c5291e9519c601686709c7f083c6614e2f850a45e270ad2c11c553836711820f1cd938266e3820f1ba937ee14292c49beb2d142564ddb842632c2657c213195d373610e8d389b7316fc1034db7809e01346e642fb86620bea467c8cf1ced22ee5728b4f11762c126dac2e71b6a0c742be8db505ca21aa574cae926cd36d610382050a6249aa6d7cdaf160a0c0456c4daf860a0be457249a9983627a44d482c1139136462d985e484c7098c1884c1b98360afc1658ac69b0f2ecc0f449df93962c4c9088b0a935748ec4ef48c3a2d203a44d589ca81d3230c8b2407981d201e26b8c283050a36926acc143028e326a6abc047241135562d9869a9aa702648e8449d893a2a625cec4670da9038e37086d7173901e607180ff00f132f665e8e3f070638ea6a0cbbb1b7134ce89592fa9a1b04fc08f4cff827e368a086c10d1ee5320677d8cdf071a3a62540ca811105316e3418e9a98a332041e88c5a989331441e88c4882a702ac0a942e78b7e0b9a67ec5b10d3533de048830d04092a8600b8aa085cf0b9c1034ced8c663f9a673cd550d063562669c4f906f132de36482e3056532b627c8374994f0b7c7b9446f831211ba645c447112d2c8e44b844b1fe525760878026857729dc15d89d492ab257449482bf12a924fe83b86750a8524ee49f891b057e24ea55ec44b1ab1161e48a8b2a86df0dbc2c34a7b957a29ec5914c898376248263ec4e31fc931ee78486831e09244e4898ca50286339a63bcd331e3d31d621a844b1aa5319e3198c3d90e63f9a617ccf319fa10cc67b48c391862ade1618ab697ef17648724bbb8882110c21e8eb08cef19dc339854296db118c6ee4b6b84162b5629c8270959b16f436a4149829217ca565c7e917712b0e6df8eaa956334e469683811a952a8600f813895030b940da4a7b85862752463c061118d29ce5398e810d0a39d2539c6830d0e39e251bca37057e2632531c03511f928f60e384b093cb394473583811cb926ce2f391a2932f4854710499599da472c666838119a500966568995004a32ba4cac381070632da4c0c73b261233124abc3ab08ca0ec248bcf631f350cee048833b040924568998ac29227051c09f8db2922332d409f8d708c73075402b8639055216c42a149019202394243cc1d500ae06d43338878921f06a40d18182921b05cc0b381b492173e24277432d888205048d8832d0eee0024385875a92130a0c88f49078ac21792482c44b051a45e2481c6830a7e41a428d48dd91ba39ba480ce6907a2397a47fc045015d23f62a58c7c91f728f44c082cb148923e604780ae91ef040401348f581da03940da48f38aca44a2478c54d0aa63572443c8871e7523be4ca8664899b056426648ed81ea23ae1518ab091d3012c04148e795aa26cc9c448e5962e0afc56646a38d461a8478448e38dd612ba470c55719111dfe3bf84a091bf0b2c4ef48dd851a35ea46dcd47043a3bea46cc63904d9235e46b8d3d0422385a46bc213043a3432263c4c7035923566f88dcf0d4637b2267c693099d234610d88cf8432355a464c28304ea35d2463c46b14f5231604d83ce91870afc1658aca917f4b7491e48bb85f22e1a45cc6a901e122d605e8fa685e3096418482f091630e5419e48af8ab24812456c6011157032c11c48a984524e7a453c27910b9229602f805b036917ee0d48fad1e6617ec1fe48a3871e45e244fc04f0712227a450c5491e85227e09f802d00e521be02a805310dd03be07781b4913b2d1420f489b8aaa400a44cc15f0369225e44b88991b5e11146c34899885a10bc6c8489793ca36e244ac0990369224e0e28155061605fa1e5c3cd079616f426648918ac23f5c811862b0c5a20bc2ef47bba5ae196a27cc4f90f7515f627c857c8f2f13e43cb482f89f220ba447c4f9248d16c627c85b0911b13e4540488b89f24e72444c4f92405221627c938a910713e4938488189f24e32423c4f9108d023e27c808e8c6713e4319487b89f24c1243cc4f91c11030627c80c08c7313e431c487789f2433243ac4f921b919ae27c866a90e713e4873466989f219a2438c4f91fb121be27c8f768aff13e42bf40ff89f203fa36ac4f90da906d627c81b490db1b5c924486b89f21eec1bb45458c62151227ec5750fa113e663384f909fa121212bc62904ad21a6017916290cf16842a14865a2e22152431c02f21c23edc017917290c30a8c460485f805e))) (q (q (ReplayFast.packedGroup 6 0x3c561fe80c926dd3c4608488809cc7398c694416382de058c0da46378c6e4ee25cecfc3097e2e74120409f813e179a75ace971de210cc7834eb1865e0cd47484ead859629d2716c45d226136ae2ac85570a9a3ad2120c6331fd10836120820d1c5a11146d54e2d841a3c44756493f8d8624fa120ce2d04823ac42138f149e5b13847964f1982ae132a456c25f115924fe36486cf127d3a8694c8c831ef53a767aa88c09b7b1b2436786d1127d23162da88c49b5710bc74e48dda09a237263acbfd1d492cde09b8679098e2f3a2dec5bd1f092cbe0b588f8911f05cc0b3888e95f736f47508dab086636324b2c69309a114ee57d8b2f12ca2d0c29d8b36985f30bc63a8f191a6d3f8e02685711fc5357e34286871abd195e2ec865690d713e40da886b0192009a44ac095112946b65ff8c368e57084c6b745db8bb61caa8d1d2411501467e08088468ce31a0c2a48670a333282c4e782c713352abe1618aae8b730c7487c85b89d7b0f1c75e459f83e2186c2cf51739de610d46d150419a8a10d467a4b1d892a124c4fb459f8b3e2c7411f91832081167e05082470b3e1bac2d2861921c641f4256817d02f22d140fd91731321460e9cf9036963b1694123859f0dd6230c5a281c7095a3d9215fcad1057e2c724d7c9cf058226ba8b9d129053d223622f888ca2e300640688108804b26541098024a2d30a8c68e50d7860a435a8b2c0a711653f7603681bf1fba17ca71fc6dd269932ae6558e3e80cb04d40324e5f9ca2397c1e98e6c9c3b387453dd27714f61992674c6db0b0d328e651844b19d12af655e8cf880cb033403247558eaa0d8a899d27915fd43764b382cb1245387694a8b0293c31b1498b49a7968227841658afa9023025c1e7459f83e22044899861b134e08fc123859f1c3a2d142579165049643741bc8017019a2aa468951659b1247aa70ec61b206e4e7c82088c2934f186c30c8811226609242cf89a7168a45942578ebf1d26336477d824b009e15446098d9d043605dc73349a7849244cc408861b047e091c1b882bb135212c466c8deb1df601b410d82131cce2e1c70e89a7224e0a8c16f8e42a2cb2d1486e8379262e0034057515d812e06d280ccfa12032475a6d4d0d9190636a25b8cb0f25662dc253bcb45095526763328a770596267219cc347067223f2402c8050d1144ce89981f085f30be44ed830113712fc65f892910922123c4fb51338b4a12327f1cfe30b2944c6319841aa25321ec9a04cbf850a09d465f50fb8532457414f50f780c61c0287ac00d06f10b4e332848f092e2672035c2d300d6074a877c56f10d1030e0e480c2a1cf4c2486e50e5852a197a463c8c707fd080e1018238a1c3180c33180cf25d1131e26381b4a1bb2d141b991a30b020ad2866c6032199435677d8e1584263872702ce150436084c70250cd819e08e285ecfe905392cce5998b30a083186c7cd42018402410217cc30505f2271a85bc677056142864fa85d513f1427e2ea8a24913b227489c509b93ce17544f54bb1a3be2c4211ac329064e0b9c5d89269046a1b541568a809f4704241384659808e4bba329c6590a3a194a7c5cf8b1f46465284cc7650fe24222849c1250202390a848c091108708b493946ab908618321f6c6ab07d91f8e0178337009a15c43ee87e31e8a1c240ed907100e1421e1839087232d42262ea860ca10f1ad41dc50778be23e3283ac6ed21a141ce084826e9cff1aac1fb4d5d9a960e0469c4d4187c231c25ddcd411775349e10c8d5c91a3349c73f45df8a72177a467c8cf043a2342834ce3504fa35ea829c6db22a5413614592a0a08b153480bc57123053a967528fffa02e3ffa820c0cb06b540d66a5821d1e0939e658589cb09162c4a420c8411b4539d673c821d1ce934262ab8f26842b342410a4d2f885234ba13fc0fb006609fa819c603250d40961a68f5aa02f0f7c96850119eb63772807c17502d206d2806c17102ca06d2645c26f24ba211a084c1050211225e2348461074d21ce43988970892322a2dcc5b9079121168d685392725131e2638844a00716e41e74acda4ba21ea2dcc5b91599107625e841c9dbf3b7c1ea8d4e9fff34b41ec8e8a9d7334e41ea8eb89ffb32148a585ff07d93fce165925a9e433c849cf4cf3807633ca536c6b514d93fb686789169fcb3f9c15e4fe189563dcc9d38bce9e43433c7b14db19d5236c42258f2099e700cc01b8cf29e2310b47884fd98be240422efc52b0bbd3f5636583fc9f9b2c247e2cb63059627b2339c2b10ce6196a196c38d0659217e142885e9f830e1c9d14671886e19c2195c4dd06551e7e2c0879e9367497c4d947518c061d4232ec6df0cb9038e36f80e29f6f04bc8194faf807643827d5c4bd0a520f3c00f852b08413c8e03f807b01020fbc013457f83aa15fa005c3330015222618f88888d23495c34848418ae22102753cb13162a19145844d899f5e3bea6a0c4391a812eee6c48bbb1e4536267538ead089236226a0c43f1a813e9e14e82e1053d2c965928b0f09ce2c627bbd1e30db62caa76dc2b324ae199a752cedb1a920f5474a4c8b8862322c7524f6b9fd21342380d2570e013d2e1648b1c967f0b1c1628a0a94f70b144f44a6196aa27ac1658b04936f0b2c16089b685772cfc53d42b9857629844ce82b91361298615f82c514c12b3e15f8ace8213) (ReplayFast.packedGroup 6 0x7c2974cd1511ae0e049ae4577845a15da540c1a703562a02235c46b0da93bfe77f8cdb11463a52970ce6b0d0639ba6ccc1091f463664153808ea5bb237433241998be217540cc42b7851e0ac20ffd2d903fe096436786cb056d4b6e2a1860104053c5655088948fcf18943f3488f9062223a49fcf15190d11b649f846c80d3002403492dea5b3007c00781ff11554b5e2b283529137112c44d51998bc231fa686c2831a19207e28f813f103d45162ae85a6a1eb0e348bc4bef8aae00bc5f7481f9f0201d2016c02d051a207a801c1790fe53d9e2b1910a9e974f0415844578abe06761cb9338810f1eb40ce808708ad3ab61c48c569c9f3d4c6254e1b9ece0462077c0e701dd222e801801f11152cfe8cc8e1b167e3d2a70dcead0cc9184e3c086129c1f0374414895e9b33009c0f182709aff35fc7274d8b869e0d4429390f49b07256c51f8b13162213fc4e545f79b3217dc6c583d71b0535fe7078d7f041e086c1e88e1aa1d7093411781f0a1674a5c0da50159aea1fda7fad0e7179d3d662ab8285228a074a463c1af118d2ec65d88f589c63452c7184f959fce08324a9c12300911f66870824c8313062487c90b28807254c20147b983da167a38bc7c9032e405227fc0b70be21c5a201c4a706d23e5427f83fc868b02e47c983450e1d0656336868d080643ac3d387a90f721f640ca8ff492a70da436286cf094e254a6d4cda9076133ee187829e99e309641054b2399e2084c67d41c183822c3c0dc89f2838307045914a89961e27cc1628a88904f3d1441352d1968a230a966ce991d160f5c74a440587ba10123ddc55d0f754b2e8898e309f633ec477d515d87ee0ff40d7915ca483490439d529b88ca4a6a697c43f22f1043e0d4810e97634d946978d3696532ec42ec8b28a58306349714f438386061409081231e854ace34f881ea54b2d8c24f89eca54317c4809529f9be24b2466f4aa981222aa28eac377094e0dea8e9d1d323a94a7629c8f98a537018409c51e1a6c6478294ccf01043a3522594c5d7165142861c48d3896ef4d845bb85d516e92fde1248bf704924282944c4ab251212c294bc46118791bde198804f0ded4a562b881dca52308746f84a9b95362a7c2e98a869e8705ec7a181628877109421d8ef49dc73b8c14e4d2fa76234ba92ed3811ee51d0e3a1925ca50f01347435223a4460a7a941c1cd00c6009a940cec519be4b4c782527d8426389293cc565267149de29c9148a4eb2c045c38b4aa4e72d3c5c38b0496d7026408482e916d536f66de84749c1f083c10d8e0ea4e344c4889824aa4d7081c29891d8a4c731fc11c90cd24f938c663f81f095ab0b7c56a92309a2b34547184d0983a64aec6844c899e0a084c71045078a0e32224afc50724c606dc4af410f835e043c3c04d178426345a933cc11235d498e2838c8913a9380648b90369b2f084c70045f787ba0f4c6cb436f8bee0dba237d0a908dd36ae0b988f8964b0da473f4b1f964a2c7c6d58b089e5b353c1468cf49b573cb45924d679b56359a644c1bf191125ae8bc8c3691b33fec401896a84d309a446c50179722137c5c44b2f80862cba265c3cb0995034604680d09acf2bec80b8d66935b26b44e6457f8afe07a292fc39507f11a9636b86a492bb05444ae49659ce645044b24f6ba42a48943324a999ed62a6455384e715113dae7b58a8709c62a3a7b5c4e109ca2a7a6d4c85907512fae9d5829e886303dc2188bea97331c240048072971707b4521c1eb0761135e26b84e51715136e27084db09ce2e62472ca4311c9213636c884c995b3d8c6d446378b6618da071c50101c52eee36e92fe8407031c1014751819e1d4211bc5bb046d23de0e888f695732eec9df46938d263daa4c0c37d1301052e0e1814a8293126c0a44879839a21e231cc1d10c711cde2b08736899f133c2958fe885ff097433b82b50c020bfa521c2cb157128de51b8a4286db0db4656525d97fe3a5204fc1a7035e027a456c2611159496e7289253843234b256fc1df11550bf618182fd060e2b7a925cf73095511ae23581b4a04b409486652498286051c64f524783be09321dad23d076908de11b9240a2bb23148ae936e9337010c6088124893b077c5a242d385a612744cd5245886e399291ec219041e343a91dc8c11d09482e0f581ed241548e634188a09b7b1b0c6de5225850a4f0a90ad29f0d0a1a1c783450380f6078c0998502a41b168c2b183b098b7316c74b520983d207c235fc6770d7d145615882af0d861452902c6cf1155480e0f68b44a3fb16840f281f0a3e729e4165899ea3c745640f851d3a3a611242178d9aa3bf00dc0198cf4a3ab474c77784371b3d474e6d28ef508623c0a267cc9102ae133a834cef71dfa10bc7764e6382da05844384d75802247f2263c46108be131a656c78107f90c767318e5108663992134c31d04d1283e5078499093627da12fc25f1e4513fe0d18f64851313fc656427ba0d20a2413d8d74a3a31ad4804449d893a19928e7c6df0c1d2e763198b9c9cc7398c72d5011a0220eaa8e5c6810ca13da663f8f6922b1133e7f48c910a66133a8e1c45d083d46d622e8ddca35f06a40d1817e97fb025c5fe5131a50244c41c58391198d44c674b838d19b94136350881e81c7038c36d86e517411e0606487809ef73c1c74d838f19c13d5646e91491c6d)) (q (ReplayFast.packedGroup 6 0x403e2ea9008a01b091411e8a409f4708c41264db3843a2c8a684cf871a1133e66d9821d19f11b365c7802f0d993d9668183e11be1015e02b90a889fb015c27e48c780ae231a486c05712193d0e02b8fa28da7015c3694f1580ae4862235c05708d53c4602b8f149b33015c6cc4e6380ae398a447c057111d225602b889481df015c077446d80ae11b211ac0570469222e02b888a9dc3015c7a14e8380ae45725b5c05716d539de02b92969c5b015c770428980ae0a22263c057098d090602b8240966f015c59b4e0f80ae38b25cec0571739058e02b81629a83015c788488d80ae2232676c057233d334e02b912891f3015c47c486b80ae21aa645c05719d931c602b90728213015c0844c6b80ae403a0a9c05702a530f602b8c3c98cf015c8064acd80ae2b3233ac0570ce915f602b857c98c7015c66948a580ae229247ac05711e9224602b889089f3015c27c479780ae1e5a417c057105d16c602b85b0910b015c442488380ae220a440c057110130de02b931a908f015c423408f80ae023a319c0570c6521ee02b887a8183015c060487780ae21da334c0570cd121c602b887081ff015c07f46d580ae1b520dac0570369300e02b8c6697c70e448f84bdb80ae42ca5eac05702be33f40b584f88d2b1a540488c0525da082234ad3410cbe301434a9190935f111c4d74bcb80ae322c00f9170976b164453f4b99836e4152599c38b27652afe924927e956f2adc5894a0f941e2cca282c05708ba141255dc43f08823692202c4051dba0f447804237a19e4e7c11b49af888a36924d6c55f0ef123969008b2e8da31b4410c821d1d051b466b0821b1a510afe312843701ee2f6a0d9c21d1ced06ae0d58abb135d06ae15f8a0a834b4604460410d821a4a0a02bc1b3034a06ac02b81d5155a07c2363c51f0e5a1fa4141868308921a7432943218d06369218fc72d0fd21f9a135d3390a56445a0d9c26b063e06cc1904473851a2e62190c26b17aa087455f8c70863f0e8c0d5426b8356157c0d28352836323944d689fe834b06ac13581b1073e318c368839708e60692135c31f04d6015c0ea8c6b01d607c218fc26b06ae06aa18dc55321f909ae13580670366446413580670b4a45ea135c26b176906960d2848484d706ac1d0826b034b1b1c0d581a51eca0e7c1d0917a835706ac0d881a5064245cc18d8e0f22ad0c6e61b91731a820c7c18d88c283f7152c84a41ab835617148b980a1180506ae0d580a1043a300a0d5c1fb03562f2c10d8be2a2e745cc5ea4c3181ea0452601c219180630c28d1c62f222d45ce0d581faa25f1174627512d84f244225f2c68317c9446e10d820f1ae5365e6cb92c2a20b0e443ad4e538a720f3a6dcc45d1b710d3625e834c9a870d243b786f90ee61fa432a85211a8536e620e801f266d36067298d809b571fcc25844fd82ce23d46d54331866213f26cbc21b1b2d1cae3958da289ab135c26a48c7a73e220c6dc9269118e1b527ecc49b1fb142a6055815f0cce23d27d5d10b0a4e4532422cfab0ef2003c00888449ffb154c3cd87f91ff9025e04b878107994286393872d0dea1fa41b3852110412e6601b88e1223e2e643974ffd8bb24aa2486c173252e243232bc28d0a9e189421b93590f361fe432b4079835601e2428c44710a12a0601092da8b7706a454045778b7615da597c54b25250db60d58b2e8037006c1b644d789c2135a4afc0811ff921be0d5886e8cd706ac33547b983de1ee2463c6cf118d22664af85078a02141a101c5fd0405151e0b582ff835622620e8c1d105fd0ce62a38338915b0744456488d911a33b2824c2731ea941061f091729ea70f8482041538386054a1b6c00d06d93b3e2a491ca9d3b3a741b14eafa1ce42a2433c5a310cd3a0636f86d916a9383e2db912d234533ae1408bfe83331b640cc4c518ac6308a613d27d1e1121461e8885095ff00bc01b8c9e805b10dc01646e3984e1b843718afe984f2d343748b0296cb06fc8248e0e95cf15342ac8e96949329245b08b6520162b9a2ffcf5b184e17fc39d80c90a62149c7bc85e5206d3126858829e984f17fc298939f2481308614e91ef22711c0e1c18c3f0e061f325fdc391274a3d4c8a84bad80b2092448e4ba7807a4c8a537c2751c91299664a90a11a9525ae0d481a303011cde7b9863916891b4e31792968b9331fc86692e724c515069148c7f056111e67578ceb07063b3a1fccddd056104ce09982ae835706ac88c8aa518e205dc10d8c2684d706c43688c63090a12341cc84728357015c0ea81ab0b4a07bc32c859e8357028474081ab06ae09aa0d5cc2103560dbe0bb82988357015c89781ab06de13ec61b8559184209cc14a847901a607bc2a0837d25920fe22a0c6c7034a12c40bc851688f306ac1b784fb03de1ee488c43f9974e083c5d6436f83561b4c363836f0a824d021b7cc630d8e06947b2848483570fe41be831f00ae07540d2831b03e2020488c85c918c614646108273057606ac8a3847912d506ae040911907de015c0ea81b10da61b1c0d586d10a820dbc238910502f21cdc63545c980ae07541fc81f101024464303837d221a0e7499385c904e6266a2e4c5c9186e148c8d687290df205e4628929318910fe602b81d5008607c40758bfa87ef0e44290851d22350bf617e8a6f06020c14532423787ee08dc1fc52ed8452) (ReplayFast.packedGroup 6 0xd7c236cc3906cf022c8a3801086bf0d7c216843506c32fcc008817918d10d7e1af876d0dea0d821afc08b09ee13cc27a846d26260d7c208840f00060024079851d0a42188c1a4836707020e0c3c1873109d22e945d58bbf052635aa274cbf30fee09cc291446d8f3a1dec1b0cb4706c207bc63643bf886a4c4a0a6c38d209d00460a68011077e05ec5f9401188da31a4008833f1efa13cc278864f09d511b62368c7318d205345f98011011610b4630862f077e0a547eb43bf985208645eb414d97ae004401a84f309e214b463983e1029a31a42238bd114b90536008852d18e6154404584e918c218bc5eb84f709e61714636814d189a143c632844107160efc62c939518a612f45bd83691679143e2968c730b8a31b40a68c4d011613a46308bd700220f842a8862f09ea13c4897845d0216314c29a8c590b5e2d9c1be850d0a1e15f20a6cbd7002200d41c0814c8b8b022c2748c1d18c114b62748c6118ba022a274cbd70022022c21a93130df61dcc4068c73115e0f546158c588023022c61c856527220042236c21d17ad105e602846c802310640088c3887c745046304011811615945f984f709e20f8c3c584e926860044009804118ca2edc0a0931918c218bc42291c9189e056c59289fa87c7105c5eb8c69030e0bdc18783e3031e1ac435d807d0ec61ff43c3808b0c7a1adc35884f10b8a178c353907d16e50f8e1ec83e318b231446394417882e3194274c08b221a2edc5f9913f269231b4626854d0837013c609441797e6022c20d8bb72632105a20dc08b00821e2a20cc08b1bc230e220bc8f318c10f4e140852286bf18a407d841685170e2c2a5834881172a2c63c8bd706be022c1458c39089631c2145cc7915162f5c04580451e520d442af8c6d05162d5c5f9428b89ee110c632937f072a2edc62691872641022e1af8a8b17ae022c6398c79051630e41e98c6109e61dfc32b8c7087a70d7c5458bd7051630e402284f709e613d427888450ef20d4429783d316fa2e245c284190c250f4e1458c3906be2a2c5eb80450ef2157c636835118f213dc27a83d316f2129c5bf8c6487a73d8402283510806106a145c35f18f2022c639854f15162f5c279803b051631841e9834b0eda3d441de852d18b10f4e1458c6107a631641a6821318190a2e01d84f3263a1f7c32b8ffd17e60a2c59a435f98f2022c6398c6916b60d7c61c83dd09d2193e3df8773115d0d7e6348b5b011631cc63c869d15162f5c27b84f5008a2d5c5f9877906a2157c1468c6d06be31949bf8395176e3134990804f21410d7e1af864f189a0e645db464f8d0213d4278839109421ecc3d887e10ff6193a5abc08b18e62a2c5ab8bd696b7022c6398c7915162f5c2248bf316af086c59ac177185109ae1ca826a9517022c3c3c21d18e51dfe27b84f509e200a45ab8b5f08062d6a296c4bd16b90d7e27a84f1070a1a043bf835e829b360c545408b98f22cd4296808b029a30e2260c4c117b505365eb837d0aaa16bc0a68c58811714b41be8c7901160e7c1d0839518da2edc626835f0f061cc4837932117e5022e63285630a5a31e46288c590f0e1a141be84f509e212843d78f510116302c6064787888641bc5f942418c6609047e1845f097e1b52296d031187214b463c855520720efc2228c690f0e2fcc296903918f215541df84330b5e40346308b9d212a421c62650958bbe445a843c3810706413e63681ef176d2e7630e86170c362e746368381189940e659a8bd6a01b14b48188b3518f22f5c61c8c650aaa10fc1df452d8a5a31623c3d0310a5a2cd43c38c7897a34cd43b9478797ae316461c855508960efa296cb3518f22f5c0a69031187105363c38c6d0a5a31a45e1814d089610cc5f98a5b18c1053601a814d189a2f44396853e97a313d427886fb0f664c746308db918ca1a041c584a08a5b00d42968bd10eed1e1e2da8ecc877f0f541df8787209d350e2aa8d429efb2f5c63483df187105361c0814d1b073df41af436186c22eda59acb350bc531c60bc8bf2968f0e041af4b3586ae30e430d8c6d166a303463c803b168e2ea462c808b0f1a2f46398853e975346a48aa4b4798722cd4606824918f213c45a3820f185205f4634844512dd2d1e050823f0336063c06e870f1f5230e430d8607007631e463685490d7a13c43418a350ae2200c52a4b358bc608fc86346998d324a8a545c55117a10d8627b84f5009e0e0c1b043bd87a60ef2529c0c502a63ef2528c2ad0b3d106e276841a8d771af435d86b114a629445884a5389e22c3c27991a91619294627b8b0709e22c3c27a8b0b08062bdc4e58b13093e2d1c2c887ef100e3a9c3444a4f9b062bda526cf651bb129069328a8b0bb22aaa51cc87518e128d63418ba90a7d1d763ae8a7481732cb457b8b3512c602e436e8305207128a60bd8fce930b08848064937a1321132416c82d14a226141658a40905b20b4806824c905b293c4c29095149a403449b882d21da1f243f887c50ffa294451482c3146a0bc451c8a5321120c043478683077128a65278985212a29348068937105a43b43e487f10f8a1ff4514908714a542565289351059228a2843d235210d41ce27c8c3a9483091c520500d847a40323aec303060a2a7a14dc1c319fa1d7414d8109004d2b3e5678a06a01b40344c282cb14a141562ea83052025))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c28c415d82ba119c7c445a7829a169a21dc6a90d2510a621d8eef08523c0a32ac14d0499194e02293228a9f153c32986550d3a189477747378d3a39a237dc4e509ce281a324ca25131a402c4e246418c92190235ed11f0e5e002441946bb829a451235bc6170c3a38b2326c64d1b491ac65528e748b03364441743ada27e4dfc14f900120de149c294852b1dd608fc0f883ad21f607a486c80171af90eb614f906f09f64004294902107420eb414c8249047e07c410382a706da08520f2cb4503ca1cda1fccf7306f616041fc46a9934a0b2c557469395662b7233dc6e919d11986780869f1e0504a6094921a8267078c099412f98c604bc7894657946e25ec519464f89c627b2309c14d03e10d1609481b700da0d12262c4c5111518062b88a348bb71ad480945c58db21fbc40a935688e7152423945b98d0200dc14688e122c61cb429087e9188910be21791668b5f0d6433145a58c620a4c9cb457d80a601540b14535987a0af2296c01721ed03467d683ca80b7016c068451d9932086c64643ff80a60ffa287c9e3163a4a9227bc21d1a8d13d62ab8e8689e7154c470869d0bb513c613a8f1c89d700bc95e44e9853a0c3444044cd806e2384397871d051a3db2261c91d02ca05c443844a3880a4b32250c04303c604dc7b9808f11ed11b63498c9688334b4425743678aaa4b3a15cc2b9108e007c1b38108881f370470440ef81de07c21dfc631052219821decef31b463a646868cde86cf08ac102414d829a1ee21b0cf3f21d90d7e05b8b64862b08840958600857308b49344195a23635ea008c0110329021e008808683370044840418f802244020c0c0110fb505d600887d6829b169489e41078742408204bc61b1a65022e02a90b0802b063c1248c510b6a3b3400a83a700b2022c987890717660fbc123807f012e0f241bd8107029a1314233882e829b41942664107826e225c06cc20d0355025e62885b51d9a0e9c4838ba717662f0c1fa8369012e007c7ca8106812f042c43b84851e7a3f347718836802b022c124818f174e185c1f7839d127e055c04b8a8d078a0ff40d18181002a33f487c8838812f16d41248617079a063c5d3839d127e022c5fe8247012e314448383ef0c3a03640d084ab003e005c007888d26d2133206cc24909562cdc26388c306e245940d540979e5646a41e4408b8c2e063c04b839d02ea053425e91a902f611dc269824918a216d4483861d048e3f840cd830d053a3504058808b01b22552045c249174e022c61740d9848e09245d380d9011630bc5678b1881b3019c04580d8833709245d382f705723fc49b68d7114ea0d7c49d4097833616d40c78c511d9a2ecc5e1861702ea146427784bd02f616d448382bd074e091c03f82490b6a241c1f7861d105e07ac59f817502f616d4186829d062a0aac12d809718d50c5633d8d4106d22ff20cdc18f0b6a185c36084c3273220441fe839d21c613ba0c7c24918a216d42f28ecd17662f0c48383ab0762091c0c7819b1b720c5441784c31fa605ec1868b3f106e49bc1afc0a7185d0c562cf846316da19ec1fa8a5118d5066e83e85b518a23b341d89289049231442da8ecd0756066c30e8247076211dc48382f710e612ac1b484630b720c441398eff163e2e1c5c88b5f16fa25bc57580a70629066e62885b51d9a0eac1d8819b20fa05b4255895706d22ff40da419b8b6a3cca0c7cc510b6a3b341d583b1211a2ea4942414d9d06321a085cf232295041e2428f3d1f99022e7908249174e07bc81b8607076600cc76882111c2638844cb81eb011637143ee88e500a21bd492a87c0811707ac57385b50c0e46dc2ca8a35120e467203cc55d10f6150a008c01100f2022c1b391371871022e0a68c65067e01e40cd839b011615742bc87b90b4d01e61af8c4d00f205346328c6d020e30e41c7810b06c231841de842d031e2fca1b0c14d18ca041c61c808b234644bc5f980f3088e4492085cc6d00f20534632810718721534045810b18c211748d1912f083e2fcc07988c9027e4b7a085c3bd06c1041e008808b008a0e544d04079976e05346328011007a31b4207835f011631341ce805900f22fcc28f87270f360efc630845d225e3214083810b186e020a03cc0112162204c0558078882303cc484440f81160d9c5db910d18710ef621a931510150d9e632814d86ce2edc0a6846d08820e340a083bc86cf05340f78c6d028605342368441007213d4278838b1dd20a2a0a6cbf3029a10620cdc35f189905360a68bf30022066c0b5836683370044045862f1fd2066c1f7810300860d7c046802700ba31321b3c01106ce069c2a343678022022c3178fe906be06d409a84690cd605dc603820f1849066e08180431026057c0b58f130d5204d40da414d8336051c0a6419b8336413a0a6c19b029a0d9a1f1c86f21610d9e01d836718c10ef627a84f11dd23eba1b3c4f509e2109c25184f309ea1ebc3d9879b0ee6103c28e834883370e2c27a84f118c2109c7d787730f661a1c250418f8a9600c41a4876f0df21dcc3df876d0f36004405086bd09e6063c0cd86b109ea13c46308411081e00242908bc102ee05e42ca83b71fa213ac10d8c2c86bf0d9c1af8011011630e463083e30a5215842ae8c7318da0e045a3877d0dea1e243b683bd237231641ee914f18d10f8e04583e306bf) (ReplayFast.packedGroup 6 0x7ea3edc0b103263dfc11c44cf899e3c623bdc3c509dd06ce0d98d248d23395c348467b8dd23dda244c65705760dc433d835e88ff09e43ed412988fe04a21a2c489068918662a48be4846b08a411a4537801e24320f3c53703cd16ee1cc877a8a5b003429644eb807613aa0cfc19f0b7515de30c857690db06a443d401b835e21b200cc01900351376566854280231374008493ba68a25922a0c2590a81131e2638c02924b2aec55e46d3835e1b4a43dc19f16d521b60d08e7689fb0964157445f8c3a185c319842108be322a134c269055213f241ec54d00d51ace8a18c550dd6185c43d44bfa2da147a22fc4bf08be20ba344c87b266506168a58c7f0b3d060e0c28183262e4c92327c5d309ce182e53690128bb71b6c74745c58db63b4a2d2c50f13e627e432785db0c16143c2e281c113e616944fa90090be208f44c1460b93f216942ea89f48bb716942e289cb0a1e27cc4fc89f5124a0c1485289ec8b8b143c4f989f90c9e143c4f989f90b4a27d41228925037e1754803900f0d6a142434189f68a1f143c4ee85c513961bbc4f689f90fe63efc98f90db13ee134c23b89ef13e219b4346832b0f2a21b22e2c5a513ea27e436c85d5060a171449281bd089a1d8c3fe89f713da19142ed86a68b8b27e42d28323038e143c4ee89f5010208f44c1924f137a05542e292ad106e0c3477090de8b8b0c8c41e80ad015623d433388c28a1f27e42d289f50a1e08ec7e7898320160c2c4de450f93f216944fa85d513da0df436c89cb060a27dc28786450b22171440386890d661ae430586a68b4b091c2d289f3139627b45f889f909c60c147f845a5939627dc1248925037a46a483e89ed13e227e426983050c8a169248acb71170e2c4c4e58b07203228fa487c04f21fd1de606f813f06a1160e2b18d91105e187430b8247047e160c2b18d91181641bc3bc800d03d20aa4716829d236518e62f1861d0c2e158c123823f20de1de4794800d001e010486286130bca2f0c5d985b303d218e432d829d23660ed228ec51d043a0864661490d803e024445549099c063832479cff3144a0b1c4d148d185060a046bd486f807a05dc437833a911b1a14702428b8a960a2a445d23b1bb122168f48ff3133e0b1c5104881837a06dc4eb487186fa49c2432c81d1f1e3a920f3c5270a62079c85b48398d9232dc159828f19d920ce5618dbf1b1e110c75b40798c3201e240cc03b006634b204dc781004e026c39d47ef8386221236ec037251d026e04d81b4821b2d14086924c8b4b1b7440c901a89671fbc2598aad07320e841d18e6703d60d5c691837d1cd639743dc8dcf00661ec49588e6f0b4a3cba409cf21042912ce4058d230fde21bc736804109660cee177809102be05ac47b8027067608ac07f480d83d63752405c0a11ce91fbe6bd8aad07320e841be83a31cce1ee43f747e1853e1f823fbcbeb0cbd1fbe7358e5d050600dc90347e194e64b723efd2e10cc90c7e18f88e08fb71d2c7a282a31eae002494a47d791a2086c69343ff80b20ffa3e0c5e31ce91efe2f880b71e76411c11247b98d0e39aa3d9c557050a1a148838bee8eb7445c299875b222a01740b147b1850a1a0c90347af9f0e481c36687ad85862e8a35dce730d751e762bc875a8f0f15e42d3478385962452145c38b274a41fc145426f803e4b64137477f8ab6169a3bec3c1053a19923adc39b23b11abe0b0816d036913560539062875b14c429485a6870f08ec8f9866486a336cc59182111ae50a6e5108b5100da25d20acc051070e21943ad414b9f6612c2084c0ab0cce319a02fc109008a1e2c02f937f0295017e9129137008a00a414f829920de4004083902102f205ac295815906fa0eb402f87191c0e13541a880af011a0a6a1a8cec51e0a337c63d90ee85370bbc5b781f11b32145c36090d880bf0a7c0af82ef01ca02ac47a829b00be07c2084d137008a05dc0b88351035e3ca49bf878b0a56052c186829d021209c414e82a703e113f636a82e3108d052e022814b02d645f444280fd01ca0db20a5c1591e5214ac0b3804509fa1abc210801f0032052c05746af82b23ca42948f9920a2059c27e890f24be23748e98a87152e2a4435790f289fb056479485290a560d5c0b3804502ca05c41a881af17b6474c27e8d7108a21abe54b8a8709be2a7a27ec719130a45da0b3c04509fa059a265c4cb1b45059e0228029226e1e2c1ab8f6102ce243438c817d02f223743578e0d0e5649f491f877d0bb22a7a3bec21b24891abe0bc817d053d132e46e8da51af64acc6cd416782fa05e446e80d304924a0414f8a4082b301140ac8f290a5e13b40b384cb015623d42f384aa8997056402284cb09fb06bc27e44cb8ca605640be8179008a1e2c7b0871919060a7c4868357226e2f648248eeb148238320acc6af200214bc295802902d6132c02288f90ca620c40d78e7702b11abe8288157008a00a4794878b0a5614bc2658653015e20c460886af02b202347f38bdb094e05c40e29049053e0bf454c8e688997055c07280ed01562f6c8d38fd509950d46631834f82e223e2014c39520620d441a78ef3072a00a21a8c39508ba362a1a7c39520a200a41a7852706a200341bc845d043a35120c0c7ad03011dee1aa852722951dce6718ca5099a33ba354c28f239908c611881f08d270a1453745198bc6)) (q (ReplayFast.packedGroup 6 0x1aec4d683a881332424047d1771ce900862ae85790b4e02641b48021078e07b42a18631216e2a840478bc50d7a003c0f7801f002e01941a1846b0992230c7cd83f3038e026a264c0910ea21952235c0c921e227845094343804215e42ae8543029a07b431890b711ce169c1b48aa10c5618b400b800f0b120aec37884850daa40cc32b8d3b06e2054478a4099811e05340f78359002e162442c9203013208f41a181b111ce195c45a82ba868702fc010801f002e3c4c5094099829a005c42c9203011e0d642c4809583620dc447385ef232a1e4c3f58f490c221b9c2c3408f8aba01940a680210af207bc35e8bc504760914047801710b20d0c26490d50aee024404c80950b7e233c4c1832908d51326264814709ba242481b80930b4a16760be84a289bb024448b85a48993337c10e821323f232521a1c54309ba18b431883291926081c484408f8af208ec1e3855d0b4e0da412280651f7e07b45e28021029a01942ae848506860efc4c190b71e222a840478d12894f129c5e281ed00ca157473985430c6242dc2648fbf0476082447f8e7a89932f140a688c306e2239c05385d7226a3532253c1ef029a01941d487ba882f356448843f187e240da1dcc7ed0ffa0ee21e2cdd31b96109c6e843439c0a45dc46742fba282105a042cdbd095501e62f78fa52059019635d839b010a433c1a18655010a0bec03c84a709de0f1432f834307de0e942ae830f03da1fdc032865e85f70e6c04284a706860fbc2ae8e7f0c5e1322042c079094e157449d855d22820e7c7b1900510b60e941cd837d0aba196c8c98c050c463e141e68f970efa02147da82fb1a9a3bcc76280fb014e1bda17dcd0b1f6a0f842a88d0f1a8a34e42d680fb05f607b4526407990b60d0c2ae914100f2178c1cf88650bf61672032c4ab00ca33f22cec39b073e1954867859c8bf70e7c42d855d00f221941a185e30736128c04985fb015e197c02193c48b3b128c04985fb079501e62ce834307de01e2253cbc5073e216c409881d144e024c50484a706860e6c60886550bf6313c86783ca944f2f141cf885b0946204e5138bc510b60e6c1cf855d102605e43fb481390263e6a513c50d178a334c513822d02fa40da513ca0906861952504cfcf140f0c3c32f4343848a216c1d2839f0aba07b41a18673a32619ca1a1caa501a60df456089f70356337c74c8df106864b224fbc2490bae239a4cbcf3919bd25c667f8cde91c7331c09f8d8480f3301403c485b86fa216c471897111a22ffa4b8c85b178a15745e489091cea057c0488043275e08f438c48e391c60e941cd839f06fa15747428cc7009e154c6098d85179207b441348e390b62f141cf837d1d3233ac736485b978a0e7c1be855d077e238c74c885b1c8d238e2ae83bf074a0e6c1cf81ed11c6209e6638dd91c7200bc1518275104e222a471c37d0cbe20b61398bfe841b3e54106810315711c5e805882c8e23282438888e2829306fc2f98717029125562728f408e2328242fb823b12aa25c441680a7036e41842fb823b172a25544b880a7105a02dc0db88b7171a1e5437791e10e221cfc10f81f500462bb245bc6db09ca22da4aaca09048a238e58d82cb1725231644e88728f0f3c1c2668ef086e711741b9474395764efa176cc83118a0bb230fc23b144d01e630f80788d7b157c1cb87868cff066441643af92aa0eba2fbcfc5161217dc1238b608bef2d8c7e28b090b4a181c16182c915922a1c11d82f11491049e0938458887b0b8c18844058e862afc57f85a51f6217dc7ce8405087a1af474c456d8cfe15b48b146bd8aa6050435e92ba8efb3474359c21d1c8d16362478b428afb15f485843818a5214e42da8e7e846f0e0411b899687030e0411f83810d6627ec4f988bf198a0df44cb91bf218a210c48b862113ea238a1c0c3810d6627cc1264381998a07ac4cb822113f627cc662837d0efa1634573881913ca074c3938f4507023b0c6f18f4d009642c48df89f7043a39824fbc6f3228647ba2c6c22115ce27cc662837d0b1a40548ff458d8d66462c14187270cca3d141c08ec31bc616442c68a79058207621c0cc3f1bde0e046ec49e593f62ac24cbc9fb13ed1df64f98cc506fa0a041418a0713c91ace4f988bf198a0df435990b10afa36aa359c23b198a07ac123837d13e633146ba91ff13f61acc8ce8a33233a2b9c8ff918b0e5a1d5c3f4872705060c8c33282cf0efa1f9c14f82a115aa0c2491189972272188c2ef8eb11de239848db916a8d6727cc1be8cc5237e27ec45f84b10d66301410490369467316c22586831d2e214c2f19370940f278c8ff49fb86fa27cc6048cc493f346dc51a49f393f209144f949f9954a33140758237206d27ce55289f293ef265c76882111ab927ce66288bf06fa12b44f989f5a6fa230a4f9ccc501d6380249dcbf9127613ba4f8c4b1157127be46791911c0927b6784821d1a2d278e73190b093bb0814653915884ab162490a82551be514ce2b8856f1bcd10a62a98ce486eb10a40d5437386e60dd42998ff6939715e43bf49c596a20b2c58049bd8b4a28fc1658a4a934b040486549858bc62072087c049021d260e193824c92f7427c510496f847620b24b2c18f0fd5255602f83aa921b14c475e487ba76e21ea214c42920d121ee7338cd91dee3bf48348eed005e41320fdc5710e66) (ReplayFast.packedGroup 6 0xdf43938d570fa2171c723411b811e166c08d8def1a963bc4151827e823709e460b40ef80ee09cc04780ef000200cc6818d1d1a960a8c7af8735252903be2ab8273011e074c39486f901de39146e48d1d24720df46ab86b281df09cc2ab81d30e4e023c077835d04e6023c6ab855703a61c9c3a58f45023637bc15188a711823bc41358ec28237155c0e9872708fe4a4468140ef9df211fc6f5408f8abe13ec0478273052a0a3c89a83a301de37ac66c8efd1c862fbc15187271e8a23040ce8ebe81df0e8c0778457023632a465d8cd1192a0a8c01988c1178e458208dc685005e155c0e9872f0e12046c7e08de28237155c0e9872d0eae1cbc38481471f82317c71e40ef874633846f98e49005e0a8c35e8ec7034a3f02047c08f02ee03bc010817b09f61af408d869308de4694242411b804219943428be681df05342f1408f8b3613ec0238deb1dda00841d18efd19b22fbc393874b114e424a043c6ed1086188203bc08f1d32046c077817d010e3a5c077808f1d323a540bb8d8500ee1b1c74d407780ee382c34a80771c16076e0758091237903be0478e990436394205ecc0522ed023e043808f18b601dc70585b7120d023e0478e5124a602f407782a50e4e3d140438e9703b601dc7058aa5218e1ef411092ed1bb200f49588f4d06fa23a20edc0771c1600bc01b81da854b021c74b80771c162b9c8c581d3171e076e6c2881910de331a047c0bd01de021c573808f2316074c6c281771031023e03b8e0b017a0b7c71c80ef0cca0c240438e9715ce1c9c39486f903b6181c04785690b25076e03b8e0b154a021c74b918d049a3a6c114847f1bb103be03b8e0b050209d472882df1c7102f60438e9700ee382c2db8aa525f2416c3798809103208fc9768dd9017a0a148c68e9a817b4ac41be91be811f16dc3038d7d047e146c00b8fdb06fa0ddc11b408783de03bc0108e9b010e14c42bc857b011d021e0438529054a088466381ed1bb2013429580ef1d32008474d8557017a0a145f78e930e4e1cb434281471e8a1fa43ab82d118be076c1508e390a421ecc32881590d3e1aa472842a581de3a6403b8e0b22ee046e10e8d2c817b331c0108e9b17de1c9c7a88f4500ee382c04385291fde03bc74c8dd9009a168c047879d017a08840eb82a1054638e44368a3d036902f603b8e0b273e08248bb8e8b002e046c696408f9bb2331c5f787271e8a3a6403b8e0b1d0a209c61f82212462023a043ccc7005e03bc74c80211d3601dc61a85a703da0df46ec804d1bf6310487f8bef036e3a4c09e872707361bd47a28e85111615d41b28363187e0a947d080bd0e8e021c40d40ef80ee20fc705407784263a641078e5100ee008430d8e9b0aae0a14895877f03da07bc1be8dd9198e43f45f788e3028e1c9c7498f450736222c16182a30cca0a3c71c407784263a6474b820f1ca201dc2b083bf1c7209d407782cf0cca0a540f58d8511c6147c397872d0e121d5c8a182d1047e129a167c2131d32083c72880770ac20efc71c82751d2e2b9c8a08e9121ca361428f87270e964c341618f0a81df084c74c820f1ca201dc2b083bf1c7209d474b8ae71bb215c415191411d623a44314930d0e9a1d3c7a3852503ee076203bce9715ce083c7288e9b18b60a1433283f71bb207c403b87dd0fca11fc3988e39231611aa03bce971bb23a6c1098e99247208dc02c8c5b15ce15c42c9860706fa0b3c7488285041e39440f985df225645348a5837700ee3a4c5a290cd01de38e423f87f908e103be14782e106b603bc126447188fe0a8c8848753092a0b42167ce970ae2084c1428ae7041e394418f8d85051e38e423f847105461d4c3ee87f9059e0b442c9842f0372182a1fbce9718b63a6c1428ae7041e39440f58cc7171e1cb43f483f71d221f9c2178d8502f63a521fbc2131d323a6c62d8e9703d6331c2898285171e1ca437c86191d0a1cb43f4872f0f6a1c2433283f7177212941be83b10a361174303841f0bbe42f2252ce9703d6331c573820f18fe0cf42298e9322624c2c0a38075214a12921fbce9715ce14841fb84dc8a273a5c1428b8f0e521be430c8e850e5a1fa40178ae71eb24afc29083f71d2213762cb8e9306fa0cf2264c685028e0b42253c2a1054637648ac81eb1d0a227c66344718c4e11fc2b9446b851e361221dc6870fad1016935888287e70a0c13a8d76879f021c3fa4373872a0dca1e3c8b103e10ea63c38da087130e24366435b853e0a7418491388227044c3264343a42a1a4c33242fba10a107c14c4159a77e1d0c74d84431b09026e2e0835a812b05f40bc829680bb27dc4614021829a1eec04d80210aba07b40328673268a450432f865b180a07bc1398295061e0c3402e86bd05f6129c2ae8065268a026c0f686732282196c60281ef0cbe09cc14a830f061a017435e802104162f141be80d3047a06ac21d865703ea105c04a8159196a32cc2158c9a82b3013c9628dc71ae638ac0ac8e26812b385c6e1831b195d01765e2855d077e00840a681ed00ca0ea41ac805d035e018404a92ad02fa054c28984851f62230a04ac14d03da1624975809480bb0ea4315837d08e20d0c02e8c6b268e0f3c20243439b52257497580ad0091026e1a1809b05de00840a680650aba1eec32f87f703de2f541d44343a26a026e0a687c080430194007802103de))) (q (q (ReplayFast.packedGroup 6 0x17da098c5270ac60612086c09f048e09240868b45063e0164098856118922642098c10d063e016412490b10c2e187404f861b0cea2fac7b5410d8c3608fc30e8617013e091c0f581e5261245647b491990ac615847ed8679105e043406484c52675043689881310cf209241f7810d264a254c7504131853e4a343f0409f887a116403f83990c3609241f780151786119c1318b45069e1e7c098889705c6027c11f82e7105d0b8e5e1861b02fa05dc78c86170c3a20bc6aa8c5509d20b8c1a1434f887a116403f8249069e1164233824704c62d1400a843d0732146403382490575098e23384591766005421e807f0732146402c806704920fbc1bd933b048e068c0d7878111f2098c15dc8c31ffe0aea131c25b04c642ba233c1eb0879116621e81eb08b10aee1b888c3057619ec7a0445988de119c21e8059049242c422c446f887a2ecc8a5443d847e11bc30d81f118fe10f47b4446f8c360ec42c1861288cf2d14233861b049207c402c86050c3a091c2d889071aea42c42748990887b119c237861d261217e4123823f0daa10f48cc446f88de0a3c7b9823f22b111be0f5824708ce186c11f81e5105e46642b1856105c618dc89891a513e2269a22cd03108b2167c11f8f6888b340c4123937d03562f0c62a8158886f22bc8dc838b1a8e33d4256843508ba3512214cc550531079611f91590c2e18740f24413a3aa41740d1933a863f186c0f8428d9ae2367c7818eef0303155c18f413b8aae10a2016c549086e03dc312828d264200b4239831f0e4e1ca436b813b0cfa1e6c37c84150826165434684590ad60602235cd811af5106620c8ccf193a110c66544699b622aec9d644199576328a1fdcb45083e42bc7f341c1809a4adc1cd8dea8073353419f8f971f36207401c811101860df41a4889b23623d4c9838d471b7200841d540c3867e3eec2a8854b00423c12044cf9b23d601f67cd808900fa07bc2d281ed2336051c20c88da80fb07bc06192d503da230c5a2807c81133e6c1fd81c1046e09244618b71141e439c5c380c50e762c4458985e90111115e8cd838f20690fee7cd845725aa27d41fd4457846e439c4614425a3a21422210c03106910fde957860c86ef175c35543658baa22ea1b1cb3911be2be21aec4910bed0cd6260842086373eec0108cc8862f086410e8dad02f6233c72c84271ce10b3e78d821d176101f62d28249059e26f45b48b1316ea2d640dc86e700fa498481342cf85962c445858487160d0a96149865e84ff28a43f9414980da052212bd06f096633041be82571cce051c13f8397004207b47378db721fd09fe2598cc1028e1ee451242579cda12cc660837d073e0e547358e5d005e1ec418b8e6e83ef09e41be81a500ee095c13f839f07420e540fb8cc11cd639741678e6d054a0c5e2b2856f2326450432f8e351cca09cc01792bb10d21eb41c442cf874233041ab8d2300560e5472e839f1cd60df43d882cf1cdd07de13f825704f201dc1ca83a1073e0df483781f6859f158c7ba41f783ee15948c991410502086c7828cdf1d8a391c779802f0f5d09fe12b8077034a09e4837827f043639a473384b3198241bc13f82a50aca0df48c991411ce6197c71a8e6504e610940a38553005e0c6c0e988d50e4e1cbc3a58709261a01cc150804b03d208ec0d542a583ee1cdc737427f9cda37840fb425780ee069413f40fb81f6095a13fd06f02f239d213cd02100ed09ae0f8890910de39d212ac9090e3239d20fbc6a30cc1069603b8005204106763418cdc81fb354c81b400580ee18e403b8005011e03f40bb9037033a14a4800419d861a20220b6d0350ade373476240fd872a011c4d2859b219620ec5de817b02da03f443b819d09561fcc28b86c31db626420cecbcf08ea1b0c364822f0afd023e03b906f00ee00140478efb011e05dc27b41258abe15ec2d3411b851e3faa077c55f0b4d023e83790010abe14a4872804708ee05dc0478125061a202481b408f820204841a1400580ee03bc002808f20de37c2047c005043a05dc6814005823611dc047819d20de15340d28273051e48540f880051c920a8c135825506fa0e147638f4b03ed09ae72482a30c460c5c0818fe708a62d140fb8ac70b320e6476341f795a212544da400588ee485414782730a9a011c00286230c4a189c7238e4102063f9c0fb837d070a0d5471e85270a5e45d423487810d5d07de13992b1042608743998dff1a3a088467b400588ee48542b8827f1d9e09ac45092b10df2001401987330fa608840fb85a90b9e09e213fc5710ff220043fd8f450e621be46848593000a00cc7a787d1044207dc2d485cb04f3388c8bb8d4c84d70df455641a5833a0694340915a834b046c837817717cd0676837808f02ee40d208dc2950b3649e41be80471056023c08d81f1235606742a68687274a1f7437a8f4502ee09ac9588275034909ae000803322d24a520cec19d1d85069672088551c79046e0478047105637246f782950d0e09d433240ef80ee03bc08d817724f2355c5f3419d9de213c4722411b8236023c1ae411b811e011c77c8deb1dfa49e414a859b10563bb4721827505463c749868ebf0e9a0e647a38be919b103be03b80ef051e2692077c1770c7a01dc04780ef0b361a4c08d8e451b92347472085490d0615c401983350c4a4ac47ac8a3503a6) (ReplayFast.packedGroup 6 0x5bc04a85f907fa03341248d7902a20054628859f026242c20b7c0950bf235e412483bb02de167a0a8c09506fa40c411b4015813e02546bc85f9127e0ff40d181a902a2060c2b092150c3a05fc86d80150961060e04a809f04920fbc1c085e482a3477c04f80951af217e449f83fd034606a412483ef0702181c0a884bd18a2241c6b88d6702fe00545a04151813e02542fc896b07f9027e35b81510c3648540c180950c720e9c5aa824902a2186c0c1921512ce2ce404f8067035a091c58141ad837a113480e8f9282e71dac80e844c82a3027c7b3814d030602543038ae702a205cc40c81ad0c2e18740f590050482083475a89f91be641140bd9224841b2b9c03b83490eee05ec39892250a45079669c8d4b0f62353a0d6c61d0c2e38b404f8f6700ee060c6b891791ae2027c0f586170c3a08fc7b38173103205440a681830492181c6b3863308be006c00f922d218a31ac1da417382a2027c7b38077029a060c1248607237a40140b9817d02f202346b88247053e00ec30e861703d62cfc2638d6682a3027c23b824920fa091c0a880a1047e07ac53b848882a3027c124818320fa091c0d6807f07de01ec0a88f6700ee11dc03380950c2e07ac0f28ea5127e308c00a8bc30ac2061c79a93b5195a0bf487d90b5056907965ff82730b4a0b145448b0712b6414c58a41ad9ece11dc03391bf18ea2cc4596896315ee1ba48a94183813e02540c1814d1ece08da0c1c61b012a22fc2b1837d06aa027e04f8095029a18e4662415d97c633441c28cdc821b0a0c2248e1b11c1027e31c861b013d02e61398d710d2648940808268813f02541d5823f048e167c124809f01424234418810d06da05e40bb8bb3017207a448082ad054e4a342c085610531043604f82490b3e20c411f8d87012a0eac03b803b04922b9c30b82470c3a05743bb83491c5a04340ac90db24ba12b20aec7310a462324139915f1ae1043603b853b096238b43a1409f812a0eac573809f00ed042e69c8c951a96393c597409f848e027c1398e1c813f025404f8ec31a9633740278bff014e3e0a04fc6170c3a025412483ef0c0e2ffc29187290df2146c2ca8c570ad23ae434486831e423a7a04ac09f021609cc086837d072a01dc5ff8095021a0df404f8395073a167c8da8bb300c647545e18c5502ba042c5b686170c3a16c44858809105e37742328273049208fc9cc807722b2223c76f83b522f2112c21988391b350576086809f012a0e741ca859f236a37745b6810b0b0220bc11f91590bc248a47738fd31e3216f4098c0150769043604a9309063e02545d991748217027c0868563072a442c085410d812a027c086859f073a091c8738990821b05344488095013e16140318b6d1bba46d48ea8465178608fc30b861d048e20bc8ac85e10262043446e866525c20bf43ae890b10e50436124836d229220ec4858c75106d042e04a93092062167a04ac09503d6027c04a839d095a042c5a2861d013e17e404a824704920164994839d1c5a26442748c488217027c04a8249073a35d204ac14d03e2027c04a8c7f08c616148ec833d029a17e411f861d048e07944178fdb22b216c429585630ac2042c65b869b21b640fa085c10b053e237433292e11dca4a32085c58523b217e4124883906da0ed204ac61d012a027c36485b3072a167c11f915917860da4085933b035e0acc08682590d36436c255410d8492027c2fc839506d2167c123823f1fb6456404a86c91b2215845e181ad02164cec0d181af021a0acc098815d19da499c423415d8cca027c1ca859f22b20acc1cd824704923e2464792e102ba0db4688875c82bb199459f8ca115f61a0c1078e291b4a3434708410d8d920acc139810d026332dc188410d84e6060c46e817923860a0441b831d167d042e2fc8bc3012a1b240d68d910ac2027c1cd83950b3e08fc8ac8fdb06d200541fa810b244a16cc36482470cca4b8417e8f891f320ed2085c299054e04c40da4095813e0e542cf823f22b20e6c2fc8fdb048e2f0c54686d5055202542b0810b002a0bb42148e37021904c60e384aa821709241f7933b0352032417a810f23663d5417e810a821f33f414e410ba3661f7a04ac09f072a167c11f91590bf21b54154839b1fb617942da933b03520bd41b4890d151a091c12483ef0cea042c2558bc321b6383c087817d02f2025417e846b167d043e0878cfd02f63d54086c2fd0fbd042e04f85e50b6a0da41b58a8d082612aa04fc09f0492185c0ae82e302de2ecc30d83ef0c3a042c8d7933b0d120a7c7b5410b85c6027c08682490c2e05740b78a8d17862ecc098851905ce07ac2b0810a82df4c5c8de410b807e16ec03390750576042c106848504c5042e1fa816f01fe1dec08542bb84924cec15d81af019223dc15742e7821a0574546824907de0b8c01f815117862ecc0988519013e17946c885b5121a4cec2368f7917ea3cc2171c10d02ba04c404f861b049248341d885e518a2243499d88ff20de46ba0aecbb3026237741bd80590c2504c60868bc30c36315404f8131053e41d41b485190c2e1874837829902420ec40f58b4504e232b40ae84ef1f860dd2098c09f1786186c62a8f6a821b027c30d82490c2e18740868c7f02620b8c2cf80590cea31247b542e3821a185c62890c905c617fc64242e3821a31fc18f42639e7a)) (q (ReplayFast.packedGroup 6 0x35144599166823301946a78bef0e5a1fa40708559067e2f4c08c8d1d225a11144598d490eb634e40a2812583da340a08cc0651a9e0a14332828f1cea156c691814d227648f207bc147192a050c67a80f71a9e038419f8819007e00840f58d4b1a060e2c14592b1084e09cc8878d4481ef038419f843f028e325440c81eb1a060a2c0f78d4a81c303846a380f719ea050c07b8cf501c2351c0928d4f11c21cbc38e8f2d08860462092cd2d0c7239d4696856501ee33d40708d47077e347407a827d028210ac8a08d4481ef06940b78d2c81c334b40bf8cf501ee01946a5854d1a5a443464a8283027e038496f40f79a9e34b40928d4501ee13ec1cf8cf511c21c9c3cd82be81ef34b46a580f7030609cc4d28f2c81ef353c0a88d2d0d2603da092cd2d024a060c139859b1e59060e6a78d4b02a234b407bc0f719ea05fe0d2816fa0de39d2092cd2d1a9e13ec1cf92ef19ea3cb400688e1222a1c9c3968d390dea1fa40bf841f08a60494681816f1edd05fe1cf92ef001a445469c84fb19ea155c68e86390c4e35344108d49108a34fc2d58331024a340a0b7cd4f1a5a054489f8d4a82a30df413c8cf511c21c9c3cd82bf1a8a12b422e85891a5a4dfc53240f7806e16240f28d4f0b72351c6968395006e3e1c393879b0b120afc6a28fab078d038601b800901ee05446a280e1192a05bc6a3806508ba352c53292b882df32540bf8f871f024412070cd2d221a038489083a31a8e34e41be8d4b0d0e481a0a0cd2d0306050464a910d0286351a0a0c18302de05046a34183a23e15340bfc0211a9505be03291251a95054607980f7189e3512098c0150bc503be8d18d44818f298409580b911f6031c4d4900b01de496456c40ef825602e407788fb201626a41659259137503be47d812b0be22c0c4f481b920aa2982063c0b913521b2434586cb11f6031c91482590a820acc1588a61035e075409585d501de2c0c4f481b9060a4a82095c051167503be36b85d501de0c14971818d254103be57e866d0e920ff457c40c791f61a2c02880c701de27141658ad920162982077cb0316a2291416e8ae2818f27244f382dd137502e605c89a903be0884066913301de04c4063812b0d9e0ada077c9a903be02e411080cd2266096c821849d00a2096446981e7025605dc14a8d3301de269c2568fe7059d031e11080cd135202e41d680c72266077c105813121a604ac0d78f0c818f088406680c7226502e64d481df03e226a405c816f03be0884066817f226604ac469820b02a105fe11e91be82df077c12d823d03e2022c01f91c709fa032c36790d3237e082a05cc9a903be096c11e849d0a6217f410180b903e2019c045803f22960f8c15784fd11560a3c14990e10de61b441b187d714c21a0c58181ad12cd02e611080cd017244ca0a8c9a90172077c12d823d03e242c401f92051cad04c64d48221018e12740ef83ad03de008410582990b9207442ad855f02a102e64d481df0256234c11080c7047a12740288a61026202e44f489c91246279c4dd909b037a24dc34786831c7d04c602889c51d0229844d488d3017217546bd813f02620d8c30190cd21c2082c3798d5b0a62330c1ff8378826304c40fc90dc826317bc5818afd15b2473c3368964825726a40ef8221018e08f4098812b03e247940208e570266014c367825921a63934105412b83be088409583ad0abe42dc67881d0826304c44d481df208608f424e89a904b6269c256847b1fce0af414882b10a2a07c436186cf1c5a130c18b8d3119f210d46a841319352077c12d9043093a00844d384ad1fc9031e4d4812b1c3a410c11e849d03be005c8df80c703fe080c09886cf20660c548e382b1034207c411686150042157c0a8828f134e12b429a415193520a842078d97195600c405c8db703ae1ce43849151095a27ba098c1c71352077c11e91bf001e096c56f85370406127444a813113520ac48df800f00a207c40108d33134e12b420f92ef059d04c636182ab0cee07c42ae829d053205ec2568510819b23ec70e89a9093a077c2808051047a141c24080b924e60324975906724ea0d941ed8af881930c3446940b985ee234c6d74051829a005412489a9054208fc47d91eb019225644e481b701723ecc0288af8817302e40648afd16062724245824912b247ac11f88fb10fe44ca064d1eb047e23ec05c824921ba032437191330902029c1af40c9849243740de91eb135208fc47d814d002a0a847d989ab00a317d405b814d002a092430380a720c21c3c7d48793100608947fc81d500a215d40ee81f31e8a1f740f88c0911e2315c68a40b9829a005412489a9093a387447d92290172437405b80c91f661b8c60a8daf07e1032612480b921ba26a424e88fb168a07544d58ffb0e8e1c548dd80a723d502e64d4849d11f62d140ea8249139202e47578ff508ee10044d38af715f23fec3a387150e8a1e8c4ac81b7211e463c7c983d907aa04fc22740b9802a05347d99133135238749148ad9049225645818b050d1e0c043b889a6813f00540a68fb2812b13947ef85da802b186c00a809f012a35e405c8c51269d02e60a8809f012a35e42fc893f0c3a00541fe80cd019202c412483ef07021794628856100ee091c05c8bff026233f486d84b10e86269a098ca85128241ec5384015813e02548678fdb013e) (ReplayFast.packedGroup 6 0x39e0248d4f007200540108d4b00d6325481b81eb1a0615c46a6860701c2156419f832f1cfa1e647cf881d0ba21f746ad834d0fa20b7c6a286291a3901ae0248d4f00ce00e400a860701c2156419f8819009640dc0108d4b243e3f8c68188a9021501261428049192a00e407080e7114601aa073c049192a18f401c86070096038419f843f089611144598d4719ea35242cf80e717de34e4394833d0eb61be41be8d4b2442146a024c0491a8e038414280ef2556352a077c14d007101ae0a68d4a809318f401c814d024900e608c8d4f01c2156402582850072012406981ef192a07b4743804d1a0500e60708559067e206408c8d4f050a074c39486f90e5a1d5c01c804b1a964884955911d05a2351c69c82a1024a478a024c04903de3252024c0e10ab20cfc40c81191a9e0a140e9872d0eae1fa439787750096039c5cb8d391a8e0e6c02482d102820cf468182a323863472024c0e10ab20cfc40c81191a9e0a140e9872f0eea2e5c6a3804b01ce34e41cd80490e4e3d1416089cb01de03845cb8d470096039c69c833f1a1a3dc46a28f9f1b722072024c04901c2156419f88190232353c142804b00d61a149108d4703de32540738d39073604646a7828501c2156419f881903a61cb43ab804b059a0a8401c80e71a72456468182a31a3a01ac910939b1396353410d8d230d52040a024c0e10ab20cfc40c81191a9e0a14025832300d648840f781191a9e012c0708559067e2064142832300d61a146a381d30e5a1d5c16682a124420fbc01c8c9501ce34e48ac839b0f3a272c2bc8d03273635341518d1d0436348c4c186a905c233d4024886b08961042092cd4b244205ba08cd1430072038419f804b206e4e7c085cf9b0b4903ee9cf8f9e8073038419f8819009600e46a381191a720dfc0858cf508823ebc3bb870b01f6312c64a410b8072351c07081191a720dfc0858d4f087e38ba085c119024a00840854125844200e408c8d3903d6351c68180e106fe30fc90e873908a611543ba8d451f5e421421f8d4e823300e46a380e10ab20cfc40c80fb192a0e349d98cf5023210fc21c84271a9e35246a28baf1eb600846a583b117f64c24681411981c2351c64a838d276633d402590f510c638bc13a8d031a9e34740ef8f3681f700e46a380e103de352c5998cf5007e03ec0f58d0281f703845998cf50d0e0e2c19f881925620a0413a8d2302363472073c383121d00e611080e7047a046464a823b01c200e4032839b03da353c9cd8d0317de01343938f4503ae0a8407d810399ea112c0d540fb81c20cfc88b88b3035500e6110823d023208ec070833f1a96487c0f892ed03be343c4d4803919ea2b04070833f243e352c64a85591032074c45187270e9603ec6a7922111660544081845d1a92107480840fba3463cdc6a28d1d01f60b5c8728d228073325407085590506462c8c28bff0e5e112c3ba8d4f200a00e208cc0e10ab2012c0f781eb00b24ca46a58d0319ea0a0c8c58571023e1c9c6a28f4508ba0764151811881cf34e411080e1067e08ec0738125046e02e605c8e1c8217038419f82371a9634e42ac8819009632540858f5d1896013c1c4870b003a09cc3bb85d71f5e35343258c011a9d04960708559009601940f781ed1a9e32546818285070643f2073c47700960df40738065074a07b46a78c95038243fa073c37d1a72038419f88191a960eac0f581e51a06239461f87391e8a1dd439391b904a2175c13988911a99012e07380e1067e20642ac82c903a61cbc3ba80f70096351a07bc49f092e3eba025c04b01ee01940708559067e206407382c903a61c9c3a582c303d6325409f8cf502fe0eac8d1812482ff01946a580e70592038464a813f19ea156419f881903a61c9c3a586f5058612b422991231a720cf4092cd45261a0a9468e404b81ee01946a580e10ab20cfc40c80e70592074c39787750e4e3d141618d0303e24a54460804b1a720e74092817f1f5e16440c182470e2105fe0708559067e206407382c903a61c9c7a282c31a06230469c874b068212c4256845d168a351460d8a5f261a3f3c1488d1c824b0e748dc84370b224ca42568249048a2d1447340f781ce48840f780e71a9e1a146a3922101c2156419f88190592074c3938f450586325409f80ef99ea04940a68d4f01c20cfc85d88c10ad234e41cd877f2736353488b8d451166217c2ec884e81cf03dc6a3817f00ca352c07780e103a2039c28f81e704a1074607081d1109e214c0f3c27304ea33d441d8d1d007e2ef447b41d181c20cfc0e88015047e07768c18f9a83a31c442eb91431a99060e2568b450355039e07080651a961ca437c911d1a7201641ce872f0eea1c9c3a581eb1a060cdc1a08183007e42c48d180e71a8a20ac3f78d1d04e621720c1c39d00ca352c21b80e082ff03bc0f78d4b01de03dc6a3816f81c2353c2aa803b050a14fc2e687270e5a34e43f4839d02820cf422e8d0308fe046620f8d1c81df03dc6a380e1067e325409f8cf50232352c90f80ef02f603840188d4902a243946a74151850a11146a140ef9a9632540708d230502228c2e68d3902a23524222842d01de353a0a8cd4b01c20cfc90f8c951a460a0412887290df2146c30385cd1a72228c67581511166450c73a4151a22e36e429c852b0bba3e7a08cc1191a8d05066a780e1067e)))) (q (q (q (ReplayFast.packedGroup 6 0xe481b92ad273e47041f6800505220fe408cc21d250100160738249047a02f4552903711ce221404092ad067e078c070800523de070c44140e781020df405e833f154a07c40108397073e44d48cd8e7517ce4adc0028abf21fd02f603b824911ce2214552823d013202f409580e7039a07b40f581e308ae04bc07040e7847a2d1407381f10b4e15e4085c4ad0495039e0f780eb13e640dc9cf895e817b0924552807701862214139823d06fa020405e81f10042039c085821317fe32c49cf8f9c821701dc1be80d322f23e0c96381c1087e37ca073c0d3253d02f6040837d00ee0924442827311ce2a9411e80d303da078c07080bd1e0a337c40f82511b461ca414a86f918f6146a05ec249047a2a9444288e703c602f4070c6b1121203b40729127111219ac14b40bd84922e2c23b808103da0eac47381e3039a47f403b823d110a2a9404c82f7017a00e481b92ad07c2085c9cf91c107da475448a40bd83c6073409740ad81222774554920a81332a942948249047a02b404c8207061a2212056c529049208f404c852f206e039447380ad0211021e0638e1c80a315641964047808e4434974404b85d2220a023cd151a260e1446b4033a77610cc2258d9a805700ac00a804b029a00cc0158015183e3c1464480910436021c73581f1012200f4380823f19ee2642019c047006600ac00a81ed1e0a086c7354047805600540f69034806700ac00a81eb029a08fc7828c8919ba449c0bb855305be368472288c9027e03d496f402b847e00540199037008e00cc0158015121201dc0bb817d0e5611441ee8447115e1ddc398851e808f451c019802b0492011c329821300a101a691281771ae1014600a8909067e00ac30381a502fa01a2023c047006600ac00a860700ee00ec484821302fa0142034cd6f1c4a387c70c85ab07ae13ca028ce251c3e0f7434e8338808f0df40198047067e09e4015801500a205f43958c270d8e1142028c0151211011e2c489fb06fa2eb401585890426489a019c589002a0924019809122ee42449cf8531008e0df402881eb00d202f403b89fb226206147bd898100760e3c8ac833d13ba067414281a30942328466b8181099502f604888fe80d302f401940518b1200cc0488f7903e1011e2c480330122449c8bb939f008e01440348f79005609243038aff257641143978de919521dd446588ff00ed01a6139902324862372028c86f03e1011e2c48033002a3bac124804722ee14a42989127012223fc38c883100ee010c0f48bff24b235c486088c8808f00cc00a8091273e00ac12488ff094605f410d8e5e806703bc015402d82ba479a015c589002a307c019807700a200ac0348cdf005e00b46d18279034a07dc0238257072a39d448482811d8a0cec04880870712481c72b8782805b00540348cdf0056014401980770a9a00b40708df080d300ac00a8051006601dc2c483a1221a07ac13c8c7b1ae221046f8402b802a014401980770a9a181c1be82791b4600dc0158cdf221a07ac78486011be100ae019807700560054019837d04f2368c028854d01f6039c6f84051802a3bec01980770a9a181c0348cdf0722091c98580510fca1cc45c78103050206940fb825680d3005477d80330a9a162430381eb1be21a1c2b885930fca1cc408181a504d500ce00a8249006601a477d838b2766042a034c11900660cfc12480690b3e01641ce891c80d30054034838f03d6337a034c06902330054762856f067e00cc050858913ca15341248607097e042e6d180430e3205dc4844069802a00cc031810b073a01a46d1804302ee39b419d84b680d3005466f854d0506304c034881e805b00542a6802d1e12046420d8ec482330e5496b802a805b005463784770c0e2384482872900ee1be462b8ec5005a22c477940fb80ce16241be91fb071e0cf403b8ef325ae133478440e7802a019c2c480e106fa47ec1c7807725ae3c242668ef306e611747d984a881c315c430384be80570054015804b829a40d2015c0150096466c19f8e75034a012410e8da3027e0a0c01586070a9a147c1c4872f0e523b1438e86f926163bec7858c311de6470c7234033809208740a680e1009600547828da319be0e3c01982831b460cfc024917917fe41042208f9f103a36e477d40e1829a038419f804b047e00540248eeb0b3e039c10e8f090066042c1d891a3002a3bcc11f90371cea4e7c0cf8edd09a2303c0bd929880670054024821d1e0a00cc11f860702da40dc07d88fc8217091c02840e786fa3dec11b82a52331038619f8015029a012c024859f01c20df4898823702964c22070c033002a181c10e89031e09012e0a680150092012c1be80e100ee09e402081eb2522005481a854d01ce15c400a86070b261f9439880ef0207462c6d140ef843a0122073c015206a0df434189a117cd0386025833f046e00541be86050c421bac81a838b067e005411f9037273e3e6c02c82490092087477d93291b46214c2239299002a092477d857d0952368c22e84351de5012e070823f002a012481b8e75206a4e7c0f58f9f252206942b8804a81c3005430380491cea40d40f592910ae2298c0d2804b802a181c2a6821d097e368a024c039002a39d40358c950092353c01c82490096038419f80211a96039c11b838b00b2351c9948cf50506047c6a28e732299) (ReplayFast.packedGroup 6 0x2c5c1a28b20800311dc00080391cd609cc44884b31cb239c46ea803b084e0a2a000c03903d639ac25980eb0a9a1a1c0258dcb274a4ac43ee80011e8a4a5415082a31e6e38ca025c03b15264ac41e240399cd612cc88882730262396401d838b0d0e4ac440640318baa006e0158b510e22279c5a9864502560b241618a83158a0c3c1788fcf15c2428c5a54007804207c2002caa500960204002831b003608f41228bcd049200e403b80d317da1ac481b82f7273e02241be87cd238a1ddc003870d0151006e002823d00962a940ee4005810200c402b8005050605e464f4005800a015c070837d010203b40188063009601dc291884f0e5e12543ba817919b2327c00d8f71046e008467040058102015c5528cdf0bae001202bc031154a08f4031813f02f2015c9cf872a80af018c09f803102f22a9408c804b24f60914031804b00ee092402e807d17fe0b14594403180c6012c03b80810492015c0f8802100d201bc1be807100623c7c4d7884f07ba34cc08c4071809601dc040824919b63384222884f132e0f447c88cd4806303940768057010207c4010806900de012c03b838d070600c477b80711d8100c602b808103e20084034806f009601dc1c680e501da00c477e807123e900c6040805703e20084034804b00ee0394076806f0062148c3978775071a03fc1be8249088a0d9c52e807d02be23d469980811f624a6c8fb40718f3a0bfa037c04b00ee034c070803100de013403887070e52148a037cded1be611148bc4057847a0914025808103da02ac02b83ab010d015e0e6823d22b201bc021805680df01bc5528063009608f40f680ab01c204fc072807701023c7c08c83dd17fe2344056872a80df08f402581ed0156042200dc063009601dc040813f10a6112c21a8ce119ae18bc282801b08ba06a41444063809601dc12480d300de2b9c05d806301c201d403c870b0e0e2fdc3bb87290bc6040c210852309ce0c1c780817b1cd9018e040806f03e24ad402580628177020403781f1256a012c05d806386fa27cc2c2806306f2294c98440bb848a276c0378081047a263c0f881d5009601dc00280d301c201d43838bf70e520f4c05d40ab93e601f48ac407981a6476c070406f80de0084025824900f235c4912817b130a169203cc06f097602040e180f1017e4ab462380c100962f34122858900ee01e44a98cfd1172031407981150e361cb429140798102070c07880b11f7a092401c8077000a264c4cc86e700f20f542d2406f83da0084025808101a601a45fb8aa51be2337c18d9286809701bc02580ab01ce031601081ed1ae20312073c249009601bc0738283047a091489a80390b1202ac002821d04221ac410c860d0fd63ea43ac80fb053a093c08f897f07ee062c16c830d12f9047e002860d0fd63ea404085f1044a02c40e180f081f7264c4bc92a10be2063411240e78042012a062c08101a6327c6b28da5009a13d2037c2490156012c2af8081157e0e7c037835300722a943d0406f873e157c09f863906a602048cd404b815602040258abf154a017c0738118809701bc0258aa5206d02ee2f886e72582404a037c04b010207c411e80ab00de2a94040872b0132322405d80c5072203ec86a40bb823e0012037c0050be22a94025808103e202ac0378fa90fd60492037c0050be207540408aff01a6089c05d8099191201bc2a687070e52040c2eb85a4824b0914002919713b649b42d2404b810207c40ea823d015600140f98aa5009617c41118fa90fd6049402280e501da02448bb91270a62055443c412581022bfc12480390f4200142f880e71e0a473c95382831079039e12480e680970204552823d015609240258039206a466c5528005024a16444c641258a9a034c03a87070e520874081411f8baa263a025c08103e208f4055804501ca03b40489177224e14c443c81a700960b94464829712f1046604089708157046402480ed0156039407f90ca81570cfc08f8119009209e40d282ef010202aa08fc119226a012208cc0a1067e0694358410b804201a2062c0d3103e038203ec24906fa031408c81c9048a4e6c010920300fa0394085911309f204cc030815f02ca0a7c51c410b818a0df49018081021501f61be823d012e01f208cc37d018a025c1d68081047a480c257848110e2005c10490d4818b0df4040913109620df4040913126ee02041be89f321ce0314509852d24ae054c96540eb871601da040c067154a038404080eb047a091408c807d8d6240dc17b939f00f904660408aac81c303840408109848a021a070caa501c2337c0848cdd0232047c6708125193e1b1c2dc8cdb02ce3362092c33f034a086c660411f81c2046466f805f1bc22afc5fb411984922fb401c410981c2337c124913501cf087401c40e181c2039c0408245018d039e0708077000a092441685d70bc6337a070c077000a03840738aa519be175c8cd8bff02ee0a0c64f40e7848a020470e40e181c203ac35840e1998209242f180bd8436337a055c0ab17aa0eba04ccddb19bd00161228aa50132092444288e7017a00141a98355047a40dc9cf81cf049200e413980d3255a1afc8e083ad07da439c08c4005817a09244738885154a08f407381cd03c6038400280e5008a0422002c0810492039c11e8aa5110a239c0f180e103da0734139809901a6)) (q (ReplayFast.packedGroup 6 0x76a0c5c3a1026200f41be8167050609cc0c5825885070e8403b837d17fd096612c807683b7076c81b8909265616720edcf2103b63e6a12ccbff05061caa108c17d0091053e6dd8f27099a3c5a008c01100420eba008c01102ee010c09880048023017c1d781ed029e1694008883711860b2c14e829f04b22d8c0be88c4829f0ebc2c4805f02620df40a7817d1f7635c403b899709463c84613872b027e08420a7c29f11ba09f4072814b126e23ca066cd71030102ee06085d5021100c6018809b93d6026c5a780bb14c23f3c1848a8505922d5205dcae50176026c5a7801b14c21bbc7e782f70476291c0a790db1691026e5aa858d0176006c8388a4704760332015c02b01350a6e0158710851b00ac4c241f3805607ca145c02b12f50a26015888084fb00ac442426b80562dda132c02b070d078e01581e283ab00ac0ea4263805629020e8c02b03a1070e01581c284bf00ac54d41a5805606920cec02b0339096e01591e084af00ac9cd4255805647ca071c02b01c5094601588e6849f00ac9b0410980560422126c02b14d509260158af2848f00ac51642458056262a120c02b170108fe01589fc847b00ac51042318056286a054c02b015107de015899e83d300ac59341e780562a8a0c7c02b1421061e0158a5680d300ac034415780562aaa0a8c02b143105360158b9a826f00ac4eb41298056288a092c02b1741046609282ae819300dc343906a807300e402e40b1826a319a02bd02f00ad027e28e8391119d02760b78c6708ca4b2a025c2df051e0c4200ac09104be449a008c0b1009608fc51f814d002a2c1c2fa8b151626027c585850f235217dc0088b0c80972c4c04f8b0b0162012c588850f02322bdc0f384870b2201b45838ab7013a20dc0ef83590192438208ccea70162143c04f8e7916222c4c58a86d7161619b42fb82c901ca046458684ed02ae04a409b9355207607dc04982fb1186073c28183ca826f2c5417b830d15b62ca4347818f23d904a658885ef0be22c1c51f809b1185046636b866d0252004419593030f4a1824402409f809602c458a811916261b5c04f8b11026e100c90b8b0706b22ca47c54137823212740f3409f8162071c02585a5036e046409b8679047e48ac04f8a3f15ee2c1c03685f51f261c3c7d4908303d1046655b85a4816300ac58785a506ba2c4c2d280e9023228fc0ef8b2900962c3c05885a502a22c2c58886e5037e142c3e387a9242204641be813107b61d542558df682a3046451f80b116222c3c02581bf16520f6c97a8b068163012c5878af7162612647e387c90e261f1c3d486e10b4a01b45cc915301d202c405b8b07147e12743018ab513bd0466110811881cb29d4098802b14f229f42ea865f246e3c2204ec49f24221e141c9409b8c06033c0ef90d31eb64cf40a8809b013a3edc79180e50b464bb2072c0e504ca061a113c02b02310836241866d153a065c1064225871a3622111c16721b1086636d895480af015c26c4015802a3eca0d0c1a10da5085e274829e80231b5c00842118896215a107d37100ee0e3c7cb4013880627244e785a50682276c2e9820f13b2191403b801320623c22107c9cf0b4a276c2e9840313920d044ec849300ee40c477d420d86c220a2019c23700650826838861e806701dc019917883032ffc03b416d9abe339a086c1250369000e00183a9041a0c82001c0030f0e153400191d31ae20a3410480371f0e1cb43f4872f0eea15340c0854f1de605b40249029021a01dc0a18f671dd905b601e916f02da01dc4288ed68007474c6b88da51b3e36846cd8549085e1fe4400879b0e623e1c128800323be01dc20a81e5096a3652106cd710752153434182099dea10c4781410f897a296c648853908c220440b140298052043a002c00504a907fe00289e283ef00a426741f3800a260a0f4c00511b1079e0028a4e83cb001432941e3800a0a6a0eec00507c5076600284c280b7001402d408b800a022a0eac0051f4507460028bca839f00a467e41cd80522f520e4c02910cd070e00292468383001485841a5800a43aa0cfc0291b79067600287d8831b001444c418b800a266a0c3c029216d06160028d7482ff00a43c0416f800a20c20b6c0052645059e002871882cb00a43cb415d800a30420a9c0290e41054600292ea829700149374141800a0dc2097c005237d04ae0148668824b00a4333411f8052179a057c005015d0466002824c822b00144944109800a24ba081c005128d03fe002893c81fb00144a840fb800a2502079c005129103c6002894a81db001448d4083800a020a013c029004d039e002891e81cb00a42a140e1800a24d2069c00512d9031600289268183001449940bf800a25ca05dc00512d102b60028922815700144a240a9800a2532044c00512cd021600289188103001449c407d800a250a03cc005125901d6002892a80e30014498406f800a25da034c00512e9018e002892080bb00144b0404b800a256a014c00507dd004e0158013005214342b2805f2216019432f86750cb64bdc118824d1f7a2b32014c0130aca196c3168e73232630148a0878b001e0034885802917ea0f34867806524964822009d00500be37840c3896b2342004c0e381b5180a03f2009cde100be46843c580130052012a02bc4db09ae405a025c56522823014042403993b2) (ReplayFast.packedGroup 6 0x1c4113806705f201e40e181c705f204c40248e6d02fa0c4478085172086139c26f86c107f6469c502409580c6175c033807105f2089c0988079014e06ac0248e6d09ce05f409d40798dbe175c03189db138e06f482b92e520261d8435a85e90eb21f6c0ef80c880e3019c36f85d700c601c403c89c70156440c3a0909c80f301e4038800b143d01c62eb800b00e2021404a823b13110256031900b1046270c3f5905f04a502160988fcf09da0c3c0548e8c80e3002c0388a170dde08ec4c3900b00462702038c13100ce175c03180a70016137c11d80710f2a04ec1088e6c80e31a3436f85d713120c642f8900b1f92066c4e183070cde01f417889b080cf002c033823b0c9201e450e4067944a018c4ec81bd060a193c50540518df6182a005c063014e018c2eb812d0016263c03185d7025a20d40df84e5203e403c10c842506ee17b42f5854901c2263431f87248017002c2eb8063211608ec4e680751401002e2eb8063037e002c02883690cc60ecc04a806300ce01c47dc40678f8a1e3c03883e680a3180c09880491eb6433c0b78f0f262e07940578cdf00ee010c6d180511df611741de400b8016285403a823b13a1002e2eb8063010a002c3d387ab0f4a1e3c38987f10f86036c30690ed00ce16247ad847707620ecc19f83e4810b180c09881bf00923d6c867816f1e1e4c5c0f280af06b2444c63f8cdf00ee010c1068f051be2152c6d1838f065a1f8a005c06306fa002c272807189c22832005c5d7211606fc3728fb906ee3d0445e88490f8a065c05980b5005e1ae42f685eb0f1e0fa41f3854b00160ecc2d7845a80c7018c32f807d018201c432381090262090c2d2407986163f3a031c0c100f2089c0a0849d00c501e60608071061e042405d823b010a17c47e78079022a123c27190e880c7018c08a4075860a2092031c0bb00ea03cc073868f01ca018c18981090db201c4322866d0d4e2054407880702ea19742f785f1028202b4062802b010903ce0a58141061a03c60e188d281cb0c1403140ab8476263a054c4e7028501f605480e501561994377813121b603cc03e89cf04be2a5c14d8a9f01e231bc34686df263e2a54336819b0be225ba03ec0a901ca48fc332807d0c8a055c4d186df036e08ec13184d5146103ce32f82631e1103c605480e50cca01f453f829b09fe25ba054c0a9064603c44c8802b044d03c607880f305522662079c0f300fa03ec2ea81f881f71994191825481e70c14078c2a9134502a633280a90596268a054c0a900fa29ec2c88936815301f400d81f700da055c1328173048d01f605480fd0206139c03e40a9815209647e780aa815302a407e80e50baa0c1430581b903b502ae07880ab01e6039407d815721ae0a6a07dc0ab03ed03ce05581f70cca03c411d80ab0152091c05b81bf23ae1f2438980dd0142079c076c1311ce902ae9328a9901da02ac54740ed815603c407e86e51f72212480380a71e821f0c3e286b50bde17b42f588bd0f6e1e3c0c980b3016a00bc1f383e9071e152c00584b9078603843c6400b866603b41e1800b1ea21bfc3b6872308160d22076c40d0eda0d2420484070df903863988b8e8157175407881e7026203ec73683050602039412680ff038a082405581bb01d902ae90783db20ee3e343e380ab01c21ae43d490cf019e4bd41ac8875024e03ca104c0f101da124408140fb81e2082407d80ed0baa1b940dd85f309361f3c83b876901c20c94156424d826203c40f385d51cda1b940df865f0d463c247dc906d047648d2104c5d503ce03c40988e6d060a039433288ef049a082435092f2841303c433288ef0b220822126c66501e206fc2129007246e2ed20f3c28301e2079c0ab82f70616093434780a905361dc43324283854a03f415280f10dca0a0c0f3823b146217c405b83b7151d0a960f3830b01e20bdc15290a5055e1c5c53342af8476079a152c28301e20bdc2ea81e7061603fc3478c7d02050a0e0f380f1037e0966054830b01fa096411d80e083cf0bdc07880e521861d9c3e582d30a7a03c64ce8283054a2a9c0f380f11046402c3f58a691f5243440aa8fcb0d82253a152c2a5061629a2152c1e7054a2a9a156c23b01c90aae5de81c085530b2c33242a5a0160a0e11d8a2a84b3402c07f41db837a03b20c5cc2f208201da0a1c65f246e3c9209dc1311e0103262c389b715ad01fe8bc8076806f00ec01b92b103d635949d98dea806f36842208ef8802b00d490a8d71006a04c41be8015006e01fc23491791d5101fe9458d7122c64ac4684852103d61cb46b48acb1bf100de00a803506fa0e6477e8ef91d7e367401b87b0802b00540648131027601fc6b88665053e0c3c0f583991b4a0df411382211b26359439987b080ff03246d04015819236946b88665053a04c409d837d00fe00548bc8d8c802b1994098837d1526363c0f58d63256233cc3998213044200546b6407f806a04c42b38d710cca0a746d38ee300fe07ac5a2889d06b630844568226819335c401a837d006e050c0648469256207ac6b440c988860df41cc80c91e0d050e0a18a0a819303242dc81eb0a6506066c4868726e1030e1398180806b04c41d080770316012401a839d074a0df406181db0b4a0d1c3bb876f0e621be410e8f051d8a4474164852283b70e840ed418b83160e8409881db873a))) (q (q (ReplayFast.packedGroup 6 0x1dc02f90d480531754145806d00dd00360018023044e00240f883ad004a00a40048023000607c41d68589000e006c0988991028200340368099232205dc8f740298046089c001800903e20eb40128589003604c40a0800d00da466a012c009168a17249658017183204ca006c14104a20bdc4ec81bd05160fda001c1ef0036000c02082370062006c0118003001a00fc0208029044e00941868009219a0b7c0384029825e06140f78237044e00241888025219a082c29885290a7238c45a282710cb600a2012c35921ce0944064814100ce06c2001c03103b204bc0c282f703de008c113801b0262002404180cb00b201547318c6b0006007408c863d008e42e44c8830d033a356c8178251019206c42f780248007020c0188023000600e4186899080730164018818505ee008c00d800904e2067489c8635140600e41288141207a06c2001c08300aa00c40118227030a032c6358e63025e07bc0048b45056a099c36486cf04721514619902f0846000a018d32d01d9008e11d801b004600c404480750102296452a898d0db2412a044c0a10036008c0188075014a028c0408a5914aa21f44c686d90baa06fc2e2849b02923f743e18f8d0222064c05a87590d6a224c51d830105b6429407a82770239020600d8075016e020403681b7215a2e7c3728fdc81032874246907080eb02fc040806f00c617547ec4031829a01a40c380b701c63f7400540238dde006c01180750062289452c806f15ea07d403681b70f7d01d6377802300d2002c0c381e3049206dc0fa8075110e090203ac6ef004609240c381f503c6072c09888c704d601d465c40319f9e0c3c03e86ef00461fcc13f84d30cbe002c089867f15dd006e00d80310136021c377802315c608ec52290a7033101d67e786ef061e008c03a4085850a27b203ac07d03fe06146b8902b07e501ce00481f080632d045a68089037e233400d80310136138c803900f084a17b42f585490c86425a012caf1004901c632f801c801300240388229044e0c2c11a4009801203b2038c131206e00260468071001100961dc9196801304c41138229045e07ac0468095010a01cc010807518ce00244ab9010801305f4664817709d60274012845100ee128c39584470011025604a808500e60084521409580e6197c0f58073004202540d281d5010a01d44c080c6812b0c3c046c0950056462404640a7852e09ec03e408d812a07ac0988057032a0234655409580e640141138229121102168a3807380e6004c02b8227045202141ab8908810b01cc0098057044e08a40e180750026015c0bc81311afe230a039c1eb03da01d4049822703aa070c0d281e1045205dc0be8c67003a041403986c1012a017c098801d0b86159c928887304b61dcc0a780851ae2228a04ac1310159024e187805a810b3a8c6668eb31b1e19c475b401d853a0f0403e400986961ddc38f8099027e0074004811680e30c3c038407580ea021436281d525ee197a042c09503d601d40108085140e0692042c0a7012a07ac03a88a9010a024c0ae817718ce02a40e18131015602b600584170426244a055c1a101a24a6c1fe40a9812a281c03a40a7812a07ac09888a902fa05ec3bc800a812b07ac09888a91956085404980af00860654046c13f001501d604281ed012602bc021815d265622a4009817d02e202340ea81c3034a01cc03a86c100fa4bc414e91391e86469c94e408d810a024c057804300260c3c0284075812602bc021815d02fa01d2042c8a900f304c481b407584e60f0413681891ca501ce10b807d04d20f02038c65f00b7015c02840198032015e013807d02ee015c080865f1c6d015e8be8027808600ac0e2830f21a2400c0af81210d861b04098823b004e06bc046817f02561a440e6805b000e43ec1b785390a5618ec0cf8485095627ba013d1270242057c0bc8043036a015c0958027023e229424284ab05f6001c43d4057826205e404980571c0d019e36c85d51f1500ae185802a80a335c403e402b82aa008c36082f3005608ec0aa80230d820bcc8bb8c05002500ae02181668033197c009c8dd053e01f2005c5a5001604a4031800b002608c40df80a700ea22dc09b80b704760912009c00b047a04a42ec8063014e004c042815109be1a3474686450d4a205440b87a90ebe1e4400c818f2466006c2019213047d0066336847d0321004e005823d025217640318289026e2eec18287630ffa1ab414d400b8016018c05385d700ce1b7c038807900a201cc4ed80131392164400c90888027018c00580a70bae019c038807900e6276c02886df0026465c00cc9cf0fda1ff43fa879109ce191498183e713a60ecc34c401380c6002c05385d700ce01c403c807300a2071c0aa82270bd217bc4e680cf002606d4024801902ba00ac09c407385aa089c11086df00c602543b287f10c1e18342f5859100e50256972844d05ee032407888f280e706f43b387630e2a1cfc06d80dd005e02cc05a80730e0a1c1c39e872903fa087c1818f8680a3175c0c689d5143e0c14028407980e2089c033806305f201e404a89b9037a193c4df40958016019c038822705f201e42eb8063014e1a3c04a884b031a2754426907b177624dc1639059202638fc32780b30ece162c2c8858f22f217ac31f879107ca1f543c483c2812b025403180a70bae) (ReplayFast.packedGroup 6 0xa3c00a802102ee3fac007800b051e0b7c93b820a80170014147807d02620212002c0010036002c00f800500a204c47dd800109d609cc0e9872f0eea01dc7d7817d1571005e000913080170014049837d002d0016098807700160df40088d710009002e6b88131001601dc015802d044a00160029178805b0564427402b800210647cb884e8017005404b802b00ee2ffc8bc800b103900ae03e8001002e000c81b8309064e10140304015800201ca005cf9b274e062a002c925043a20ca000c00500fa005400588d1050212cc1428035026207ac0f78cc91cd6000402b82270442197c098837d14e63c246eb8e5b049e07ea000c015000a01f400588d1050207bc0f58275050a00d409881b3005a0004517802a805b04c45ee8d288057087468c400b800a002c03e802b21ca1a4a015c03f0235005600580050555002e00580050cbd002e0288005802a002c083833f026200fc002400b801600ac01a8fbf005600d400581eb002a089c018802d02f21b142884031844e00ac01a813100f60df400581eb002a09cc0e7815b21c64694101902507921b140bd8f9b25b227d47648ae91ca9002e00a803f0262002c19f8107000b023c002400b83d607bc00a8273006600d4005805706fa04c403b803b17fe3d949b881812561002e019803506fa002c09881eb04e601dc03f852317fe1cbc0188775090a477407b8491168a2b4a019c13103de005413981c103ba022c0298059046e09e45ff8163103900560158033008207bc3c58014806700ac005803502620df40f7827300ee148c8bc8bff0e5e1dd401880f7006d00c66c4922f26563b62016c5371ef100ae99680ed061e005a014c1c903e100960988ef2804744f41cf81310abe0e8c0058f29200234ac10e8912803f004400f80178006089a008c01f044e00d41be8023002e0e6c1cf8021219e004401280ef02623eec1138221001203340148cc1199a037c0258cbf17fd00a603b8bff00520a146fe402997fe1c0c1428ed4804b04c47004023802e008c00f803507360044024402385ee04c4405401f803e006600c80ec803f0024185801f004600941038205075a04bc0f84023861e0c2c00f8329038a0ae403e8009006a08ec003820510760f0200fc23b140e0c3c03e830b065200640e281310012190434989ed03a20a1c1f5835119da42ac8a482a10a56007c1be80351d3a07c41cd88d6803f00240ff869703e1006611d802900fa015c00480230032007c0ec40298056449c098830f1211008e02b8009000e33ec02d401f806a001c6b84017806a01ca001c023004a08ec001803d044204c40168017003e2f7c2c8827d000604c45ef859100121a0c0188033008e09cc14a8cf90dba03d401488eb1bed00a60988cf90dba002410e802880670a4413e403182623c2410e816c803f00b400b800903e200f401c80030d0e1a14890805c802f00b401280030262008400b89ed0d0a344a00bc02d002e19640f78025007a04c40778c80802f008c1d6802104ae07bc012803d0012007416f820b001e005c00f8271168a4bbc438402d804600b41d68021006205dc8c882df003900c60169135005a1d440f78025007a002401882390352068c839824a806300b43a881ef0046009401e8233049630ec05885c8805b008c0ec8025007a44c4012803d03ca00cc7ad8031005a0114011822b012226cc633403383b2008e0128003004600cc99681310876233a019c03d004a008c898803d004a008c01992d702621f5c098809e8067008c0128003026229cc10d8c768047009400181310042008c46786850da1008e001803d004a07bc01980210026008c89a824a80670084098888d184d009609880250066017c02a8021053e054c0b584ad0a8e04d4335890880bf002411d8033004a0764003817d061a05dc02f801d118a060a019c0250066015400481d903e100ce03e810b004b01e4012807d0066008400183ad04ae08ec0318693045a002416f826f0415018e03e81310da2192c59f4025826239d403c8033047604c4115802509f6018c7f6937b1185018e019879d0d5d009601983ad0042095c0f7803d003a47bc105800f003e09c401292ef00c304c48cd806b043a47da02ec13101f100ce019807880ab00cc0988908807b08ec05c403380e600cc02a803d03ba08ec02e403d80aa00cc05382eb0476017401e822280bb000c09880090fae021c2c8825111a609f202ac033025e0024105853900aa029c0c28df504e1015609881dd1ce900ce2588033061a0b7c03e81ff0cbe0f02019c23b030a07640e3812f045a08ac10583110a6214a429c827300aa04ac0b281b50a1a0cd41aa91d90cea00ca02ac31103b2071c00481a702c205a428b86c3056a3e9c9a1800b051a03a2023c1311c96087468f4039826203ac81a40299a3e23b46824023845600e200dc009000d003614c8e3700f9000e011801b00060034014806d00ba0c14037402993b20c14512400d8262003400d800303c600a4736403982d6151c030866a8007000c0068cc1026202f2006c00d0072008c17b8003003604c466f804700aa01a40f481ad024901562ea8b2b207a01ba023c2410baa2e0a01cc02300360bdc0f1800d0072017403180d3037217bc0149012807301b44ec903d13fd00360118227001a433a018c1311912026481b838f0722)) (q (ReplayFast.packedGroup 5 0x9cc0018013002e00540f68021001a3eec0bb81d30e4e3e6c983881d0e9636e400f91790866009200bc00b000a0044004802f000e09cc001801503da00840068fbb02ee074c3938f45002e4c1c5268ec518de05147234013801600140088009005e001c1398003004607b4010800d1f7605dc0e987270e96004c7cd9307149a20746dc8e47114e0092009c02f000e09cc002800b0012004401180211f76074c393874b1e8a0004001800d02ee07b400b80131e1232f46f283d507be0e0c4538ebb08f2043c765402386fa000c00081f1132a009c10740118016000c00880150042008a013c585233247641178546804705dc0064011801200bc003827300060014008801503da00847dd81d30e5e1cb43ba8757003246e400480011901006671d8ddf1d563adc15184c880230014008801503da000c005800900ca3eec017800704e6074c393872f0eea006200fce3b1d6e377c4538ea280331d2c0328df100ee3c2472388a706ce3bcc3ad8f00802311dc0028009005e001c13980030002004403281ed1f76074c393872f1e8a1dd400b91f72371005e71d8e8910c2377a009cd611a0e34d46908be1028a34f2008c009005e001c1398001199226540e98bff0e4e1cbc3948c431a6a3a2475986f50e121be402792d31d5a312c3ff92072246035c06a856d027a17bc1e791ce801300440118005005e001c13992bb0e5a1d5c39787750016000c0008009003608740068177002500460088005003100460118005004e005c0f6802100220884017800704e64aec3938f45000601dc1c68deb003e390a008c003001a0df4003822703e60ca41848011118e36d200bc023000a005a013c0050002092c011c00b00060054032800d02ee03ba00fc04d0546075a009c00f0025006606180068027000c69b8d011a3634c4342814718bd004603b838d1c29002e001800b0039003e9838b971b11001e03e800100361a4c001c003000b008c00a4003800601f4098801500420014015917f0025000e0028015004209cc003800306fa004400c829f004e16842d1800e803304c492d88cf1a5e1b42007c005000e000c14f8101001209cc00080190246003c13082010051003e003800300220df40029139001e05e406c4019800a001c001837d00220a7c004827304ba0fec540800f008605ac0af81530219003e098925b059e45e2003c019000a000411390d1038a1b040078057003e001c83c8f3720460a9c85f8874803f04c4015807c803309cc0028001003e0a4c1138131004e3eec5e681d30e5e1dd400c8001119e1b4428e8b9724b500ae14286d0803f0014007c0130017000400d4005800a) (ReplayFast.packedGroup 2 0x100360014001800d02ee0072002c1310002466c09880010036002c003800306de00bc0038273000a3eec0e9872f0eea004c008800f002600140048015005e001c1398fbb03a61cb43ab800303da0062009c00500220024005802f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28218 : (runProg 6 (evenMask 217) (s28218,get4 s28218 0) p28218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h102 h104 h106 h124 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1064,(R (R Z5035 u76 76) u126 126),Z1064,Z1064⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z7434,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4366 u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u28 (R u18 Z1299 18) 28),Z5547,(R u28 (R u18 Z1299 18) 28),(R u28 (R u18 Z1299 18) 28)⟩,⟨Z2247,Z6690,Z2247,Z2247⟩,⟨Z3085,Z7731,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),(R Z4692 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1509 22),Z5714,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2454,Z6922,Z2454,Z2454⟩,⟨Z3327,(R (R Z7828 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z719 78),(R Z4956 u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1821,(R Z5835 u124 124),Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z7127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R Z5054 u76 76) u124 124),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z6442,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2906 u104 104),(R (R Z7471 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z247,(R Z4466 u126 126),Z247,Z247⟩,⟨Z1341,(R Z5579 u124 124),Z1341,Z1341⟩,⟨Z2263,Z6742,Z2263,Z2263⟩,⟨Z3196,Z7756,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z491 78),(R Z4740 u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5741 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6969,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z7847,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4977 u76 76) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1859,(R (R Z5872 u124 124) u126 126),Z1859,Z1859⟩,⟨(R u84 Z2683 84),(R (R Z7155 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4092 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1217 88),(R Z5457 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2151,Z6558,Z2151,Z2151⟩,⟨Z2968,(R (R Z7612 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4536,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1401 28),(R Z5606 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2328,(R (R Z6832 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,Z4816,Z580,Z580⟩,⟨Z1723,(R (R Z5772 u106 106) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2538 113),Z7012,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R u15 Z768 15),(R Z4997 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1894,Z6022,Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z7296,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1268,Z5517,Z1268,Z1268⟩,⟨Z2219,(R (R Z6631 u40 40) u104 104),Z2219,Z2219⟩,⟨(R (R Z3015 u106 106) u124 124),Z7708,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4620 u102 102) u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1479,Z5669,Z1479,Z1479⟩,⟨Z2359,(R (R Z6868 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u63 Z3270 63),Z7807,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4857 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1787,(R (R Z5799 u102 102) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2572 113),Z7036,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3614⟩,⟨⟨(R u84 Z950 84),(R (R Z5014 u76 76) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1943,Z6093,Z1943,Z1943⟩,⟨(R (R Z2802 u86 86) u102 102),Z7361,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1072 u86 86),(R (R Z5039 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2090,Z6318,Z2090,Z2090⟩,⟨Z2860,Z7444,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z4410,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1305 18),(R Z5555 u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2251,Z6710,Z2251,Z2251⟩,⟨Z3092,Z7739,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z449 65),(R Z4708 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1527,(R (R Z5718 u102 102) u106 106),Z1527,Z1527⟩,⟨(R Z2478 u40 40),Z6935,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3357,(R (R Z7832 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z723 78),(R Z4962 u76 76),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1828,(R Z5843 u106 106),Z1828,Z1828⟩,⟨Z2647,Z7132,Z2647,Z2647⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4008,Z35,Z35⟩,⟨(R u88 Z1156 88),(R Z5424 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2139,(R (R Z6507 u40 40) u104 104),Z2139,Z2139⟩,⟨(R u49 Z2932 49),Z7478,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4478 u102 102),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1382,(R Z5584 u124 124),Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6772 u40 40) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3200,Z7760,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4744 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u88 Z1647 88),(R Z5751 u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2526 113),Z6991,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R u79 Z748 79),(R Z4981 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1866 u104 104),Z5978,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2700,Z7159,Z2700,Z2700⟩,Z3719⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4104 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5474 u102 102) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2155,Z6570,Z2155,Z2155⟩,⟨Z2979,(R (R Z7617 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z341 79),(R Z4550 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1410 28),(R (R Z5618 u102 102) u106 106),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2342,Z6842,Z2342,Z2342⟩,⟨(R u127 Z3253 127),Z7782,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z587,Z4820,Z587,Z587⟩,⟨Z1736,(R Z5782 u126 126),Z1736,Z1736⟩,⟨(R u49 Z2543 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3543⟩,⟨⟨(R u79 Z793 79),(R Z5002 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),Z6050,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2756,(R (R Z7325 u40 40) u104 104),Z2756,Z2756⟩,Z3761⟩⟩,⟨⟨⟨Z146,Z4338,Z146,Z146⟩,⟨Z1282,Z5528,Z1282,Z1282⟩,⟨Z2230,(R (R Z6639 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R (R Z7714 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z390,Z4636,Z390,Z390⟩,⟨Z1490,(R (R Z5679 u102 102) u126 126),Z1490,Z1490⟩,⟨Z2369,Z6877,Z2369,Z2369⟩,⟨(R u63 Z3274 63),Z7815,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4867 u126 126),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1796,(R (R Z5805 u102 102) u124 124),Z1796,Z1796⟩,⟨Z2594,Z7063,Z2594,Z2594⟩,Z3619⟩,⟨⟨Z969,(R (R Z5019 u76 76) u124 124),Z969,Z969⟩,⟨(R Z1950 u40 40),Z6118,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2806,(R (R Z7370 u40 40) u104 104),Z2806,Z2806⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5044 u76 76),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2105,Z6338,Z2105,Z2105⟩,⟨(R (R Z2884 u24 24) u40 40),Z7452,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4436 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5559 u106 106),Z1321,Z1321⟩,⟨Z2255,Z6722,Z2255,Z2255⟩,⟨(R u63 Z3140 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4724 u124 124),Z459,Z459⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5722 u102 102),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2501 u104 104),Z6940,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3393,Z7836,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z731 15),(R Z4966 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1838,(R (R Z5849 u106 106) u126 126),Z1838,Z1838⟩,⟨Z2664,Z7136,Z2664,Z2664⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),(R Z5430 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2143,Z6526,Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z7486,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4504,Z300,Z300⟩,⟨(R Z1389 u92 92),(R Z5591 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z6786 u40 40) u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3235 63),Z7765,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4749 u76 76) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5757 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6996,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u79 Z752 79),(R Z4987 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1870 u104 104),Z5994,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2727 113),Z7164,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4116 u76 76) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1256 u17 17),(R (R Z5492 u106 106) u124 124),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2159,Z6586,Z2159,Z2159⟩,⟨Z2987,(R (R Z7690 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨Z349,(R Z4588 u126 126),Z349,Z349⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R Z5636 u106 106) u124 124),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2347,(R (R Z6849 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z7793,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4825 u126 126),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5786 u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2547 49),Z7022,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z6070,Z1929,Z1929⟩,⟨(R u22 Z2763 22),Z7347,(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3765⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4348,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1287,Z5532,Z1287,Z1287⟩,⟨Z2238,(R (R Z6646 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z7721,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4656 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1496,(R Z5700 u124 124),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6886,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7820 u40 40) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4886 u106 106),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1809,(R (R Z5812 u102 102) u124 124),Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z7077,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3635⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z5024 u76 76) u102 102),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2002 u40 40),(R (R Z6142 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z7381 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5048 u76 76),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2122,Z6410,Z2122,Z2122⟩,⟨(R u88 Z2892 88),(R (R Z7461 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5568 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2259,Z6729,Z2259,Z2259⟩,⟨(R u127 Z3166 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4736 u76 76),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5734 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),Z6960,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3412,Z7841,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z738 15),(R Z4971 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1848,(R Z5865 u126 126),Z1848,Z1848⟩,⟨(R Z2672 u20 20),Z7150,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R Z5447 u106 106),Z1181,Z1181⟩,⟨Z2147,(R (R Z6543 u40 40) u104 104),Z2147,Z2147⟩,⟨(R u113 Z2956 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4520 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1395 28),Z5600,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2318,Z6791,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R (R Z7769 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4811 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5766 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3505⟩,⟨⟨(R u15 Z764 15),(R Z4991 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z7169,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,(R (R Z5508 u124 124) u126 126),Z1262,Z1262⟩,⟨Z2214,(R (R Z6603 u40 40) u104 104),Z2214,Z2214⟩,⟨Z2991,Z7695,Z2991,Z2991⟩⟩,⟨⟨(R Z375 u40 40),(R Z4604 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1468,Z5653,Z1468,Z1468⟩,⟨Z2351,(R (R Z6864 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R (R Z7798 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4849,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z5794 u102 102) u124 124),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7030,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3589⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R Z5010 u76 76) u124 124),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1933,Z6078,Z1933,Z1933⟩,⟨(R u22 Z2773 22),(R (R Z7355 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3773⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4360,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u28 Z1292 28),Z5539,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2243,(R (R Z6651 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u127 Z3063 127),Z7726,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4672 u106 106) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u22 Z1502 22),Z5709,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6896,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R (R Z7824 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z715 78),(R Z4952 u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1815,(R Z5817 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2623 113),Z7120,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨(R u22 Z1031 22),(R (R (R Z5028 u76 76) u102 102) u126 126),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2025 u104 104),Z6158,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z7391,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1065,(R (R Z5036 u76 76) u106 106),Z1065,Z1065⟩,⟨Z2084,Z6306,Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R (R Z7437 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4368 u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u28 (R u18 Z1302 18) 28),Z5548,(R u28 (R u18 Z1302 18) 28),(R u28 (R u18 Z1302 18) 28)⟩,⟨Z2248,Z6698,Z2248,Z2248⟩,⟨(R u28 Z3086 28),Z7732,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u65 Z441 65),Z4696,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1511 22),(R Z5715 u124 124),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2475 u40 40),(R (R Z6925 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3328,(R (R Z7829 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4957 u76 76) u102 102),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1822,(R (R Z5837 u124 124) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z7129,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R (R Z5055 u76 76) u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,Z6494,Z2135,Z2135⟩,⟨Z2912,(R (R Z7472 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z250 22),(R Z4468 u126 126),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u28 Z1343 28),Z5581,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2264,Z6743,Z2264,Z2264⟩,⟨Z3197,Z7757,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z502 78),(R Z4741 u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1606,(R Z5748 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,Z7848,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4978 u76 76) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1860,Z5954,Z1860,Z1860⟩,⟨(R u84 Z2689 84),(R (R Z7156 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4096 u76 76) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1218 88),(R Z5462 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2152,Z6561,Z2152,Z2152⟩,⟨Z2971,(R (R Z7613 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z334 79),Z4540,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1404 28),(R Z5607 u126 126),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2329,Z6837,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z7779 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u28 Z581 28),(R Z4817 u102 102),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1729,(R (R Z5773 u106 106) u126 126),Z1729,Z1729⟩,⟨(R u113 Z2540 113),Z7014,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4998 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨Z2750,Z7298,Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,(R Z5519 u124 124),Z1273,Z1273⟩,⟨Z2223,(R (R Z6634 u40 40) u104 104),Z2223,Z2223⟩,⟨(R (R Z3016 u106 106) u126 126),Z7711,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z380,(R Z4624 u106 106),Z380,Z380⟩,⟨Z1480,(R Z5670 u124 124),Z1480,Z1480⟩,⟨Z2360,Z6872,Z2360,Z2360⟩,⟨(R u63 Z3271 63),Z7811,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4859 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1788,(R (R (R Z5800 u102 102) u106 106) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2573 113),Z7058,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3615⟩,⟨⟨(R u84 Z951 84),(R Z5015 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1944,Z6094,Z1944,Z1944⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R Z7363 u40 40) u104 104),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3866,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1074 u86 86),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2093,(R (R Z6322 u40 40) u104 104),Z2093,Z2093⟩,⟨(R Z2881 u24 24),(R (R Z7446 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4420 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1306 18),(R Z5556 u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2252,Z6716,Z2252,Z2252⟩,⟨Z3124,(R (R Z7741 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4712,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u78 Z1529 78),(R Z5719 u102 102),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2479 u40 40),Z6936,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3359,Z7833,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),(R Z4963 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1832,(R (R Z5846 u106 106) u126 126),Z1832,Z1832⟩,⟨Z2652,Z7133,Z2652,Z2652⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1158 88),Z5427,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2140,Z6510,Z2140,Z2140⟩,⟨(R u113 Z2940 113),Z7481,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4480 u102 102),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1383,(R Z5585 u126 126),Z1383,Z1383⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6782,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3201,Z7761,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z525 15),(R Z4745 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1655 u92 92),(R (R Z5752 u124 124) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2527 113),Z6993,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R u79 Z749 79),(R (R Z4982 u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1867 u104 104),Z5979,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2706 49),Z7160,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3721⟩⟩,⟨⟨⟨Z88,(R Z4107 u76 76),Z88,Z88⟩,⟨(R u88 Z1228 88),(R (R Z5479 u102 102) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2156,(R (R Z6574 u40 40) u104 104),Z2156,Z2156⟩,⟨Z2981,Z7625,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z343 79),(R Z4552 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1413 28),(R (R Z5623 u102 102) u124 124),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2343,Z6843,Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z7785,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4822,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1737,Z5783,Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u79 Z794 79),(R (R Z5003 u76 76) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1919 u102 102),Z6058,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u22 Z2757 22),Z7343,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3762⟩⟩,⟨⟨⟨Z152,(R Z4342 u106 106),Z152,Z152⟩,⟨Z1283,Z5529,Z1283,Z1283⟩,⟨Z2235,(R (R Z6642 u40 40) u104 104),Z2235,Z2235⟩,⟨(R u63 Z3023 63),(R (R Z7715 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4644 u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1491,(R Z5689 u106 106),Z1491,Z1491⟩,⟨(R Z2370 u14 14),Z6879,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u127 Z3298 127),Z7817,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4868 u102 102),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1797,(R Z5807 u102 102),Z1797,Z1797⟩,⟨(R u49 Z2595 49),Z7067,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5020 u76 76) u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R (R Z7378 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5045 u76 76) u124 124),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2107,Z6342,Z2107,Z2107⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7454 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z4440,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,(R Z5564 u124 124),Z1324,Z1324⟩,⟨Z2256,Z6723,Z2256,Z2256⟩,⟨(R u127 Z3162 127),(R (R Z7749 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z475,(R Z4728 u126 126),Z475,Z475⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5723 u102 102) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),Z6941,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3395,Z7838,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R Z4968 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1843 u40 40),(R (R Z5850 u106 106) u124 124),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2669 u20 20),(R (R Z7138 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3680⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4062 u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1165 88),Z5432,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2144,Z6534,Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z7578,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4508 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u92 92),(R Z5596 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z7766,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4750 u76 76) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5759 u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6997,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u79 Z754 79),(R Z4988 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z7165,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4118 u76 76) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1257 u17 17),(R (R Z5493 u106 106) u126 126),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2189,Z6590,Z2189,Z2189⟩,⟨Z2988,Z7691,Z2988,Z2988⟩⟩,⟨⟨Z353,(R Z4592 u102 102),Z353,Z353⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5648 u124 124),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z7794,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4827,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1761 u102 102),(R Z5787 u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7026,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3581⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5007 u76 76),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1930,(R (R Z6073 u40 40) u104 104),Z1930,Z1930⟩,⟨Z2767,Z7348,Z2767,Z2767⟩,Z3767⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4352,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1288,(R Z5533 u102 102),Z1288,Z1288⟩,⟨Z2240,(R (R Z6647 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z7722,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4660 u106 106),Z406,Z406⟩,⟨Z1497,(R Z5705 u124 124),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6891,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R Z7821 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z712 78),(R Z4899 u124 124),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1812,(R (R Z5813 u102 102) u126 126),Z1812,Z1812⟩,⟨(R u49 Z2607 49),Z7080,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3637⟩,⟨⟨Z1023,(R (R Z5025 u76 76) u102 102),Z1023,Z1023⟩,⟨Z2015,(R (R Z6143 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R (R Z7382 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5051 u76 76),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2130 u106 106),Z6414,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2898 88),Z7466,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4456,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1337 u92 92),(R Z5569 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2260,Z6733,Z2260,Z2260⟩,⟨(R Z3175 u126 126),(R (R Z7753 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z483,(R Z4737 u76 76),Z483,Z483⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6961,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z7842,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4972 u76 76) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1852,(R Z5869 u124 124),Z1852,Z1852⟩,⟨(R Z2673 u20 20),(R (R Z7152 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3697⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4080 u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5452 u124 124),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2148,Z6546,Z2148,Z2148⟩,⟨(R u113 Z2958 113),Z7595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4524,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 Z1397 28),(R Z5601 u106 106),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2319,(R (R Z6811 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z7774,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,Z4813,Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z7006,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3506⟩,⟨⟨(R u15 Z765 15),(R Z4992 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z6014,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z7170,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,Z5509,Z1264,Z1264⟩,⟨Z2215,Z6618,Z2215,Z2215⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),Z7696,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4608 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,(R Z5654 u102 102),Z1470,Z1470⟩,⟨Z2353,(R (R Z6865 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u63 Z3267 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4850 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R (R Z5796 u102 102) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2568 113),Z7032,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3591⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5011 u76 76) u126 126),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1934,Z6082,Z1934,Z1934⟩,⟨Z2774,Z7356,Z2774,Z2774⟩,Z3774⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4362 u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u18 Z1293 18),(R Z5540 u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2244,Z6658,Z2244,Z2244⟩,⟨(R Z3068 u124 124),Z7728,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4676,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R Z5710 u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6899,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R (R Z7825 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z716 78),(R Z4953 u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1817,(R Z5818 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩,⟨⟨Z1037,(R Z5032 u76 76),Z1037,Z1037⟩,⟨(R Z2027 u104 104),Z6162,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),Z7394,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2087,Z6310,Z2087,Z2087⟩,⟨Z2855,Z7439,Z2855,Z2855⟩⟩,⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R u28 (R u18 Z1303 18) 28),(R Z5550 u126 126),(R u28 (R u18 Z1303 18) 28),(R u28 (R u18 Z1303 18) 28)⟩,⟨Z2249,Z6702,Z2249,Z2249⟩,⟨(R u28 Z3087 28),(R (R Z7734 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u65 Z446 65),Z4700,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1515 22),(R Z5716 u126 126),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2476 u40 40),Z6927,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3351,(R (R Z7830 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z721 78),(R (R Z4959 u76 76) u106 106),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1826,(R Z5839 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5056 u76 76) u124 124) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2137,Z6499,Z2137,Z2137⟩,⟨(R u49 Z2920 49),(R (R Z7473 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z259 22),Z4470,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u28 Z1350 28),(R Z5582 u124 124),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2267,Z6746,Z2267,Z2267⟩,⟨Z3198,Z7758,Z3198,Z3198⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4742 u76 76) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1630 u24 24),(R Z5749 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6987,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3467,Z7851,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R Z4979 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1864,Z5959,Z1864,Z1864⟩,⟨(R u84 Z2692 84),(R (R Z7157 u40 40) u104 104),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5471 u124 124),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2153,Z6562,Z2153,Z2153⟩,⟨Z2977,(R (R Z7615 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4544,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1406 28),Z5614,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2338,Z6839,Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u28 Z582 28),Z4818,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1730,Z5775,Z1730,Z1730⟩,⟨Z2541,(R (R Z7016 u40 40) u104 104),Z2541,Z2541⟩,Z3539⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R Z5000 u76 76) u124 124),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1912,Z6030,Z1912,Z1912⟩,⟨Z2753,(R (R Z7300 u40 40) u104 104),Z2753,Z2753⟩,Z3759⟩⟩,⟨⟨⟨Z139,(R Z4334 u102 102),Z139,Z139⟩,⟨Z1274,Z5521,Z1274,Z1274⟩,⟨Z2224,(R (R Z6635 u40 40) u104 104),Z2224,Z2224⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R Z7712 u40 40) u104 104),(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z382 88),Z4628,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1481,(R Z5671 u126 126),Z1481,Z1481⟩,⟨Z2362,Z6873,Z2362,Z2362⟩,⟨(R u63 Z3272 63),Z7813,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4861 u106 106),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1789,(R (R (R Z5801 u102 102) u106 106) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3617⟩,⟨⟨(R u84 Z952 84),(R Z5017 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1947 u40 40),Z6098,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z7368,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1075,Z1075⟩,⟨Z2102,(R (R Z6323 u40 40) u104 104),Z2102,Z2102⟩,⟨(R (R Z2882 u24 24) u40 40),Z7450,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4424,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1308 18),(R (R Z5557 u102 102) u124 124),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2253,Z6720,Z2253,Z2253⟩,⟨(R u63 Z3127 63),Z7744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4716 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u78 Z1532 78),(R Z5720 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2492,Z6937,Z2492,Z2492⟩,⟨Z3380,Z7834,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4964 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1833,(R Z5847 u106 106),Z1833,Z1833⟩,⟨Z2655,Z7134,Z2655,Z2655⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1159 88),Z5428,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2141,Z6519,Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z7484,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4488 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1387,(R (R Z5586 u124 124) u126 126),Z1387,Z1387⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6783,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3203,Z7762,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,(R Z5753 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R u79 Z750 79),(R Z4983 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1868,Z5986,Z1868,Z1868⟩,⟨(R u49 Z2707 49),Z7161,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5490 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2157,(R (R Z6575 u40 40) u104 104),Z2157,Z2157⟩,⟨Z2984,Z7629,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z344 79),(R Z4583 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5630 u124 124),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2344,Z6846,Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z7790,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4823,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1754,(R Z5784 u124 124),Z1754,Z1754⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7020 u40 40) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3555⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z6062,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2761,Z7344,Z2761,Z2761⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R Z4344 u106 106),Z159,Z159⟩,⟨Z1285,(R Z5530 u124 124),Z1285,Z1285⟩,⟨Z2236,(R (R Z6643 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3024 63),(R (R Z7716 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4648 u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1494,(R Z5690 u106 106),Z1494,Z1494⟩,⟨(R u78 Z2378 78),Z6881,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3299 127),(R (R Z7818 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4881 u124 124),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1798,(R (R Z5810 u102 102) u126 126),Z1798,Z1798⟩,⟨(R u49 Z2596 49),Z7072,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3632⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1989,Z6130,Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R (R Z7379 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1084 22),(R (R Z5046 u76 76) u126 126),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2108,Z6346,Z2108,Z2108⟩,⟨Z2886,Z7458,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),(R Z4444 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R Z5566 u106 106),Z1333,Z1333⟩,⟨Z2257,(R (R Z6724 u40 40) u104 104),Z2257,Z2257⟩,⟨(R u127 Z3163 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4730 u124 124) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5724 u102 102) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6943,Z2503,Z2503⟩,⟨Z3397,Z7839,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z733 15),(R Z4969 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1846,(R (R Z5851 u106 106) u126 126),Z1846,Z1846⟩,⟨(R Z2670 u20 20),(R (R Z7145 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4063 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R Z5436 u106 106),Z1167,Z1167⟩,⟨Z2145,(R (R Z6541 u40 40) u104 104),Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R (R Z7581 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4512 u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u92 92),Z5598,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2300,Z6788,Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7767,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4799,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5760 u102 102) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6999,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨(R u79 Z757 79),(R (R Z4989 u76 76) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R (R Z6002 u40 40) u104 104),Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z7166,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4120 u76 76) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1259 u17 17),(R Z5504 u124 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,Z6594,Z2191,Z2191⟩,⟨Z2989,Z7692,Z2989,Z2989⟩⟩,⟨⟨Z354,(R (R Z4596 u102 102) u106 106),Z354,Z354⟩,⟨Z1447,(R Z5650 u124 124),Z1447,Z1447⟩,⟨Z2349,(R (R Z6856 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3263 127),Z7796,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4831 u106 106),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1762 u106 106),(R (R Z5788 u124 124) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2549 49),Z7028,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3582⟩,⟨⟨Z917,(R Z5008 u76 76),Z917,Z917⟩,⟨Z1931,(R (R Z6074 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u22 Z2768 22),Z7351,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3769⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4354,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u28 (R u18 Z1290 18) 28),(R Z5535 u106 106),(R u28 (R u18 Z1290 18) 28),(R u28 (R u18 Z1290 18) 28)⟩,⟨Z2241,(R (R Z6649 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z7724,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4664 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R (R Z5707 u124 124) u126 126),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6894 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R Z7822 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z713 78),(R Z4901 u124 124),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1813,(R (R Z5814 u102 102) u124 124),Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R u22 Z1025 22),(R (R Z5026 u76 76) u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2016,Z6146,Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z7387,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5052 u76 76) u124 124),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2131 u106 106),(R (R Z6422 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2900 88),(R (R Z7469 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5570 u106 106) u124 124),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2261,Z6738,Z2261,Z2261⟩,⟨Z3194,Z7754,Z3194,Z3194⟩⟩,⟨⟨(R Z484 u14 14),(R Z4738 u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5736 u106 106) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,Z7845,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),(R Z4975 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1853,(R Z5870 u126 126),Z1853,Z1853⟩,⟨Z2679,(R (R Z7153 u40 40) u104 104),Z2679,Z2679⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4086 u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5454,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2149,Z6550,Z2149,Z2149⟩,⟨Z2965,(R (R Z7598 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z4528 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1398 28),Z5604,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2326,Z6816,Z2326,Z2326⟩,⟨(R u63 Z3244 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u28 Z573 28),Z4814,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z7007,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3517⟩,⟨⟨(R u15 Z766 15),(R (R Z4993 u76 76) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1892,Z6018,Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z7171,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,Z5510,Z1265,Z1265⟩,⟨Z2217,Z6622,Z2217,Z2217⟩,⟨(R (R Z3013 u124 124) u126 126),(R (R Z7698 u40 40) u104 104),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4612 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R Z5661 u124 124),Z1471,Z1471⟩,⟨Z2354,(R (R Z6866 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4852 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,(R (R Z5797 u102 102) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2569 113),Z7034,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3596⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5012 u76 76) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1941,Z6086,Z1941,Z1941⟩,⟨(R (R Z2800 u102 102) u126 126),Z7357,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3793⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4363 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u18 Z1296 18),(R Z5541 u126 126),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2245,Z6666,Z2245,Z2245⟩,⟨Z3073,Z7729,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1505 22),Z5711,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6900,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R (R Z7826 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z717 78),(R Z4954 u76 76),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1818,(R Z5819 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2632 113),Z7122,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩,⟨⟨(R Z1049 u17 17),(R Z5033 u76 76),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2028 u104 104),Z6166,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z7397,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1071 u86 86),(R (R Z5038 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2089,Z6315,Z2089,Z2089⟩,⟨Z2859,Z7440,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z199 1),(R Z4396 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u28 Z1304 28),(R (R Z5552 u102 102) u106 106),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2250,Z6706,Z2250,Z2250⟩,⟨(R u28 Z3091 28),Z7736,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4704 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1518 22),(R Z5717 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2477,Z6930,Z2477,Z2477⟩,⟨Z3352,(R (R Z7831 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z722 78),(R Z4961 u76 76),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1827,(R (R Z5841 u106 106) u124 124),Z1827,Z1827⟩,⟨Z2645,Z7131,Z2645,Z2645⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3915,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),Z5421,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2138,(R (R Z6506 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u49 Z2921 49),Z7477,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4472,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1381,(R Z5583 u126 126),Z1381,Z1381⟩,⟨Z2273,Z6747,Z2273,Z2273⟩,⟨Z3199,Z7759,Z3199,Z3199⟩⟩,⟨⟨Z512,(R Z4743 u76 76),Z512,Z512⟩,⟨(R u88 Z1646 88),(R Z5750 u124 124),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2525 113),Z6989,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,Z7852,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R Z4980 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1865 u104 104),Z5970,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2694 u124 124),Z7158,(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4100 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5472 u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2154,Z6566,Z2154,Z2154⟩,⟨Z2978,(R (R Z7616 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),(R Z4548 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1407 28),(R Z5615 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2340,(R (R Z6841 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u28 Z585 28),(R Z4819 u106 106),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1735,(R Z5777 u124 124),Z1735,Z1735⟩,⟨(R u49 Z2542 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5001 u76 76) u126 126),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1913,Z6042,Z1913,Z1913⟩,⟨Z2755,Z7305,Z2755,Z2755⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R Z4336 u102 102),Z141,Z141⟩,⟨Z1277,(R Z5525 u106 106),Z1277,Z1277⟩,⟨Z2229,(R (R Z6636 u40 40) u104 104),Z2229,Z2229⟩,⟨Z3018,(R (R Z7713 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z385 88),Z4632,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1482,(R (R Z5673 u102 102) u106 106),Z1482,Z1482⟩,⟨Z2365,Z6876,Z2365,Z2365⟩,⟨(R u63 Z3273 63),Z7814,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4866 u124 124),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1791,(R Z5803 u102 102),Z1791,Z1791⟩,⟨(R Z2593 u82 82),Z7062,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3618⟩,⟨⟨Z961,(R Z5018 u76 76),Z961,Z961⟩,⟨(R Z1948 u40 40),Z6110,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z7369,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5043 u76 76),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2104,Z6334,Z2104,Z2104⟩,⟨(R (R Z2883 u24 24) u40 40),Z7451,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4428,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,(R (R Z5558 u102 102) u126 126),Z1320,Z1320⟩,⟨Z2254,Z6721,Z2254,Z2254⟩,⟨(R u63 Z3128 63),Z7746,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R Z4720 u126 126),Z455,Z455⟩,⟨(R u78 Z1538 78),(R Z5721 u102 102),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2493,(R (R Z6939 u40 40) u104 104),Z2493,Z2493⟩,⟨Z3392,Z7835,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4965 u76 76) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1834,(R (R Z5848 u106 106) u124 124),Z1834,Z1834⟩,⟨Z2658,Z7135,Z2658,Z2658⟩,Z3672⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4044 u124 124),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1161 88),(R Z5429 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2142,Z6522,Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z7485,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4500,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1388 u92 92),Z5587,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6784,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3234 63),Z7764,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4748 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5754 u102 102) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6995,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R u79 Z751 79),(R (R Z4984 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1869 u104 104),Z5990,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2719 49),Z7162,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4112 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5491 u106 106),Z1235,Z1235⟩,⟨Z2158,Z6578,Z2158,Z2158⟩,⟨Z2986,Z7689,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),(R Z4584 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5634 u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2345,Z6847,Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7792,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4824 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5785 u126 126),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2546 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3559⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5005 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z6066,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u22 Z2762 22),(R (R Z7346 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3764⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4346,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1286,(R Z5531 u126 126),Z1286,Z1286⟩,⟨Z2237,(R (R Z6645 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R (R Z7717 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4652 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1495,(R (R Z5691 u106 106) u124 124),Z1495,Z1495⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),Z6883,(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u127 Z3300 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4885 u106 106),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1799,(R Z5811 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2597 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5023 u76 76) u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2001 u40 40),Z6134,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z7380 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R Z5047 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2109,Z6406,Z2109,Z2109⟩,⟨(R u88 Z2889 88),Z7459,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4448,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5567 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2258,Z6728,Z2258,Z2258⟩,⟨(R u127 Z3164 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4732 u124 124) u126 126),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5730 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),Z6945,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3399,Z7840,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4970 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1847,(R Z5858 u124 124),Z1847,Z1847⟩,⟨(R Z2671 u20 20),Z7148,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3686⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4072 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1171,(R Z5441 u124 124),Z1171,Z1171⟩,⟨Z2146,(R (R Z6542 u40 40) u104 104),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z7587,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4516,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z5599 u102 102),Z1393,Z1393⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,⟨(R u63 Z3239 63),Z7768,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4806 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5761 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z7000,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3503⟩,⟨⟨(R u15 Z763 15),(R (R Z4990 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1874,(R (R Z6003 u40 40) u104 104),Z1874,Z1874⟩,⟨(R u113 Z2733 113),Z7168,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1260 u17 17),(R Z5506 u124 124),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2212,Z6598,Z2212,Z2212⟩,⟨Z2990,Z7693,Z2990,Z2990⟩⟩,⟨⟨Z364,(R Z4600 u102 102),Z364,Z364⟩,⟨Z1452,(R (R Z5652 u124 124) u126 126),Z1452,Z1452⟩,⟨Z2350,(R (R Z6863 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u63 Z3265 63),(R (R Z7797 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4836 u124 124),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5789 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7029,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3585⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R Z5009 u76 76),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1932,(R (R Z6075 u40 40) u104 104),Z1932,Z1932⟩,⟨(R u22 Z2769 22),Z7352,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3771⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4358,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u28 Z1291 28),Z5538,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2242,(R (R Z6650 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z7725,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4668 u106 106) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R Z5708 u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6895,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R (R Z7823 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4903 u124 124) u126 126),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1814,(R (R (R Z5816 u102 102) u124 124) u126 126),Z1814,Z1814⟩,⟨(R u113 Z2621 113),Z7105,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3641⟩,⟨⟨(R u22 Z1027 22),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2024 u104 104),Z6154,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z7390,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5053 u76 76) u126 126),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2133 u106 106),Z6434,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2903 88),(R (R Z7470 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z244,(R Z4464 u124 124),Z244,Z244⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5571 u106 106) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2262,(R (R Z6741 u40 40) u104 104),Z2262,Z2262⟩,⟨Z3195,Z7755,Z3195,Z3195⟩⟩,⟨⟨(R Z485 u14 14),(R Z4739 u76 76),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5737 u106 106) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6966,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z7846,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),(R Z4976 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1858,(R (R Z5871 u124 124) u126 126),Z1858,Z1858⟩,⟨(R u84 Z2680 84),(R (R Z7154 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4088 u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5455 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2150,Z6554,Z2150,Z2150⟩,⟨Z2966,Z7603,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z4532,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1400 28),Z5605,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2327,Z6817,Z2327,Z2327⟩,⟨(R u63 Z3247 63),(R (R Z7777 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u28 Z579 28),Z4815,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1712,(R Z5770 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3528⟩,⟨⟨(R u15 Z767 15),(R (R Z4995 u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1893,Z6019,Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z7172,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4324,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1267,Z5511,Z1267,Z1267⟩,⟨Z2218,(R (R Z6630 u40 40) u104 104),Z2218,Z2218⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R Z7705 u40 40) u104 104),(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4616 u102 102) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R Z5662 u126 126),Z1478,Z1478⟩,⟨Z2356,(R (R Z6867 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R (R Z7802 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4855,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1786,(R (R Z5798 u102 102) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2570 113),Z7035,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩,⟨⟨(R u84 Z948 84),(R Z5013 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1942,Z6090,Z1942,Z1942⟩,⟨(R (R Z2801 u86 86) u126 126),Z7360,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4364 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u18 Z1297 18),(R Z5544 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2246,Z6670,Z2246,Z2246⟩,⟨(R u28 Z3080 28),Z7730,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4688 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,Z5713,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6917,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R (R Z7827 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z718 78),(R Z4955 u76 76),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1820,(R (R Z5821 u106 106) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2633 113),Z7124,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩,⟨⟨Z1063,(R (R Z5034 u76 76) u124 124),Z1063,Z1063⟩,⟨Z2029,(R (R Z6266 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R (R Z7416 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28218 ok28218)
