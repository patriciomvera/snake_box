import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956054201) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (node (lf 11806208975238511067168) (lf 8265006128515753967656) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1013431976714764448) (lf 8707601874500905631764) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 927837191354310790) (lf 2105473) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128105521225897) (lf 878307491728326696) (lf 128105521225897) (lf 128105521225897)) (node (lf 893021) (lf 9371846808334429126708) (lf 893021) (lf 893021)) (node (lf 62129454227529) (lf 129753110380576) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143619768329) (lf 3244303) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333678124) (lf 1135014321366990912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48934106603593) (lf 16577282090) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856897071) (lf 8191345257408394657840) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832378013) (lf 3440955) (lf 14832378013) (lf 14832378013)) (node (lf 16711622837) (lf 1134990677302935576) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 122054918258696) (lf 139103322218709) (lf 139103322218709)) (node (lf 958515) (lf 9445732883612413182040) (lf 958515) (lf 958515)))) (node (node (node (lf 1409359877) (lf 17114816731) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 107212584615960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 9150548923247225389096) (lf 1728707) (lf 1728707)) (node (lf 13134604257418583777378) (lf 972858889278717972) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 10134659219) (lf 70926889394241) (lf 10134659219) (lf 10134659219)) (node (lf 102266259726498) (lf 117660831105068) (lf 102266259726498) (lf 102266259726498)) (node (lf 14430134419) (lf 8265105225299742343240) (lf 14430134419) (lf 14430134419)) (node (lf 132506789404873) (lf 792723699739787300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 119307817394327) (lf 3244315) (lf 119307817394327) (lf 119307817394327)) (node (lf 417827) (lf 1117009268907638868) (lf 417827) (lf 417827)) (node (lf 53332287234073) (lf 14765416540) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203773452463) (lf 15838576720) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 105014166282395) (lf 3178833) (lf 105014166282395) (lf 105014166282395)) (node (lf 12550758555) (lf 8265096191712208519192) (lf 12550758555) (lf 12550758555)) (node (lf 1576329145255452702) (lf 8560289124092278980616) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 2056371))) (node (node (node (lf 10134610055) (lf 16980599021) (lf 10134610055) (lf 10134610055)) (node (lf 6912532515) (lf 878294296783290396) (lf 6912532515) (lf 6912532515)) (node (lf 1646665) (lf 1008911876090232876) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 96767358402586) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 141304224751809) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026184060943) (lf 1035935128356700206) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771093) (lf 9372062992111659581512) (lf 134704738771093) (lf 134704738771093)) (node (lf 9150666052579048063144) (lf 96768432144426) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 466967) (lf 1035953271707844708) (lf 466967) (lf 466967)) (node (lf 123709622493337) (lf 1112510067527876678) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926084202545) (lf 130856782774366) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 35736342749213) (lf 3277151) (lf 35736342749213) (lf 35736342749213)) (node (lf 105565599989916) (lf 963856087935975452) (lf 105565599989916) (lf 105565599989916)) (node (lf 1843297) (lf 7969714093854136991758) (lf 1843297) (lf 1843297)) (lf 16712114389))) (node (node (node (lf 13490135177) (lf 115457138711704186634747998) (lf 13490135177) (lf 13490135177)) (node (lf 31339370061833) (lf 878300893987373086) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906121) (lf 1144046255204073516) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266394310) (lf 8191327230915257237530) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651726) (lf 1144021519816441908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748167) (lf 9127223304) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722662957) (lf 118759067680816) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129237069845) (lf 3260721) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023591) (lf 702645107706527768) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 720650712538939400) (lf 14832853147) (lf 14832853147)) (node (lf 141303419363565) (lf 990910671452045392) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10805829785) (lf 3260783) (lf 10805829785) (lf 10805829785)) (node (lf 8523341855) (lf 8265042151815214858270) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313249) (lf 891790796914212878) (lf 70925010313249) (lf 70925010313249)) (lf 2023639)))) (node (node (node (node (lf 1106053) (lf 9445854497302812229816) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 3441021) (lf 11476967587) (lf 11476967587)) (node (lf 96718788228421268019740704) (lf 8412616109902717845544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1859683) (lf 792714903646765076) (lf 1859683) (lf 1859683))) (node (node (lf 10805698697) (lf 70927023841345) (lf 10805698697) (lf 10805698697)) (node (lf 8560118009301034123428) (lf 1008913530189774888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845519) (lf 8265042170506912530496) (lf 16040845519) (lf 16040845519)) (node (lf 57731139051561) (lf 7969885240535582031904) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 48929945329673) (lf 3178773) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879702697) (lf 1008916280780783688) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 11812134960) (lf 66526963769431) (lf 66526963769431)) (node (lf 1648379043718676526) (lf 13288210502) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 14832345237) (lf 3375425) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 8855220865286147522584) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 140746616209416) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 811091) (lf 9445804944504986124382) (lf 811091) (lf 811091)))) (node (node (node (lf 10000343173) (lf 2072701) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 878307490654584856) (lf 125906229469349) (lf 125906229469349)) (node (lf 56629748359175) (lf 9298167911833444024360) (lf 56629748359175) (lf 56629748359175)) (node (lf 130307766132963) (lf 1071938082557263892) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14161207443) (lf 70926084087873) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064422562) (lf 131954482479148) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995624981) (lf 8855446071655795523656) (lf 51132995624981) (lf 51132995624981)) (node (lf 128108608430249) (lf 108862657576996) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 119307817394325) (lf 3359007) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466515) (lf 1026938375871692886) (lf 1466515) (lf 1466515)) (node (lf 123709622509781) (lf 15570108467) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372026984762365821102) (lf 122060286967896) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122608365609119) (lf 3293521) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001260044443) (lf 9150548914451132366872) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025162911) (lf 8781713103371979554824) (lf 123710025162911) (lf 123710025162911)) (lf 8389599349))) (node (node (node (lf 13356032135) (lf 17249050869) (lf 13356032135) (lf 13356032135)) (node (lf 11745435815) (lf 900827138327379996) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745223) (lf 1144019866924613676) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 118757591285786) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 99516339658901) (lf 141303956250849) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458762415) (lf 1144021519413788718) (lf 131404458762415) (lf 131404458762415)) (node (lf 9003002018649834406036) (lf 8855446078252865290324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150666052578913616040) (lf 118758665027626) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1270046982769180699) (lf 3457321) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515699) (lf 1144039662764933220) (lf 1515699) (lf 1515699)) (node (lf 123709622395033) (lf 78074452492296) (lf 123709622395033) (lf 123709622395033)) (node (lf 62129722695729) (lf 140753058660456) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 53330676293663) (lf 3490145) (lf 53330676293663) (lf 53330676293663)) (node (lf 138550948823196) (lf 7822203199355556839452) (lf 138550948823196) (lf 138550948823196)) (node (lf 53332690051105) (lf 765690007347609614) (lf 53332690051105) (lf 53332690051105)) (lf 16980549813))) (node (node (node (lf 1286277) (lf 141304358985951) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582280) (lf 963877533244899358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874296258696) (lf 8265006131814288850990) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908841) (lf 90170691190816) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 26941189365801) (lf 1035935129162006586) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441649815) (lf 12013699092) (lf 119311441649815) (lf 119311441649815)) (node (lf 7315693613) (lf 129754184122416) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805813403) (lf 3424565) (lf 10805813403) (lf 10805813403)) (node (lf 4362543157) (lf 756688303235072024) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 8117306057544056471560) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363505) (lf 1153040260453302352) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 15100813471) (lf 3457393) (lf 15100813471) (lf 15100813471)) (node (lf 17114341567) (lf 8265105202209998159902) (lf 17114341567) (lf 17114341567)) (node (lf 70925010214945) (lf 1044913185855504398) (lf 70925010214945) (lf 70925010214945)) (lf 70926621024313)))) (node (node (node (node (lf 1204359) (lf 8523849851) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 3408255) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953526449) (lf 9371846801737359360040) (lf 12953526449) (lf 12953526449)) (node (lf 15772459235) (lf 9932767252) (lf 15772459235) (lf 15772459235))) (node (node (lf 1450121) (lf 70927023743073) (lf 1450121) (lf 1450121)) (node (lf 8560118009301034107016) (lf 1116999921246863400) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62128917192777) (lf 9150593972437638709312) (lf 62128917192777) (lf 62128917192777)) (node (lf 66527500509225) (lf 8117540257918819696672) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84628054252200188107210772) (lf 3277079) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16174686383) (lf 1117002671837872200) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882073) (lf 13289021510) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203907735787) (lf 127556637229126) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18144022454287) (lf 3547567) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 7822284261949826400280) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 990866690986868744) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2007267))) (node (node (node (lf 11074183301) (lf 14020102025499227619436) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682362613922) (lf 1008913529116033048) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127008023060679) (lf 8855473075661373751336) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 9445723839029763080212) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 29138736029715) (lf 141304358969585) (lf 29138736029715) (lf 29138736029715)) (node (lf 59926672416805) (lf 878300895061114926) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262711230546) (lf 8855464086054305038408) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136904835899593) (lf 122056797306916) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 119307817394313) (lf 3211553) (lf 119307817394313) (lf 119307817394313)) (node (lf 93091568007182266614972436) (lf 1135024766928781398) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509769) (lf 15839158380) (lf 123709622509769) (lf 123709622509769)) (node (lf 62129856946281) (lf 140751984918616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7010483411371519295630) (lf 3359063) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123835) (lf 756690502258327580) (lf 16980123835) (lf 16980123835)) (node (lf 140202699612319) (lf 8559955861018387841038) (lf 140202699612319) (lf 140202699612319)) (lf 8389566565))) (node (node (node (lf 9740061028098481635332) (lf 139104664527069) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 1026927927893983260) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852041) (lf 1117002666804314156) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 129752707727386) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117110136348821) (lf 9482770506747171700960) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015105904783) (lf 954870335466537012) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 15906726059) (lf 129753781469226) (lf 15906726059) (lf 15906726059))) (node (node (lf 837756402579759250) (lf 3244331) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 1144040762276560998) (lf 2023609) (lf 2023609)) (node (lf 8265118743802991411352) (lf 666607517010395144) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 70926084153425) (lf 972886377069412422) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 53330676293657) (lf 3424613) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 963857187447603230) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 9530114062) (lf 70925010329681) (lf 70925010329681)) (lf 9298276040562678857908))) (node (node (node (lf 148436083138566) (lf 141304358756543) (lf 148436083138566) (lf 148436083138566)) (node (lf 128104447402149) (lf 1080971123556745246) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794255) (lf 8265105211006091182126) (lf 1794255) (lf 1794255)) (node (lf 57731273498665) (lf 96767761055776) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429659287) (lf 3178761) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 900827140743299136) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 135799618797588) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104396091621) (lf 8117459201921619902512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121506572230805) (lf 3359031) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543145) (lf 783709901133545496) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 765686708812726280) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419314353) (lf 1044957166320730192) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 123708011454621) (lf 3252619) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 9371954882630858309662) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212065) (lf 8560289127390813863950) (lf 123710025212065) (lf 123710025212065)) (lf 113643491687329514818043960)))) (node (node (node (node (lf 1597587) (lf 16980599019) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3539327) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 9150539916047970631720) (lf 141300197695665) (lf 141300197695665)) (node (lf 8634112179769926238370) (lf 127553281785876) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 70926889590881) (lf 1204243) (lf 1204243)) (node (lf 1342104577880981547) (lf 107214463729708) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14430150867) (lf 9298276011418640646208) (lf 14430150867) (lf 14430150867)) (node (lf 136904835916005) (lf 9445723845626832846880) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174817457) (lf 1008922877850550356) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865737) (lf 2023504) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203907735759) (lf 14496235600) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 34636696870927) (lf 3342663) (lf 34636696870927) (lf 34636696870927)) (node (lf 11585104751532957909018) (lf 8855337958876459368472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 1152996279988125704) (lf 69825498701855) (lf 69825498701855)) (lf 2023651))) (node (node (node (lf 4764852231) (lf 141304224768237) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682362613892) (lf 1116999920173121560) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7896134315035445444742) (lf 9298275998224501112872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070778040484) (lf 6493992588950267789338) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 46732801155093) (lf 141304358904001) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189349391) (lf 954870335063883822) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 9150620998433449492552) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905372803241) (lf 140748495257636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7969714099905612644488) (lf 3326241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16443154597) (lf 1080987068958376032) (lf 16443154597) (lf 16443154597)) (node (lf 119311441666201) (lf 16577839214) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926084202601) (lf 130856648556636) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140627843072142) (lf 3277145) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953493661) (lf 8412471988117571960860) (lf 12953493661) (lf 12953493661)) (node (lf 9371954918371161194654) (lf 7969687072256372719630) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 7852564533))) (node (node (node (lf 9740205152083657170950) (lf 9445872513900345131228) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1384489) (lf 1144021518205829148) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593320968) (lf 1080987063388209196) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407277777063) (lf 972862187813601306) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230220957885309074) (lf 9482770504547611443392) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 1035935128759353396) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151126) (lf 9372063005305799114848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15772442795) (lf 999892582073499690) (lf 15772442795) (lf 15772442795))) (node (node (lf 981886983952621714) (lf 3457325) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 1135043458626453624) (lf 1564839) (lf 1564839)) (node (lf 9150593986187708924056) (lf 84671522357256) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 111225898279995991999184944) (lf 8191345269503022563398) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10625756967207516225560) (lf 3309929) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341791) (lf 8264952079822667284510) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313305) (lf 127552879132686) (lf 70925010313305) (lf 70925010313305)) (lf 974935))) (node (node (node (lf 10671480967) (lf 9445881521099734106302) (lf 10671480967) (lf 10671480967)) (node (lf 128104984289445) (lf 107213658357800) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925339) (lf 9371954891426951331886) (lf 1925339) (lf 1925339)) (node (lf 66527500755017) (lf 118757993938976) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429708439) (lf 3293449) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446957) (lf 1026927930309902400) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061472918) (lf 1112511164489383968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554371817700) (lf 1044931877553176624) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10805813397) (lf 3506487) (lf 10805813397) (lf 10805813397)) (node (lf 8120639513) (lf 954846689523761176) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 108860778528776) (lf 8389369941) (lf 8389369941)) (node (lf 1153054011597586608) (lf 1071984262045827152) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 15101075617) (lf 3449251) (lf 15101075617) (lf 15101075617)) (node (lf 35738356162593) (lf 7379481348182792060968) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961569) (lf 720657309608706068) (lf 123709890961569) (lf 123709890961569)) (lf 136905641238745))))) (node (node (node (node (node (lf 155655) (lf 136904835801273) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (node (lf 11806492703664705568816) (lf 9150449844055423057960) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1153045214564941984) (lf 93468420816916) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1171593) (lf 70927023841401) (lf 1171593) (lf 1171593)) (node (lf 128104984289417) (lf 900827139132686376) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 8855446060660679245876) (lf 14966972615) (lf 14966972615)) (node (lf 62129454227497) (lf 130852622024736) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 18143619751945) (lf 3260687) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124835161333678120) (lf 1144021520621748288) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 66526426882133) (lf 98417699848234) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826572574767) (lf 8560280138883256778800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832378013) (lf 3506491) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 7084333434206809341976) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 127552476479496) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007715) (lf 8560289170271767347292) (lf 1007715) (lf 1007715)))) (node (node (node (lf 2483101701) (lf 17114816699) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 878297595049787416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 8412724196293774934056) (lf 1859779) (lf 1859779)) (node (lf 13134568226422340206628) (lf 990873288056635412) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 10403094675) (lf 70926621089889) (lf 10403094675) (lf 10403094675)) (node (lf 128654538793122) (lf 123158389325868) (lf 128654538793122) (lf 128654538793122)) (node (lf 14698569875) (lf 9150548940839411433544) (lf 14698569875) (lf 14698569875)) (node (lf 132506789404841) (lf 7969786163542802956324) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 119307280507017) (lf 3277083) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482931) (lf 1135023667417153620) (lf 1482931) (lf 1482931)) (node (lf 66526963769369) (lf 16577691740) (lf 66526963769369) (lf 66526963769369)) (node (lf 9372026984762366017742) (lf 15972810832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122606352326811) (lf 3211601) (lf 122606352326811) (lf 122606352326811)) (node (lf 16845856939) (lf 8855392002071987912728) (lf 16845856939) (lf 16845856939)) (node (lf 140202833862875) (lf 8707863076682223829000) (lf 140202833862875) (lf 140202833862875)) (lf 1859795))) (node (node (node (lf 11208351879) (lf 16980599005) (lf 11208351879) (lf 11208351879)) (node (lf 6912598055) (lf 878297595318222876) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852103) (lf 1080969471201902636) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616163) (lf 792718202181648410) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 117108257235091) (lf 141304224686305) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026049810447) (lf 1080971124630487086) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206549) (lf 9372081006510169096264) (lf 134705007206549) (lf 134705007206549)) (node (lf 8855486620552901755048) (lf 792726998274670634) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 32437673631771) (lf 3375401) (lf 32437673631771) (lf 32437673631771)) (node (lf 516135) (lf 1080989267981631588) (lf 516135) (lf 516135)) (node (lf 136903762026697) (lf 1112519963132674118) (lf 136903762026697) (lf 136903762026697)) (node (lf 62129856716849) (lf 140752387571806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 53328528793629) (lf 3293535) (lf 53328528793629) (lf 53328528793629)) (node (lf 138551351525556) (lf 1008892084880769052) (lf 138551351525556) (lf 138551351525556)) (node (lf 53332690051161) (lf 90169483231246) (lf 53332690051161) (lf 53332690051161)) (lf 16712114357))) (node (node (node (lf 13490266249) (lf 115457138711704186634747966) (lf 13490266249) (lf 13490266249)) (node (lf 57727649128457) (lf 878307491057238046) (lf 57727649128457) (lf 57727649128457)) (node (lf 127557845983430) (lf 1135043453861691436) (lf 127557845983430) (lf 127557845983430)) (node (lf 9076870068535266394278) (lf 8560280126788628873242) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2080579607) (lf 3227907) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 878307492936286266) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748119) (lf 12013600776) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727060930605) (lf 120958090969136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51129505521685) (lf 3309873) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023575) (lf 7822122132363240767512) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 8560009900915381501960) (lf 14967070931) (lf 14967070931)) (node (lf 132507192107185) (lf 999917870841004112) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 8855337962174994251806) (lf 12953575611) (lf 12953575611)) (node (lf 70925010280529) (lf 972855590743834638) (lf 70925010280529) (lf 70925010280529)) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 9187586568371679461560) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3539325) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664302850080) (lf 8486403086197690269736) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 6913040483) (lf 7969786154746709934100) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879440521) (lf 70927023808625) (lf 11879440521) (lf 11879440521)) (node (lf 8560081976655523119240) (lf 1026927928699289640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972559) (lf 9150485886046581620800) (lf 14966972559) (lf 14966972559)) (node (lf 66528037642313) (lf 972865486348484640) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 31338296188937) (lf 3195157) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030849705) (lf 1026930679290298440) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348761) (lf 16577331248) (lf 53332287348761) (lf 53332287348761)) (node (lf 1648386740367253550) (lf 118760544075846) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1810589) (lf 3408193) (lf 1810589) (lf 1810589)) (node (lf 16711622825) (lf 9150368770466037219352) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 891787498379329544) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 111830139851395718072385586) (lf 8781713156148537688168) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 11074084997) (lf 68727732019293) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 900827138058944536) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468229559387750471) (lf 9371954888128416448552) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 130307497681061) (lf 1153002877057892372) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14161240211) (lf 141304359002361) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131685) (lf 136352529055788) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672078421) (lf 9150593976835685220424) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905372803301) (lf 11006509092) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 101715094446217) (lf 3440927) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 1035945575126450262) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 15570722920) (lf 119311441764553) (lf 119311441764553)) (node (lf 9372026984762097385646) (lf 127557845188696) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606218076303) (lf 3342673) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227823600260169882) (lf 8855446045267516456984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862863) (lf 9445795890026731372552) (lf 140202833862863) (lf 140202833862863)) (lf 8121131109))) (node (node (node (lf 7305658333200028598407) (lf 141304224653533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 954870333855924252) (lf 11342766215) (lf 11342766215)) (node (lf 48933166964745) (lf 1008916274136809516) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 120956614574106) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108525703317) (lf 141303956250817) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221903) (lf 878304193998700596) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098997070630109332) (lf 9150593983432754987092) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16040960235) (lf 120957688315946) (lf 16040960235) (lf 16040960235))) (node (node (lf 1270046982634954770) (lf 3522857) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1564857) (lf 1080990367493259366) (lf 1564857) (lf 1564857)) (node (lf 136904298930329) (lf 639585919246123016) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926084186193) (lf 130857722298476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 35736342732825) (lf 3514795) (lf 35736342732825) (lf 35736342732825)) (node (lf 138551351476380) (lf 9371846795140289593372) (lf 138551351476380) (lf 138551351476380)) (node (lf 53332690018385) (lf 96766553096206) (lf 53332690018385) (lf 53332690018385)) (lf 16443547861))) (node (node (node (lf 1278084) (lf 141304358985919) (lf 1278084) (lf 1278084)) (node (lf 89464347826477860678565896) (lf 1008913529518686238) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874296258696) (lf 8265042160611307880494) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129454243941) (lf 738678305187987488) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10268893331) (lf 3514795) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622125) (lf 1080971125435793466) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 16577101844) (lf 122609976631495) (lf 122609976631495)) (node (lf 13429788193594314358828) (lf 130853695766576) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 121506840682651) (lf 3473717) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639465) (lf 7822176175558769311768) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 8707601867903835865096) (lf 16846119067) (lf 16846119067)) (node (lf 141303419347177) (lf 999920069864292432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805813401) (lf 3482023) (lf 10805813401) (lf 10805813401)) (node (lf 12819325103) (lf 8855446048566051340318) (lf 12819325103) (lf 12819325103)) (node (lf 106390194929471084095537184) (lf 1152999578523009038) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 113643749955258445950943320)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (node (lf 12953460897) (lf 7896161319033439420456) (lf 12953460897) (lf 12953460897)) (node (lf 15772475619) (lf 118757188632596) (lf 15772475619) (lf 15772475619))) (node (node (lf 1450145) (lf 70927023743041) (lf 1450145) (lf 1450145)) (node (lf 1400875) (lf 1135014319756378152) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756680) (lf 9298167925027583557696) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 108807456308923179341512744) (lf 8191327234213792120864) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84628054252196339615170568) (lf 3375385) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953460905) (lf 1135017070347386952) (lf 12953460905) (lf 12953460905)) (node (lf 53332287332425) (lf 16577511494) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203907735783) (lf 129755660517446) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 52229017165851) (lf 3162439) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576050203) (lf 7822320290746845429784) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 999873890375827464) (lf 1826911) (lf 1826911)) (lf 2007251))) (node (node (node (lf 1105927) (lf 14020102025499227619420) (lf 1105927) (lf 1105927)) (node (lf 1026913085091496068) (lf 1026927927625547800) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007083520135) (lf 9150620980841263448104) (lf 127007083520135) (lf 127007083520135)) (node (lf 134706081079461) (lf 8781713109969049321492) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 29139004465171) (lf 141304358969569) (lf 29139004465171) (lf 29139004465171)) (node (lf 11068532859376786292772) (lf 878304193596047406) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623764) (lf 9150611991234194735176) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835899561) (lf 127554355527716) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 119309428072601) (lf 3244321) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416622757) (lf 1144031966183538774) (lf 12416622757) (lf 12416622757)) (node (lf 136904298930391) (lf 16577822828) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926084202605) (lf 122060555403356) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 8191075032088930599054) (lf 3408215) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12550840477) (lf 7379454319987958022172) (lf 12550840477) (lf 12550840477)) (node (lf 140202699579551) (lf 8707529813608332689422) (lf 140202699579551) (lf 140202699579551)) (lf 8389566549))) (node (node (node (lf 9740205143286557491204) (lf 16980549869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 1080971123422527516) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 1144024264971190316) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777123) (lf 130852219371546) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117110136283269) (lf 9482770506747171700928) (lf 117110136283269) (lf 117110136283269)) (node (lf 131404458746027) (lf 963877534721294388) (lf 131404458746027) (lf 131404458746027)) (node (lf 52232775721031) (lf 9298240000213807661152) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040943843) (lf 130853293113386) (lf 16040943843) (lf 16040943843))) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564851) (lf 1117024662070427760) (lf 1564851) (lf 1564851)) (node (lf 9150593986187843240088) (lf 8117233999950018412552) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 70926084153393) (lf 1044943972181082182) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10625612834976808796184) (lf 3457381) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 1008893184392396830) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 118756785979406) (lf 53332689952801) (lf 53332689952801)) (lf 991351))) (node (node (node (lf 148437156880390) (lf 140204578824415) (lf 148437156880390) (lf 148437156880390)) (node (lf 128104984289447) (lf 1116999920575774750) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925327) (lf 8855446057362144362542) (lf 1925327) (lf 1925327)) (node (lf 66528037642343) (lf 792721500716531744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671546515) (lf 3211529) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 954870336271843392) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 135800021450778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135039063399416036) (lf 972874282441506864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1286299) (lf 3408183) (lf 1286299) (lf 1286299)) (node (lf 4362543129) (lf 810731499300421656) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 96766150443016) (lf 53332555767837) (lf 53332555767837)) (node (lf 1085498367919587504) (lf 1071978764487606352) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12953329817) (lf 3375481) (lf 12953329817) (lf 12953329817)) (node (lf 17114325167) (lf 783718697226567720) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490649) (lf 84672327663636) (lf 141302345490649) (lf 141302345490649)) (lf 113643749955258445145505848)))) (node (node (node (node (lf 1597603) (lf 16980599003) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 878287699444989976) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197630113) (lf 9298113868637915480104) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 70926889590849) (lf 1812111379) (lf 1812111379)) (node (lf 1342104577746755618) (lf 107215269134380) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698586323) (lf 9372062987713613070400) (lf 14698586323) (lf 14698586323)) (node (lf 128108608659657) (lf 9445732852826087604256) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84122774184073) (lf 3522841) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564880040) (lf 1026937276360065108) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 48933972287513) (lf 14496981080) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203907735727) (lf 14764703824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882915343) (lf 3457353) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325099) (lf 9150485864056349065240) (lf 12819325099) (lf 12819325099)) (node (lf 69825364418591) (lf 8707836055084459556872) (lf 69825364418591) (lf 69825364418591)) (lf 2023635))) (node (node (node (lf 10134560903) (lf 141304224768221) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 1135014318682636312) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9372080988917983051816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099005867797004452) (lf 90170288537626) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 46732801187861) (lf 141304358772929) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026184060971) (lf 963877534318641198) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510330785941) (lf 9371981927318366765128) (lf 121510330785941) (lf 121510330785941)) (node (lf 132506789159081) (lf 972867685371740196) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7969822190145161576596) (lf 3457315) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002839869819446395028) (lf 1117015865977405536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 17181892736) (lf 136903762043033) (lf 136903762043033)) (node (lf 62129856913489) (lf 140752253354076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140077751713934) (lf 3178845) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123829) (lf 9297915703657241051164) (lf 16980123829) (lf 16980123829)) (node (lf 9371954918371161129118) (lf 8781343811501069385742) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 7852433461))) (node (node (node (lf 9740205152083657170948) (lf 2089087) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786647049) (lf 878294296917508126) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 1117015860944044076) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608413863) (lf 990876586591518746) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230218758660702340) (lf 9482761497348356702400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010555477762724118670) (lf 1080971125033140276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511405016791359471638) (lf 9372081019704308629600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16846250155) (lf 9445732858323645743146) (lf 16846250155) (lf 16846250155))) (node (node (lf 1286173) (lf 3178801) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 1144050657881211000) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 693629114774667272) (lf 14967087323) (lf 14967087323)) (node (lf 111225898279995991730552880) (lf 8707854103567829532742) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10625756967207516209176) (lf 3195245) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 8264979101420431556638) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 129751902421006) (lf 53332555800609) (lf 53332555800609)) (lf 2040055))) (node (node (node (lf 11745222791) (lf 9445881521099733975230) (lf 11745222791) (lf 11745222791)) (node (lf 101716168319113) (lf 878297596123529256) (lf 101716168319113) (lf 101716168319113)) (node (lf 128657491869890) (lf 9372026949020989390894) (lf 128657491869890) (lf 128657491869890)) (node (lf 66527500754985) (lf 120957017227296) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429642887) (lf 3326217) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446953) (lf 1035935129564659776) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 12013830180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554573168868) (lf 1062946276331094064) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10805813397) (lf 3522871) (lf 10805813397) (lf 10805813397)) (node (lf 12953526453) (lf 1008889885857513496) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 9127460872) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007733) (lf 8191345279398627213400) (lf 1007733) (lf 1007733))) (node (node (lf 8265006124671624773784) (lf 3473785) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862583857) (lf 8264925063722461151272) (lf 70922862583857) (lf 70922862583857)) (node (lf 141302345474209) (lf 6493992585651732906004) (lf 141302345474209) (lf 141302345474209)) (lf 136905641107641))))) (node (node (node (node (node (lf 286739) (lf 9445854497302812360920) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3391869) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11806492703664705568800) (lf 9371810772940340330536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564909216) (lf 765693305882492948) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1319055) (lf 70927023841393) (lf 1319055) (lf 1319055)) (node (lf 128105521160329) (lf 954870334661230632) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 9371846811632964010042) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738633) (lf 140748226822176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 48930482233365) (lf 3293455) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124835161333661736) (lf 954873085252239432) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 48934106603545) (lf 11811577904) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438291503) (lf 8707908134668730171440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286293) (lf 3522875) (lf 1286293) (lf 1286293)) (node (lf 12953526425) (lf 7379481339386699038744) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 129751499767816) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007699) (lf 9445732885811436437596) (lf 1007699) (lf 1007699)))) (node (node (node (lf 2483200005) (lf 16846119099) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130211) (lf 878300893584719896) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 13134604255219359170596) (lf 999880487445594132) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14161191059) (lf 70926621089857) (lf 14161191059) (lf 14161191059)) (node (lf 128655344124075) (lf 125357412614188) (lf 128655344124075) (lf 128655344124075)) (node (lf 8043744303020015894674) (lf 9371909869724328706120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136904835915977) (lf 8117360116132747804708) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520954912905) (lf 3293467) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532083) (lf 1144030866671910996) (lf 1532083) (lf 1532083)) (node (lf 66526426767385) (lf 14899634270) (lf 66526426767385) (lf 66526426767385)) (node (lf 9372026984762366017710) (lf 17180917840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521357582479) (lf 3244369) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 9150539907251877609496) (lf 16845856923) (lf 16845856923)) (node (lf 123710025195679) (lf 9445732839631948070920) (lf 123710025195679) (lf 123710025195679)) (lf 9224480056518695862450))) (node (node (node (lf 13355835527) (lf 141304224719085) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 878300893853155356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 1116998268757737516) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273482311) (lf 108861986488346) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117108525670547) (lf 141304224686273) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403519221931) (lf 1116999921649516590) (lf 131403519221931) (lf 131403519221931)) (node (lf 1098999269854716114) (lf 8265105231896812109908) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9150634525732254580904) (lf 108863060230186) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516119) (lf 1117018065000661092) (lf 516119) (lf 516119)) (node (lf 136903762026649) (lf 118759269007440) (lf 136903762026649) (lf 136903762026649)) (node (lf 70926084186217) (lf 129757942218856) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 35736342749209) (lf 3318163) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671697354908) (lf 1035913683047645212) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 53332690051153) (lf 738668409583337486) (lf 53332690051153) (lf 53332690051153)) (lf 16980549861))) (node (node (node (lf 110512261243017) (lf 115457138711704186634616894) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 900827138461597726) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118760746303624) (lf 1144050653250650156) (lf 118760746303624) (lf 118760746303624)) (node (lf 9076843046387410583718) (lf 9445723842328297963546) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5838675991) (lf 3260675) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959233624260750) (lf 900827140340645946) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 16577003528) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389501029) (lf 122057602613296) (lf 8389501029) (lf 8389501029))) (node (node (lf 1279072873855819796) (lf 3326257) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 9076653869361316282518) (lf 711652306961285144) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 90169080578056) (lf 16846151899) (lf 16846151899)) (node (lf 141303419363561) (lf 1044953867785797712) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 123705863954585) (lf 3309935) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 9371846796239801221150) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 990869989521752078) (lf 53332287299617) (lf 53332287299617)) (lf 70926621122665)))) (node (node (node (node (lf 1335429) (lf 9445854497302006923448) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (node (lf 12953575585) (lf 8855337967672552390696) (lf 12953575585) (lf 12953575585)) (node (lf 6913024035) (lf 8560081965106489327636) (lf 6913024035) (lf 6913024035))) (node (node (lf 11879587983) (lf 70927023808609) (lf 11879587983) (lf 11879587983)) (node (lf 8560118005452542083208) (lf 1035935127954047016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714383) (lf 9371846814931498893376) (lf 16040714383) (lf 16040714383)) (node (lf 66528037642281) (lf 990879885126402080) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 48930482233353) (lf 3227925) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953460911) (lf 1035937878545055816) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 98418102501424) (lf 66526426882121) (lf 66526426882121)) (node (lf 13503584177088541540398) (lf 120959567364166) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1302559) (lf 3440961) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 9371729699350954491928) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 7969885227341442498568) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023669))) (node (node (node (lf 1220741) (lf 70926889492573) (lf 1220741) (lf 1220741)) (node (lf 125906229436549) (lf 954870333587488792) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468220762355195910) (lf 8855464068462118993960) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 134706081112293) (lf 8560280123490093989908) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7748434236364146507923) (lf 141304359002353) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59926672416811) (lf 138551552344108) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076821) (lf 9298167929425630068808) (lf 51133264076821) (lf 51133264076821)) (node (lf 132506789388489) (lf 118758262374436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 119307280490633) (lf 3490079) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363716797751741530148) (lf 1080981571400237142) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762043093) (lf 15570231400) (lf 136903762043093) (lf 136903762043093)) (node (lf 9372022478413690945710) (lf 129756868477016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218043535) (lf 3375445) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953542837) (lf 9150593950447406153752) (lf 12953542837) (lf 12953542837)) (node (lf 140202833862815) (lf 81373390077966) (lf 140202833862815) (lf 140202833862815)) (lf 8121131093))) (node (node (node (lf 1122313) (lf 17249050861) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 963877533110681628) (lf 15503532199) (lf 15503532199)) (node (lf 57729259986953) (lf 1026930672914726956) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808365639) (lf 122056126218266) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 117108257235077) (lf 141303956119745) (lf 117108257235077) (lf 117108257235077)) (node (lf 96218744414351) (lf 878307492533633076) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 8855446079352376918102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906726115) (lf 122057199960106) (lf 15906726115) (lf 15906726115))) (node (node (lf 1270046982769172498) (lf 3162411) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515687) (lf 1117019164512288870) (lf 1515687) (lf 1515687)) (node (lf 136903761928345) (lf 8707502788712033533960) (lf 136903761928345) (lf 136903761928345)) (node (lf 70926084186161) (lf 140753327095916) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 53328528777241) (lf 3375461) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 9371954881531346681884) (lf 1564735) (lf 1564735)) (node (lf 70925010329689) (lf 792711605111881742) (lf 70925010329689) (lf 70925010329689)) (lf 16443547829))) (node (node (node (lf 1171471) (lf 141304358887647) (lf 1171471) (lf 1171471)) (node (lf 97318121824421) (lf 1026927928028200990) (lf 97318121824421) (lf 97318121824421)) (node (lf 127557845983368) (lf 9371846805035894243374) (lf 127557845983368) (lf 127557845983368)) (node (lf 66527500755045) (lf 93469226123296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671562903) (lf 3547567) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688749) (lf 1116999922454822970) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631447) (lf 81369229582356) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057873125) (lf 140749300564016) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10537361557) (lf 3506485) (lf 10537361557) (lf 10537361557)) (node (lf 3825639449) (lf 8412471985918548705304) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 8781388844198808289288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 132507057856689) (lf 1044956066809086032) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12953329821) (lf 3359091) (lf 12953329821) (lf 12953329821)) (node (lf 12819325087) (lf 9150593953745941037086) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212121) (lf 8191327224318187470862) (lf 123710025212121) (lf 123710025212121)) (lf 113643749955258445950943288)))) (node (node (node (node (lf 1597575) (lf 8523833403) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 3473791) (lf 29140078338083) (lf 29140078338083)) (node (lf 17248559281) (lf 8265096200508301541416) (lf 17248559281) (lf 17248559281)) (node (lf 15504007331) (lf 120956211920916) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587977) (lf 70927023611969) (lf 11879587977) (lf 11879587977)) (node (lf 32438747504683) (lf 1144021519011135528) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 9371954901322555981888) (lf 1728595) (lf 1728595)) (node (lf 108807751488355205353373736) (lf 8191345248612301635616) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 84628054252200188107210760) (lf 3408153) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 1144024269602144328) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769429) (lf 1466448) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507192058063) (lf 130855172161606) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 52229017165839) (lf 3227975) (lf 52229017165839) (lf 52229017165839)) (node (lf 67623924883483) (lf 7896107267041817853976) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825498701911) (lf 1044909887320621064) (lf 69825498701911) (lf 69825498701911)) (lf 2007219))) (node (node (node (lf 1006706695) (lf 14020102025499227553884) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1035935126880305176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 9150666016837537234984) (lf 127008023044231) (lf 127008023044231)) (node (lf 1099008067021611234) (lf 87971265249306) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 29139004497941) (lf 141304358969537) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351139265060642852) (lf 878307492130979886) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 12544308438262711230484) (lf 9371972920119112007752) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 128108474212521) (lf 129753378816036) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 119309428007049) (lf 3277089) (lf 119309428007049) (lf 119309428007049)) (node (lf 134702591025317) (lf 1026943873429831776) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 15972810803) (lf 123709622509721) (lf 123709622509721)) (node (lf 62129856946257) (lf 127558113624156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980074677) (lf 7822176177757792567324) (lf 16980074677) (lf 16980074677)) (node (lf 9371954918371161194702) (lf 84671925010446) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8389566517))) (node (node (node (lf 9740205152082650513412) (lf 16980549853) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 1116999920441557020) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 1008923970718318636) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608643271) (lf 140747824168986) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 6641530511650192507012) (lf 9482770506747171569856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384971407) (lf 1008913530995081268) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232641470535) (lf 9372026976508780085344) (lf 52232641470535) (lf 52232641470535)) (node (lf 16846282987) (lf 140748897910826) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952629915) (lf 3326251) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466535) (lf 1135039060579942512) (lf 1466535) (lf 1466535)) (node (lf 9150562459341049888920) (lf 8559955857719852957704) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 62129454063665) (lf 1153030364848586822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10625756950164884652056) (lf 3539301) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 1144001175226777630) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 120955809267726) (lf 70925010329633) (lf 70925010329633)) (lf 1040503))) (node (node (node (lf 148437157003279) (lf 140204578824383) (lf 148437157003279) (lf 148437157003279)) (node (lf 128104447402121) (lf 1135014319085289502) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794243) (lf 9150593962542034059310) (lf 1794243) (lf 1794243)) (node (lf 62129454243913) (lf 108862389141536) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429642899) (lf 3227913) (lf 14429642899) (lf 14429642899)) (node (lf 35737416605737) (lf 963877535526600768) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 12013797408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 131957302051044) (lf 990888681219424304) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14832345243) (lf 3424567) (lf 14832345243) (lf 14832345243)) (node (lf 8120705081) (lf 864774695634173976) (lf 8120705081) (lf 8120705081)) (node (lf 8389402717) (lf 792708306576998408) (lf 8389402717) (lf 8389402717)) (node (lf 1153054011731837104) (lf 1153043558988234832) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 15100813465) (lf 3408249) (lf 15100813465) (lf 15100813465)) (node (lf 17114325151) (lf 900812289283031080) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 693635711844433940) (lf 141302345490593) (lf 141302345490593)) (lf 141303956283625)))) (node (node (node (node (lf 873787397950718084) (lf 16980598971) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 878288798956634136) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 8265105207707556298792) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930430971941) (lf 130851816718356) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1812127763) (lf 70926889525345) (lf 1812127763) (lf 1812127763)) (node (lf 1342104577880973346) (lf 109964249595948) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14295916691) (lf 9372081002112122585152) (lf 14295916691) (lf 14295916691)) (node (lf 128108608659625) (lf 93469494558756) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 119307280507029) (lf 3162395) (lf 119307280507029) (lf 119307280507029)) (node (lf 434227) (lf 1035944475614822484) (lf 434227) (lf 434227)) (node (lf 66526426865689) (lf 16577658968) (lf 66526426865689) (lf 66526426865689)) (node (lf 140203773485287) (lf 14898937936) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 86441664369572614550798358) (lf 3490121) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 9371846792941266337816) (lf 12819325083) (lf 12819325083)) (node (lf 1576329145255452758) (lf 8560280116893024223240) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 2056419))) (node (node (node (lf 11208302727) (lf 17249050875) (lf 11208302727) (lf 11208302727)) (node (lf 3154452519) (lf 1144021517937393688) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 1008901980485435436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260004) (lf 93468823470106) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 83417800140907063963435012) (lf 141304224751857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189316623) (lf 1008913530592428078) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007239381) (lf 9150666034429723279432) (lf 134705007239381) (lf 134705007239381)) (node (lf 136904835670185) (lf 990882084149657636) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516153) (lf 1135030264486920288) (lf 516153) (lf 516153)) (node (lf 123709622493385) (lf 108863664291910) (lf 123709622493385) (lf 123709622493385)) (node (lf 62129856913457) (lf 127558247841886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1318945) (lf 3162463) (lf 1318945) (lf 1318945)) (node (lf 16980123805) (lf 783712100156801052) (lf 16980123805) (lf 16980123805)) (node (lf 9371954918370892693662) (lf 87970459942926) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980582645))) (node (node (node (lf 11342520455) (lf 70927023726687) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128485) (lf 107212987269150) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 1135030259721961516) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526599) (lf 999883785980477466) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957683957892) (lf 3162371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 1116999922052169780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215052822) (lf 9150666049822886068324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1941613) (lf 108863462883376) (lf 1941613) (lf 1941613))) (node (node (lf 18143888236565) (lf 3211569) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023615) (lf 1144052856904466556) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 8559982879317617229832) (lf 14832853203) (lf 14832853203)) (node (lf 111225898279994892218925104) (lf 9445732873716808532038) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228243487) (lf 7379562407478526738462) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 130851414065166) (lf 70925010313297) (lf 70925010313297)) (lf 2089207))) (node (node (node (lf 11745353871) (lf 9445881518900173848766) (lf 11745353871) (lf 11745353871)) (node (lf 128105521160357) (lf 878300894658461736) (lf 128105521160357) (lf 128105521160357)) (node (lf 761937) (lf 8265006135112823734324) (lf 761937) (lf 761937)) (node (lf 57731273269289) (lf 122056528871456) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7895918115861830975622) (lf 3162383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 1080971125838446656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1777753) (lf 16577232932) (lf 1777753) (lf 1777753)) (node (lf 1957999) (lf 8117540266714912718896) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682645) (lf 3359035) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622761) (lf 1080947480969183256) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441811996) (lf 118756383326216) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 958563) (lf 9445723876413158424664) (lf 958563) (lf 958563))) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (node (lf 70922862583841) (lf 8264979106917989695528) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345441441) (lf 90169885884436) (lf 141302345441441) (lf 141302345441441)) (lf 141303956185305))))) (node (node (node (node (node (lf 1161947396767268868) (lf 9445854497302812360888) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11208532131) (lf 3416479) (lf 11208532131) (lf 11208532131)) (node (lf 11806492703664705503264) (lf 8265042157312772997160) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1153045214430691488) (lf 96766955749396) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1450127) (lf 70927023841377) (lf 1450127) (lf 1450127)) (node (lf 6789194545579406164104) (lf 963877533915988008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165199) (lf 8855446063959214129210) (lf 13893165199) (lf 13893165199)) (node (lf 66527500738601) (lf 891800692518862880) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 31337759285257) (lf 3326223) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751783081) (lf 963880284506996808) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287348809) (lf 12013928496) (lf 53332287348809) (lf 53332287348809)) (node (lf 1648386740367253606) (lf 8781695110963702595632) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 16711688377) (lf 7822203197156533583896) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 130851011411976) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007667) (lf 9445777921807710224476) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1122437) (lf 9372081034554964132026) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 878304192119652376) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 9150593959243499175976) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418583777316) (lf 1044916484390387732) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 10403111059) (lf 70926620958785) (lf 10403111059) (lf 10403111059)) (node (lf 128655344099490) (lf 126456924258348) (lf 128655344099490) (lf 128655344099490)) (node (lf 1744981) (lf 8486511190180933402696) (lf 1744981) (lf 1744981)) (node (lf 136904835915945) (lf 8191147092427720228900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 101715631349909) (lf 3391773) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 16577708126) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8855513644349823500462) (lf 120960775323736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 105014166282383) (lf 3260753) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911211163) (lf 8265105198911463276568) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 8781695088973470040072) (lf 140202833862871) (lf 140202833862871)) (lf 2007157))) (node (node (node (lf 13355901063) (lf 141304224719069) (lf 13355901063) (lf 13355901063)) (node (lf 11342766243) (lf 878307490923020316) (lf 11342766243) (lf 11342766243)) (node (lf 44535120453641) (lf 1135012667535654956) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 10335420442) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283283) (lf 141304224555201) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403519221927) (lf 1135014320159031342) (lf 131403519221927) (lf 131403519221927)) (node (lf 990910679573217428) (lf 9150548947436481200212) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9150666052579047833768) (lf 11409162282) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1270031589472165906) (lf 3424553) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 93696104730989123072213014) (lf 1135032463510175844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136904298930377) (lf 135804450734160) (lf 136904298930377) (lf 136904298930377)) (node (lf 62129722695761) (lf 130857453863016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 53328528793625) (lf 3342687) (lf 53328528793625) (lf 53328528793625)) (node (lf 138551351525532) (lf 1080949679992438812) (lf 138551351525532) (lf 138551351525532)) (node (lf 70925010329693) (lf 93468018163726) (lf 70925010329693) (lf 70925010329693)) (lf 16980549845))) (node (node (node (lf 7379454317793297612932) (lf 141304358985967) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 89464347826474012186542088) (lf 954870333990141982) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127556839325832) (lf 1144052852273938476) (lf 127556839325832) (lf 127556839325832)) (node (lf 9076870067985174806694) (lf 6493992592248802672672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5838725143) (lf 3293443) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 1008913531397734458) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 135798813491208) (lf 122610110881943) (lf 122610110881943)) (node (lf 68726792429613) (lf 127555160834096) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805813403) (lf 3391797) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 8264852997332330070040) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 738665111048454152) (lf 14967070875) (lf 14967070875)) (node (lf 132507192074417) (lf 1071975465952673872) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12953329823) (lf 3342703) (lf 12953329823) (lf 12953329823)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 70925010280481) (lf 999877188910710798) (lf 70925010280481) (lf 70925010280481)) (lf 70926621024345)))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 3383707) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744817) (lf 9150485872852442087464) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 108861583835156) (lf 15504023779) (lf 15504023779))) (node (node (lf 1319049) (lf 70927023808577) (lf 1319049) (lf 1319049)) (node (lf 8560118009301034123400) (lf 1080971124227833896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071978770998018190) (lf 8855446067257749012544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129453998121) (lf 999887084515360800) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84628054144109948558278664) (lf 3277077) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607919) (lf 1080973874818842696) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106505241) (lf 13288128563) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507192090855) (lf 122059079008326) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18144022454295) (lf 3522881) (lf 18144022454295) (lf 18144022454295)) (node (lf 9150449853405299277976) (lf 9150395792063801491480) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135028616763703452) (lf 972852292208951304) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056437))) (node (node (node (lf 1351813) (lf 114852675792889672658419804) (lf 1351813) (lf 1351813)) (node (lf 810740302977712260) (lf 963877532842246168) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1468229558448218118) (lf 9150611973642008690728) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 130307766132901) (lf 8781641052375011262484) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1220629) (lf 141304359002337) (lf 1220629) (lf 1220629)) (node (lf 59926403964965) (lf 139651063988268) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 9371954905720602493000) (lf 64327672045589) (lf 64327672045589)) (node (lf 132506789388457) (lf 120957285662756) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 101715631349897) (lf 3178785) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363716797751741530132) (lf 1117010368419266646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441764505) (lf 16577790056) (lf 119311441764505) (lf 119311441764505)) (node (lf 1974385) (lf 130856380121176) (lf 1974385) (lf 1974385))) (node (node (lf 122608365592719) (lf 3391829) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953542813) (lf 6198817663272125448220) (lf 12953542813) (lf 12953542813)) (node (lf 140202699612375) (lf 666610815545278478) (lf 140202699612375) (lf 140202699612375)) (lf 8121131061))) (node (node (node (lf 40134926082057) (lf 17249050845) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 1008913529384468508) (lf 11745419427) (lf 11745419427)) (node (lf 57730333810761) (lf 1035937872303685676) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808136231) (lf 127553684439066) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136316053) (lf 141303419248833) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384971431) (lf 900827139937992756) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854716052) (lf 9150593984532266614870) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16846266603) (lf 127554758180906) (lf 16846266603) (lf 16846266603))) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 1135033563021803622) (lf 1515671) (lf 1515671)) (node (lf 9150593986187843240136) (lf 81372987424776) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 62129722499121) (lf 140753461313646) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 53330676293661) (lf 3391845) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 8264898036627138740254) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018337) (lf 108861181181966) (lf 53332690018337) (lf 53332690018337)) (lf 16443416757))) (node (node (node (lf 1215997190170861574) (lf 141304358887615) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 92919941079177) (lf 1035935127282958366) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 8265096203806836424750) (lf 1695939) (lf 1695939)) (node (lf 57731273498697) (lf 765699902952259616) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 1135014320964337722) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 81371847065620) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104396091627) (lf 891809488611885104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537361557) (lf 3522869) (lf 10537361557) (lf 10537361557)) (node (lf 8120639541) (lf 8855193843688383250456) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 93467615510536) (lf 1810525) (lf 1810525)) (node (lf 141303419347121) (lf 1153042459476590672) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15100813469) (lf 3391859) (lf 15100813469) (lf 15100813469)) (node (lf 17114325179) (lf 9298167906335885885470) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 8560262105793049591822) (lf 141302345490653) (lf 141302345490653)) (lf 113643749955258445950812216)))) (node (node (node (node (lf 1335443) (lf 17114833147) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 3506559) (lf 55528357404707) (lf 55528357404707)) (node (lf 17248559265) (lf 8855392010868080934952) (lf 17248559265) (lf 17248559265)) (node (lf 15772442787) (lf 122055723565076) (lf 15772442787) (lf 15772442787))) (node (node (lf 96767761825928) (lf 70926889590897) (lf 96767761825928) (lf 96767761825928)) (node (lf 1342097980676988962) (lf 107214061027372) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5839167571) (lf 9372026958916594040896) (lf 5839167571) (lf 5839167571)) (node (lf 132506789404901) (lf 8560280130087163756576) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84628054252200188107194376) (lf 3424537) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16174686377) (lf 963886881576763476) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332377) (lf 974928) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507192058031) (lf 140750776959046) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52231030448159) (lf 3260743) (lf 52231030448159) (lf 52231030448159)) (node (lf 11585104751532957909034) (lf 8265042148516679974936) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001951) (lf 1071931485487497224) (lf 53332690001951) (lf 53332690001951)) (lf 2056439))) (node (node (node (lf 4764803079) (lf 14020102025498824900700) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682161262724) (lf 1080971123154092056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 9372026945722454507560) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041039229092) (lf 7969714100451206758426) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46731190542357) (lf 141304358904033) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 900827139535339566) (lf 1433647) (lf 1433647)) (node (lf 121510599237843) (lf 8855473093253559795784) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905372803273) (lf 130852890460196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6789122479188201341064) (lf 3293473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148056213) (lf 1035951072684589152) (lf 12148056213) (lf 12148056213)) (node (lf 136903762043081) (lf 15973376110) (lf 136903762043081) (lf 136903762043081)) (node (lf 62129856946225) (lf 129757136912476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140627843104910) (lf 3490135) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980074653) (lf 8264898035527627112476) (lf 16980074653) (lf 16980074653)) (node (lf 8265145767599913156766) (lf 693632413309550606) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 7852564565))) (node (node (node (lf 79791760605869319544422404) (lf 16980484317) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 1135014318951071772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532535098123534344) (lf 1144031961552699436) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 131407277777095) (lf 891797393983979546) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822122132367603810436) (lf 9482770506746634698944) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 1026927929504596020) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641372183) (lf 9298276029010826690656) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040943787) (lf 990885382684540970) (lf 16040943787) (lf 16040943787))) (node (node (lf 981886983818403986) (lf 3440941) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466519) (lf 1144046259834699888) (lf 1466519) (lf 1466519)) (node (lf 9150593986187843141784) (lf 8707529810309797806088) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 70926083956785) (lf 9445705852119044259910) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10625756967207516225564) (lf 3359079) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 8264925058224903012382) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800657) (lf 122055320911886) (lf 53332555800657) (lf 53332555800657)) (lf 974951))) (node (node (node (lf 1215997190170861574) (lf 9445881521099734106334) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318121808009) (lf 1144021518340046878) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925315) (lf 9298167915131978907694) (lf 1925315) (lf 1925315)) (node (lf 62129454243881) (lf 10738073632) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671546503) (lf 3260681) (lf 10671546503) (lf 10671546503)) (node (lf 62125695672361) (lf 1008913531800387648) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 16577200160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138554573168874) (lf 999895880608383024) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14832345243) (lf 3473719) (lf 14832345243) (lf 14832345243)) (node (lf 8120639529) (lf 900803493190008856) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 8117360100739585015816) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153054011731804336) (lf 1062977062656868432) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 123708011454617) (lf 3424633) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 1008898681950535720) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 87970862596116) (lf 141302345474265) (lf 141302345474265)) (lf 141303956283609)))) (node (node (node (node (lf 1089541) (lf 17114816747) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 878294296514854936) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 8855401018067335692328) (lf 1630403) (lf 1630403)) (node (lf 64328477483045) (lf 140747421515796) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 5570256915) (lf 70926889525313) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 116561319460908) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698602707) (lf 9371900862525073948744) (lf 14698602707) (lf 14698602707)) (node (lf 136905372803303) (lf 96768029491236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 88520954929289) (lf 3195163) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 1080980471888609364) (lf 483379) (lf 483379)) (node (lf 66526963769417) (lf 14764703795) (lf 66526963769417) (lf 66526963769417)) (node (lf 131407411994799) (lf 15570108496) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521357615255) (lf 3539273) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845889723) (lf 7896161310237346398232) (lf 16845889723) (lf 16845889723)) (node (lf 1576312652513853470) (lf 9445723832432693313544) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 2056403))) (node (node (node (lf 13355786375) (lf 139105067180253) (lf 13355786375) (lf 13355786375)) (node (lf 6912548903) (lf 878288799225069596) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489704943750) (lf 1080959575597105196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008067021611172) (lf 765696604417376282) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 83418980732527781374738436) (lf 141304224751841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34637904994319) (lf 1026927929101942830) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237781) (lf 9372026963314640552008) (lf 121510599237781) (lf 121510599237781)) (node (lf 9150666052579048063176) (lf 999889283538616356) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466983) (lf 1144037463741677664) (lf 466983) (lf 466983)) (node (lf 136904298930389) (lf 135802974240838) (lf 136904298930389) (lf 136904298930389)) (node (lf 70926084202577) (lf 129757271130206) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18144022470681) (lf 3211615) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980025501) (lf 900805692213264412) (lf 16980025501) (lf 16980025501)) (node (lf 9371950412022486253726) (lf 720654011073822734) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16712114405))) (node (node (node (lf 11342651529) (lf 69827243663455) (lf 11342651529) (lf 11342651529)) (node (lf 57727112224777) (lf 878297595452440606) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1144037459110920236) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143297191) (lf 1071941381092147226) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957885309060) (lf 3195139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781442908838841073806) (lf 1135014320561684532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110882003) (lf 9150666050922397696102) (lf 122610110882003) (lf 122610110882003)) (node (lf 68727060930661) (lf 11811815472) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51129505521691) (lf 3244337) (lf 51129505521691) (lf 51129505521691)) (node (lf 1368215) (lf 6198808653873847435288) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 87970057289736) (lf 16846135515) (lf 16846135515)) (node (lf 132507192107241) (lf 9445777909713082318918) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805829789) (lf 3211631) (lf 10805829789) (lf 10805829789)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 53332555735073) (lf 140747018862606) (lf 53332555735073) (lf 53332555735073)) (lf 2023655))) (node (node (node (lf 13892968591) (lf 9408965512754617893054) (lf 13892968591) (lf 13892968591)) (node (lf 128104447385737) (lf 878304193193394216) (lf 128104447385737) (lf 128104447385737)) (node (lf 893009) (lf 8855301945472603127860) (lf 893009) (lf 893009)) (node (lf 66528037642341) (lf 127554087092256) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1253401) (lf 3211535) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 1116999922857476160) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287348821) (lf 12013879338) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826572574823) (lf 8560262124484747264048) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1319069) (lf 3391803) (lf 1319069) (lf 1319069)) (node (lf 12416622745) (lf 1116976278525018136) (lf 12416622745) (lf 12416622745)) (node (lf 121510733455517) (lf 120955406614536) (lf 121510733455517) (lf 121510733455517)) (node (lf 958547) (lf 8560289168072744091736) (lf 958547) (lf 958547))) (node (node (lf 2885984291) (lf 3539321) (lf 2885984291) (lf 2885984291)) (node (lf 70922862469153) (lf 7379562412976084877352) (lf 70922862469153) (lf 70922862469153)) (node (lf 1153045214564942040) (lf 738671708118220820) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141303956185273))))))
set_option maxRecDepth 524288 in
private def p37141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27be4f7878aa1df1b5c39450ed802608ca496c9cb125943ae0868058a1d302fc485c8f300b7280c485405980b6000402c50838fc2420a486c9f1121926d64fc89b4a1cf108c36c847aa1cb083c00e41d383a6438e48e8a01125d43863b290df8ffa2342824c55b209124e64c38938a1bb11ec86dc6d50da61e924d7c45321b5245648a89aea1b7098c02a50d9841e0aa286bc02f00d5435623d90d388461e9284dc6d708f5253684d894ca1a300bc867c209045d43363b288670e5124d64f18934a1972534500895aa193156c2dd50c58ab621b486250c78ab643162f785baa1870b54860c6d71ffd028e0518ff6a17f1b5c15450bd814642ee2b38152a1731f843ee85bea16f1f843ee85b4a16b035c1dc80da9247278c49150b38ed21ca2424cf270bca39ea41ec83d10921e92858c209046542be3fe876511b542b61948327003942ae3b98263181906960d28fa09eeb3dd42eb85e51d293dd67bd85df1d25258e46d871b11a9178e4e289628bb317642f185cb0bae3e122f1c5d91ede170c7ba45d98b9a178c2ec8f6aa153002c03550a7883e3e8c1b2843b087a091c241801d094213d22dec2850256019a0d3c6d108f506960d281a706c916e62de84710b71429623984790b6d1c4638c871108f5428e07a84f4a0331f741f7901890f71f7443d50a187160a3a84fc071213b014c47ec8fd213728044785099869e0d2c0dd50498be2163247ac9f111e928368248a0c93b7280c4ed4fc1871a3f0284bc5570aa222c484ac7c121271ae4844509187d222e420e508f819604ea1ccc31f073142361a7834b0361422e5078a0ca1131f6c1c58806a10f066c0a3508586b61072841c0f9093213da840c99513e2240283fc07120fb000c0a3498f931e2644505496993f225a24beca0f12f941ee12482db06960a2283cc3f105b540c63579030a0ef1a8c83ac24d0cc941ce21386ff1e2941c631487a4a0df02e470c506d81ce125c26d506ba06a0cba80ac7db07164052834c7dd0b4e21ec1ad84faa0cf38d40cd8e7ca0cb1f6c3598806a0c71f6c80a492b863e0f640a187d306f2038c49550618712017c09b505f896e1e9282ec7c50de2216281bc7d306de40da82dc7db07161ef435c8806a0b31ae4811505787e61c9a7f6c6b90d661bd24d8c7d30f5a3e9c3f89049136125be3e4833a925706741a38fed125523b6476896e865f0c7419750558fba205c43b5053940e26ba828c1611c69413e81f8112a09b0c7405c832ea09707bc1e04971868e1fc44b89049941e27ca81ec3770fa640f2823d03b04d125264f58948a08b0c9441183aaa08726344fbc9f913ed410608a903f91d627f281ec2690fe240ee4a489eb13f540e61bb87d3063a1ebc10c90378fe20cb481ac96713e906de1fa81b0836706cc1ad81b6a067086475950318f8a1bc431a902f8f3a2162816c8ed131d40ae48b8114a053013423350278ae23cd2812c7db0f7e40741a68806a0471f6c3e18381100d27b605c8dfc922b281c48a48ef91de27b43c55021a006244a80fc967122940763078664a037262c4b3ca0712cd4066411887aa02f23bc4b88346928f27e44a349d7941e275a48bc91713f2263280ac7bd100d27a64f589e8a0271f3419d501188c204c4033491981fa0d92475c8eb1231403e19287dd10461e9219dc32306754036774882d1dc5402e0968066a013204c1cbc31f072d401e2138d78a00b086c1325003941e26c2170c81710f10b7e16f835905c140063688fff84120a8a7fec3891ff703c409e490f93c6243a7fcc49909953fde2b081529feb1f84078849909e93eee3ed87bf1fd130661e88c0588120d1c7dd89888c7f1f6c60c46398fbe094430a8662828318e43c8863e827305041a7813898073014600888d18053fce64a8cd5114a33627f8c7cb0c693fbe1c4828e93b3139421c48e991d2276226ec7d909b920361c3880c9fdb27e44ba443b883e10ea7f5c7db07162032267c7e10e2211ec24f85af104213d41ad887a898f131c3c984ce85231e3c3cf84c485170a2c1a682909fd30e2c4054ba59fd22e945d484ff1759308606784ca983b0e344064c19871a202a609cc131842309c27f8c189827304c60e85031829304e284851518253fa65cf8ba70a062e825cfc5090a2a2e7a7f3c2550c1e198a7f2c7bf10093f8e2268fc49fc328044a64fdf82b6163a4a7c2c50e4d2386470894f052d3f760c88fdb807201c27ecc02304be01524a9c8e912a53f5e365847a927f271449f4fd58ac61e927e9c3f106c93f46501894e9f9f00d40394fcd80723f2e16080729f9301cc7d7cfaf129d3f1e2b3847a9f8b00dc02a4fc385760a5a7e0c7bd10113efe1c2841c9f7b281c4f749939402264a7ddca0f12e13ee608181d49f6f00e40394fa587ea205c7d24fb5940223f208fc11f06c93ece500891c9f63247c7d7ca0311fd24f64f8893c9f5b0d041a284049f5715c43d988329393272c4e44fa9879e0c7c14a83969f4f125c26c4fa58fba16b4457887a9f471f7c12683649f4312340404f9f844a08ac00e4f9d871203c429784f7050204f4241803f00ca10ea7cdc3d3039210227ccc7dd0e423e5e12a86669f2b09343314f938a720a027c8c4f309f603c42ac4f8f86d20c7410f832c850303c427a4273850209cc1b24f8d86d2100a3f5c7d30fd52e3e1b48373171d) (ReplayFast.packedGroup 6 0x472e20f845b13b146be04d91aea393208c1f788789f930b0c7e490fea38f05d403551c5932a20c28e1c1950b9246828e0c037004211348629139230d46fe38489c51209466e0108035230e23c47da919aa37b06447d351bba01601d28d1c035234544b601c819111be44b28dcc0510656096411751b78bda1622884c275221104d609a812306c943562ad85ed0b16163425e84b7107e45d486a51b5894a1e9216bc2d705b20d928d9c4bb22e906b60d681af06c9447e7de803709a6447a276c4ed094946c6113801ca35f064c0a340438bee1622020c04100860d924d9d053136546b60c881472357438c0ea51a9832244c40a351a78e521a5c3965195895a46528d2cfaf00e945fe20f917ea34706542e791a1a32e467e0ea900b926a240a014c029201546760248364a33706440385199813602fa8cbc19500e1465608280bea327137c2525191858601d28c7c8510986163a7e3c6cb1f8d46361078618a317097c7f15189821a00d402951878206014a8c2c24905b9460e1f582e2940b12145025181857201ca1cac2a3001a01aa1c9c95311cd08861c983950f1502c60ff82ab044202c4471517f8d96444a32dc65b087945f63e18381101145ee0cd8074a2f303543e780d6a2ef17ec2c6442b8c8e10aa8bac6cf0d9a1e928b9c18d1fed45c63b7916f90961bda8b6c42f056e1904393516b89a610b287fc1ff21fd45a688587a50d9e11ea8b3c2d50551459637a86f910961dda8b1c56b0752055a8b0d11b11fa01428afc0170465037e21790811f6d036606f800b01b1457636882a2a2b715a43d2515985aa40028abc6f3220b214441f910b220a1e928aac62d0c52442c2c6858b107e417a8a9c19b00e1454642586f2a29f1ff42fe88daa29b236c46c881710fd452e1f7882310fd41c63169070a293183c331514785723eda8a2c2c31f9d450e36587630de904be365875f0de9047e097811ea28318bc37a513f8b3e265e4e08996a27b0a9c10787a4a277129c05f5139932623c289bc86d0b6944d604d8161028d44ce7da8070a263248c4818070a25f026c0a3512d91fe01c2895c7cb099944a60ff8296a24f195c21b4fc789123f1a892c03f0039448e27284368297026c0a582b700e623fc48f88df219a24860fe8391054d052e15182a503fa0e4447189210295448687c8fff056e0e440398fb10295447e4788993085944764758114a23700d47e551198bfa155a88bc7fd11b543fe161829692f325e44c550ef840e00724c2c9851431433604d814aa18b191c217506d856e0a8a81bc4850cae1c9a7d3c03500e1049e08c812706c93e762428438931f263c4194f91890e01140404f8d80c210e2610c6d705492e7e13f8066941f066c843800300e1281e00b80d4940b195c21d4a039f6a01ca4f2c03f083e2792267c719099d280624c8f9c93f31f847c8492b837e24aa4f8c7af206d26c628189b093df123487f49eb8daa43322dec0290b79278e3ec906c93b3120c4ec49dd8f9e30824e9c523173d19463eb865089b31f6426c49d18fb23e9a3f7c7d30fdd1fce3e987f28fdb1f4c3f647f18fa61fc226dc7d909b521963ea886490c31f5443048638faa218a196c31d06590cc618e8330939f0f3c7c649cb891a43ba4c8c489218926164c88984929726444a5491b9322246a488c9f91221261e4fc89d092ab261c4aa4907930e241a46fca0311bd26de4e589b6933b272c4ce420593d608124dec9eb13a525664f58958933727ac4cd49b9940e27ba4caca07140925fe50389ce92f3281c4bf4927940e249a494ca0f125103a64f180e892ef278c4dc424593e20912471c9f111c525d64f8899491bb280446e4973940227724a0ca0113790d1e4bc8346927725dc1a3491192ea0d1a472c973068d09164a08244840b24ec10240e9922203a2003c8e5000d237e46f800691cf239c00348e391c6001a46ec8dd000d3f063ed8fc0a0eb1f7c83a50778fbe41da851c4a121450b863ee82e0a0cb0e2c83250258d32409280ec7df203930763ed8c1c9fcb1f6c7f2480d8fb620327f4c7db1fd13f9e3ef8fe6887f107c21f4437883e10da43bc7dd10ed2e3e1ba8b8e87570c941d5487f8fba21fa43cc7dd10f1129621084a490171f6c40548078fb6201a402c7db100921f63ee887c815b0ca405648098fb62022332c7df0cc93e5e3ef8f968ccf1f7c33346618fbe19827c7c7b91f1d3e563ef8f948cc71f7c331443d883e10f221cc41f08711866211861884230c9c1084f938fc23e4a140c7e1050113ce3f084f289f71f8427d44f58fc213d227cc7e109f1416e45e905a9feb14bc7fa4fbb8d663eea88ac9e11383278c4e05113890a11ea885c55f221527960158209003927164e289e4a2232174385403d807600f41b2510f8042042402948fb930e23ea886c6d722070b141514fbd806e440a3c5c3470f163ef44b9423984fa0d92118c239001a08c2885c55d0f4944261428364924b254c492497b868e26444bd491f9406247a877c2d521dd436636c90d8a20f1b24363860f0ccd4416210847aa20704342258052a203208443d4c39987230a44468c3aa1ff21bc16c8728a1fb29e454d82ef152d13de3f084f6a1f71e9486d842308f5247648e80bf1402242287cc209054d25964c38964a1ef12643d250f58bda12fc2c550f384c63f8a878c5f321c1)) (q (ReplayFast.packedGroup 6 0x4afe42686faa3ff156c2f791fea467156c0d349d186da48ca25ac0e713a1045e2b887b30969043e08b8341021d21864088860a57b0dbc3f7465b8092196a88cc7fd22314676023919ca57741841af8feea5730fd40ac521b82ea486a95bc08f254d4ad64ff87f0a56707842db52b18ab6120c2da52af84ca40ec3f852ad841208da955c0911aad4aa610c8eb4a54f3cb46c284511e414a969018492a5471d5c2495113883e444a950d20300b14a3602284870871449e2429126a4ef03c427b413f86b60d2c09f516b806e45aa938c549027147ce4bf89f4a2671a3481e50e583363e9a84ec51d0f5a1fba7e0c54b1f8142662d683f510f932e60c5806a981f13dc8f984f4981713f427a89d293df32e46078673181515fe01a913300a90b4e0c183c6859f11442258f0883773c2c092c4471e3103ce42780f281ef033c07b40f3a13203cc23c841711aa258c3ee812503760a8a092c57f0f9e0f2a077c0ef01d6007208cc035213a01ca079c0f30aba156c23c847508e21f6c1c690e5037649c40be81250252046440582810eca49dc2c880cd0186007416789ef0096195c89387270d620b4c9468d15174b11fc69849ef88f20b544f78ba5064a0d92167c47908e219641678726a4ef1d943ed847908e222ac4e587290e460b3c1698657005a49da938c0f324e2151494f5099a13203ca948d291252635ea169c2cf05a60d9294fc183253b213c2c8529984ba30b2938d0e50aba060c42784cb0b21439607988470f8242660f58590941f3ecc7da8a0e999f248c4d34ca383da236a079c18301e53286314910a975b03d400e41bb864e083c88540f3837603ca5d4c47908e21d943298726974f197421f4b9b8e921d5479041bb85aa157423c82a3054a004c193820f1f42079c42783cb0b221f3c885900f0fb6235207bc7cf067503ce5cd92710ac2156c23a8417109e0f2c1e3859106461f3c1f681bb06c603dc07990e522152e6e2ad856124e2426420b884f0796164406987cf25311e1e84587d507be49443c39016972b2e9c5ca8ba9172e14245cd4ba98a22142c6554b95974e32845ca852319452e9e5d68ccf174e147c5d44ccf8a4a14846674bad8a0e14342878baca53716544e84c1985de08f460c5299a1ae0cec1e552978c3a302294ac47f1e254a4e2268f08a52311142298d789967113c659528f9e3a066c6e84cb19962172c2494cb188fe3cfa617cc2f1961436672090d90136381a6b5c26304ba35aa946c4790ec21bca945c76124554a263d48830a3b31ebc8ec5287902620c2505c8ed141532e63468677197130ce33a868b0d1e30ca942c7fd08c2155a941c7df0fba1c8a940c44508923c6293fc02324fb00d402a527b88f201ac00682a6a4f3011c21d527788ea0d5c02590aca1b33b946638dca9b1b363486c8449089a363a86ccd8d1ea211546c54d8d888a114c2278d8ca10f110c6884ccb8c3a33ea663d17b198b3ec48434ba5a17e4364193910a93a72e944e98cc50a1614146654cc5998e145c66749d38a3a274c2888cc499bb1a6c80e4cb3888a3c2a617ccb319ba1a3c3408c2e99bb32cc61a868919b932ce34586910d0a30b201ec03d00cd32c693b8cb319621a1c65e4cb38d061a346595277981a303c33f8c08886313d427d84310ab142ce43690b2a4eb06342db5273808a2762938c41703f549be2e08590a4db00e421743a7874e0ea443c526b90ba16820b5c16b1fed49a62699267807210b2932c6d1054d498e0ab8017054d498601b842c9213040c0ae809b017e24247da91bca4bf00248e3525d88ba019c29d8438a4b708bc11986ab204549663d587eaa4af159c0aa424f803a42b41278364a4ab126429784f69fa7038c0e381148f2f1e843cb82551fa5206640c881b08f5494e0f0807d037149461ef8862a49f0024009823685330aec14c524d88be00fc502524b902e22bc42c52498f5e1fc2923c81110c549163d983732099490e45683f30e360b8281fc7ad0a3a044481f87eea483222491fc3d5080948f61e98404a477140c4e852398f1a1e6c26552378a2a1fba91ac0e30a3a48ce05c8110a4630f4c917c89b06ea1fbc916d043080948ae36586f6a453205c43d52278ab6122423d52258bee47fa852c473214a16d41fa8878a44725244b552218ab647f290fc4790de948760b5921b8ac2162a90cc4790b15485e2f79136a42b02647fb52138042461a908c4b7097a45d2907c391026715840ab4121826604841b25137891244da899d13311e148363ed86c0a41707f446f5209909617ec2c684790de5481e0ff88dea40b241c4d5512d813644b2901c8fb1355480643685b8a3ff212c2c4422383fe088a8fec48b0b6d47ee17f807523f33ed44ad51f78bde16328fac19500e9437620f90dca3e7120c21d51f18ace06e28f7c6cb0e5147b60d590bca2cf1b5c8b351eb856e0a628f4c02d00d5447e225911ea3cf159436d847aa3b7247c7e891db028d4796016818700d543d62ad818721e9478e4839196a34704348d151e18d961d844368722a1bb121486e51df858201d214bc2ad052d477601f841f08ba27628edc005052d47661b787eca3af0b0c7db51d591fe247c0a351d38c2610fa8e8c4e52396198c21f405380a602fa8e7c58d0b161f1c40c87a4a39b116c50240538006014a38ec55b09ca17b421f871d0b69) (q (ReplayFast.packedGroup 6 0xe484090c48e1b1c3488a859ca5eb4bd42cf49c7920e271a98bc24d05110b4e1698d8526064c4298ac01b05454c0e0138cb8a5e747cc31052c183fe3f0a95bc8550f490e9e2b08177074d49d62c6858b08f6215442184bb21a51a8e199827d045d0e9e1d0815485a701341d386a305a6025a86ed11b058232c2169c6a31bb600d41d38ee90e5e3c8486e82d3223601cc8c08f4b056e3b4436b8fff1d6a096c0119275254a0152169d0dd0d46376c79082d31ca2059c3978fb51342124c93a92b6a1bb3c841698e5102ce0e9c0268d311a664a9c2238f13258211f479b85f90b1a162c3e384b721ba213c3ba52c185a639442b092eca56f435c75a529f805e49ce0c0806a85a74c0c79b818b23d20b4a875c2b9230232c68fc82fe85a70b4c1d386a31bb64c0c79b8cb103161dd46988d331c3649cc0c6819b1e7e412442188550be212242ad858b0b6e43ac7fc52738d46376c7d38021074e3ba49818f370316435c75a825b25820b4c7a686a31bb600d4480890311ea2704028805502123cb479087750ef2111c789912709a2139479f85d10b3d43ae2ad858b096e3ee63d290db0846489a658c3a70d46308e026809685a70e9c351804d012e4c0c79b884f0d46376c0c5872f0bf6105c824929f1e7e066c7d388ff1f6a247c4d08c231c36026c0a6839105a5308e25f8f2d256e32c47904bcf810a3a024e1c4770e59269e0178cb88d471a8c017930319723cda4b9c41f24e51c1e0b18fb88d47021474093111d6a008c1d38ee904b61cbc79086a31e2600dc223805511e623c447a891f13262694930849309a217042f285d31e5a3cfc87a922125e6386a351cf2126224b041d38ee91d6a096c026872f090e011421d870712e61a8c79692a7021a17946038b97049a0e2414349739e4201342e085f7254e4a9487547078eea47b43bc46a39e42011420f92c113b23cfc2e984870872138427e84d10876190498883a71dd23ad412d872f0d46167c0c68081179e0adc38b895b1e9625cc38446a39e4219042b792c1074e3ba475a825b0e5e34c469989c3138227144d3849308a63d1450286a30d3e195434b8f4b0eea309c611870711021eac92c885f13ea26544178c2910aa20ec3d24bcf874e3ba43978081056e1c5c18187730d462f3c0c581c1176d4c469818f36a1d7013479692a721d54c361af8286a5833ad41d38ee904b611049608f2124ea4c346ed5275874e3ba42e0802304b600d42bf805508fa23c479b8fb51326446c8c08f4b1da21b5c93a8f3f0b2e066c9338e511e26158420f8485213549d62ad8489244e49d420f8f12a61b170422080851d0217a42f285d30bbe3d347968f3f1e6e122c2ad90f51c36040c02c88f3123e4bcc91090c70a5622b42c452f3831a06ac728912f82ba44ba960ceb50882008c1d38ee904b61cbc7908493134a23d402a8059006a376c0428e8102064b0470d92e5830a01aa960c02d005e386c75a8103258123860ff82ff11c225721d3c087074d42f602292e4874f42f42208f210e5e376c0488d85254e114c22380351e8a3c4c3b387711e963d34986847d1e6e024c74083a710ba4c442f68f3e874f3d2c97f82c31da20e9c4828903138a2704383864125e61684989cf3f2247120c89152f3883e06440ca8e5125e63cfa1d3c3a700e14bfe97f8072a623216c42e8f3f261f1394958530da17a3c846c284531e8a1dc47a684471e26107c95384411a6234cc2e085dd0bd2174479b8e811e7e156c4ec848309ca012421b85b70d3e06a40908556874f063420f919703223cfc72889d9090613942b380110b7e0e9c0ac530b8016055a982c039218942f679093050e5e34c469980931d0202446c290bd08fa124c79b85c10ba617a42f28f3f1e9a3cb42ad877121ea119c70d841f0906139423d85b5103e22b42c4858d097a12dc0ba87a51ca2184c8cd843f008a376a85ec093217a3a02984d0a91fed4c1e23b801ca60b3c8439780931d02021c0488ddb1b0a42f423e84931e6e174c2f485e51e7e3d3479687710ed243d47a28f4b1c3647048cd8f131ca2107c979d25f13b142f60438ddb134226947da88f50122361401a8fa7232e484c0c6819125e63cfc70d90bd1ca14c0e23e8f20a603152c60e52f3806a484c9794c8b912a322a876c00921d94bfe48289c50e154bf600986390875462e011918aa5f71c244aac95513cd4be601f843aa5ef183c33052f5938e241c038490b85463b4202bc057121602f2979ce1b032205b472852f183220522977c9c10b413f8e01b844d1fc644e486252ed88fa3cda8ddc1912376075a0cfc0a7033e054a975c337045d47b60228a0482df05bc8f652e984de081c11752e78c6618ac3d252e5890e26a44d089c5128216842ce818d09a2020421f82b70c821c32971c1e901014b861618118a5bf105c2098776a5bb0dbc198497b863e0f644bd46518c16194296dc1950afd4b6624680450cba10ea96bc1ef21ad4b563aa8492a5a70e8415252d18c5e04ba8b6c0391f6a264c8b68072a3c708cc118820b06721e9289fd2690072478c4cc442d889600dc269913f08594b3e0af8146a4eb264c7da803924ce01c42689274a59b11e4377858e885f00dc21745e787fe179c0ed52cb8a5213d2964c62f0df54b1e34b8fe6a58b1794228810d25874a8424952c184b60162208c4110635) (ReplayFast.packedGroup 6 0x21bc13947ff8ee21ffa934c90112ea49a2a2dc4e5090616daa2cd4590f8a1b22502c7fd0d911ffe2428657140a1b1c93c80490ffe0d94437c2c910de1c92a2cc6c90d8e183c31e494f890a195c4a7505f897a417aa2bc045087151562b081770b19428612490a0a53b062494e5453825a2e7a3c5c3cf0f1551462fc84bf0b2150e609484bf2871513e1318fe29ef31cdc3a48f78a89b0ffc0ed544b8846082c00e54498baa0ffc0ec53878e9a4e1a900c5f32401511e16a8fa0a88b1f1431e5443825a12fc2ac53fd8eca1ff49fe544183061642a1fc757287b17a4249543b9006155a05fc10902c202faa1cc17d01ad50262439408a86f0924144543584ea1184884939928671f6c2ab5431830a435aa17c385026d45ce04c917283a7064c0e991aea85b1f2c262542b887250a634d843ea84f04340818e20a84b134c58354238bee16324b0c93512c1504e1f4887c897312e4a09542189a24982a0fc2b70e493ee641d88471f713bf62f285df1df9507639f8b98a837064c2d054198b12505e29688d0a82b197c21f5413814a464aa08c02d25c95036a06846ca81f082c30c471d883e1c728fbc55b23ed5036272843e8e3b1c74913540b892e1e2aa04c45b0875501e24687dd0fbe0b5436b872c973f00ac2308b9ea80b0d6c1af82dca80740ec133540187fe17a40ec53ff86460c9c11a5035a06a4b729fec86d0be623629fdc757270d4fe613d826f06c94fde1c8829ca7eb11840144bfb85ea0bac5fd53f381da0d929f8c46126e14fbe03085528143046c05080fca7db0abc89453eba06a4af2783c7470e6a3c1a7c5c7430eaa3e2a9f4c0f903694f9e2e98f74a7cb179424953e38b6623529f0c017045d4f7e0d793dd85b23e429dbc487276d4f6e2e4859ea7b3428c00e53d792a624fc11182f122514f5615d870a93b705d486b439583160e52375c9db0dd501e6008817500f23fda9e4d3c90bee20ec423905f24354f4e3fe86c4a7a30ffc2ea81d6a79f17b42ad818b0b1543c643690f0847309c411c491d820646bc0ae809b12391c3642e870ca79b064c2cf49db93b60c12985c3a102e649ec985806a93b7276c4ae53cb82ea05562b08154a79305d49e3c5f727814f1615d870890ab4f042c5885522154f0e9e0884722154f062c68591097a442a8d8c22d2361457e005915ea77f0c8c1938236a77b040c02c53bba756055c0559174a77311e437b53b78fbe1f84022843ea59b1bec96686f8a76b215c37d53a590ae4e9498e4e9b8b8a177474d53b38fbe10fa965c49925954ec637984790b114ebe3b692c8a75b0c8c19283c8a7570ca41928156a753174c2f48f84a2b715ac8ad53a78bf245529d2c4790b194e8e23c86f8a743003c00d822ea73f11cc37c539d8f1e1e7431d539b8b1e163425b8604a7331f8407c8364a72f2134914520d8fbe48329cac6f50c761f1437b539390ae060c824535581da04ea9a8c337046130661b88c18a353057c8d451ad82be46b29a0d05526a140ae0e2902aa1ff0b0c87f525d807e497281fc379207d48d61b69234a4631ea491851d18906474238ec4830e3928063f08a00a5e30dbc9aa529b82be4bc2167c897268106ee16781ba824b112c092529389fe4a6a484c021121130ce229929293df30cc4f740f38bf603ca91bc7ad246d494e1f89252840b0c8410249f1863a27c299dc36f26754ba601592e8a6670f54999532587b64c9296ec7af25b92e9e2428ba6a4930dbc92451938ac6464a9c8c16121994e3e24581af07e602028c6c6d121f13f0645f8fc08db31b648c640f786fe03da92ac0f124a9428e3f090a2a0cb1efc832538d88e61bda9c5cfb10299237646e88f100a94e262b09112a70f0ffc180538590ae0e729c1c6d10ded238e4718900a7031f3431a49d9883e276282bd0570e454dfe307869d1f294df622e8028a5d700c4975537b804e01aa05ec103017905c6228910e814705c4051439387260a6a217c447085d46de2ad91b6873b15840bb858e834305a41ce81a102a14de6368839b05494dde2e784d30b3d4dd6015827f04124dce3178232a6e304d4033536f8bca4b529b6c48308f54dae49e8950a6d31b4437a536789ca116c8935365808a47329b1c035232d4d8602291caa1cf439c3d2535f88f6434e21090d2a35f05748d7519982ba46629aec7c110094d6e8b688f0929f1b5c3b3894ea6b3096c01a80232342015297ac1950b924bd29abc175261146864788fb52301431622290c4930b06548d042818a6a0a02395c3db102a0e5c4c288628e4b1cac2398724a6ab4cec81a91d8a1df107c02490eea6a703c4297813aa6a321f480c83e9078d4d3e4098832a69b1ec440986df10614d2e3d5868726930ddc3f6509d86f242729a3c3770d1a1fca815c0e306e640ac91e534593d21d629a1c3eb05b5239e49f88e6a6831ea434687eca67f08f4132533d8f6a0cba99dc7af06594ce629192bd8f5e4af299bd08b248d4cd61f9887ca6672224998c81110c94cbe1f583aaa65b057c8dd532b8d4a1c8a994c7ef106646964ca89f4a1ff469487f522f8f5248ba993c84f0b194c9640a88649cc3065473053238ec648aa990c37d0f9a08a419d531f8f860e044054e938ede37b642686f69b833a4c6e081931bd93a4e0cd81911d254c7642b86f6a637107c2109276a633095417151159f9a)))) (q (q (ReplayFast.packedGroup 6 0x25a7e2c02304b63f12aaac25b2aa3098c75951ab832646aaa75c2632aa1519e44794669f030dcc7c054e9a9d253aa7bcc74f1ef13e2e3a78f8a9e0f1d3c783491d804224729f3c1bd27cd3a6e2ef8e9aa5830aac96055378c565552a6ec3872a6d0cc63dd83308b570f6c2d544a58aba1292a6dc27d29b551462b494dc82fb1dbc95f40a182fa514201dc03b014150260229408859f0ddc167525381da494a2d4c0f90b51052e0b0814aa4eb062493a4221863e0882853d19d214d015e010805680a7008402951e3a7fe478a8e7c479239d559640f847a98e731cc99a8cd4aac7040c8e15561a2360b048df555f81360584663516b889645aaaaec2b92251556e4338722a7af0aac9eb5559807221b424480df8e521c8c15b864101bd46ae8d785d302ba040c8d550b3891242caaabc02304b60152a76c62929d95556105865d0c31554e8aa812ea4ff096c93f47ff88b61ffaaa8c75508a6043495093e4aa1b1cf4a8652cb8e46415c88052c78e2e4b1a053c047014e10e407c8ff68b5316a4965554faa9e3d147a687531dd1553eaa78ee70e8a3bb2aa7c74d0e923d22840d08124cd55367208ee50336372aaa5c71b07e621e2817c7c5205e18f2aa4c2df07d60a9aaa3c3f105c54e661f89398aa8b221c648546791062234649499d933a27f2206c34b081a0faca334cb1996201caa1bc30b286d542615c95092301470e0b191c2aa87065484f5139889600dc8b59139221d44d60cd91351f623f6aaa0c71f04aa184a8bbc84b22ed508e221913e8c6f212ca1146118c2218daa9fc4890e5a1c9c4368778aa7b05cca0cd0a902a54db62b3841f26d93ebe7d7829ca26f068c0b54fb98bde156c89b886d09be3ee4a0c553b909a4a2aa9cc17321ad4ad612886150cc925ee071852512f64ad2a9bc8cb0d56201a05ac0b525b954d634691d8aa67152c8be553184a200727c0c1c524790cc61b680b906613df67be8f811922224c66c4f81912222a464d4f7d914a228c4458c949ed300c419b82369ec33d847be85c51ed13d862e385d11ec13dee2ec8f811ec617747bd46198d9a1862a97c52d0a8610e2841c55b226e420c4c8552d8e863f2ca95d205092516ae40a83968b4716ac2d1847aaa53212c945552782f2025aa92c5e1289903d625080f50159548e2fb9326aa432e9468a551f87c6209aa8ec045090e10ea06cc17d025212fc06c551b9f5e44a2193c35506925454193862f051d54660bf90d6864f0c9c19190d700d208daa8bc45b2a2d510642b9440aa2f195c3635515864e0c8c017822eaa2748148eb55118d96489aa87c4510042042408c4fd988a63f62a86cfc30576432e86582fea2cf0c9c1929166aa173e643635509a3f20bf2a83c0352301541642b855b0b1d540e01c94f4aa03096c67d54ff9f5e4fb2a7ec35506a60c9c19282a1054e1b5c17154fb888e484a5d2d4fb17490b16193832505894eb60c493aca10f421c68d54fb88fa53cc6905265864e0c9493254f999c6111c68854f78596123436587630e4d44961938329083e44929d5c17527554d3e3da934ea9eb026c8d453ab8ac24eaaa79c18b275b215c9d654f184f218bc9d794ef877e08c2a76c62d22d153ae6be844f1b0553a622984511e55515e12f8058a7b30114243841f08da515c97e93d8a9cf24bc0ea54e58b1a4b2c2c746138c26198aa71c7cd0f4953861fa8f90a277026489d54df82722d82a6ec4e10949536e19a86310461536623f8e80994318b465054d7888635f2a6ac4710b1d281e50392eaa9a711f473d54d188fa35faa67c6cf075553364fa87eaa997111c6af44a581561292a64c1ab0101531e3179476a3fb159c0d591fca98b1dbc9d8c5f710964ec490886f2a987212c37d49bf832626fc8d754c1932a18843c1882ea97f122c91954bd869a199aa5dd0a31fed52e620a88daa96f17a439f8492a96b1cfc6c454b1804652c2a59d31d10ae521aa58c25f1fc552be2408f1aa95b0ddc13254ab89023c9aa54c4811c29529e2408eaea94b11fc68c54a388fe3c8a7adc47f08fa3d6aa50c47d1e11527e23f92eca93b1204790549b88fe0b4aa4cc47f1d554dde23f8f08a5f711fc78f442b888a10aa4cbd2fb225110ae2699377132e10aa8b8c47322e1525e54c821d1549175e2f285d71cf552563cc863aa72b108c23b9394937f247c4df85a0a56f215ca2a484390864ada9d4c5df275132f60bd8337078132de4f78cbd196e19ec606549382f6215ca28537d807e4df2a48c035242547c68f88156894b12dc252548f8ab6516a94ec4bf253952361d78158a9170d7c1a6813aa22f213488b42538da24c72127c24f04a60d92172c34d05c9138e27184a4a91300fc22e806721121562172c34b05c9521e23c858ea90b0adc894548383224b3aa40c45f087151fe41c87a4a8fb215c37c547b833649aaa3ccc251856224c60054778eda4ed2966c857259951d60ca8fdaa83f1904a0f547387d21ca2a38c7df0fb61b1a88bc415222d28162308a04a8df0c8c193822ea17f3edc380926c858b0b1485f546d8ee2105418d536ba7da4dac111546b8ada11eaa34c5fd08c94abe1bb92aea8cf0f1c4b783c0a8cb00fc21e54638caa1b62a30c51d0fe1427e01a909ea8bf17e4a20545da40a01d293cc1a302d20e8492b486f8f82151431f47ff8ee2121432b87ff24f2) (ReplayFast.packedGroup 6 0x62c966545788a6515ab12c35906960a3ab11c5d528f5260e11e82f12959092e078824a8f0b414c4ca8785096124b61ec8399033a24b44c1562187ce06e2b0fc23d05de0992917c3d1245d58761d5961b8da21be20dbc1b724be472ab0cc88125e102fe04d80be91cf026c4735617807e117c0335615a2e2069a86ec2b104b64372b09c16d23d158461c18249050d581e0cd938b21c94756872819b013647521d4c3a921f146ceb03927c829700e40a546db8db60e8c87c518f88f2463c8d9560f8da2463486b862f076e1be2b06c895060510d60138434ac17012432f843a932f0aec4cb5609856e45729e9c46127a5581e47e8072a2df1dac8b750cba1964b027e5c03524fa23f47e550dd8e6e4372077c0ef0275581620a88d2ac071b2cb00c763263957fe42087a4a6530de429187a9265148d61ba81c1838248f20e5c511039648ba80fc3750f5a071491a901f209948b6453922ca07f072c05b851d113648bc1a2903eabfb0e1c40355fb870e2334af555f987d24402916c375039e48b491b53f387e24fcaafbc7b506594d762a1935cabeb125c05c84b2abe714fc9ae55f18f820e342a2880886630cc480f89d0942f039408a49b787124c3402f906104260d7c9788669051d12d62cd83e1096a4cc44db8a16abb30e34aec55ef8f860e0419d4bad8f5614943f840fb81f62eb2af6c625137a25aaaf5c7c10a7e2022af4c0e50a0a044a810c0e5092e02e426d90210225579e24c8c0e8f0b1e1441955e5aafe415437b53a583164e92af1c00b02a557862c184c4a35b026c8d655df8a8614f446d4d0d90ba26fa681d265174a34341558d029a7b2e9469e55dd890e011494686a1087d431601c90c49807300c61c88891136228466c4ccb999634aaaedc883160557662a5880898eb220c4438c74abaf2e9468654fd93160cf29c3cfb723f24e1a8b3d16729f9575633c8b44aba711fc68a4a03856e280aa7fc2b929fe451aae8c5b307ea03e443d879f09f50f761ee80e3202d573e2ee85e11ced57362d79100ab97108c23b863b0c7a1dacae255c9884216342665307845a089c3e6832323624c1cade95c68c231bb430855c7904e434aae2c6f70c79521ea43931cab870f94186841cab830f94187841ca66f4cdc4f955bf8e6e20c21ebc29507ae0e5aadbc7cd0c794a461f4887aa0a30fa445a841c986b00acadb4c1b982a41446fb4c1582be058c6f94bbba52230d25dbc3b900d52ed65dd8bb70aee15c45da4bbb983630a42b98bba976f30545db55bd88ea0072addc6c91f461afaadccf2b1e3e110c78855b784de081aad9c3b926f656caadac0f5015a12742a755b383e60dfca088136ab631b2c37c55af88ee1be2ad6c59907c24cc2ad5ca51003956a6524801c938711bc4e155a78e064942ab5c6df2ad61d62acec515111a5672802c3772009565e1749596ab4b1a349a455a389020b4aad0c47f1e35567e73d85d31e3556763f58a0d26494f9e7ba93e70b963a42acdc20b0f49305660a857b1851185630a863908b6199a0f1c1e31ef70f9c0da45d98bb23deaa0ac049090a5052103c2070465566623a858aab2f08f495744b58b3612d2acad4e91e3d564e3ed87dd11a1337e31786c8996f40eca564c359b063c442238f1e98633a6c9d48e7a93df30d465b89ef0cf21a446184663a1de198a0a8c3e702a130d665b89ef19be19f461a415182a206c2ac8c61b2b2656428f8c883185505468f88150ab271a1c33f8a8eab232a445a986831689563e2bd857716315636a5687a920761faaac5cf931dd61cd476f4f938e9e1cdc791424b9f2610ec27d42478496091a8e2c81307b6491c3958a11055a4712aa3c24900fa551a986c38920c2017c98645ab902a25f484585ab057649424bcc3d112f102fe01084ad017d425e84b85b491cf07fc4738222a9cf0574507c191141e539aa32c6d508f5516e4d28492a87713443209464835313944ec945b035250eaac4c03525e9561e82b922881bf00e406f543b8cb64674090943aab0b06548ef55838f9618ea123c247003925e61758fa912f2100aac0c7ab0cfe1fb2abfc81f10ed28163b58a04aafb1daca3f557b84920b8a958c7cf046d3f5e2468fd69cc317ec71bc84b0b2106de2f6855b09ca2764a2d92b1008e06da6e0c87107e216ea6dccdc11c6e39846dc55798f5e4764ab8d1c513e9554636882a4a8ff51fc8ba88450c5a1beaa3fc6f50dee18b4314947e9d4b008c0284d699aee3a94aa88d689aef35dc781825b1b3935de12e825f1aed51ae30e8f348f47107c234479d8f461e742b646178f1e55c2108c01b04221e8c3ce861728d555de07685ad036955d6740861d1cd155ce3539074aae31e7431e44f98dfa3e5a21ad0a3003a10d407d84f8aadf1c0cab6c8630eb655ae4f48a14aad3094430a8210aa370ae4a10d1810556546a9ccc19b0afd4d7e2db899328411bbe41f86ef10a24d7a92cd0230ab141ae2b3945a9f4312f48db42d985b23e82802c23d05d240127b0c79d0f3e13ec1af8666906f09249cc4835906a1dec41b4c058cfe4962390c7211fcd102e3eb8371047e3012203c3d920110cf6205833d080d315e28f922e98ab14ec31f4bd58f5e41ac8ec45d98b2617647b04bd197a231545e9859b18bd2f4662b8bd10b2a2f5262bc5970b32315a46ec037088e2372ab3d0d70302)) (q (ReplayFast.packedGroup 6 0x9ae563889b1589091e44d888f187508f645682e0845b1a6c97b41fb870a0f949f9836501e216fa0fbc7ad28c107763e58ff88383125caf48915096506763d488990fdd05961f28307083904563da8219065a488c99f410f860e584207bca0b0659034e2b88834818f227c17d84028187141407289d0816b314c66080b51902030c4ff902d13ea265449389f312fa323465788a706ea031c66187a901a62f2c1d98c85079e204c8048403055a20c2069c1cf0aee0cf441a82f50dce30440b281fb1969031e1df8bcb039e10141e783b51909030e6468caf114e0dd458a9237193e030c5ce852303a21fbc3f987ab0cd232d407b8c1126420df411480af018e034c123828d05120134173810f122e0cf207bc3750fde1eac65a87a919861fcc3c0877b0f9e0c8c3e993470cf632fc65d87df258e183c63683d105de306420480e518a62624652897d09323ea40fb87a4818732341ba8caf114e48dc64f87cf162a0dfc07b80cf018630449a58cb518a6089c11682f5022a13f428480ef194a07840f584991fea067482484c8822b4d2c65a83750fde1fcc9a3877b0f5219ec65f8cc319760ed49638c8512f231b2061cc8d06ea229c91b8c9f019e4c8465a87ab0fde13f428481dd194902d66608c8d195e229c1ba81c1016a48dc64f40b5998232bc64688a703824af42848ca50fc213f408a8b9d0f5e0dd424c8ff524aa120c06180b51822077405780cb065e2f2c4b381cf29f9077602f8ffc816b33048ec86690f5e0cac1ba8b15016a54d433d8cb5197e32ec3e5860f2a424b1c3d28c6d0aca049c4c68969065a084c308847a818733046468caf022a2e7445381c1257a142465280f123b21ebc1ba823d12ce262c06181bd039e2f2c065906103b908f61738669162a0cb4197821304ba02bc6088389262e2802061cc8d022a2e744538375247a10145f283cd079e321419281e101860e240eecc1105ea314a0e0ccc1191a32bc08a8b9d0f5e229c1ba89f513fe259c816832d065e02bc0ee8bcb03822f9407681e120c209aa0eec9ff205a330408a8b9d114e0dd40ee81271f360cf420189cf18da2f940de83cd190a03b411e41dd99820dd43d789f512ce0cbc057832d13fe40b408a8b9d114e0b9c0ee81bd136e09ae608821918a5077691e840517ca0f341e883cf03ba03b46368c85047b053c03e81b0822b1ebc45383750a464ce40e889f513fa27fc4b388eb205a0cb419e8fad04260b9c08a804d04b63044629828b05f23e3c65f86af196907ee057932083ef2074642413f86f24102066c0830361030e1b78b15257a48dc27e85230a12327c5ce8ca526a649543f080f109320334061919d06ca54c4607412787a2100a090c68d023f086497840b598a633043438c81043a4bc44528cbf0f7232ec1bb87ab065a25ac4a4961f18da1c5c12a8967131625644f884fd11020bd405a94ad04d607ec02681bd12522e7409f82dd0526591c15940b5816a3234640821d19821a1c3d58377065a4bc44b588a5129232fcb0f831118d902d6640821d19821a1c1bb80b518da08f4132894512ce4cea05acc810c36096411883e5043a3304343861b04b23acc36486c52a420c3c3ef8255016a102c7339035173902d610e80b5173a0e140fb8121024e047c6578ea31ff6142465240b5843a1a1c3d58377016a259c4fa81f92c8a32ba05ac0b503da2f2a81ac21d0d0e1eac1bb892904d625144a5896713fe4b7408287f09253043408190350fe1102e1c29619083907ee19f8343080106763e38bcb07ee17040de8be503f60f4caf68ca50b2e039c91a8cc12be2151431f8881067a26344c48969125206740a18c85076a314c640831d1f1e32d47dd86991822102c65d523581ce165c453923506ea14244c689f7136a592aaf6c7c724aa14bc7fa849909064324262533f85d24cfaa6ec7bf29b91ee61b8860b043a1ee4af6832cac9b156c2c6564b89b21dfc3f753eb8f5e22349f5832eac93467421f492d828624b201ed10909ee118401e40418082020201dc4cd098a00ec88493f4a9ff37441698ec71e123b7ca7f8eaa94a32904522821d14a10f763eb83dcac8f1b743ba43dd84860f727dfc1f31f7d4ca62ba9328ac8b148c3f856438d5a118ab20c72304aa1ca2b1fcca9180e19dc65350e7a3ce439aa62d2b50cca108c00e50fb8d961d7c39141e381da078a25dc4bb098643eaa61cf3728d63abaa43c76b29851df63b588390de5189e425876f298a1bdc9dc863322ea12dc91246238c461df431354339dce0ae47674c4985720b047694c45988a312284ac551212a155a9e0c7e128654c9eb1e8fd6a31f215c98e918f290d334e6688cd31136323a904c5fb264d336e8bb876b1942482266cc75f245521569e08855096e210a64ac7e10fbe10da0d4c5f90ab606a230cc85722aa4f042c6865508e21864009843a98cf336466d889b19293196426876b0df5318e1a7834b0371311e44c8571269d31166318c4711063112631c88f1112318a624cc671892226c632563d8aba11c4a76563b8ab617bc8418588ac7311dc00d83af054d58de23b962d0ded58d61d982a6ac6758b4ad74bd586de2f52b18c4770846108423786310d36556c3d2562f90722114869562d9082214c86942cd841a0b348ae562b8da21be486b83b72319265e1558996ac53096c0118fcaac4f) (q (ReplayFast.packedGroup 6 0x7e498b54fd8ea61d4476f416598a619a40b2873929f957b6a90962c8e7311dc23792830e713eb67d695ed16a5591e33b8a80a72b19ac3388a8ea06b0fdc0a88c53272a40d2afbc38b076140d6334842116a641245a28753217e341c6859034a72b0fdc3348c5308421f8c452888f20922d0c5ab87dd102e4e54a9092e692af1f7440b90d282cb05944ab86692b5e4054b308cbaabab0da4afb430788ee11bc18383832b821cb265dccbb2baa2c2a65dc66f2c8d27b656b8b1b14662ca41b6965c92af0594a9081510036003cad7823312ae27b4545866d15221f6cb1649ed8cd219c433d8b452046418c56b838704322be417a8e9e92af2a943388a7882cb19040b286692c9e40cc37881510846003c00c841f0eee32ec31d939d0f4e1f343e589570cf619f456e8b2108ce018410c8a3901b627b24abc6410cd2314c20f8a931522594453e8a851106226433c87e90fce2a54544895707d221ec2d3846700c22a1c0268a1f2cbb02e40e0467d8cf619f45884cbb8c6619040b286692c9e40cc378815118a6108c2108cbb2002270c807965d2ca2595433d82e915da0a54760565da7420544007837b212257a60f6806aa0f715c45274cbb82ca4e84334964f0de2054462980150032107c38d907b075a4c1c65d8d12a0f7594433d8b592bd22d6a65dc669002a006420f918d260e346465d84452cbe020c23341658de2190423b846f20ca597483d8633045205942118421201e0f0c183966383da0f220b2c72d0cd2314c20f96612cbe2eec33c827b16b22d6c444888715fe2cec0fc8164ac33586454e5661883e018c233507bacba419437886410cd2054462984770036107c145907b1d523b74b30871b0546598c7625661883e1904334847708de1cb4a1b8383011e018c73a965f07fe19e457f507b8cd20544145965d20ca1bc43208c532cc241ecb32844500c62c44589889b11322bc458481f9060d5996334828b1dbe3aac7639663855658640318a9ca0f719a4145847708de1cb4041907aacc319a414586f108ee006c151871b286e0e0cb308edf088a018cb2f56618cd20a2c04780632cbe19e42228aff07fe39dab2fcb111626220c58a565d8cd2596e0a88776acb3107c68986471a71595e145828f06a24b9ab2ac26b1569594e20f8eeb0c8e3b72b28d5cf1525593e211801b001e496cb25c7bf0c75591e3368b108e73107c21186611a2634bc69c86470e722d2ab22c01b001e408c832822eabdb19ec54754819e8e3b3c1618dd888272b0c5628897158d0ec623b9063100e1efc37942b596221a345414151a902314c23b846f056a34bc0a88d390ec64a0a0a8c41f1a261f743ed83630fbe11d423780190c8e2d345a88883111e21745a78afb1a4e104c1d883bd2172021c0a842b5a90253f415a83172bd95606ac08b4eac332aac33c8aa6abdb107caf6847729fa5484b1686f9084618ec3df87cd083e1d8c33089572c230244233503395562a9c33d8a7892af2a745418b11159e2c3433d9032856b11dca4094fd2a4258b437c841f08461d8c33082e70dba006c0078213062a496cb08809108ce2a745418b11161a0ad411f867b12ae251ca565611883e57b60488bbaabd3222457f55cf9502226c5485581969a226c57d431598a6107c13b9065062a54d62338bbb2a632bc4588889b16255206629876d290253f6a909636a90311dc37b87db0fba519485f8b5716a6223c57e5465801e0ef40355461902e42fa9f9d5cf1e3617a473d537388ee1bda9a9c4752be257642c45049a0922d545a9889b15f94cfe99c8d7ea62f4c5c59d8b3d112e2ce299dc1ef16794ce620f8f1b088e3c3298bd31716aa228c5ac5317913a22645a952dd837635e46be84431af54b1e40b9263a17e2d5c4478b52a47b11dc00d82a6a17f42fc44988a516b5488e9118893113e2d72911cb5711122d528a0c04f146d42fe581888b15fd42160278a3aa0934124580889715fd4126452889f16b141064528b3aa06b4e5440b92e6a0370e0cae15009a012147c2838b2ea0132c442848b06a00b2c447f5850924ee2c1a7f5ca2b0a462c4260ec00f002a30747f580669ffb0ac45524ffb997e29ac0e88a629ff33ed44c990be9f5b19cc33b8a909f5309343334f9b85f20bd458786b5151d3a8e31890d299870ebc0354cc196862a2c3468b4498a7314c7924cbf838e071457b4cbb88ee11bc65ac7df06ba0d843ee82db0e59314e652818b18a53296007806a993f0bdc54d4c8d88ee4502642c01b001e4dca640c1ff18db096c46e4c5388fa3cea61dcb0909fe145c60ccb07263628aa607c7ad0fd52f9658c8b211797108420f85230a1228b493b8b16973b1f1431a4a07940e2cbc2828a38940f140c28e8a2e9403122c2b2946493e303941bc8511209e1fba4e8c34f2109263e01f9480931716fc2dd852909ed04f61ab8349027925e63e58a9e87430e8493149698b1203442c6403180620cdc0bd8a0686530ca405592e692b317f446081f30aa525163a88eec9253590480e8722924f1f7c3ed89ee922f158c97349158aca4b9a432d4e90f7335ec3c0c4551e311dee7758c491bb918463ed854e88170d64332905687a31dec432433d891a0b54020432f86e2263c063430f86de5602069c89d01a50c1e1c1831521210b8634390048567410c093428da036049a144c7bf0c69) (ReplayFast.packedGroup 6 0x34b455551f9aa4258b45578d2d85d6342a448c1c1034a0544629801508de2244624877b010234b47f68b59114e223c59e909916b93fb662983b11136222484c8b5a9a5b314c5808aff11062264581909915ed312623b86b90d661bca3bdc77b1a5a31241618ec09a5b371c15d8dca92db3b8c76582b91ba907060d281c128ca101a448c47708de1d7c39387e58d3a1bca203c4770dee1abcad741e788ee3fb20e0c01b001e079c0e095210de229e45458233077629f410f83dd99fa58b20e0c407152a0f740a88c5308ee006c00a846f151e224454481c107ca0f9c1f191ef14f6020415487030ef5101e0f38151001e1f74b168d0724ca33fca378cfb055629e21eec1e703e30d441a4962c83cf0694018815118a6108c20f8a9303ce1d7c3f28a911106226454a8a8907d221e443e9099101e208c2c985a714b629fc543831f01ce07c41a68367070a0dec3338a1f14fa2a34288924913e625f41ee840714f60a4c16e41f1a12206f40f8892d14811f960d28c5302a2079c39cc4770d561be20f3ca93151e225c442889d15222a54544838703f241420d2cc53034a079c0b287e507ee0e1c1c18307860e1ce454947e598a64124afb8a8f1502227c5494307951e0e0c57e41e7806234ac697962d03ce56bc18390652c9d0c1e629803102a23b9c0d287e52b5e0d9c1a68d2b08461084b28837d07120c1c4b68aff159a1ea4441889916062bdc1e19019201e208c2d387cb2cae2bd4579804d0a0659724b6c3ff076239fc0f783ca8fcb2a4c580838b06fa0ffc5ac8e7f114e4cec1e543b19136228459d43079472226c51442438e361dda0f3c1a507060e1c5488c5302ca2a4c4418a9506f600c40a88ee70036003cad78a79045e3acc9ce82ab2a96307476741a5806234ac697962d08ee069437b41c182a21f920d2c1c10062054439781a52cb6090c18381e70e3650dc124828f01120ec20f3c3f7083e3c4477381e71bb200e460e8ecf286646048fc830283cf005423781e70101090e0d2965b00620544773896d0e36090c73f8d2d25c62b1c1758aaca5c70694b2d896d0e3600c40a88ee7048639fc6968c53114230749718dd92866595483295aea5c70054237841f01124b8cb308bbb161134b60188151083e2ad460e94331bb20224b308bbb15e1307623b931484873c7c696841f1e22314c1ff85e91602590c55a8af7048659845788bbb0886109c02f8f2b15ea28a429485330b4e57445798aff2032298c3d9837912f62b8a4b6c031034a596c78f81c102a23b9c6958d2f18a6005400c89c3286e092414783b101120b5c73f83ff0bd22c0c5808af71106017c031807d15fe307429980fc876334ac697847708ea1084ad792e7104e0e7c1d182da834b00c46958d2f18a62a4c0d29651100e1efcb1941a587620704018815118a6596c0d2871b152a221c0fc8a88834b34ac69784770036005453d8257034a376415194328763070401881511dce314c00a846f1cfe0ffc540841d212257041f39379138629ec04094808383108c20f90750cca0d340b28a930382314c54783b10e73225c54841c1883e05940188d2b1a5e314c4b690252c65059601880c39a5634bcb16403182a219a40b28739018600c437881c10fd3108c00d800f083e2d345a28aab0cc241d438b8a9104662b1410d82e91d3d070639c80312a42059433481510fd21a1c0e087dd2c59599e389866083831bc4a908c532cce223cb2181c1151a59a44e18776acd30e0c00d800f077608dca1b56678846107c5a890751529590e211841f15f641d454047e98de254845a081c18fbe58b2018c0c30e720594334815118a6108c20f966703821984332871300621fa43438b4711062d223f4c359069a314c5ac8b5b1112221c57f8b3b0fcb07e420e46898d121a445a240318e72107c334842302a2059406196670382198438987170cca096462987e516b22b145ad8aab05d2222476e8edf15fe11140188b108fcb107c334842302a2059439c80c32cce070433087170cca1c4c12c872f18a61a44b2f84670062595462282e91dbe1f942e0841f1dba124c4d0899324da1f9e0418dca8fcb519c6338b5d11422c0a018c41f08ce118c1ac834d06be11d4211842108de107409881f903ce07b42dd858d09f6154c3e584cd006218ea0e0c66918a6107c5a69581169e1fa43f387e50d0e1a44441889916822c345a88b372c860fa42a484670a7a14c451a804d163a2cac0fc81c1083a02e41bd8ad8accf030c39c81650cd20544629896d169a56045a78a8d110622641c18b51166e07e4848496d8846107c4b68660accb108c20f8b4120ea2a2a4b6c423083e41d43898a911526220c54a40c38cd211dc211841f01861994812834d20c61be2406ca9311122a52061c7db2a4258b4334902302ca2b64629800f0032107c5a787b501862d44444888715f62cdc40693012be6151c29984fd146a036c58e8b0d16560db405c8e0f089a0702061c165169e1ce4334815108ee030c57d94dd0df1030e8118ad90f6a314c00784210032107c1b488a1166e4c04af98a3501b62c7482680b912da381c47583ff01862caca7ec5330b4e13ca81acb4d0cfe2d0239cc15118a653f439c440b88ee108c237841f08151ce662986690e7205940a88423083e2d2c83a866506aa0d341ac83b12b2240d457e841d2c5a))))) (q (q (q (ReplayFast.packedGroup 6 0xfee54d82f715fa54841748ab504b211dc00d875f190a194415383fb15f258cc10d8cfc8ca3096464282f705be194412d82ab010635ba328c41f1d5233f4755962d2b5e0d1c2238429810635921fdc42308421aac378862d15fe2c0480795da8763108c20f87171f2d03a607495af01d2054400381a507622be412c801b001e08cc54d821b1d3d0ec607481a504b2054400d800f04663a7c1dd8143a92e086410d8ad681d305446858d072c5a054468380311dce342c2109071083e3b7400381a518a603a40a18b0103821aac34b8edf15fe560422384430f5208fc81e41c19602314c210841f20922bf4812889d110a2bec57b8b03084e53f457a414388ee1bdc0a881a504b200c477383b10882107c76e847708ea003c00a8edf088e35cc03383851f7e4244a8f40e982a200c4773862f1d3e18b400381a518a6030c0748a9d04322b3c1bd9411067503a60a880311dce11dc35686f681872bc40e086b12091001e0d282590062054462983f70186050c773800701d20ec40e083472092227c3588b1287633b7c20f8edd088e110c6b984dd1dc10d1e0e090490d622c3a0e0c6ad0d5654c2074c0c32b5d001e0a881431a16341cb198c5302a2050c73883fd1a12342c682841f1dba341c0188ee7018606941b883f704b2003c21080150c5e41c474f81c10d5a1aac34b8edf2a6256042218447047e109c2148ee11ae609a41fd806727ea250c1d183a501fe381c80b8ec11c82026c012818f03fe03a400341c1806205440a18ee70c5a030c1fb81a504b2314c007801520921ac40e080671ae60d1c44f9141161d0d1e8428b128383314c06183f7209257649a993f31672227c59e414381860fdc0d2825902a2314c211800f084200541ff82f505f607040a18651068e0ec4317862d1cd2403c12d8d5f07f641245aa86b11142019caec8b3887f718b4317800f002a1ab403383c3078e0dfc064833a876333d4b19434787fe33d49118891101a1aacb1941438382069417a80c300621b7462981432446224440686b70d3e1aac1a383b116ba225459e43b19142222459f434783d20fec1ff837104b2003c00a841f07622d745898b4f14ea07d43ea823f1476019c02780e319c235ec6bc8347088644721d8c3fb06e20964007801511122c545a88b4914ee07d43eb823f0f62182c51e80670c42013c071897f19c223920a1c1c1034a0bec06183f704b2314c23b84750846003c210801500320ec4379904916aa18b435888a1201e2c3c59c8aeb03de07a40fa8a5302a629c451b80670286013c6ac43b183820694061875f0e720ec21f7c3ef20890ec662983ff05de0fdc211841f2caa3e64aa593352b02203c4118593047e1fc447683b111363fb42d38aed14e62cbc0f780e7125a2952476cb5915de2cf40f781e903ea295c53a892b14751fc645088a716b1070662981a505de030c1fb815103821fc4b2a824320911fc60e08c5307fe00c473f81a505ea0bbc0619373155a2284811815111da1fc41218ab091db4c041c68abd100e1e3caa547f1a046069412c8031001e00543f8935d2be6019c5848a31009e360a3f8c03102a2003c00c80db1c321fc458c80b914611fc63f8824315711fc605c80bb03de286a0e0c03118a6069417a80c3001e0064448880d20462ab4450888915c22cfcaf9930101b62c948378a3c818700c406181a502a21fc40e04891911e2aba3f8c32307ee096423b801b08de0ed4b1682a70fbe0d741b087dd1a1643ec17a82dd21f907060d2825902a2314c0e081e7011e1944b168d0707fe33d2328cd0b07fe33da0f3c1e72c5a342c672825b19f9137600780152021101e3e384c4867f140c59341e79a0e540467141c18036003c3178234834b101c8fc8407112211dc0e081a524861bd20d2c1c103ce101c44881a500621b746298423083e0cfca90875f1f2e13745488b4d0d762c44b16841f0fc2344c2138b2e89bb10841ba888f152a2d245578b510d761eac3058b150c4227544bf88ed13ea3e3c26e87f115c228f427e851913ba2c9219fc4770de907060f384070382314c3789263080e069421087dd102e548483841e7880e22440e081a500620544629847708422a040f38a9b067e1f7492188170dea18bc8388d0319f50cfe57f86dd0846108420f90bf16062bf444686f10d7641dc57b8af915e22bec3d5860b0c4227344bf89d713ea0cfc26e8a2924ee2bd4213850d1e1513761bc8bac867f1eac27e87f1067e0de43288a29084e14d457a4407834a101c26e480d96b622245ac44dd912207040d280310dba314c211841f15022a4cb28880d113e22847cc8a8f15122a343af86b72a961aac84c933515061e3c5458a5b0b26169caec87b10c162a1c50f8621084e039c28789cd20061372448c1c1034a0544629801508de22445408a7b183a34b4549880d113e22845478a890ebe426467f4d2d98a605440d281c11122307469691f98fb657b2696ca7b1502005423796511522229c44788a515122a545478fa50ebe33fe040877a912330740e081a518a6224455a8cff1892595267fcc5319fe47e45644cff9126223c56186b9158922460e081a502a2314c23b846f112247e469687db0d7258b43948d0719fe0aec69b4d2d8846107c85f8d2d15fa2c0ca90875f20ee58b457d87051a7147e63ee95ec9a5b47e444795212c5a) (ReplayFast.packedGroup 6 0x3ad410f8aa88487079c00383bf0036003c3de8381046e216440b8aaf15c2090c5a483d98dc20f621c0c4230c6a18f435993a084871ef40038859102e2abc00d8423001e2d5c169905b24b618f43748b4883e3314c0bf93f283cf00c40038c53148e079c0f88a550486228444a8a5714b21ef440b88588487090c52281f114aa293ca998019001e0e04af580d721ae57ba121ca4f03e229540f38007001e108400c832b0486286c06a841314ae1ef42668a4b017252a470d4413865607c452a81e70062291c0038c5308461084414889f1112294c52c83c505a6403c41687c11c2a02e4525424383e229540f38031148e001c629801b001e4c047e095d914ae1efc44f8a5305a61ae4416823514a23aba0f8c1e70062291c0038c530036003c00a801906ea226c453888f114a295c5278a5914a6492c7d2881720ba1f1c3e48a3f2b56292c522901f143607c430186070b26169c2a48a4d1492039c34289b083e307d452741e78062291c62984230842079c1218a55111e29643ee81f0848700c452381e70fb6108c21081f1aa42210a0f3cc5308ea003c21080190b1a295c2c7889b14aa14fcaf8917d0f82035426541158172386a018c1f1022a00c400381e704860c4c5548a8f11221d1456d821929323ad2121d465001e2edc34f81e7022a00c40038c5308ee006c35184130e96440c1218ec7055e3aac3a2c27927411ce623b846f0e670f94a394413800e079c62986a30036443476881150d3e090c652830d08260a541d78aed112e2bba34fc69f001e32e2377c30d0e511a7e65287db0062001c629847708ea54849f9869f0c0e180c3fc90d3075e209c43986a38d461d2c3998f228d473c8439f8f4a8d3f079c003847700362cf41d782a715462b9c3718ed1052a0c3455e440b8dc64c421ecc21f1d690eee36f8aa4863b020c6a743079ce239040ae8e0683cf04540038c5308ee108c00d801508de107c0f3841d06b20f941f483e705461ca4040877b0cce2b0c5648ac10dfe3bac3a68f4a83cf003ca328cb903cd090e1218aac83cf314c1fb8115070e0e0c183931706f600c433480070c0e13f418e900d04860bdc0f38ada84872aac44b8aa883cf40e417b8b52822b00c4334800718a611dc23a801b001e11bc16981f103ce0c640358cb9077a0ebc1dc82a704860d441a6834b06ce0e0c351811505ba0b6c38d808300fa2234303860309fa16fc298965f267e20b4549831d955a2b7c81c8b58822b001c169952118a611dc007801508de0454303831d0eea180c9f880810b5a1cb48d386a12cbe194499f8143105a2a4a08ac66918a64fcc5518a89157a2b5408a8b3c863b548400780150c0e4fc404b424386322744a908c5308ee11d4210846f083e5704848841d111a209c1ae83e721a61dd430191a713161f420f3c1f1070e5704018869f000e0c6482889c30ee903a6211841f2ccd00c60038c5308ee006c00a846f006207c465283bd075e0ee415382432a9e079c1c1841d2b861de41f3840b01d1079e003954f18a605449d0831d0ef2079a18ec2d31dd23ad412e8a8e848711dc00d82a706320c4c18681512742079c7688eb5028629e453f829514f5079e3a28aa9034b2d0c3738b5482cb564466041518846006c00781410c6a0ce411740e999fe2b0a018c00725f63d12003cc5308ee054401881a504b203a412181e71a5e34ac0b2800707ca58b40f8841d070e0dec65283af0dee4e8491e871b1d663b3c15586ee83e3003caf44007848605440f88c1d0062079c6958d2f2c5a39fc0b280e9000e069412c8c5308ee108c00d800f002a11bc20f8f1f0bd20c7404083e7083a0d341bd86650e5a08bc47695af273a16b4948431d9cfe003c6ec943300d605cc0ad91bb1c9d07c601881e7048603a40d281ed011e360c86b955482cb079c0b281e702a211dc3bb86f683cf090c0a8842103ce54843af83bb0e7207c41f282df05c648f41b095af074641c20f8c73911ca0eec0f881e70ebe090c0d2803102a2314c60e877b15622b1c562831d06d61ebc441889915922af41f488792826169c84c88231576297c55980e707b224ac3ea841c92571f4c211841f069a0e143338a231582144411f89708e73090c0078cc304860eec23b815103ce54843af81f111ca598c91e8c53034a03a449586f908ee11d4210801508de1ce420e8351069a41c416e882721320202495c75f001e22341f49091069a0b744768cb927e523b655e82e915452236476888d167e220c59e488d911a22645ae48ed96b22d6c4438b3a91cb090c448c00f176d1f5616f877b158e2b1444c81f915791ce623b847508420d741f483e3104e41c2377caad1556220c5574651883e3aa475584471ac90eee0f395210486069412c847508de1bc464283bb028633f475586ef07bb11f475741f1aa421f6cb1681e704865374ad741e788ee1bdc0d28259190a079c0f88243077603a40d2865115522b6c10c8cfb07b9194662982f705e22aac54b88a32b8607e455141e788ee1bd40d28259190a090c0a8800f002a11bc20f90250d621ce432890571f7e019c0f3473984861f6c1dd81a515522b6c10c8cfb2c5919463ed80e918a61d0469b962c87f700542378cff1569090e0748007034a0964018815118a62a6c17482f7156a2bf4a9083fb1a5e58b4ad78b012c9e2bfc44182431605)) (q (ReplayFast.packedGroup 6 0x592a476c3df2add23961098774914311e4852441387d2104a1c0c7bf0701224e27e8c3a912313f45f2488d8a2a2f2a1d0c6d107411df6367877c910f060c90448858d1a260a439c36d2099185644395ac83bb14ac0ee41f786f207da128c2510c2921662f6948e90870c24aa3482d890a582a162c2c522cd20361429434816324f405847458aba4e6a374d471220d1b960b191948d5f17bc84140bd804202f20e9c15d03a51aae9d593c88d4f11e49dd46a38846107cab9469f883e152430bc06108c9087e20f84628287050c5458a7d043e29e22c1c19b1c690a2621080d10b060a222d3c3ad260d104e23b847506ba0f8cae3426b884209aa1ebc421083e169c29884f2868f108c20f8b0d20ee2a0a0f2c3f503ca55da185c42105131f3c2664281884e2cda135c54113b9090ea9090d2800f001c0ad8ca483e3108c9c041e788461efc35586348383403c1e140c38186410459c40c39152229c5a94031883e1adc2a38462800f079c0c581e70062001c629801b001e07c40618b01077e070411782370f8a40c4832885928c22bf20e0c03101862c040038a9b077e2b348178af9043e16b2061c031000e314c0e080c302822be4a61882d05a63d1457e866b0d06590a061cc53000e07041a3830b0062030c34f8af904862a0410d8a9a84871ae435386bd15fa2bec578889d110a109c57b8b0304d62bd2061cc53000e070418588290062412416980c30d5e1b9457c40c38062314c57f889915ee220c581800710524124169828115f2030c34b824315f50a063738a9a8487110401880070842107c32084270d8a2bd430b90688383314c003830b105200c4211801b001e108420f81c115fe41243e988830f5222641698b0315ee20b41218669051208ccae780c30c621a5c1bb900f15f62b8c11f842715ea169cae8828114c625ec51442898d7609fc99f8af08487314c003882900624124169882d15fe220c5818f3501d22bec33d96510e8a1de20e0c0070846070412182890382090c811801b001e08da121c01b001e1aac35c82328383314c003830b105200c42108afd113a221457b8b0304d62bd40e08339066e2a6c26686e315e615e479b41c18062006c00781c12c8a08da0e0cc530036003c0e080c315e21af411a41c18036003c0e08427046a1a9c57d41f183ce090c0f843479d6a20b47574315884e2d2a185c41f1e2620b4786426b8842107ca7e424398a6228444f800708ee006c121826b0d3e0c2c1c5831505a61ae441694371d5e51ac1518aa5055e3b2a18ac69f15522d0c35186e708262b6a185c0070d3e0c2c5478aa916861b9c10d8eb48617001c34f8c5305a620b4757830b0d461b9c0a18a8a86173abc00382d30d3e005453c8aa51546050ca3595332bde45f49fa86b7144235fc0278a9c84d7314c44d88290062001c23b801b20922aac40682d30dd220b41518ecb055e3aba121cc53000e228444d889f105200c400d800f048608cc0a8834704d6573c8248aab05ea0b4c806882d01224cfa135c01b001e08bc00a841f24b645f48128a8f16722d2ca998533146e2e7c596804f200d090e6298007113e006c007824320ca08dc811905904f22aa45a1900d0dce0ffc0bf8e808487314c44d88290062001c8248aab101a0b4c18586e704d62d1417586af062a40320f8c1e70062001c629801b001e07c41eb83bf0486210c11b87c520624b1c42c484388ee001c00d83b7054e314c0bf818502e61fc455588a7111e22945518aaf1552492c3018607062e1de43e385a7261a1aec2aa47f1883e16b41f78f131da23a047288e1b055607fc0128ee9225a1f560438dda87df0abc23f8ec684870f5c0f3800700360efc0f88c53001e08bc81783ef0faa006c007822f14fa090c54547d5828616b6757847d1d550fbe5558a9914f22a941ba888f114a1ebc0a18687155e2aa4196924312d62a5c4a4961e87af07c40f385ad18a62d644478b5d0062412423b801b155a0f5c185826b05460bac3a28ec1052a2bbc0b983ee8e8b107c13c82772a690c2e23b801b07e61c6caa5830b10461006153918487af2ab41098c5316b2223c5ae87dd06ea1f4c01890492a421fc459e80070846006c0078421152608cc11782f50f9a18d4869900f0cd21a5c4078aef2b020c7c1e7823f04ca250c4a3897d202e26341cc83d7080259540c7871b213229d22d6cc5316b2223c5ae80070062412416987f1167a11dc00d8aad0dd209ac15182eb03de180c30385ad14ea1d1418b809115261dd47348651038a54c42a48a3a8eeb108c10c821b15be56dc5a347459d820abc74f46e9800e1c6c18887748d3f108c37441f183e2001c00d800f155a1a7c3a28b47046e08cc81186b904f22d543a5c2f90dc23ba23a2c213155a314c211801b001e108420f964520ca40943df86690d562a4c1178b4f24462d541b882f5047e45f43eb900f115209945778b3d12860c7c1e795d90a66405c51d80e516611a7e0f3800708461a8c34f86e98f7e18f2351c1852bdd1a7e0f88b47155a001c56f8243843e1ba475a41f183ce001c629801b001e10843de83bf03e20e0411b824311261a7c5a18ad7166a2a9482d8fc1151628cc0c28219099a37f405c8b1a8d3f224c1df869f15b62a6437482d28d3f224c1df801b001e1ef41c0823708261ba4554905b14f2050ca53441385a6) (q (ReplayFast.packedGroup 6 0x2d4c3718aaa912b41d45a545eb88ea17aa445c7a906ea55c43f642b38f520dd415987ec8c2b1f3423b84230dee571431a82290d8d17ae3e595c88813095c09a43d1883e293492a8a1c867f1f144ab41cf95e22c242f58b11114e314c1ba801b001e005400c88d507a2073c0e895a914560efc1db8acf067e2b9482189ce87a32c541ea8b091622229c62983752a42108c210840907a21f8441e43d19312422c4c689f716222c1c804859507a21fba2f5caf10b56185458a45ab9162001a26cc01b001e005400c81bd039e0724ad48a65019603b4830903515050b865888af11612229c62988ad16261ea423a801b001e108400a8019083e28ac7f581d1169227f44e482e1160a16242ac8571207e17ac74895a90b26077c4fc8a650b2e2c1a170cb091fd62c4457888a718a622b458987a914562d244ff902d13f625240e8837508461084918922f080a299455b83cf12c62b94421900f0f960b82088d52115e22c242118b15112a0f546298615162223541ba84d914563fac35c81d10f8e1014088898d278227dcb1787f3169219a43d58635161513665848b15112a314c23a84230036003c210801508de006420f84d9160a3e2c92a95a90b6a2c1c0e78595246a299441e81e119f113661ba83d5112a006c0078015003248dc91689f313fe56a4845902d247e072453283b715ca16ac9928ab70b26494a088cb15161210845f284cb160e02bc2ca80e509b2044235cca2b16222c545848b050ab242745f289f3160e400c2ca80e52475185644a8c53117a2c4c30a8a19205a28444ca88110036003c00a80191f562c1435c9241037a073c0e481d12b5229945158545071a03b484746b986e20dcc5418a2b0d7221ba30ad3330c2a164c2ca886194ca2eb458343418846107c37e86ff1f2e2c320cec4230842107c1a7834d09f621b433340cf96221ea4003888120122c1c2ca8861142627dc4da819d0fd64af45a4834119762b3c51592932642033c58248619022001c4408a51208e218455b8a650dfa210a3f1cb11161e2c544458c53209a1f8c57888c716261ea440887ed13ea265482247e396222c3c58a888b18a641341fb88d30fc627fc81683d51116100c17c8a9ca09b108c20f86690ce641d458650498f9a08a4ae5504787c2166c998475d8dc60bdc3ae5045906241063718a9c8fc71fb43f987ad09fa2b44582434387ee22043f18b0f10520b3c66088d313fe40b41a18ae510463384567812115390b865888a8316161a1c00d800f04662a7410d82e11d662adc1d886c49f0309641a384fd1102233c46188b715e22c4c58a83750f5220441ea87ef13e627fc845902d2666218c52886fd156e210c532859b160e14d47c08a2aa07340ec5289039156d40ee00388810f52108c2108a11142626544fb87ef0a062c143e584c51fe215bc36e882ea0730f5440880071102108420f933310c6164c37e84f310862c1c2cd8a64a06b0bd454e503188421f2caf04c198dba3fc2281c5030a3a3062817c6f10d5a18d2354c423083e1aa2812c3230f921e92568c581080d228e3fe8466867f3e2c19f92bd0fde1eb456840c381862bdc57f88a315f90cfe27e833e8a2b13f428b833f91224c6c28a833ea03f2bd42ca8b02880f10842034f8b81963dde3e38f769ef31f1c4ab4f778842161c2664f078846107c683866093073c1c4c18b569e0f1c0c3828b4a9e0b3c1477c8f791eed3c167c58f071e0940465a2867b1681403620f876b08c5401e46581e715f13fb62c98595175a2caa7e0d6531dcd3efe548866d15153ea621087cf09893e9659186df163d3e3e23b86f702a13b0e7d68a8d16961a345a64d2d9a12087456d86df15bd342654986df151d341e23b800f002a11bc00c841f2c8253143914d058d6224aa681c673155533fe21195b699eb11dc21183bb04521f34ae24ce18846108419194e2979728a45668aff15ea2f2c5794cc18fb61f744694c1d8e863072642cb53165a28dc56d8bcb163d30ee61d8b5318762d2c3368b42987740d4335867316893076ac58ee88d671acc51f477f8efe0b0415d8dc88eff1dfc6e64aeb8846107c7d4477f85863b0a354c24d0d52199226cc0e51226246c80189ff09b21dfc5a4488d911a2c442878b2e911b14442928b068a470d3c1af828e8a2f2244291851d0a2e2cea291c4fd1462223451c45058a4628bc2828a2c8a47148c282850b1631148e5938517162d14262848aeb164e148c5974509946228e42848a2e97cb11d4210846f083e13cc27b80f90b752f2e05c89f0975b108420f80f909f52d261bc87ee95df0de41b98afe95db1ed43d48adc95d714442858b3a8a0b141427f8a3095af107cadc4ad585be0fac8c64ac19e8e3c542228f2294eb32ecb328b0d0d0a2d32528c70524a129360038421083e03e427b84fb0be64f8a3d1d2811e1101962a680650f4528fe23b84230f7e1bdc31a43bb834a2ab41dd8aa8834b069450dc6e30dc22d1a4ebc00711022c445ea8ace93ab165c599426986ee09a24c1c70116a1251e37f8ac0818f0dc44a3898d0686031c576826984d240ec167434386e2260a063c3710686031a4e6c377059e08fc823494793ee251c1678269047e2d324c1c3cf018d25ee33480071102108c20f8f970d321bf4585956b10c525c61e7840292d7086c54e492d968619dc5a0492b8846) (ReplayFast.packedGroup 6 0x11d4237927481ab101c31190d3000e20ec35784210996160423b8423001e0064818811b00be035411495c482572234577811282371abc81884070c46434c27b80071076203c1358421099602bc2c0804d0ade11dc007801508de019c09589dd02360cbc1e2841311760d9411d964104d22d6456f8b3115260bcc3d7850d1e323cbc3a1903c84d3001c4408aed04d20bc4548836b86d620ca178c00711020bcc5ea42698846107c56e8a7d14160bcc1348f9705e22ac21e2c00708461084469900f07890cbe003847708de107cafd88b310de1a643918a0b065e2cc45ae9073169d0cbe3da832e9417107c56c8ad320e62b82197c00711020cbc419c83314164cf2197c36906d62a02135c6af0842188c2658581080e15bc003888108ea003c00a8b0f12d209aca9090d31f76203c41d806715062c4c4ee80cb159e16343da95fb11662bc458a83d5065d1abe3118407000e11dc20f91510d5e25a45a2952121a63c4c79684f7160e134c79f85ef06d91abe203800708ee45444b18623083e54847d48d130d5d3ea620395211f52001c23b915112c6188c2218d190d5d3ea6203800708ee45444b186231a3a346c357d0d310760eea27bc007084211bc20f84f309ee03e443490c68c471604203800708ee108420f87c70f961f048a886230d0a2b5c4c486c90d5e017c279896312d62234525c47f1e3125ae5258a3a92c7107c7968f1308863c82311c7c10f9e1f2c3e387a70f1a15bc0038881161e2c4c5858b45159e2c4433f91d913f627d44de94c08b0316043e587c112c5160620389d712d2548400384770842107c869858110d213cc583862322a22d147898f2d09a63cfa311c40713ae10842c0800712d25484265847708ea11bc13588b324e916064eb89692a42434c2c08f070cd2188c34c826a8c47101c4eb800710762c4c40789690ade22044b18b0b168a1a8c3d88a83105e28244c3896b0c4516064eb8b1508ee11bc5868723161e1bfc003840712d25484869883b162611dc82086f71e9509ae4b484072a42434c21084cb0b0209aa4b4cb0f08ee11bc3ef87dd25062c3458a86ff1a7109ae5888b0f0ade001c440880f10762c4c3d4882f141227dc1678a83209a25a43f691d906f22b3c1358a2a93af107c96e45818f96101c003952113ae20ec2c08f7921a62c245f290091a39275e5879041162525a6057847512d2275a4b1c407083e258c7d48891177634bc5a24fa992c6101c20f86bf0fbe4b745a2c00716162c3c36f8b130f8e20ec1214963880e001c23b91510842107c7898d851e5a112c5888b0b161e19fc7a289890d5e13cca128f3e880f001c44084770842107c2038963098a131c7d486f30f8202bc5a283bb1e263614796844b16222c2c5878acf0cfe2f525a2c421098a1f0423b840712c61bcc7d4801b001e005420f906f00ce08d461786c924ee3acc7958f451a5a2d14594850d161542fe78f90b588fa3cd2837c4c708421314007801900be41bc8bc50a186124282234c0630d7a11a21abc86909ee0d5c869492d83de1802341c92d272a2d2c3418a8c948f07340e88a46a14b15c458048d991b228f284cc03925fd28361ba87ed141a4cca848cb23163e1b8c54f508f84322b62842c03925e9420e590857116b127c63d489f0a0f71f2c23b84230036003c37b95c51fe21ad4117506f801e32e40c284c6a0d3108420f85b309e50d161a28112a0bb1bcc43390708eeb2ab43ba8a92949728dc36f8a3293ab4e840a089d48ae7292c5918a570ae62cf2525d58f20f6292a528c47706321bda472c41f2c211476334800711020eec453869b0a3a239456186e3152d239652886e3155e2a7c510881111ca569a528cb57163e28dc5a5881114a22396506909c8a3b2a4c5918a3b158e2ab447287ad0a3a565a661c00f1985416e35886f2a0b31f6c23b847506461f0c86983ad104d24b64968a8aa0a3003c00c90b49123108c20f8c3b20ea059228bc421083e14544488517167613fc93b8b2e973b108c5ce50478d7a3fa27f6cfed166d2ad687e8ab5151e0be4540504580c60c4c147501188461ac431a4325864a20747f548a3883e228c2324671a0221a1c3388b4ca05f1f148174a4394a629041788a42a0870d5c27d46bb8d765982817c423205d2b4629e8ad0956b0bd41748ab4a07f2bfc17a8a90a06b107c231846500c61b02812c41f012a51a27f5c7db0f7a434a782c097157f05fc0354a25884651121b6c47508de21a42da40f781ee0db45708ad9144a1c148158ab1108629821b6c7b52baa282c41840f7959a28a43da836d01ee20c2340cac3157e1a047824fab8ed61bda7c5c3170ee21dbc0a84e9182e601aa67ccaff15022b3408f8a9a9977003c00c85fd11aa07cc0f6855901aa17aa64fc47708ea108c21087cb099a1e949e385f7104e0ebc46a4c5385f6327a53bc3530825288e2fe8096914f229c5ac45a7802a00642d393a09433108c210835706c620f24eac1431d65236651187051469030e06188d918a51a264fe80e511d6044a342c423083e19a43448cbb14ea599483a86851521273e4e78b3f13aa29da4e7c9cf14d6165453449cf8b32166c593472b852a1caa4e4ca9117aa29f24c4c6c915d61afa44ad1090d911a2e211842120490bce211841f0cd21a4433c868b112a2a3a093c2f3024d258e210942c914f)))) (q (q (ReplayFast.packedGroup 6 0x2ce2065c41f0052035400384c11e121ff4688826921a6042c0658557033a21a4468962f10763d6a0cec41f1cea11d400c8bad1e1e174c53581931c8a0e940ac40cb8052107c0858e751a2209a486980d5000e13047849255019606741b68aeb1e2a3c3c2e98b39166e1d0c3808edd06122af2085c0d5000e13043fe841f00523444134810b03e604a418a88da8217107c0148d1104d2035400384c10ffa108c2108557068a20f4085434581aa001c26087fd0aae107c0148d1104d21374142862309960c541a244c1883e00a4688826901aa108c00780151e220bcc2de84c11e122eec73a80e3026202543e080671dba434c83a8755065e2d2c7f8866f168516f620f80291e22344413480d5084614fc34287cb1fe20cbc86944c1883e00a478882f31a2209a406a80071e12038c3e0852d21a60cbc1b68f131e1e1d1c2e98b3881c72d4c2488b3a805309a406a800708ea108c2108019083e00a42a2854124aa038c5dd8131025a017ca90831511b6234442d85bd0f1e0db41e28823099a198426082f113de056478f8e7f1c323cf47278491137d16f613480d50052107c0718bbb2a4204b418a854508ee434c3e586f30d0a17aa071c02901c65484065c0d50a8a1b243e58541083e4954134800708ee108c00d800f21a60db40ce86e906be0d341ac914d2b66032c0968315045e5712260d45503c5032e0f9813701963292071c02904d2001c210805f0b7a51fc06a80290a82017c2de841f24aa1514134868901c626240ce90d30f8e0eea0cec0070846108441e83c481c7108c3e5863d0d3a434c13c82f1080e562a014c0d5000e006c007841f0052038c5dd87fd0aae13043e387cb0f9e236c46889890d7e1b2432c819d062608dc14346899b0a111c79044c18052038c2de80d5000e107c5dd87fd0aae09a4869810b2c5e20ec99f949d0052038c00382690b7a434c06a841f17761ff42ab810b107611f499f410b84d216f486980d5000e107c5dd87fd0846108446d88d1098229dc80788691ec2042c36345bd883e53e468a410b8626001c23b801b002a11bc5d682a7230a020420b809681c700a413480d5000e108c0078421002a019c08585bd250a2e7c14280e30c4618f4a90947e8c47035400387fd08de09a423a8421083e262435f84c10c4613ec9fe886d13160f9ca908fa28c47286400344c1800e108420f83c521e2410c86940e381aa042c25e84c101c516f622284770b7a1f1c3e586f30bd70eec7a245bd888a34ac003842321a60cbc7f88f4507763de441d8d071e6a3d1c39a8b390bbe023c73f45819cfe13de2e98f3c865f001c23b84f6821709a406a800708ee108c68a832f0982434c08584cb1fe213de41c86f6899709a406a84c1002a001c211842128a651fc31e4407800e11dc23788670e461a74683410b9a2a09a40038423084220f408543c5800e219c8708d06865f09a419780d4868b001c2f586b319450cbe68a831508ee108c2108015065e1f2c266931d2b8a2e7c7f8432f9a2a0c54085c4770de6042a18ac00708421f1c266812b9076434a014c0d5000e11dc21085f7005213343e387cb0de6038c085c3bb1e41038e21084cd0f8e1f2c23b86f3293d00ee23f8d848053035400385fd2a4217dc2f985290a7e09a427e888108ee11bc26090d301c63c6c78e83c50dfa219c3948d070cd200a401d810b147228dc50f8a2f147a0ddc3f9859b13f604ac50e410b9af639dc0038881009e042c5478a91150e2a543f9859b13f6296c095c9e900fa1d6c1738096807711dc237800710ce341c391869d0efa5272014c00701aa17f4a9082690982434c4338d070cd211dc23787232c821ca437e880f015e17cc294853f09fa005402680290b7a116418a83090d3a0cbc4cf83450076246c44a873902550f1600380d50be6038c78e80af0a5214fc27e8881002a101c026802915d60f145978a2f05e60de43f9899d08b10f160038881084e135c5a68a3505e60f12203c0d5000e038c2fb8f1b2a4209a4210841f17761204a3f8f2081c7035400385f7088e038ca6843c586f2413c3f940e381aa001c2fe952104d2130486980af0be614a429f84fd0846108400a846f083e00a40719075049a2bac2de869d050627ac43383452b761ce41b5c83d11a50d1600a801906b603f403e82db036605b48b1403b802a035400385fd2a4209a426090d3101e17dc2f985290a7e13f44408421147228dc5198a3d180a27cc8458863079a0f6c01d8a2700fa0e940d9432f81c20394073879714390c560038881165e28bc59983790fe627cc4fe908b11d60d1443140e3888a111c003888108ee11bc1788315165e28bc59583790fe627cc4fe908b11d6044c07080e314d2556c40780071102210c55d95a70e022ccc7a3886b22110c562228447000e22042138b4d146a0de434487f284d3035423b8421002a11bc20f87e10fbe1e34689928312d234e413484cd1a32111c2228ce51a5e00a41418d0b0e860bc618a8b2c84d733942238d1884d31f743ed80d5000e17dc42788d081ab107c135811b01aa344c68c84431a39046e20f90871a29035635784210c46132c0578581080e15bc0038881001e0054869880f107613dc08d80d516aa2cb41348067151e277456d87b506d509a65aa804d000e2204359805f16a627c451b411b880e188c21084cb08ee) (ReplayFast.packedGroup 6 0x38e01480cb033a54841a2800708ea010c3fe80e311a2108420f854f13f221a486987a70ab203c446d886d0b6656cc33484fd0846017ca8581ca81c7038c59d90831e35072e23780150102001c440847700361fac4fa8995082a330c154877b15722af45598ac7188e2ac20cec7e10c21037e4c180df158505ee20f8ac081bf260c4a38ac881ab107c00387fd177614ec02f86831e3e3c447a28f470e6a0bc2065c0290842107c5828b0f12d2032c06a8b1103961eb406f8b090a2a5484869817b0a9e06744fc8957103a164c58a959d15c905ee5848b0508ea09a206fc029160a035458887ad161e072c0658969000e220423b8423084211bc20f817b0a06346c78587eb21a627cc4fa89ff101e422c4ca902d056a2c4c1a18ae5201e2c54ad38ab706823cbc92380df07c2374c03e8a6486872c4c4078007110211dc23a8391104e22ec4338af11e5e0dd4adf8970856b25a40bd80d5162200a458285031a360d120bdc029160a035458887ad161e072c0658969000e220427e87eb2a4227cc869908b101e05ec4ab881d162a2b94ad383db156e0d04431417b96262c3c06a81cb000e17dc85f817b08162a720bdc9692a42045e003842128fd0356003817b0ffa03540ce8a3f022d0356587817b2a42001c3fe80cb12d258bc4ab8b9d162a341c7838b0b161a035437f8f46833b2c240658969161e54848698029160a001c23a8b13008615c40ce8f1a82f7032c4b48029160a11d40bd8b0911265484869826984d2205c5898589051315c479342699612001c58a8be5160e0db42ca8f2882f72c3c0038881119a22cc45f8af1162a2c4c1ea81171f762a0c17d817b161a1bfc33b9247142a41049a2417b8d323c1a08bc007117e2c4c4598b151022233457883d5161e11dc23786f316161b7c06a8f45022e1a8c54182fb12f62adc39487031e95045e58a8b0f08ee11bc58687230dfe3d2a06acb0f0cd20352065cb0f00522c1400384770f2a1e3c06587f50fee3fac3df8b130de62c2c08b86df11263d1445980d58cd63c1c58640cb80522c1458880cb09fa140a065cb0f03962c443d380071102032c3f5836f01aa2b3c3e487cd022d032e58781cb16221e3c3d3896900522c1400388810fde27d406a8f2b02f62c4c08b8ce10c5a2b3c79687851056032a08bcb13161e11dc3798b0b0dbe3cb206ac9f520a627ec4de8b0f03961e9c0148b05001e006406a80af09661e2424b8b0704d22c4c08b8b090a6a036c3e68b0b0dbe1882134c1cb0f4e1f1458582690c410356587896902f60352134c6e11539035658781cb00522c1400384751626010c06a85791c29072e588904d056905ee3c78795000e006c00787c52c5e1a2c5858acf153a08dc1ec40d5800e00a458989f5132a1e9c5878b0511021e142b8857b161229242f985fd01aa1f34585934d07662b9206acb1300522c142b88b0913f627a45888b0f000e22043e88acf017228ac0658813102220ac5728b151176452c57886fd06861d6454182e7136d032e0038881208255e2014c0071102035427e8029161e032c3d387c70fee1f2c3e78b1316222c2c567836f0fde1b7c33f89fb13ea26f44ca86210f0620c2065c02901aa548413484fd000e108486980cb0ade1334057817b0a7e14a42f9854116222c1c51581cb074a11f478e41cb86f2001c44084230842205c45d900f16262bc457287a9079e1fbc0e589f51492259c144933d159d0e9601480d502f61504515853f16220de42948b07000e17f41348b0f2a42434c40784fd1102003c00a8b150fc6166c0338a8314ca4d1c4f9908b2b4e2adc1a0807d10c6025c1ea830d15e105ee1348029161e0354a9090d3161205ec7bc881d162a2b941d284051e3a16542cc8860880b13f400388810b260db4992852d0a5e284c5888a2b13ee10121d2c02904d22c3c06a952121a605ec40e8ae51ef22c54003962f1612032c27e88810bbe17149928a1313ee0e941b6852d0a5e2c44515840586f24d1c3f9904d15050e960038e7d1e7e1d1c3a78f3d1dca1ff420d80c282f700a45848269161e0354a9090d30196001c58983c50aee29241d2817b0bbe171473e8f4103da1cec8a78f3c82f7035413480292a42434c1d28421019615bc2668b09162615dc5248f1d0b9205ec73b43a5800e0db44349416819700a413480d509fa001c44087a1101e032c29f85f70a822c4478d8a2b068a2c4c3d48b4913ea265423f882e868b001c21184211079032e3d080cb00522c3c13480d5000e11dc23783451e360674b178f791e6e1d1c39a874f1e6a3ce477180df13d60b2c6ea419d800e0f1479c873b0e861cd479a8ee3033a3cda1a2c0291612032c58780d5000e22042118421083e12fc41d83c5068a1ff42a2852d0cc228ac583836d161a1f6407283a5162a22d48078af115ca0dcc0e8831f079e10144c689110c9e192c7a343a58b2a1bfc7a0434580522c4c23a95c901aa13f400388810846108458888db11a20ee48078acf15ca4d3c8d292bc819700a4587826901aa001c20f8d1121a6032c78685f710763c241e28f150e761d0c39a8f111dba3c4c0cec7fd14a2236a065c41f294100a606a8007083e00a478480cb0bee042e23e8f0c8197107c01480d5000e130478487fd08ee032c3e387cb097a236c37989890d923c3478990f106263c3c76e85c50e9e)) (q (ReplayFast.packedGroup 6 0x39fc79e805f025a38644df8e4f01be11d400c815302b211dc1d986f713a9037e04580d50052155420f80cb1776048c00380950bfa03742f983f5010606e206ec08b01aa00a42aa80df00be0374a3889271a5d037606e95210689037e06e95210196001c2118421107a107c1358d1281bb022c06a80290aaa548400380950bfa032c23b84750036003c20f88d301be2eec140831301ba4184986836321ae0ebc1dc88271d4608da06ec00f0032047406e4281883e022c06580df177603540148555000e234c1c29521012a17dc2fe85f3001e0064a3886c70d920a04374835f026e0376ad9818501b90a0620f8bbb070a13f423b847508de006432c87290e720c349298365012e0474b1b8cc31396209c0ac90d30c6219443f88007110229743ba8aa1153e12d455740df81aa001c469808b00521554a9080cb001e005402f80df0cd251c436382810cb21ce49f84281811604b402f80d5000e234c1fb80ff012a17dc2fe85f30846107c7cb832f05023ce47418f411c3a3bac0e9816305e2394a197d605000d0a0606a800711a6022c09195b3025a017c1fb80ff012a17dc2fe85f304d20a0478d8e771e3a38440e981631c8e0bc60b98a428503001c440874316a62b6c5ab8b55102211fcabc42698116025400385f703f73b7c08dc47d1dc5037e20f8f071a0e3b0c0bd8f1f1e22037c178830d0e863b9a06ac08b2a420254065800708ee11d400780150032107c3ed87f70ffa20042a58533116622fc8698bbb1e0e341c413806702f6037c124884307d62462045c11b000e025404588bf116609a420f80d51e16032c23b800f002a11bc4eb80e315ae019c3518c4905061c8c178958b1e59046e0038095011622fc06a80cb0052275c0418f191ba60cbc2f7811788fa3c9a045c0d51e32035404a811b04d2107c78580cb0052001c440844513ae2b5c02f86c70d92022c58f8b53165a1eb4607849713ea414c23e84b08117107c785844515ae275c68d8d1d000e108408b8ee10116374c0fd819d0e6a258cb178a5120e20cbc43488d283f7346c68e80070cb20a0479681fb0f8a434c1a0c83b295507ee68d8d1d000e11dc23a846f065e21b485981fb11a50cbe20f8f0b007207d473c80ff0b8211d479486011fbe2612140c007084258bc528907110ce234a08bc74f022e258a08dc26901aa346c68e8095019600a40038477001e108400a828105123cac19789d700ce0a0c770811b0e861d3c457819d20ba258a197c0d51e310a26211841f0cd20bcc33a868f169a41d45484281800e220458f8b53165a28dc17987ad181e125c1bc80e513ea26c48298593096212cc2b780b7125a294a134c41f01aa0254003842109e617bc793847d1e31046e0718ad7000e11dc23787430e9e06744b187232c5e1f9206ac0cb0052108420f80d5023649dc1348b210a4a28b2134c5190a3628e208dc11b0a321404597411b9642143458b40d5812a032c014800708ee107c46688b3117e035408d826916462bcc5928b1707aa204414086a31e0e1a6454286690de62c6c17d8fa51e26110c00388810846107c476956d09f22ae2140cb2508ee11bc20f872320e62c72134c501166211dc0718ad704d21a643798b290dbe258a134cb3308ee11bc3918b2b0dfe067208dcb1f0a022cb206ac007012a22fc45980cb005211dc0078421002a11bc20f927713ae038c0338ad70d461acc62482830e46258cac5896b0a362c7a04ac0cb0052001c06a80950236145c14488ab17c9046e04a80d50196046c00384230842347441e409581aa032c0718ad7023600a4003842104d2025446885170fba3c642488b3d2afa2a8c3718962812b035406580e315ae001c3fa809481c7107c65987a2812b1f6c01480cb01aa09a423a85890236275c0038477001e108400a841f21a6038c434886709e6067404a89630de63eec033863f0d320a04144c2890a26141c58b4289964e140458c4281883e3c64785849105022c9a134c4750b122c7c59c8b550a260a2204ac41f2b161cd404a808b1e323c2478d8f1d1cee3744269908481c7032c06a811b0fb6001c46b83871016045c00388d701aa0e1c40580e30196275c02f87db12c609a434c83ba84d3108c36185a70c79067620f8f151e5e110c79140e381aa2f9423780cb13ae00a423b800f002a107c03385050d46312478c8f0b0e46258c17887351e5d03560148007033a54841a282690fee434c06a886b0826235a06ac0e30846107c014819d08de54841a2800704d21fdc86983c50cc2032c0bd8bbb08ee006c0078421002a035406f900f10d20aa415a855100ce2eb4359832f010202443bd8680856b006c00a805f081103560718423083e00a40ce9521068a001c13487f721a60f1433080cb17760ad446b80d5061a11dc23a8827001e005403383a323090ad6014819d2a420d1400382690fee434c1e2841f0196038c5dd84770846006c0078421002a403c15a813500ce0c2420042b5aa4200a40ce800704d21fdc869842301c6107c1a283c50cc2032c5dd800f002a092403380d5a6e618d406a4269883e032c0718bbb000e00a40ce9521068a10842a7855911b623444fc80f100be56cc43490d31f1e1f42071c007005211d40ce9521068a010c06587fd0a9e156446d80f1070a07cc071933f026e06142b941cb8846107c7cc82490d8d) (q (ReplayFast.packedGroup 6 0x2d42096cd2f023a54840078019161217142cb8f3514ca50e40ef80de823b107c08a8f2b09a63c4208ac02901da001a07cc4d10052001c20f8f0f1e7a1dc477280f91e52110c5849009119616ac08840f9800e107c78784d10ffa023c88c8d8103e607ac0f0844715e229245328b11246a2c22044c0cb0052001c06e80891e7a03b63b5949a81bb00a40038421083e230c46488cf0bfa07a40fa84f314d22cbc5178b3115ea22349184089819600a4210841f01ba2c2459384fb06b60d7c076949b0846107c37e8667166e001c3b5876f1f822eec0448dd905c60b0455e40ed8052001c23f82d30ed61d847a340dd80520374a4d40df88ea163418a959881bb171400384750ed63cd40c0917681ab00a4a9080070846273c3ee88b1115a155c0f593c6819700a40038e7f0ed60b4c23f8e76816f110ca12408b800e1ff4a908475009e16cc0458589012b20ec42390d2811703e400387fd2886548423b84750846003c00a905f0a5e0c544138067149a0f8c406404faa42001c211854f06da417a014c007001e108400a846f083e00a40658095011613f42f985fd0bee548406a80df01ba13443f0853509f62eb4070804f023a27ec4cd80b7010203b4096813f1abe019c0488114827f032c04584fd000e02542f985fd0bee035406f80dd09a200a429a804f023a27ec4cd846f175a005405b808101da04fc0b6c47d1e6504fe065808b000e02542f985fd0bee035406f80dd09a211bc5d68015016e020427e80290a6a013c08e89fb133603b409689f30fa6108420f84fb01c204fc68f8d7f1baa06540488a1d14be3b8c1bc82bd057e405a09fc0cb011613f400380950be617f42fb80d501be037426880290a6a013c08e89fb133611bc5d68015016e020423e80ec825b107c99c84471e1e39d4ac48dce81db3c6c73b8f1d08b256246e840b78116032c06a80df012a0374210841f000e17cc27d835f069e17dc0768309016e013499c8bbb050e3234a4e841f088e4a5205bc029011613f406580d501be025406e8535009e04744fd899b08ae02dc22c411d800e220460787f306f228b205bc0290196022c27e8007012a035406f80dd0a6a17cc0278bad110202dc51b8a2d143a1eb460789f313ea27fc8458995205a04745148375143a04b417c8a20825b0f4c0038881080504760038881118e22ec51d8a3d10220f84418873510c502de01480cb011613f400380950bfa548406a80df01ba1f8429a8421083e17cc27d80e1009e03b41848115175a22041bc87f313ea27f44ca88eb022602dc53381c515e6231c45d909116462c944089288816f02bc06580d501be013c04584fd000e22041bc87f313ea265401480950bfa548406e87e10a6a108420f85f309f603840768309022a2eb423b87ad016e02e408e812d027e298c53093210dea29b43a58a5c827f0254003808b0bfa108420f85f30196035406f80dd09f603b4184804f09fa22041bc87f313ea26545d680292a421f8429a80e1022a047409689fb137a27cc845834f08ee108c00a81c5159a4c8437a8af915361b843108f451dd23cfc34487830d7e1d0c0cb8b9f10623e64431896f16b904b60038881118e22ec0968a4514ae296467a8811106104b60038881075e0ee454c8acb15be1b8c943411d94e2294c56d81c507722bf208ac0071102107c73a8e77023a111c58f8a37027e4272076c04f0842107c0038095011617cc06580d501be037427d835f175a14d43f095210bee17f427e80290846003c00a806717761b1c36486e91f32001c211842101da0c341b540ed8dfa0d6c1a7812d012e0cf40768a7114b60bdc52e40ed825a037c003888101da28dc5168a3d143e303c1f082fb13e628a484588c7248e28ea076c0df000e22041bc87f313e6422c20f8bbb000e11dc23a84230842006441e963711a64144661882702b2434c31886510fe2001c4408aaf0eea0f84923404f800e025404585f30196035406f80dd175a14d43f095210bfa00a4007801514e628e4076811500ce2a440278d5f1b0206fc0c98a5502e6356208aca3916a62c840038477061204740df81c514aa2bfc463905107721bdc453811515b904760038477084239dc73f8e710e9e1d0c7408e832c5e1bcc203907081db022c04a80cb01aa037c06e85351472001c2f98bad14e62d4c3f0952108ee00542378081158a03b408e81c515fe22ec1898b5b0e5258dc381958b1e950476065808b000e02542fe80d50be6037c06e8bad14e614d451c846f002a0204076811d158a2d4c73f82831ce20bb4555411d883e025c1898aff038a39d4a658e7681db022c04a80cb01aa037c06e85351472001c2f98bad14e617f4007801500ce2a440278d5f1b0206546a440df85e60a245a940dd8196022c04a80070bee047499f80df01ba22ec45780d5005215542fe84230842107c0768f9903961b1c35f861507120c241438631038103b600388bb115e003c00a846f04d20b9c55a8097071201ac04080ed03ca05b409b426988ee1bdc096831b04f2194413484810d1109a623b801b05461bdc0038881083e3b1478982af114e2a6c54b82b3155904b620f8d731dbe111c76e411d81be025400380dd1176022c06a80290aaa108c20f805f0d8e3e64a368ab504d1037e003809501ba22bc42d808b01aa00a42aa85fd0be61704065841f1776) (ReplayFast.packedGroup 6 0x6459b8427164e2eb41258a6b1462064c65f81bf1c9e5234527404f807a00a4003804f011602dc0768089000e3cf479a85d30bee2c2205bc421083e13cc06581151e2202dc79540cb811200a40038f290bca2c2404ac8c3119222dc467811c8117013c01e8029000e108420f8f1d1e3e3c2478d87711dbe022c27994251e31022e01e8089000e17dc3fe8b090116017c9428a2b175a071c532408b961200f40448029000e003c2108015083e019c09184fb0a9e2c1c2ca8b1511721364578404f8052001c23e8f1f0ed6568a01ec089019603e401e8029000e013c3b582d32b42001c2f98b0908ea11bc85b9521084610842ba883d162500f604480cb01f2013c00380290ee2022c01e81fa8117032c00380290ed60b4c3b294a2809f11d423780070be642dc3fe95210116013c04a85bb0a5e067201ec12d000e03e401480cb0ed60b4c0448477003600f415681cb0546020c00385f308ea11bc6e087650ee255ec171835f027d072e7639303032f11f4765413f88ea11bc00385f3216e1ff43b28771037a22041d88dc127a604fc2dd88b910d2065c67082f519f104fe23b801b001e01f40d882df00d6053c153403d81f213f4065804d007a27ec4cd811508b100f607c8089019600f423a846f000e17cc09f81cb10e237042dd83e721f9072e07c800f002a019c091847508de001c2f990b70052032c3b28771011206f4a90847703960ec49e9863121a621a42dd807d03620ea416f413f81f20224065803d08ea11bc00385f3216e1ff427e80290ed60b4c3b295211102108c09f81cb07624f4c31e8a250f4e1f2c3f580951676420cad041cb802a03e4007806708ea11bc00385f3216e032c3fe84fd0052548415a869703be072c46290fc83bf54840038881117221a486987a70fd62a4456282ef15fd072e091847508de001c2f990b70ffa548423b841f0b6a235492a95b30fa2434c6618826827f001c3fe85f308ea108c237841f06b221c433385bb27a60f9c51288d4807b11d423780070be642dc01495210846003c210841f20ee017c142928509ce067401e85bb07ce0fc40e588d903a22a6a096c007019600a43b582d3083e4dda07cc029000e032c3b582d30b26022420f80f901aa230c46488cf0bde0474525812d1eb63c22096c443295d04760038881025903e60148007037a548423a846f0fba22e445888b710d222b4869813f0b6e03e458482e103c2017c08e8f190bbe3c9a07cc46f08ea00a400388b7117204fc2db95210fba21a486988ad116206f4007801503be3c6407c8067022e047601480070eca11d4211841f0b121f2c26186c5297a4d5207cc41f1e16001c45b87dd0eca1dc4a90872f050a09d40d6811d01f104fe210841f20d249dc7fd813f1439077e0148007116e22c4210841f03ca2cec290900924ee28e2065c029000e032c79581df116222dc56b81e083cb108420f851f0a1a1494593927714610786210841f200a2c220efc5930052001c44080d5118623244678ad7025b2c545898b1115e21ea450640cb883e02240149521000e11d4211800f002a11bc2f9812d00ce0c5c83b9097033a16ec06588c511960e0c41b89c31e8e23640e580071102077c5628ac71592204499441df9dce11dc00d82bb05463b3a0e5cb3f166e1c1455e40cb88ea11bc00385f3011204b4014800f002a019c84b819d0b76108c20f90771a5e548421081cb167e2cdc41e88d5100220dc55e89c30195072e23a846f000e17cc044812d0052003c00a8067212e06742dd9521039628a452381df0a5a29342c390be83bf001c2f98d2f005254842ac809515e622f48528f348397001c2f98d2f084610840e8883d11aa28ec2968095204e28b20cec0070be600a445c88b1115a16cc2ac8ffb07a204fe51881c9145104b60038d2f0052548409f887101d20ad415b812c832f2a245408a8d0392109c52d85b3150d04fe00385f3083e34bca90847508de16d492a90bf012b001c04a91b6825b001c2f9802908ea22b40968589217d04b669780292a42001c43880e9056a21b47a3885b0be6107c788872f08ea11bc29785b700fa42646ec40cb8e0a3d1a044c0cb011e022207cc0d51ba6067442d90988113032c044813f01f211d423780070bea42dc0149521025a065c169876b2169065e23f80f8827f001c2fa802908ea1084237841f01aa275c45c88b105c249dc959411d88ee006c15b82a30ef503e623a808908de001c06585f5216e00a4a908f1f0ed60b4c09f847508de001c2fa80291e32035445880f90b6e078428440f98052001c45888b90842107c93b811d05c1035623a846f17ca16d2044c0cb0112035478e80292a42001c07c8f1f0ed60b4c68c813fa95e04b600780192872060406f40f98842107c2798029000e11d420f8f091e32134c5938b070b8640242908f1b117a28bc06ec1eb0b190356003841f0bfa03747848f1d09a63c62044c0cb0052001c04484d101aa232445b85fd03d207d408e8a2b01f22234794411d811e275a07cca650b362c5206ac08909a2032c014800708ee006c210801508de03e408e812d0ee21d943fe91190a9e07cc0f0812901aa273c26688ad22961e3c43f83cd07e60204154877b07f62b1c55b8abd18ae2b12096c11d09a200a4211800f002a107c788812d1776109c098855700ce16ac83b89cf1fda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b7c4fd89f50dc627a44ca875d08fa20d206fc00711022d4c08f8ada8113108c007879528de18f2027c04f0112033e01486bb0d5a0542044c029011202ee35a96608113013c06780890052001c4408423151e2a4c54886e301be18f467f87cb14fa27245429579017202ec4098a1f148229fc34f83af11b5037e54780cf15261b8c69980071102003c9d08ce1101e222c5db8a80819f1904014800708ee108c007842108de40bc5ce8a250d6a51bc547833f0e462a54065c6ff1a7220f2027c089009e010a04ac84d000d013e01480071102108c20f95210d7640bc356900d08ce2a4c5488d2f09fa01843d487eb143e27d44ca804f0c761f2c3e68a8514fa02e44e440898052001c4408423083e19a401e80432a421aec8178761201a119c5498a912cb213f403087a9143e2d241bc89f512ce2654027863b0f961f345428a7d01724cf2027c6dd012a001a021c00708ee37b201ec669005259840a840298052001c021804f007a232c46480ca807b00a4211841f011241dc12c803d0cd229d406786f11739033e044802904b200f43348423083e41dc53a80431622013c58a8347000e220458980cd10222b3c1b780cf119e3e0481c8af0819f010c588808904b200f433480290846107c83b8a75019a2b3c1b78b130f52013c58a8811068e0c5c00388811612033c5f284fd19761fbc9f589f5015e26544db883118321ae2027c0430052108c20f808920ee0c5c12c803d0cd2001c44088b9116222dc4568af114ea2c441708b1306ea017c7f787a9153a03341458249159e084c55b832d05d60a32021c0290846107c044907704b200f4334800708422eec071805f008622e445888b7115a29d42ac87cb019a0702021c02901120c5c20f804f007a1114689866901c6108c83b9521000e11dc23a801b001e11bc02188bd11920e2c3fb90d3104e037c07687730e5a50dc11b80070fee11d400d841f1ed20eccae495230ae63c32076c0df000e00a402188bd2b5d037e0038029008622f423b84752a42107c027803d088a344c07187f721a6209c40788cb01120c5c76e86691776017c2278c33084641dc44081e712561b743b080cd042605ec07b839f0db62c04556918505d62b1a021c41f009e00f42228d130052108c044907704b219a4a90800714ea010cb178b9c808702240148259007a19a4211841f20ee29d402180cda092001a021c043007a107c0448669009e11145dd805f01c6003c00c80db097e042a021c0890052096401e86690846107c83b8a75009e111468980e32a42001c23a8c9f0086042a044c08901be033401e80ed0d2219f45a640ed952219e454640df883e001c014803d019a1a1433492f70ec20542066c03d0cd200a40038881083e2a0c588867d06ee1a1c5868b0b076203a497b8ab7162a1bf43b083df173a07c45898acf1022491c509903b13ee13f495e40898052001c46585ab11920224065c111039d02260038029119216ac45e87db009e00f4334952108ee11d4007801508de107c5dd80e3088a019c3fb81310246151462a90d3008616d44138f0d1e1e15cc4e7814f07da0332027c04f1dbe107c784803d0cd200a4003842301120b4c3b08f230cc2191c5868aa701962a3434882f5169a232c57d40cb807a107c78486690846001c014808905a61d843308f230c8e2c342248c3317763464a90962f169e11dc37c888100be032c5a688cb0b5624ac5a882130452204407b40cb883e3c2401e80070052022416987611e46191c33484230cc22c345dd805f146a112468c95212c5e2d3c23b86f911021ea45a489f512ce2654065863b0f961f3458e887315b1032e003962f169e0256440842125ce022e40788308113013c76f841f1e1200f433480290846003c36e87730112022c0a881e720ee58641568ec700d6269ca189539218605fc78d8e111c8e3744a818e76811700f40278edf011219a401486dd0ee6346420f8f092a42001c23b84750846006c007846f046608dc12c907706fa29d445e88cb0b56232498f87c302221cb48698bbb18660924413805f07d60d94045866f154e1b9c5a7408b89fa001c01488c9119616ac08886dd007a19a444096651466401c213902b165229b42738bac81131b7433481411d5618747fe404f883e3c2401e86690052001c211801b001e1da43b78f8b062e3c8c33082d30466191c755861d168100f60148007009e00f43b88f1e807b013c01e80890052001c045876b0eca0b4c7918d7b1dbe032c12d80951d55032e20f8f091af600dc39784770036025475580230562032c02888f311f23f442f192c105fe41b476340cb801e040c9728e10812b269ca57408b9e3e013e01e8029000e107c02780ed1775013e044804f0ba600a40038b091186232445b88cf16262c4458a8af11022001c440847f1115013e01e80890052001c20f847f05a61dac6978f3d1776022c58485e50bbe3cac0278f34811700a404a8006809f548400385f721ea062c06f403d811200a401e804f0116032c08a8f1c819700a4044803d083e001c027808b0ed60b4c9bb8029011200f4003804f01161d943b8872f001e045476f8f2301063744ac282c1120a27143848427210a32e478d40b78316548a045c0070846107c79e8f1f15ae174c23f82d30ec2198404585f72169022e79e841f1e2211d4210801508de) (ReplayFast.packedGroup 6 0x2bc01e8029000e220423b8423083e010c5558aad009e1bdc06687a90d5a1f3453c84670c7608fc1bb9349009a084ca0140c3800e213405783230f92255c05d803d0c8211dc23782d30e463d2c55486ff155d02be05d80070846108405780f9012a02be06180af007a001c4408aab1532034c06f8bd481a700a40038477001e006420f804f0dee1ab435d846727420184ae587cb01b5030e01e8029000e107c06980430186548435d876b08ce34bc70c80612c5e2a6402793a11442572c05c89788187034c02180070842030c6748e1919d651fa061c0d308ee1bdc6528f7701a6001c4228839007a2a6454f80b901862882069c0bb1c36190405d80df1e8a0b4c07086c1007a00a4003888115522aac9d08a99144a476483d8aad13ea2a7c4ca80b901a6288434f8aa281c302ec06f8f4505a600f4014800711021ad45548aab154a2a6430587ab25e60c3a06fc0bb05a600f46818aa8808700f4320802900861aec81940c38052018434f8007083e5484232895721a614e4061836306a2256409b40bb8dba037c067803d1552037c01480bb01be190423b846f01fa03840889521067d047e54382fb15e90446391958a81c3037c36e80fd144a084c7d6803d00520b9c070830d155629e4044823f067e52b4061894b15a21a7c4ff8a9f03ee2882070c01b002a190412b80df0dba03f45128213007a001c4408aab14f2022454b831b06ee08fc19f8701110a103c20c8aaf0222250c1b280e10f0d03f607e8007297203f41738fad01be1b7401e8029000e220420f869f11ca047c026846509fa14f4090830d15362aac5568a7914422a7c167823f13ea56344b38213248a33fc54c41218052107c232853d0d3e1b74003851d11760c6a08fc0fd05ce3eb401e8aab155a273453c40fd81be1b7401e86410052001c23b84750846003c2378019023e050431e8cff0f1a1e543e5958b0e461c9c43682b702421a7c45d83d701b60e3c07e812b08c2023c300858f02ea056c86c8c5314f104ae0148007083e288c23240fd802a006416b807d01f9048601484750b1204ac23081211dc63b7c772812d8b8a2a8a090c4750b121d3c6bd8eab02423c6a095c5171e321d3c770412184b62a4c54485711509047e7d680df0dba00f4014800704262aac5568f8f14f20224167823f06ee27ec4a482650e6e0444b18958a823b1204ad040e3800e10843e3812b0989037e07180de822311dc23792831a71038e003842308425484a52883c81bf044401480df07761aec01e80071102038c15b8aab15362ab487e82b281c700a406f80e307761aec36e803d08ee006c007811d08fe047c0a1963500d5047e20f80291e120b9c10984411d8e53fc894808312a235ec47a8fc4823b11fc0038f1f0ee23b7a088c0df01c60eec397803d000e0c6445c92fb0eca2abc088811588fe3b7a088d4a307ee11dc00d8705060225747e8912908fe3b1c66182a681c70eec01486bb0036003c1199498807b190401484770036003c01e804f01be038c02b81a50d7608cc07b82a700d632e41d981430b5903de0078cb907de16b202bc00f05a634c46998f450d82015c07b806b197205fc0b981850fe103de0148063000e11dc00d82a3054e043c124830907460a1c869837d0fa2577c81a40578052018c6c282590036003c11b832b083e3c4c01b80290882003c035815b066e05fc0b98e1b1d023944081809b00ad038e01e80df009e190400384230842031c07186c101ee03e66988d33107903de08880f92a42001c23b84230036108407b8309054603b41578d01107903e600d800f01f1044600d800f056203b407cc0cb046d03b60038423084233ec67e883c81c700f402780df018e00a400395210d760b4c45688c50ee2038c07b903f05ea03b457c40f7800e108c2108d0b107903b600388810f56086c9a5860b23e61892071c03d01be001c4408a8b15222a5454087ab0c160dd41ea87ed13f627fc4de902d0c4a0ac420140df8c8200a461d86710d763efa063c007084610846978d2b1079013e00384770df21bd4a9087610ed658bcb2c8d2e807b00a4003847708ea108c0278259007a031c06f86f725163e2c356900d1f8240fc4678b3b01c618ec3e587cd244a420c56e82191d5d038e23b86f7000e22e494580e32cb2169a071c4770dee001c45c80290d5a34bc2d340df812a00f2063c03d009e08fc33d809506ee09640148007110211dc211800f083e1bdc7c586ad201a119c77384fd009a0bd43f989fb1292099c10982ab0c763b3c3e6806b2c7233e201ec04f047e0964003801b001e005400c803d019e054406f93a10c62031c97580cb01c6338407b930701da216c4348e1b1e7e2edc00388db078e17040f78e81137e05cc72840f7800e108c210900f075a234a076c2592742033c06580e300364bac109815100521104003800f002a0064983806b134e0ee418588db21221a7c1eb87ad140e4abc7cd82f715f9038e003800f176e3302065c00f077e01aa063c04f04b2054406f86310112033c01e8641000e11dc211842108de2d4c17b80c7067e1c8c0658b5a818f2d4c12c8029000e108c00d8421114e2d6477492eb082a386c46d88d315fe1a7c812900f14723a0408180c681bf033c01e804f0846289431e8cff0f4e03b407180de81db229c9548adc81c7001c44081212692)) (q (ReplayFast.packedGroup 6 0x6c21082a70dea20f401e8007001e34c468d93bf0ffa332c07b8aa480af00f43de8029012a404200cc03d0fb600a4003847708ea015c19187c321a6022c35b88b1104e006416995af1256030e1d990d6815f05b478e4019807a00a435b931f0a9a150c35d86dd03ce00f400d800f003208cc1d980d72bdd022e02b803d0052001c23b808b0d6202ba05dcb39167a1b7c59a408b864600f43ed87c321a6203c1fb8029000e11d42118421083e4c7c2a185470a6e162446b836d078a403c33080890fb2022c7888d291e8e3cd479e84d509ae02ec59b8ae70c9e19343c540bb8b8a3c7a045c029007a150c2a3853701121f64211841f0cc211d42c4808b1e723c5469a8f4109aa135c05d85c51e4502ee59b8ae70c9619143c5408b805200f42a185470a6e02243ec8423083e198423a85890a9a022c32386430c92343c7878f0d01762b9c5188b19079e0394a0540bb883e1714784408b88ea16245a78b4b166e2c74398857126e63cda044c423083e198423a858916622c5c5938b2b0ae23c3479a86471e71015e01e802908ee006c007846f083e02ec02b808b002a1bdc1c08089077608dc03190a11e263d146c28eb50e4e52c47a5408b807a00a4003841f1146118c02685370115022623b86f3002a00f401480890d062ca429b8f2a817700f4014800708ee02e635886b7015f1ff437983bb1e59015e014841f2052134402b808b805200f401880071146018420f84630a8611dc23a88b12a421f6c3fb90d3104e162423785b50d760e8c9d08d0513da1be40a182d3298603dc755812d1d61015e26884770dee013e00a803d0052013c3c7901100ae3cac7f4868280af00540278057005200f43c79011001e006420f85430a9a036c4f6808900c636146c18d871af2353c4b58fa50c8e02e456c40898036003c11a86831e8a34b47594057800e11dc237955a809f00f43ed8029000e010c3fb901121a6338c69580630d05010e01e87db005211b47958d1b00c61a0c3df90d2802b00f43ed8029000e108c00780150032107c78394c50cc20d5443390d30fee118a01ec029000e220423b841f0086013c0449521007a1f7c02b869f01161bcc469822d0d360f5c433846708c6434c670804d09fa14f43d38bcb171e02bc05d8a3915ba597459040bb807a1f7c23b80430112022c3798007009e234c20f8029045a219c67080570d3e220434d84630a7a119c02683d72a42434c3d38bcb171e321427e87210d521fbc4ff902d01761a340938a7a817727ec4f489f3015e1f6401e87df08ee010c044808b0de6001c02788d3083e00a4116886719c2015c34f88810d36118c29e8467009a0f5ca9090d30f4e2f2c5c78c850bfa21b437e8cdd04761b7479e8f111a5239fc3ac84d707f2405a057c02900ae022402780070116234c1eb841f007a11dc02186f30d36118c29e95210fbe08b443390d30f4e1a7c233804d1102338464284fd19ba08ec3548a87165e047c899408b807a010c0038423083e1d843b5866080af00f4044804f0086001c46d88d50ed603a201ec089009e010c01e8029000e220420f8b4d169e2bec3d4837500ae236c59b900d0ed613f423387ef009a01844fe8a3511d607447e98a1714de29345954057807a2d340278afb06ea02245a787a900861b7401480071102015c80688b709fa2d443f788112ae1015e01e80290d3e28d45a6804f15f60dd40448b4f0f52010c36e8007110211dc3798cc111a60f5c59585110fde27d44ca80570116338202bc03d169a013c57d8375000e22040448b4f0f5200a434f8a3511a60f5c59585110fde27d4829847700861bcc20f8ad900ae57d4231853d1639022604a8042809f001c027884d0085013e021800708ee013c45c86f680af010c36e803d0052001c4408423084219a4316869b201e2d345a78ad915d2204cabc404f808600a4003841f009e1a7c03088d10ed6119a027c043000e11dc7d58029083e118c27e80430dba00f4003888108464dcc3b08661169a2d3c5a88a350f522044ab88b488087010c02783b1001e006400a80290d42107ca62803d0d760b4c00384230cc21da408a80570dfa03a444080cf0fd243f453c8a97155e2a9446283df26964cdc556405785a600a435d84770036003c15882ad019e0a8c1038e9c809f010c01e8aa700521aec54682d32a42001c211801b001e108406782331682086c3738cfd107a2d3a021c03d0052001c2118421008619a402786b50d522d2c5538b410dc234c4699883d00ad013e021803d0052006c007804f0d3602245a58a8d154e02bc3718b4f144a032c11740af80521a6c5a58aa705ee110400384770036107c6998f131dd202bcb188f4b010e376c01c926d1332241c03991d7056e242a057ccff211e3ad2027c01b001e08cc02783bb1d6a050c5db804f0776010c36080070846107c4698f99156a0c6c774404f8086483400384230842013c191883c809f003c00d8233028603b2021c0070846107c057815102ca010c0278d2f13aa0eec3308f0710ce1a2a057d6610051013e01e8aa71696224402180c71435010e4488f44807b00f40618aad15561ea402180df01760b4c05786410052001c4408f21009e2a9481a860b0c4213f44bf94cc809f0b4c5548f451a660c8c0148007110233fc35a82132c6229e47a5823f2b4a1d0c65b40438186) (q (ReplayFast.packedGroup 6 0x34c73a96031cfe52c474140dfa9a63a0406f80e190ae336206fc00701a647946fb8cf70eda033c0118e75006e111c5d280df1d0636f4a3b963d10ae4e340d394ed1cda07fc8eb92e111fe042446f8e79013612dc1ce8e3481bf021c06940dd806e3ed44c98073283e10ba020c1ad0081036e2ad8fb9091242da06bd4f121ad03562ad921681a7536473894d301aa1d0c3ab80d31d0503560038e7529a6033c01488f5134a096c1098447009a124c06a8467051639fc60694b11d0654443b08e7d0ba23a1206ac007005223cc7e888f1088e03547419629258236f473694bf0da239f42e8916f1d0903560038cf7088e264c9308fb5174a1d7ca888e7d22d6165c2e88e791f4e3a149d893271b79034ea948e84819f534c4d38e68819b08cc66f82510d81032e00386cb091a4c9c8ab40c78ab201942ab40c388a2124a05dc2bb04b60aac86540b9849a1a7480e4095800e5852045c7512879022624f84a122fe198a032c7cb21ed015e7708ee3095a381a027c541027100f600391c92a224062018c0072202559443d4029888e3f1200dc45325a90066617901d13dd00566d3825d1ad9003e3ec831f102a218c5088a13137226d430484db084a1992003c41f001e006c23a8477000e00a401e87db002a1e9c00c95210d6e1aec45e88b121a6118c4138543009e3414061822e803300c400c808a806300543d38029007a00c436e90110775013e00a804f168e1edc591404f802a1ecc05c4031802a1e9c01e87db0052001c018804f011222cc032853700ae0db486993731a61015e018804f08ee3cfc02b86f280cb001c01e8089116600c4027847700ca00543d380cc811300c402780150f4e00f43ed8029000e108420f8089012a548423190d30d621df47968f3f0bde131479b84ab164602e63d88b1a812b0224018804f002a1e9c01e8029000e11dc46b80d5070e3cfc82d880a811300c4027803d005211dc23a846f0a8e14dc2da80658dee3cfa027c03d0fb600a4003847508de22ac45f804f0a6e16d4692962f1e7d013e00c8007007a22fc45580d51e5100c601e8029000e11dc237804f006222ac9958d068063013c00a87a7007a1f6c014847700ae1bcc698803121a6151c1e2404f807a1f6c0038477009e3d2c69b962f0ded00c620f8f130b26005421084f31e5a134c0188b3080af00f402b8477002a1e9c01486f72021013e00a87a7007a1f6c0148007083e5484869804f00ca2d0c358901108c620e42a18b550f662c7a032c015007a1f6c01487b10f6e2d5458f854301c5013e00a87a7007a1f6ca9090d30b2600a4003841f009e019427e84d308c63c4c358877c80cb11dc04a86f7007a001c7968f210ffa02e2027c03d0052107c027809501121ac423185430a8e019204ad521007a1f6c003962f012a3c8405cc73b1e89022601e8029000e11dc3798f2d0a86151c3fe80658a6e0222027c015007a00a4210841f09fa0064279846316621ac4018c7b11651005601e8029000e11dc210846f083e005427e80190062232445984630d621a94379872300ca164c279804f1e263d2c2698b2d16561bfc5994065800e00f401888c908ee00a420f801509fa118c00c86b10de6013c79f8f210bde527a027c007007a00c44648029083e005427e84630d6200641dd404388fa3ce2018c01509fa02e400c803d0052001c23b80c70d621adc3fa86f30196033c021804f01a63cfc0328019017613f4210850b09fe25ac4ee8fa50061034e23b803d0052031c35b801500321ac43798475083e034c2698f130176142c2e185cf12d63c3406e8e7481a7001c01e80c70fea1f6c00a80290d6213f406580cf0086434c40786a50d6e19a400c8881165a2cc45938b291656170c36f860b105e18844c38a08808713f405c800f083e0c8c68893ff1a4a33ec2698042819f13f4066c0cb007a1f6c003836d0485032e01e87db000e108420f84f306ae2f92063c01509fa087c01440b9807a00a420f8468809f006401e87db0052001c23b801b001e107c35887f50de608d4869836d009e3ad47548eb109a601965968b310dbe2ca2027c03d00521ac40a1404395a62ca410e8a8680632cd427f8b1a803313f401e8029001e1ef402b904700320c8c9ff814319f5006601e802909fa001c45f88ab17ca1f6c20f80e30c2e141200ac03d000e006400a88ab118222f402b8b0315fa2be404a8f071a0e2bec37f866b1e8d005601e8029000e11dc05c8019007a00a400384770036003c20f8031002a0e1c45a8f071a0e010c29b90590dee0e0402783bb046e3c4c7a28f4b29623ad2021c03d10161e3c0214015803200c40148afd00ca11b4795801500c6591c57d406580322c04018803d0fb600a400384750846108420f85430a8e1fdc29b858915e62bdc46b8af5092e15c480787d909623c346908d1f1e6a2b8c4d690d3102623bc1e286450cc22bea018c03d0052001c23a846f083e00c446588b108c62bdc58085430a6e1624579901f0b6a15c47994019807a00a423b801906e20dcc1b4808b0196031c35d86a300ca1acc37b83bb146e28cc51a866b1e89031e01e80c70051032e01e8029000e11dc35886bd0d6e1ff43798a8b1a123cb2063ca1f14fa153498f40198116006204ac007007a1f6c3fe8d1b2c5e3fac1a08f2c8117015c01e8325000e22f43ed84770846) (ReplayFast.packedGroup 6 0x3612126c07f1d6a033c6ed80831b0a111c01b80871e963ba414085e90ba63d3479f82498ab602da03fc0cf00fe092436891e5049a0944425916f0dee1cbc3b7826504f24c0c6c14279888e4a9413342658bca174c6f781cf1efd0946067825104ca179422191e5260604e46a48d4f08ca073c0828605172d09966e980831af9094636880cf088e00dc01182510bca3ef447a89a509261cbc98e4251819e3cc46e985e903ee021c770424da3ca3acc8b78eb71b8610a47568443006e093a124c07f04920934981825104f20944067802304ca447c14180871bad09960438dd284a3479409c80cf04a235f46c38d731b0635bc6a787430ed60aac0828b7c84a3033c141802304a2447c1328f4084a3479412888f31fa23cbc76492c11dc10a0e2f7824284a300dc22380292426382a126c24d04a209e604380911a91094612691e5019e4c0c09c8d7d1ade11946a78d73088604141558b76849b033c8f2824d04a209e40438db11be244e46f74279806e111c7a48ee70bd207da128c60523ca2e9442b818b0b1a1d142c88471274648e40e0424d806e111c0678251049a021c6ec4251809a479409c8037088e033c126876d08ca021c6d68ddd1bbe374c082941c849b479412185c1049a0a04146424d9e9e07dc775424980fe3acc1288249088e01343b580cf23ca04e475b8ead049a11940868e9f0e862e62128c251049109ae2ad848b0255094603f8447006e033c8f28eb7049f3ab475c8dfd04a205c203fc0cf049e1b4413c807f22de0af4368884b0dee1cbc8b78ba505124794223824b04ce23d44d284f70925099e01b84470052484c706407f84ce4c0c1258283012e1b445d2885703164c741ca947d0e8a1ddc03f862d0c5233940d24267a3ca033c22380370496099c13582a9050a0a02154c037088e0a3677694b7134a23d49098e0684f347943688eb322de37f475b8dc31d72020c6b28447006e095a127c24f049609e41468ba505520af66ec82b58106360a146cba50512033c2238037051a0ad42e982659dca099476642b5974a0a2415482811dcd0aa62fb884b0ffa1dac46d88d12b260fa443f879f28fd0a3601182891dd6555c47c88f5134a0a342e98f40851b17dc42584930e5e564c9d8861b27ae3b4a144c5f710961dbc9dc86f72b260a1e908858884f3033c13c809104ce0a0e0438d4884cf4794223803704ce021c6d6921311ea2694a5b8dde84f3092c067827905050a162f485d31e850a0e14182850fce35ca142c743050a36240418dde850b0a1c1428fd113be020c6eb877b22210a1e6c08d6f05764b044aa9110850b4b046b780831b8d0a0e6ee80831b0d09e6223803704d609e42f485d31dda099476d4279888e00dc13582791dda0a06aab8743254909e6223803704d652dc0fb89a511ea484c13ad4111c0d09ae775826b1e9e07de0fb955684d717a42e98f8884d321447d04267810e3772132c7430175095e9098251a40652da127c24d019e3acc5d2824f109617dc3b595932762062c8aa424f849609242238eb71d3a3ae475894b710ba26a44e28e9f0e864f52126c0871b85092e2f68242849310a46e1424390ae062cb264145828a527a11fc44327c908ee01c951a843f4c2c6b7421b888e086a10ec0871a99051623e81450122087210dc5e51f7a086c249421d828a033c10e8f35174a450c3148eaf1afe008c223821e846b12240a881fa843f021c6ea932322861f143b186cb282207bc70a81fb0206550c799421d819e021c79c8eaf1afe37540118447043a52dc10f8f3a845b129c8c9421fa8223a4c70a86d102064b84765421d806e26844d28fb511ea3f749098e4b2c26385210dcff911e108663b69116842b008c88f41f384b64b120a2c14503e642d20fbd203254507ce06781f703e5081e16a82a283ef11f40fb41fb89124a0c7ea812a83ef020c0138ee31d5e3754a088e15004a1d7ca9d806b19b23cec0b983bf077a1d5c1ff8e4b188631fc10a912c83e711f46bf8ee31d5e111c01488f5134a54eca1f8f3a828b42d40f980cf08fa009c79c8ee31d5e020c6ea8fcd11fe247c7e892c11d961b4403594112616056c70a8e4b004a064404d912d124205120fac0831ba907ce067847d1dc63abc79c8d7f0e86111c01480bb11ea3b2c4d286d1296e3cec0f8c84d1f5507be3b18841245507ae3ef87db0d89001e0038a0083cf001c87341e5800e093a07dc00701f503be00380ee834f001c0d341e1800e10d20efc0071fad07460038fc6839f001ca5f41cb800e168a0e3c0072a21070600394ec837f001c8d841a5800e45a20cec007246505ee003909a82cb001c8564151800e20620a7c007244d050e00391e6827f001c3884131800e133a096c0071f3d04ae003847a803b001c00e412785622382090c39b05a20a9208fc0072a761b2c2468fd705aa4de4610915d0746083c95a87a50e5a158c01841119d363a6207ecdf71cfa026c071ccc522a5033e0718091019d03e69e393c31076417c2c540f78e5e1cfc37b884b1dd9038ea6980e301db4c0c04b40e98d961d84aac40e5a2620522067c0cf1abd038e06780831abd01ee003802f20024634104962b00fe01ec0d3801d104a037e25192e68197001c3658fd70ebe1234a8880cb2c7a194c37991512b0e43ea067c47f019d034e427963a819f534c06f8e81019e)))) (q (q (ReplayFast.packedGroup 6 0x4d6a1b4cdfd0052353a1abc3b72c390d1e365825709121be409583bf10a6158cacd823681c700e407143458122354a1a1d14703fe238a1a0c2d308ce303219fc0851bb50cf69ac8eb4865f1744951432d8ba207da195d1970ba63ed44d092d485df17c417743259f6a07f4b048fb68647021c6ea431f84be15fa18ec4671b0a050494b43178d961d8c8b684891c990c56a93806a82f305e48f4431388fa3752187c4471afd095e2448256861b1594095430bac5202ec6e342f3806e3b4c75b8ddd234200a2178c48b29910b5e23f8dda856b111c6a4428d88fe3ba2141cd851c3639448d58f3e84fb1d0c3ab8f4e84370ba463440d780fe035c23e821b1e69095e2b286d50255086e968949e81af01fc10d847d1e6a527c01780cf01ae18bc13f8c3522be43b4a25866704ae17942f48f2727a63cea12bc09126ea09fc3178c35005e43b48af944b0cce3ce411882df1baa099c771896d1d9600e47e6952d120a110422189c50d8a019c79393c50ffa54cc29d842718e1035e06b8096843701fc10d8256843f087c6ac425788fa033c14190d7282205cc7258f332356385210dc21b00fd09462f991c8843711fc85a821b04fa033c22185e5293e035c23e803704ce124c4d288f529f6094210dd0b5019e095c2ef821b0507020c6bf421b888e033c12b85e90bbe17045d28f371e4e348c79d876b2afa086c25c80211c29095e12b827d8106534212bc0cf293e035c12b827188fa099e79c87431dc5095e01b84470926269447a94fb08fa0946a188e14843700dc24590d70c5e487c37d90b729de096413e827100aa06b49af88f0828b0d8c1ae81b1217102ae2b080aa81bb17dc3b5828281971b44a3e40ab82ee0e8203fc14500fe00f623f825705ae033c065821b174a0944a118f3d1e7e0a343af86cb2846349c2218023021a3ef484f88f1031a064406e916d1c9a11c40ba815502a600f441180ab20e24542128c0391e5251d448088f504a24c0c6be4251a9f64794709421b9d5a508c75840cb84ae0b5c0678ba504362e9417880cb1bb23cf410a82b481972e941788ba50196085413382508197349c6eb80cb1e7d0bc67968dd303863caa12bc47f05e6053c36b81c705e20c2c7688d850476095a185c0cf05ae0bcc178814f0dae071c223802300723cb4768810d1f7a07fc84f88f311be06340c880991ca205d485d42f388fe0b5c17880cf05e6071c3ea42f385e6071c12884430bca071c01b80231f7a23c44c9926109a20c2c0fb8ee8861703540e38f4c85e7071c79642f1838e3ad2177c4890ab642dc0a786d5030e12ec90c42e18d96454216bc47f01b50b3e18e8dac857b381c72091ab1dc9036e0678ba501b6479415e8e1b1d6a00e41678f3f28ea23fc480891f11ea46bca7d8e511b0a0b460ba937a859f34cc012855b029e12242f6817b0da61b54768905f03fe486c8968e50857b1b2cb0082be851b4c0c6c042858ebe4c7213cd3b11942489206dc0db04a20af4133cba503864c0c6a440db81b6580c3ea423f9bae46ac6da40db806e111c067823f23ca2e941338ddb1dd2386caab88f113264984268955711ee24d4081848d1a66036c79f85d3235607dc7288f4d0ac21294355812b0f22436a06dc2d30bda488406d818d28023d32133c037088e033c5d282851bb2099c4788993085e19040e386cb091a077c79e85610ba609e4397872310b6393c4df8e18850b071c0e18dd71b5a372c2e991ab03ee36d46ef81750ac218da11fcba504373acc75a8dc319fa032a0e1c6cb0ebe032c246928280ff11fc0a280cf00fe093c7a581c31d6a08fc048821b1b0908fe75a821b1dd21d0c7e68fb5134208fc9818d9a8437008c10d8f2c83873ad40e193031b09095e0488ee8838700e4223802323ca386c8cd9213020623cc47888f5213e016c7fc89a5031a124c0e18e5104ae550c79f425782ea156c2f6921b2276054a127c14500fe033c12b8285049e0a3404891e50272360c6be84651a9e1db42f28443284604146c08b97173217bca5a428da60635cc6be87431f9a481411f424f819e0134223826523ca04e4127802304360134232828c8437111c8c4920304350a3601c8e131e56484c081876d11e23fe45cc424fa3ca111c02680391d5a093c23285e5284604345cb85ef1d610a161468039019e111c75b80231e5e043484f811903220adc8f282851ca64574144c00d238d095e03f803904ae0a3415f80911b062e94144809100da1db46728d89059e35bc36893690dee18a4882824b091d0b3e39f8ce505864bfc42e8857031636049c690d4857f4c0c12642a99ae64b046b7428da606361a12bc07f0072033c5d2844704ae008c1328289051a0aa436891e5088e00e415f9213020623c447a9543213e04644c98ff9134a063415b9267296e124c15284d11e86170401e85b8857f38643b6931c85534794011844700720aa470f8e032a2652da154d213020623d497089a5296e3b52146d1e50046387469c8f47050a466c081876d26d2394caa181751e8217b48aa428580463874769919b2426040c0ff8e5311e6427c46f817522e50a0e42595932761095e2238039174a3adc132828923ca3ae412b8dfc84cb0134126c06d012d01fe03f824d04ca09461288dda84cb376c223804d019e479409c80871e963cb41698465183a04345cc42518106) (ReplayFast.packedGroup 6 0x10942338755181a35fc8c594b111ea3ce44d281d10ec24ea496a4217829a109406b808506250536a088425029a033c06b847d043a08fc0488eaf042e3ce48e08d7e847f3b8c88a8f38843b10940a680d708fe033c23e8f370052504410e81d101223ccca688e1502060084aa1421d807200a479b8ee303a20cac79942179c5e52c41a2414d8126038c014816702360534a4f806b001a457415b8fb7120223d493f83dc829b11f475793591d95038e04794d0805311fc0718029029a021c6da414d842e038ca088425043a033c0a68241047e37ca120c0e31ca2109410e80cf0052085c01b80e3282237cc01094fb020623c4aa18316829b109410e814c847f4704729421d812600a210bc0290122038c6ac402980523904071c47f01c50816369885481c709040488247047e090410b820501d2038c140821d23823d2a140c0e9040a085c11f824701c60904a08821d006e53ec47888f513262694930808b09a23d3406a828281c7057404d8fdd2336038c4808fb51b4625d44d090c524ce022c6d484d101aa36aa123c23f0482085c10280e928224aaca088247010e36ca123d4111fba240447a918b134e380211fc2470482024410b820501d20a0411f808701220a0415e82cfa382377215ec0910502352211fc09101d2021c0e3823f1a910a060ae809b1fba466c07189011f6a25d44d090c50116361c0e395291b49091e1209411048e021c6d64247842e090410280e928223f744808975218a580c70e42438ba646bc6678492848309040138cb901d10906102821700523ba4a0880291c0e03a46b991c1057a071c7754217840a06f4212814d829a01fa102c425019e081494f80e8840b10940678093040a085c04d802904823ba40748cb9001a023c01486d127263b946b982a70722581a120c0291dd203a401493931dca00e404d915311fe3b041b68e9e842f00a40428dca840b504401480931c0d00a623f802880ab19a4173828b1aca097418e402981d2269c02a8037009a109401480cf05ce03a4a08807f0cd21d54131819908ce0a2c60682051be653ec8e088f51ca626943b0808b1ca9081602682e7084a01fc13186690516119c04b80cf2822081465c818b003e2ecca27815d1c39081621280cf28221b2c65c818b001a2ecc5fa820702ba37f41558e0280ab053402a8d591ca200a4212807f019e03a410280831b69081601c9115065639340e38e52829b269c074405581d200a402a89a7029907d62e981f5235d0536212807f0cd2033c0ae82e71972062c013846705162ecc12e8d6480ab0154a0882ce80ab00a421280cf1fba064447f891f225e109401480cf01d20154083c9a700fd015601c9411222a0cac70e8e17038e386a014c47f0052394401480e90302023c173842521ae041c3348755029a119c1458d59006e098c0108fe300aa303472988f50ec2071c4d28e551c9a174400d410781d2060486b8029020e0814035801f04a6393c71d80850ebe096c6da8fcb1ca50816042810701d2060486b80291b6a38f49ac8e3a820f00a40478d58805300a40748181011e041c86b81998eaa19a41738425051635ac1a0410781d2023c0148669084a119c3aa818105ce435c145814d01360664010826321e63f8c60688dd11f223c404281fd0bc623a47da8205020e45745fa8dc31bba0adc38d82170ec2215c1818695048e377a102c2f3038e08146e38c811b85081687291471d9906660a6809b01d2060486b808f010a35240838d6f0072451c1b78d64829b03a4047818121ae50446a7803706d202146d691a106ea380a014c0e90302435c042802906ee023c0a682931b0a376c75a80212c520de41b5414d9b0a3b4419e8dda805302141bb80e90302023c121806b0da2003415182b704a61cbc0838dc31a92376412d803700521d7c8b788f91bba377c2f189c50e165834140410781d20604035800d0da20a9c1c882a3056e007c149809b011e00e47db88ff1202247c46f88f512ea0c8493692670fae0904306814d0336039c0cc830b00520464102810712750c2e9c98d8084870ddc04d808f0486371c1be8dc284870d0c1bb809b01d2023c01c830b0572451c47f890112ea499c1b68eb70e8654b497f85c10b2a090c758430b9d3a3b4c6b7874306150d0e1bb80e90302023c1a18dc71b86026c047837d804a32046a44343838e2e941a18eb31d3a451c7da8cfd1d62268466d832f1d710d0e01c809b004a0d0c0128ecd06f235ba1bbc0e90302435c04294111b5a023ca08837706fa0dd46ab8e012c5238ca1bac6d106e90df636b837486f3096c9cc437581d20604047941100d6003415182b706ea3eda1bbc08f2822380c8a38375920223d41b443718dea1be4426877683eb333c96a40e988fe11f4a088e151c9610941b880cf01ae0dd46bf8f3701223b8c0fa80391fba0cac88a8fb51e663ce44d080e901163cea1bac0372356466c8e094fb1e66375479c88f111ea122c4c989a5085e11fc04586411e6e478479d4371811e11f46bf847f08fa3cdc049941108fa38540108e4b01363b8c1b88ecb190254647574371806e392ca088e150136348c69086d106e23abc86b815b00f644846ea43719dc6504470a802118da00a40fe88f122ba3ed415b8fb7010a37521b7c8ff06db0094903436b9b0a0b4c75a8f4b1e7e3b4493f84890dae)) (q (ReplayFast.packedGroup 6 0x4b6c0e88f1c864700e400a8322856b0ad400a8ede865f119c5df4323805e0c8a195d3591d8d0c8e55f8322856b005478f8015056a3c6a190cfb7001a582215ac321023e0cac03682e7002a0b3c2128bbb08ce0a2c04b8abf17ea007c00682b522ba0adc7db890111ea43cc6bd432b823e00e400a8027011e0c8e73b94111d223844a7a8e4686430c84017811f00da0b9c782922b21ae1b2c19183b721f10c8e04786cb0dea18ac319922b21ae056c08f8039002a345473b8ec7046a460478e89032a76065449a93d11e490c8600a8f1b005e047c03682e71e0a1d84017811f002a023c73b8f2507fe178419090c1056e54e49968e4686433b1c15c932d1d22391a08fc6dd023d0c7615c82ab19610c5e0a893a2861f018c02f909485034e74140430d988a0bd464c954519350c2e1dc83e525d20b6a179cc031e4908462b682110946007215ec2ab05722fca154c8210fba4b9c31985630936127c43d86030696201c9f7854e85031e742b687930c75072e0e58030848f0aa4880411f857a047c00a8f20823f5044140811f048d0b862338bbb05c10b5e00e8283894602b2123c6cb002a1094a9d80850106119c5dd82e1005e435c16b86f9189a214c1df8231046e091c84492b505063144627866d1ed90b5e041832705ad0b861458bf5059f0b3c6bd42d7810a54ec00a9539048e0a0c77a8d471c463a347b78e5b000e040c1ff81d31ed5047ea08811e859f555477c825f1d410b161a48355051e51ba003c1df000e245a08fc11f0503021c15e411f8502047c15ec0151ba1047e00a84251dbe0ad479081df0d96123416a82c5280e081c08f92d300264ad43c9878f0ada511c2d8872c856b3aac1558ec6852b37fc1558e0485030a0400a82951ba10aa61ac901d20ad0a5600a8f21009a10945dd90c3006e005486b815b010a54ec1418ed71dea3db47118e8d1ede098c909875307fe23cc47c9539123e178c72d90cd052a0c0a141c0151dbe435c0ad804d084a2eec01b80151c2239dc7929213020623dc49a9524850300546e88247802a020c6bd423f8eae3e1a051c18d0322028c728421d896e47fa10cc76105c1085e367830c83331b34a0741078ed64b2206bc751047d03564c880d5031a13448408fda81571d8495f407f897e17dc71b40559d823ba40558e40807b17cc10c4029909e105c8a7401581ae269c00a80870332504406b801500aa11fc212803d019e01fc22280910052041c6a482cf1b590666a0880d7002a015423f8425007a033c03f84450052041c043960305ad041e2b08091020e066448082171fb5066647a8975260a3874a488d86820f00e40488cb90016007c7fb818d1fb6240447a96031b0a461c70d40db80d60034886405581ae10940c0817500fe1114014403d8126005606b8425002a111c222803d00aa35ca01ec015088a035c212805501ae269c00a8447007a361c21294f9088a360c67294d701ae359403f81810bf211fc6c2915501b6021415a40db9f9a23fc7e880cb055100f600a844501ae109401e8055811e041a01ec015088a111c06b842529ae33946c194f9007a1b7496880db030217e4aa9403d802a111c01d4015802a00f43f38055007a035c01481752822109486b8199010a033c03f8e071ae647047754199802a00f46e54055807a005406b80290ac201540ef8dca80ab0a3401ec0d7005205d49bd80d7005205d486b803d01ae00a40ba8561084a01540cc80cf00fe19a4145821d0eee212c31b858d23ee170496a89a511ea3a44005801f1fee43cc0c68d871afa10ac6c0421d884a19a42338755181a0974aaa8d648333035c0a6c1750ac24adc074cabf03d2578a02ac03d084a03a4042807f0cd21d5402a828b08ce42aa01ec14d01ae00a40ba937b01ae00a42b08425043a02140ef803d08fe066210ec0150052504407481d1043a36b46e98dd72272352210ec02901ae03a40e8801502ea158431b8d491b8600dc6ef832d1bad03a616b801581ae00a40ba937b00da025c21280d7005201b40748247043a00540ba856122ee3bb414093931dc90a0612380150ba20a04249873f1dd50a0601c806d13423ed43bd8072848f005401480e903a23b9406b802902ea03a486b8425048e023c03f80cf002a00e42b0913f049e3b843a886371dd9093e8cb85d32a55091e0368097005203a40e880151dca035ca088d731c0e44e477082418bf24ada038c5d11dc9005606b802902ea4dec03880d7005205d407490d700da158421282410cd21d5488a828b08ce0054606809722ee1dda00ac66904c6005210ec21d012d090606b802902ea435c36e806d0ac210941279177043a09f412091471f6a268424985c1256d09067698e9d2c5235ba10ec1750ac2069c8549137091d01c606b802902ea4dec074802901ae00e40368071012d085e0c6941880e305d42b09177011e074486b90a91fee063403889011f6a23d44d08217065e087211fc5d1092508766c095571d61085e6c495571d7103a606b802902ea4dec074814d81ae276c01440e988fe3ba46c280291d6a4d649858ed081c725d42ca926681af035c074953901c5035e23e8425088a035c047830e81c710940a68447088a038c06b414d842e11f40a68322842f053423e8dd501061094014814d08fa0f7410b8dd5010a033c334828b1ad211fc79b8ee30cd2) (q (ReplayFast.packedGroup 6 0x88c5d8893f11f226a4a2b80d70926073474243a99c9a3b3473e8e17055605745d843a59c323cf472791ab1cfd0e8612f80231b9655342bf439ba4e6025a1b4cba51dce0cb68bf8485038e1b2c3b19323250654a4882865d25950a5642986f883f70f740fd8294847f214c3d241fb83ae53445d2832d01c2075c23e81fb1e6a114c11f8f05001a3b8c6ea803526b249fc76588f11406457211fd53b065a11f40fd81d71aee3cd4229823f0d961224095856304ae2e949db808506ea190432e87a510a64e8c30d869311d226a424993f31e7507ee23e86cb065a12240958257174a075c3b180872646214c0fd865d0e4e1c8c15b85af174e10dc019846d09fa0da47ec88f11f6a01cc6ea438b88822764a74432d83ae5344050832d02150e0e081803523850cb6a9d917f07120e04a0881d708fa35dc1c180851baa3ccc7718f351e7600d4229832c87073b8c79a8c311c2a39ec229838300350e2624286cb0ebe195c96543879dda3b9c7038e7108a6022c1c1c10325410e068bf84852a761b2c3b1914326464b2c42986570cba18ea193c19b05560c9a1bec0452a3a14c421f436b86d6300218ac02d06290de69ef93b7090a197c38b804086ef3dd42e293e686eb0114a06951c86b300d4196423f838608fc78142cb8ec6121416583591f2247bc1fa922886df456c8bf436b9852222461543699e6a4d9c7934359890a1d8c1658f9123de16c40ef4273a39a011c8ce82731006545a1aac46b0bfe301a170c0351fb1075e041930306aa0b840488edf1ba23c6c1a18e470322057ca08953b1c223c9489790e303ad0d56170808f1ced0cf6498892f123e3ed483f4211842201aa170c02705c232e418942e1804e32e4170924d216a023c17094d3004e0244926803f28220d0c035821123ba0d2419e89a3123e11f47258e15032244ba108c6cb22261214140921f0df205441db856d093e505421f82110e2e55421a4c44f022d0cf623e8f2726de3b8a193c2b923f503863af86cb09124a0c095856301c10c965f58bd305f22f7a190c5e90ba63d72170c2e10142009c65c810a863f11f46a042e181423c22168ccb31e210a56050810a847711f47784235856e0e44aa841c38eaa25120b2c78d292904a6420856c823f15840ef40a181421d8c3658129263a047a094c0a1010e00546e8803901424c8c3b191430f8a54843658629046a024400a931d2822024c19e8f1a824b026cb0340a181424b440178cb9023d038e0179515064e01740b240a18142504411d40e184ae41c409740a1802a0284071856103a2077c6e68dc505a2038417040e38142005436580e32bae3a846e68e43038609ac0418085063e3bdc73988f3123e0492071c0151d56038c36580a12606053c00a842502520b84042829485c300546a58de71bc600dc8b5844b133223ecaab412981c64c0c00a842502520a5642b818b2822336414582cf1776119c5d98bf5052a0aac71f815d1cdd04a607186cb01424c0c00a80851a9636dc6e480370046096c155949328fa36bc30d88e681c71b2c0509303029e0054a9491e50482379c071812884831b2c16a83948253352c6df8db71bd636bc08183ff03a5038e0508015010a3742050c0150d9601b4050814f1dee04a41688d7501c23bcc89c80e28253005405086cb029e3bdc75080391c86454c47f8901123e23d40948285063d04a60478e73024b46bc071d1e51c11028600a80a101c6074416881251b263afc7b1802304b6112c0ba857f031a4c22092c175002a01ac854801f1fee06347ed890112ea35ec8b58ebb04b604942bf40e380da4c0c04b86cb01424c0c0a780150302038c6c98ebf1ec6008c12d844b24fa4d644788ed91f6a0c8403540e381424c0c00a8425157e215c00f8cd901c60b3c5dd819b025215fc6c740e3802a391a050c06d01420b44070c241012d02c604c920e81431b2c0a7930300da025c98180e10072005421280a101c6364c75f8f711cba3894011918b013602c447988f111be0c9476c40e3884a4c0c07085f9002a0b3c14586cb03022eec2338c0705c254a442b931d28fa51042c6939d097a11c431d860f01c62fe439682eb25222ffa071c039056e552c0398c1101c62402170c425002a0b82191c1950b0504a601c832281b3112c2268f648143119c2fc80a101b204a425f884b24b10d167e894848163096c8c091a10162240211dc01504763c6a1a0c25703f508ee1a0801506aa3b7c1a28349002a0d6411d8f1d226a391a11dc11f0ebe1b2c00a848904ae4a0c09585631a2a41c49b4823a8693047c968834886b3047c1a292d1002a0d241ac930b1d8d0d660128039002a46048d089011af6096c058c0b100a10d561a08345011e0d5211dc23b1d8d0d5600a83430072391ca7a8e768687009c74841d787fe17840eb4341802a0d041aa8343068a374400a8349004a35ec7238edf006e026c12d835911e6014408180851ced0d6601286cb06da237c76381fd040d0d5600a8dd1023e1d7c3658015091a077c94185690ad6345483886f4869300547554345802a38421a1c015010637421a0d2d1023d0c8e9349152823f047c00a8f1a863f005477c918b1ae90ad6011831e823f504415a811f002a10940488bbb06463c7a19ece111af639dcab18f1c8647024c01c8015064638446bd8e771d560094a7a825f1c8e) (ReplayFast.packedGroup 6 0x2b4a9d82cb058a18cc8bf802f1e0a45641c68045282212142b684cd104a0f0c0df828301ea03ac0884379870e0eaa162d5390159070e16580ad2a761b2c0e180478df254844298841071245fc2b6879b093e126ca0a804708da0dec7f7822b8462072e1df90d6808f3e742a78009249e011c87683332c4a429a0e1c2cb015a54ec24286cb0456210401786f1058a4a0c973917f0946127c24d8381008a0c5c946812d037e4e5c3948213157e01f40e183a91e3a17542e38e8c838711b427e81cb28f2153419881c30eae0bdc1bc41c39dbe070c773437997a23c72115d411015a54ec915917f0c660b2c1c0915906f20e34186822b044a148c16b438da046201c1e1834b104a0eaa1c0c0ad06df546404b42cb815a54ec01782cb157e180a165c0ad2a6e12143658763250654848a1863306de54eca08809305963c9423e8e991cca38c47c291ab1b3d0b2e0569521090a1b2c3b19283228607bc973917f0936127c99190d7077e056c04994112a6e18cc1b7953b0596084c1c6838127e6126c24f84a30d9612143b192cb0366072c914835b01c24184096837b13a610cc6dc8be0870311042a78380871b418c8328805071a104427e8551056e11049f983a0875317a474d85d11d290e860d98331074235ec78e83a91cb63a346f2919b1c450ea67088e472abe37421d0c75107410cc66668c8f1992320c5f58bab01ce071419843a1874211f46ce43a188fa3a5c7318e2d23563e0a1c4d023211208c209ec13d1e490e1e1f693dc861b31141428c03070e0c3417a9467113232721c3c3870b8e177477b43879e02174477a4381a9d239dc78c8d7b1e3a468c6e8437b893e126c2a9432d8e360cb21bcc71b29c2440206bc0d71e49037e242803f048200ac892801d01be45fa141c1bf050645fa1b4c485007e0904892836e85af011416b81de86b3002c9f04131807e121438992f9087e1174098432d99120bac635432b81ea0072193c9d31e610c5e24281d727b90bce66982f319ae229464942f3913e227444b8c90827b04f47a442d998ee31d463c42bd987247c4613428598ce519c66b8889192109063f093b2843312149db8cb480e301c47764211808a547421f852b08d90446088843883f7590416d872883af0fd41f88728839b14f423641cb9efa3fcc668888f191d04f62298d8881c31d8c16480e08223154c23640e1a3de0fa418d40d7a7520442056c0d701423c24365917f015a071c070916f0711038605680e122fe157c3659389090a075ca088cb9263a062c42b947d001204bc09e809703420eac1dd8394834304bc1a583e302cb404c1e5413d84820eac1f682d8825f0f241e3837b20250386a90832c815b45fc24280d703ae1b2c056875f0cae43ec82b94112a7604bc1c495cd039618b49b380e10ac6449c264813d1a8a1ac44e940ad83ae035c6bd80d71d56035c0eb8165059e02b4782800d0342008c0e6915d056e07ea0d0c16503ae02b47828009034245fc24280d708823e7424f821113b20862108c281062e15b2056c1a1015a0114a9d80d703ae0594167828b22fe1b2c10382d50242511c006820f2aa201ac10883a3076e0d5c1d785b10b4a18ec3df82f2815b035c0b29521010a0684a9d81d7059e0a2c14293b7008a50448bf848503ae1b2c12b93df0ac60dd41d5865d2ad21e9442986f927721f341bc83c9069e01a4056801c8343035c0eb8165059e0a2c748930b00160c9c04b81a11dbe0734220882d1ba23b1c16d82bc864f035c0b2930b22fe159ca9d81d7059e0a2c04282858c063b1c76f82ab17ee4fcc79242198f0256520fdcdd103a300d48d941cd9dbe0cac6e84165aa42021c8a193230f8a1d8c8bf848501ae1b2ca088381012607441a081650cba1c8c2d784370882391c73b919b1c2105966e880d78d9607ec14280d6823f42a40b540d781ae028475480d703f6075c050960305162eec2338d792c0654ec0e3811f1e1e3b746e783591e2d047eb01953b2822071c08f8241010a0e9412f8bf5070e0aac76240d783f6071c5d286cb090a45fc2ae80d70ebe0e2494181c10431035e5d281fb065a1b2c9c481c703ae035c75994111972007c6b2845302ca021474f95551d6238ec9cc8dc282cb114c0b28eb11c7639a40fa8dfc82cb3a9c71c8dfb2356399a06bc1d7174a07ec196828b22fe157c3659389038e0734a9d8cb9263a215ca3e8009001a1cbc0b28369012e0ec46b98d83064e45746a48d811ab2362415b819b28ba035a193c25d1a9236046ac83271add0da6365931d0e5e51f442b818b28222e94196917f0aba4e2424281c7048202146b98369088253a496c928d2a3a069427487170f9a3e447bd83ca86d30da412e83a91ab2353c0fa8d5e86d336846ae8d550486358a0e6c1d7174a07ec196828b22fe157c3659389090a071ca9d8cb9263a215ca3e8009001a186c0b281cd012e0ec41b483a1077245741ddc717087610fc236852b28bd0ee612f802307720eec71e93991b8d0eee12f802326b20aac1118ddf127e26a406b43b99d9a4d646eb41dd8876077421f43b1890a1104a74843b1f3a517c32e806486d3008c3659389038e0da412d8dd91e7a4e6472741cd8d9651f430d931d0e5e062ca9d9411174a0cb49c481c7048202141d2825f08a60e1c1d481cd1c7a39b40fa8e02839b114c12f80230556))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc07541319fca00647884129819e3a1a07dd44b236900c694580ad134e00c2030c7530eae3d4a018c0612646001c05680a10d96435c37c8083008e48ac04780d71e2e00c4a6e89d12a7250441d7918d06163b7409482d901f60af41748c5d18be220c62d40fb80c6017409680fb2b6a0382018c061015a023c06b86cb0df218cc915804701064c8c00380a100620a1409f82a908c603846568c89113632aa018c02b2046419440392e9219e0d2c16d8edd02621c640184131826a04c41b5413598be31044448c5c82632fec10d41118fba20843d2849f09361552070c2d11e11031625080c480c3018436586f92646001c05680a108ce2eec0708f1721ae011c08881ed012e035c0ef95f901f50446056804724561cbc01780a1000e4c8c78b80e11776119c319862b02621f7438c813f006220848ad962525ce127c24d854f0bb20d54a088abf022104c605a80fb28ce322a094d5f9027d03ee6578cad110632aa077c31f1a7d038605686330c564c8c3ed90232bfa419401790d11e0a077c8ad838c818b03ec27d4007815a4b4400340c19dc2172c7724061934e02b2007c7fb066a1f42003c0ad134e001c0078061015a00ac242803f048202ae9df834721ad018636580ad001e0184033d0d7077a1be2030c00f000e018401f80631f3a019c24f917e80cf02b401593bf090a00fc1209537037e56c2030c485015a0314007935104620d2c1ad80c1015607bc06b8603000e00fc0338439087e117426381fb03960182033c0ad005612149a8834b06b64efc01f82412a6e1b2c07092f900ce04ec27081c323c61c4c420839f2746209a070c35b0d96117427a849f222503160078007018a02b401593bf090a00fc12093f90d96018c7ce84ef2a721be4094917e818b02b40078231039656c2060c0ad001e02ac36582950711022619c88530fa1018637d87130509003e003800f05ae02b2007c1ef015a54dc003863300560da4a9d84850d96180c00795fd00c209dc114827b044a406c4e8841d06a60f8c1f487330e5a1bc41e4808904de09ec01f81e1208a10e2044c633090a00fc120802b0d9611747ce84e125ce209cade95b501820314a4440618d96121400780610e661bc41f393dd07ca0fa41f180ad2a7607bc06b86332bfa180ca9b800700560da437e80df17e22f5c5ed8bd301121caa06fc0df1bae39f40c88e4c81bf0c8c6de81931b6902265f88bef11062fb2030c0ad000e00aca37953b0c66003cafe81ef0c0654dc1b48485007e090405080610bb202244e8841d06ce0ccc1c2917f036a013407092e7093e126c4e980de81c306d4026879f052213d460580df810636e45f38b6717d240845ec40898122001a030c485007e090422e882d26e1003e003800f015a0894030884101bd018616580ac801f02b4a9d81ef0c0654dc003863300560da4242803f0482084c365946f026a3f942ec80ef01c204c442086f125ce075c18b9057001e45fc06f80890936089c21c806101cf274c0738330801f121401f8241005651bc9738fe52a6e18cc1b48eed01c60c946dc802b2a6e084c8bf80df0112126c1138c1305f6003a098c485015a001c0f7953b2a6e18cc0158369026a3f9407780e106b60de4301803f245604c41868219058a0f0a10cc485015a54ec8bf8007245604c41ad8fe5005651bc0f7803f048254dc36583eb073e1cb49738089093650440fdc60302760c9a077c0ad2a6e18cc015836906f251bc242803f04821b2c07788410de24e5c973964106ca02a44f286cb0122020c0fd40ef815a54dc319802b06d20de4a9d81350c0600fc991922b043204c419b8227050603ec18684c701de0c9a1bcc03f005612141a58333071e08648bf88410ada127c7c64135815a00aca378485007e090422e937d105a3e7403384e101ea04d4973884110ea0e7c98383c285af5484242803f04821b2c0759112859708a411283c322fe209406f42c5866e0a0a10cd0cf07860eac412917e83df023c00341e38bae3cc2073c0e70ea61d5c7b240e79de61d4477f40e3991e316417a8c24801f324463e8c01191e1a349784007815a54dc365800f01ce001c37c952110a621040f1848501c6158c88941e38d9602b437c884110a65484a9b83510f4a158c8bf41c38d964a0c37d81bf90a657fa071c7a506c20864120828f001242c2003c0e7001e02b401780e31e0a4edc00340eb8ac62452073c00f015a548424286cb0ec64a0c8bf8257122e450a007d53b001e039c0fc860281cf039c162800f015a54ec36586fd21ae00bca088abf1e0a45fc1d783bd13a257e437c922b05ae18cc39794dd044a06fc22080eb01af4fcc06b40eb83863bb479280eb18562ff45fb8c2718521ea48e241c382220af20dfd51d251a1c5c24f8f91099a078c218411181d635ec76f82631e3d03ae07594d104c60e92075ce711c0e39041218ee481cf003ca9d84850d961d8c0f792910ddd003e056953b001e011e96b8602801f0b2c16280ad2a761b2c02382cb015a54ec16281c31dda121436586fd22fe03ac420802f0de215b49658495093e126c32f90d7157e3c141df83b701ae0c5c946939708da1ca427e807d064a3c940888cc9190633346478cd5190e1eec07383d3001d044677687551e9103ae16582c522fe02b40178f05008a4564075879f094606fc1bc83c281d7) (ReplayFast.packedGroup 6 0x129c02940e981d23cfa0a8d12b25621332088c1510a52234440f8111025503b62fb929c81d311fc78e40b981e605ea053d1e510ae094c98e93b5134e062c09781a1299d018e053952100c602e44408d27030502be42b931d27720a1a053c0af00c703b407485d5014e02e4440804b1e46217468c9521263a018c36786cd1c2226fc7239385256e417c30240ed8172220430180e90baa029c0258f231e362174a0895e51c22058c4df8bcd02e6391a074c0a7017239da053c0b91102012c5d280a705ce1d5c0c483ff01da217407486030c0a4c740bf957f06a20d7420e8c9681db005405c8ba51102012c07680ef03064edc6a140ed814e06241ff875705ce174405c8881033203b430141998096323c04b89d1068658845f58193032a36ea0c4c0a70eae174405c8ba51102012c067818910ba06a49db84870366066466a41b3aafe21dc410812a8353062442e80a70eae17445d280b91102012c6de8cf7058231cc0ccc1830c05062605c804b1d05060e0c193a481d3174444080e8830718140bfd31d03164844a5940a7809602e42e8817f014e21740c18ba51102579466a8605263a32e49da818b296611cc36786cd0012019429e801520be10e4689418382fe02e4025873f014f3a0c77580911b0e479470e80150042040c8d58f151ca615840ba90a9010e054c0ab8ddd07da550c0dc8441014e11cc98e417f817222040258603030605fc2e88881010e062477540e999aa03a443e914b282621dc82a83fd06960fd4643878f101e0bcc4048beb09fa064c0e28399002a2eac4c0853b2be226d466689e3199105fe2e8888102fe062642e95e519a9060e025873f008505fe2e88ddd1e723a0c77581950122361c7d38903126a1c1ca088e1c826b1cfc2e8885d2179042e00a810a825b005476e40b9810a04b478e812d0126060c0c481350302435c05c41358e82217409a82b70efe45740068abe826b22040259519282205fc09a808f2682171c63d8d911d7a103412d957b186d039e07392c0831304b40498ede830704b40258f22825b546405c816d2a3202e40964169858200d497f413f83d205aa05cc18110ae5044129931d27721bec367858d017204c60d083ab025d04b609695190126012c098813f062504d609a95e519aa31840fc82eb192d04fe42e873f0ba222041608135a82205fcaf28cd518c231ec0fc840d192e55ec17a8c368263024c08d412daa32024c02580ef1bba012c7758eb70eae023c0c085d1174a34e46c3803504b607dc18e845308a23b4c7a38f2f274e4da2077c04b008503a666a9413191d02360c185f90119039e4aa870a81c3439406cc9c728f5033631780cc81af2b54abd40c588e24b2a05cc16701d101ee932807a816b226c1594063a75a018a02fc45b00bd02263198088815b111c06c40658fc20192055c48706f9029636b82068033158c00c40a18c560662046c45b0c31018e0c4918e80c3116c0d4405f92e606da003c0072a7d01760039164809702b49688006806306ec6bc4019815213b2003c0a1000e34f401880191096528478640198142001c69e8031015a00641de90d6803302b40178019009602840038d3d0062435c1df82312286017c041805d0155017e02586cb091202840038d3d006202b4017801921ae0efc9569143196a02aa02ec35106c20a3a025c0a1000e34f40188857015a00648a180a1000e34f4018804b202a011c78b805f1776119cb12836f2452021406b805c80bf02b404780d70096018c05080071a7a00c486b86cb00321bd478b91431dba011c017901510a621041df82370416017c030832d18950186031805d00bf017c0318d1301c21e9418784990ab101766558c89111e02d2025c0ad003202840038d3d045600c200cc0a1000e34f401880ad0d9618ac31986f1068202840038d3d00621bc4056802f04260064025808d00c2405411282290172029407790d700ba018c02f812d026203148e385850b0e2e540d985571ea23a247ab832101cd03be1129015005e110407090d700ba017c09680c50aae161430140e3a0320fac3924061800e028469e80310032029437888570c06035c0778edd00c2038a077cf551ebe3bb43aa80e2814b023c046c007014234f401886f1009600641c0404b8d9612340ef82471251006604880a1000e34f401886f1015a2eec233808d0032405405c81310096161486b404b8142001c69e80310de202b45dd8467011a006480a80b9026220fca7b826d044a00bc077835b06ba0b2402592e70e4a04b4052906107ea031419495b5172a36e47ab8be117ba22a45f141318c06035c6448ca7195232ac33988a51ebd03be00380b90de248a4077408d800e006405c80a11a7a00c480a8bbb1e22119c3789603011a17fc2ec8cab194e19cc654408d815a0064114808d0262406482541318142001c69e8031003202e4098408d815a006413682290142001c69e8031202a02342338135203248a41e08cbd06b605a4ada804b025904d600380b9014234f401881318de203be1848724803302840038f1108ce34f401886f10d960c6c16482c7245240740988019125211c405680a1000e34f4018802f204608bc009835917763c4423386f1124e18ccb01884101de58fcaf9853301f503be78b8f090bba17447ac4031ab6200c40568489000e028436581c70256)) (q (ReplayFast.packedGroup 6 0x15847408e69215218dc7fb8e85031a018c7d3876d120239fc47a8fd8807b024c8f2814501be00f46d68db51b7a46ac6eb403d806a3e9c47f89011206247c47a8935138200f486b815b01fa0564081949102ca075422994c70b01056670d8ceb1c2e37cc31396231c3d03f607e8e34807b09e401e81591d6238ec8d58dfc82b300d47ec81591e7a393c8d58e1882b300d422d81590206014412c81650eda51c40bf41659ca246bc79f41599c36385c6f9876d0ba6588ca0d8e1f10b6212c2fb90de807b00d47408e691fb20a1c73f400988fe375479b8035012639ec01e96131c2a008408180091e66567c9b181952a862614480890308a6056c47a89351e6a435c02881d90eda4c2c12c83f700c60c6c79d82e5109a05940be40099e724db43688ecb0586451497089051206110422989c5126a448c4ec8f350c8200240ac870900d606342488268807b024c73d8e4b007a3ccc8d594111c2900f601a80931cf6392c8de8903126a240447a8191007a3abc86b94111c2a466ca7884531e6900f673d8fd91e6a472c004806b02b6061401e8e151e76040c9f981d4836305d42b09451090613942f6936d24be42dc8e991ce828b120c272855b028a2164137805f025642341fa964903620d7c30942478206174c136409588fa11fc14191e5012a37746ed8dd31b5a024c22881091b7a17944d382379b8609b46ec876d014e05d48e390a900123fdc9da8857256e4e149c685a9285502568f28093048e3cbc7968e791c26049c04a8ead005e471c724919b298e53a204ac021051205d485481331fee0e440c68fa7213e23fc22094e91fa21db404a82c303fe0a7204ad1c7001215847648237012a018c79842899c92466ca7482878eda029a123d1e5050e007c01082791bee435c09385e5238e056c6f98191048d0a1e22891e5050e049c84f8119031a064414482c326ae394a144c18d26ae394406f819d1c790a1e2288e811bee3a0ca87810925c2427c15b8e6d033a457414480de8507375479c8f371e4e1144a088e150042543c08492e1056e3b2c368915d001a01ac049815b1cf6468c8cd8f3326da392a13dc191233e46f213cc023004237f2134c15b03a902be3b780ae843b121c2ad826910b209bc10b812b22ea06bc10e887884ef121c02281c109d60376a14928c815f17dc05740c788b609e406e84bd018d09ce0c6819510b23d02137c5ed261d09b639d92a528ad05ae2c794d50482442a00bd15d002e05aa0f2d405090e01149db82dd069a095421f90a303c90946aa08fe706e1091e19e81d48287120c0a1415989060562071d36701c508ee16185672176055c0c683911f5e464211bc4830ace27640d38ec8845701ac854800d2176457476642299fa24fda113c2af1f91038e24280e308b63252071c7670cae12148e682730ffe004416480e320ae1c9423c92b882c305848ea4159a39613942b3906b002216fc1288158844b376c1708f4484370b0c6b741f18da207c210cc6d126d21be442681f8819b1dac3fe80cc842b22043b280f2840f097430e802526d507ee7a085cb1e5d036606c917a83f31de4025877683ef210437b41f3802a3c4a0f7c0151b9d07b621c92fd06550676241819c83d3005478641e18e861d547a341df9b9a066c72140f3805203cc77441b5a1c61c1a0ccc4870ac204ac7c893cb056e0e4414f829d1d8103ce014811481db11c444340e9802a08ea014c0e9038e03b47a68f21031600a474080f31ca201ac016c02d004e386c8d58d8481e73c8400a8f13134e3ad4427856126160e7405b8ed1094e3cb407987430eaa077c7a58f451b0a4a9c24286570046096c08692db00b2376c47b804512ee10fc268819881e7005478981e10556020c6ed8195057243fc8fd8f4b04ba06d2014c9a71d6a213c04785fb082e361401488d701e63b449ac833e83c307cc6c240299b0a3c84953845300523d120efc7430eaa3d2c0dad24d1e89049e081812681db11fc07640f98bee03e2093c10d1c2503b607481c703ae077c04b8f251af639dc4d38eab036a008c12d81e11c8e07a476381272b1603b478c911f021a3c248f681ed08820adc02c894d27d903b642785f7215e03b41fb81111c21049e73b8e4703d23b1c4d38eab04b6062c68c95210176049c79182b703da3c2410a8f19016e17dc5d4885483db123402286571f2210fc39283f527d107a64d38eab0562062c65c800d005a02947088f9302ba2f1a0f0c9a71d56008c427818b0ac201e49859455073a02dc7638f19223e3c2424381e12b16195c21f85a929750786243825b0176049c79182b70cae3e442d4843e83bf11fc0ef40f3910e0604079914b24f5077e0e381d701d23c940428dd11af6077c72390e51206270448088f5006a17ec4d3884f082e3aac0da914f11ae008c12d95571e32216c02885210a1e16720efc561110d075e98181c6818b121432b86d70189074e22d87fd0d8e5164a388655278d072e13f9616838f4c440e2d49f295d070e7368e9d03e63b220dfc6d705aa40da0dac28b028206d20dbc15d198d06d678f8eab03531d240d440c5818a05ea088c10303a502b66c68d95015a3d4a063c487008a4a34a8e952f0a523fd43078111018d06a630e9298834323f48874199821a173c29340b19fa207fc1b680b10535062608294271b1d060e631935480a7) (q (ReplayFast.packedGroup 6 0x2498592ed010a32e47408eb501be3944016825b1e963cfc3a18065810a4d8474092c51e59018ea4f8049974a0024173804906de019400482e7062a012c00986d100c601740c5931d072a1ddc04b825101da0774730406380ca00241738315009603f40314065ac1e002417383150096004c36880e103164c7442b80cb025e1a5c356862d0c520e8c21e806502d503de13e8dc31d623adc75c80e390ba05a2070c00905ce0c5436880e126163c1400682a7072211f47998dd51c2a0494725406384f20f7412d806281c30024173831504f2012c00991cb01c2038c031c47d1baa3f2c79c4049809600245d282e7276e121c02282cd034e01240388ca122925474108843f08da14c40c588570b2101265d293b700f603dc00482e70092018a07ec4532169018e9db807b090e069c985828100c503de24381a700120b9c02480f708825474946849f090e069c368930b00c615b434b81f681ef01240428487034e4edc025800901ee038423e8f331e7239ecacf92c509263c9c09a845b1e764a3424f957c81ef012c173827080930024173804881c7114408b40e18012096c1ee40df85a606fc6ed40dd85ce0b4c79f85d10051034695393611bb5031e6ee93611e5d0306173872f0eae00a2058c2c3232207fc7d74049a76e120c10b804b00c6069c166856320e245241ba40138da2004c02482a72306457202ac4830ab604ac3668217030217c48bb88a1216e0152051c9a70316215c98e86fb29661b343e580a30c7502be4258045090e4edc025821d23ee01fc8f281750ed611b403481ec8147011424393b70382126406e407f90964edc13591ff0d9a1bec13b958280e3121c9db86d100ba1be4a31910480c71b4424393b70432069c9b486f928c6577440d849f047d018609f921c80a70344263400980a600246b940538012014c025828c80ab13ac8e74053801211f477189a7001204b40048e9f00aa3bac23e8ee31a16548423f8ee900a60874030872f0e7e1cec77680c71dcd0186a908d0b043a3b9477580851ce2174c0308ee708a609b42498103026a381c776818700fd0186a908d0b090e502422d8655251a138402fc1c1034a12f4b13405380aa121c0048eeb08fa3b8ca908ee108a2014c77280c1010a39c4086826d1dce017c7208561034e05d495b860500c23e449e58ff707d6002c0f2406182ea1584425858f090e4adc02285a9251a10fc34d948680bf46ac13a405380123b8422880551dd611f47718d0b2a420214738810d0bca09b4773827700a61cfca438eec80a75484685826d1dce09dc0ce8ec103fe021424989a3134a016c7e888f50316014c0d5819880a750449668e07060e014a02ac00908fa3b8c09680552ace3a7a02ac47f1dd2342ca90805f00aa1cbc0bf4055aa42342c23f8ee900be01847728dcb006a3bac02a8ec10ef6451497f890110ba23d40bf8eed1fb21dac77340559dca008c6e5803500aa3b9c229825f049e15fc738818d2a9a060408f40559dd21b441498ee522de3bb403880e100a9018624190d50302025202fc47f1dd2372c01a8eeb1dc2114402f819d0da203048f28e0702e223d407b945a80bf372c3bd950f04e900ee030805e8013021c004803b0012018c6a4847d1afe361c0518d8123ca353c058802f21ae471c0ad8d59013602bc10d8cc68163353c6c380931abe06546b280b1058646440ff88ff123e3f4465c818b235e0a74005920f1ab102c66a78d6f043e02be6c18d8708fe36140498d5f0ba600546bc873b02ba026c4df8243198e217422082b71b1245748b892fc814700246a4847d1afe361c0498d5f002a35e40318d830e76548404a8d7d29d211b423f8d8523ca06746a781391ade04141618b9906222e1204ac1b10289018e00480630077012c01d40638012352423e8d7f19ca361c0498d5f012a36040ca847f1b0a1db40318d89109645bca4393af270618b46b28d6f03fe029c161919102ea1a9c11488fe812b00246a4847d1afe361c23f8d850eda02544d38d64812b00546bc819d1ade07fc0538175215208ea045c39123d50026004804b011611fc0f9408b8012012c23e9521010e11fc6ed8f37012a3d1422980a31c3600840498e810206524484f954311ea063479f89a51322022c7a640a3830e024c86b8e811d6a028c15a40958096021c6ed8035129e195c8f28ed11c3600840498e810206025472880e302ea3cb495390d72312427c75a88f3031a48541b64095a33646ac2209313254d00f615780b08013021c00440319c7a380c73691ab1d99002623e9521001207bc0f480151e2a344c23f8f1323ca383c01e8bbb015e00c201ec093019e040c01080150232466c9709543213e0adc722818d02ea08aa004c47d2a42025423f800923ca00f469c8ddd1e96387404980211d0609cc081909f08a63d1c057c76d02fd00f68f28093007a15840ba81b121ae02bc6ed8dad1b7a375c31b81030ba6377c03182370eda114c6ec40af82ea435c13c81b10ac200d406f80fd02060564480890311ea2704a48805108a609640b2819502fa074c09e8f451a5e02ba0e9c17521ae15840e986370eda34ec0bf41d385a6074c7a6417d8ba649aa0b2cf3f1e7a18dc3b680631e85056601a8fa700e64d8c8a2818d056e08ac79f40fd9c36385c31b9363032a174c70f890310ba4bba06fc03502ea) (ReplayFast.packedGroup 6 0x17c173804b1b0e0b0414986d123ca01746a7818b10ae087c097917b0336026c1c8938a80bf00240258d870e860b04672805f1ade0aac07390ff10ba06546c480651abd017e004804b1b0e0b0414986d122de36242e880d9043d0126004804b05ce015404b402d803600b46c2403b83fe0aaca86402d80362e9401889a70096361c004803b1ade0aec0168d810e86359496082ab132e039c4a98fe10c82216c42e89a912b654746c48441109600240258d870e860bfc180849304ba0fdc2e08d830ed6235a01dc02d1b02012c24393b700120b9c04281a700e247941668d5f0ac215740e091491a9e35646c1951d088207d2018c01b29a100b623e8d7f134e012c6c3800908fa35fc0ce8d6f057602146af8d65015e4b041558d891fc2256c9fd401b803600ec017800905ce3c12014c44123d9006e00d803b08fa269c79b401b8076012c00d89a70085006e5d28029007600c40048063010a012c0228487276e00bc024805f27b2006c4d489c5278a1904a8e80a1087e02ac10884e10a6e11f403f81a50c662144016407f935227149ea885b0bc60aec79a8f3304c604d41818f3b07ee213446a401b88fa269c79a8f331cf6174c00d405f809200c40048063010a0114243805f135226844e28941278a1904a04843f09a2269c1bb847d1e6639ec9e695391c95017e00482bb010a4edc23e805f2812116c320928d09a21384abe89a71e66567c3868f3a80bf269c1bb80c31e4d012601880090576018c86b815b010a012c0228487276e00bc02483750716190431c93c5003a277c4f389c50132247c4b289a908fa124c2e0805f09ca08748fe8f351cf6392c131814703920c0a02fc46d1092038494640498062002403190d702b602140228487276e4d8402489a91356271449c93c50c8210fc275957d134e017c23e8e7b1e4e3cec086944c80bf4fcc0f14049a6c20024031847d0092124c22889a71e4d01269b0862f090e085c042804b008a4edc01785c1109209aca4386cd114213c427580e1034a43bca6d81ad06ca4e3c86440318012018c86b80851cda01240cb91e502ea00c2024c04b02b64edc00480491d9e53ac02f8ec8809318bc9b08ec908a24f942f2810d135624e40ed83ff0091018e02582e70e5e078413e92c9109609c2024cc651da900ee0148009174a00ec0248ed11d6a376c9ac82b90556096c01a91a1254e54246588fc9044a0fdc3ab80c11e964ff47a6404980120b9c025877b0092370c01a8073120223d40318eb3135e0c5413c40638092370c0258eb700121d0cab08641006a0b9c3bd80731f6a268467e806307ba03dc04b80658302336a031c0631d5a116c891406380963adc3a1845127ca0f7402a8e68809300240318743009202ec6e38ecf08a658a2031c2e700961dec6ee8ed3006a5082024c00904b60b9c025877b0e8602ec6e38d01006a01ccb14890108a223d476483151d4a380c0818e6d011a065a01dc029001210945d282e7008a00ecaaa828b00920b4c7688eb502823d1415581ff0eaa114c042950d185a30347408f4b0c3e11b496280df184a03742ef871d1e6d0126004955500c601247598eb108a6021473485d30036269447a8059020650446fe40498012012caaa80491e8e3d0422980851d06174c00d89a5282223d49de8e1c8093002402581e101763b3c7668453010a39b42e9804904d9018e004804b03c255549db808500c639a49628ead043a0f72031c08500960784aaa93b700c63a0c9628f2f043a010a031c085009607849db80bb0386017e10e81968093040ca088e02807700a40048ba500763b4475a825b0092030405d8f4b26ca3cb49628bce8093002412d80291da20aac169806d010a4d8406880651d023cb43ab8743021a3d347a5805910da195c47983450e4900ee9db8009009600ec024940908b61904042928d09a213a4270806300be3a7475b8eb11cd24f142e989e113824f3423e8e3b1d5e05d42b0885729c9017e22d928d09c2502432a8487276e017c02580430176065a031c04b2afa09f2024c03b0096002403180491d6e3ab475884510b96124c09a8eb90ed611f40518eae8093002401d80630096096c062845100fe01240258063018a11449db80bb1d9a070c2e581810926336c09a8ed4818b3b2405d8f2e80ff002412d804b032e02ec797804983f60124961406380960b9c397847d0146099a024c10d010a3a0a01dc04b00da002404293610076070c0248ead1cd21144086847d0bca4f9475789ab0ab602bc49c91e51d72062c6fe940107fe06340ed90a902a6057471d404984b602ec06392c51d0500ee025872f0e8609f403f8042805b4e8c2c44029805a012400482e70052559ca4f4029805a01246ed800900523d1413184530eaa0b4c1738eb50516008c60680970afe527c23685f9031a309442c80dc805300b4024800905ce00a475a802f0736018a014c02d0092376c169800905ce00ec0608f3f0052220406280e31e9500ee0048049005a527c12d80231bb634cc5d284830076156c953817b1f963d2a016c049005a269ca4f40e1a3ca471c07a402d80120b9c016828b2aaa012421282d31e8a3ad40a0875508a630b40428c0d2aea187c23694eb01be309406e85e90bbe3d341248f3681bf11b40e685490a62305c5b78c1f0202040c24b84db136612ca016c06d0092)))) (q (q (ReplayFast.packedGroup 6 0x462030c0630085004e08d81270026043403081450bb604ecb0980c8828b01840a1d1e5023101862408127002601b427e8119008e00bc86b91c702b6041c03080c88277057c13d40779f6641f403b4063aa3200ac049808f00da0c54031803e824f024400f4123a00200c2009c06d09fa004a031c10700c60192078c1a30ace059ca0c40e7812600fa009c48100250366240811a8147012c10a40a1a9e605fa020c48b008101de7da8fb300ee08d40a440638212018a03fc101008f004c981804680e305740304063804600d412d916080c304348cd80611211011e023817519724c2c0058ff7026606341c88065016200c2023d1e50002041c00f8047019224240ae80618a2609ea000c127000203c202ac1950181011e08380c92336007a00bc8652b29004e08c8043002e011c051810b011e110496e8093002600fc160911b120a27140c086fd01fa548466d8055002a050c08b40138302435c049808f0dfa04ec03f8ce300e2018c66d80550582028409187410b9a217407380ab00d61b4400990a9001a457415380d907d602bc17193190ac2067c03095e70cb5028e04792a7021600ac0c08093007e4374029d0d700c9011e8f2810b00560604049803f21ae58a402980470145050e3a09110800300040c4413f80020b3a09ec001251d04ee0008ce6826b0004679412d80023962092c0011d1d048e0008d92823f000468b411b80023c8208cc0011e35045e0008f1c821700046e8410780023842080c0011e3103f60008d1881f7000467740f78002389207ac0011c5103c60008d5081df000471540ed800233c2074c0011bf1038e0008cec81c3000471040df80023c8a06ec0011ecd035e0008f7281a300046cb40cf80023a2a064c0011c8d031e0008df4818b000471f40c38002397a060c0011cb902be0008d5a815b000472b40ab800235c2052c0011b15028e0008eba814300046cc408b8002358203fc0011b1d01c60008d7480cb000475540638002359a02bc0011cd5014e0008dfe808f00d40d0911a802f000478d804323ca00040478093002e3be47138de91eca365488d8035120223d4aca910e802f060486b80011ba2000404787b9002d007e0008d7a802f00040478093059e060400f80470056005c7e59629004237fa00bc0010dfa54847048ef300aa04240108ef7213e07440c681df056e005c3bf40478002023c167828b08da011a00fc001015a435c000801f1a9637846f494b11b89007e00082cf003e3be46ca96291d65007e000805300d6007c7f18fcb1ddd014e0008d75222a362a023c0010dfa1dcc60687310e7a3bea021c0011ced00fe0008ede8077000478f403180023b1a015c001011e35ea00ac0011e49002678480018012020c0328313008601c4025806d01160024018800126ea0b7c13f862f00fe00ac5d28065002a0b0401d8461140a07ac86b8c350466457c11890ed04162e7c09183bf2b664e8c37c86cf007e1b1433391dd008e4ea461e8bfb18d100fe3fc95f10a7603ea01dc0090062000413f80710c5e01fc0de802b21ae08c401d80650215005603280090062000413f80710c5e022c03f802b0096435c11890ed002a28145cf8eed02460efc2f495b3273e03a48ee925d008e06cc142403b83960dfc06483bf02764e7c078898e802b00c486b803100e20004317800904fe08c4029807f01163bf4025806d26ea0b7c00a81bd0056028476e81cb01920efc02b81070c0e31ba000c03f0002022c03f80091dce018c3a191dd08ba00ec79e403f80021cec032803e814300c4036807100960adc800877a8003019485a941100fe028c050800081471cec051834909250006036808b00e2012c3bd807f0012268c4d0805b1f6a01cc03a8001000606441a18e4b1c921b946f940a3837a177c42440a180e200c486b808b001200ac036804b011b463480082090766035c117404380e2012c032804280630194045803100e2012c138403180ca00c4077807080630194018803f811601fc004811b0216477422e803b02d900c6032808b00fe00c408d810b08fa3ccc01d958508823ed44d093e51e4d00c603283dd0116046c046810b001200fc241803108be10ec3208997032d00c623e8f3500623b2a046c065022e022c032811b0216002401f8483048201c45d281a70286158c04690712c36518c11f408d80e2120c00480270da24db401f807f009650440f6844127ca26847da91df032211f4725407f80fe0194a69408b8122002203fc08f001101c623e847f1e6e0196981800880c70054788405f8ab617b485b885480bb0bc40bb81ab01160552024c34b05b900ee2e980092b0a06541608905120627144e087092876167a018c25d007500b67b4937f25d5001e36b82d5000e4ad4052401b804243a402c400988fe005400d8d790036005478980150036012c78a802d003600c44d38009002a3c445dd87431d5202ecb148ec51b9e02140e780cf23ca3c3c1238e0e806300b400d8009002a00c44d38ea880631d0c00a802304b602ec76286d123ca45bc7078f17006206ec1258f0f10ba05a46e78085019e46ac9858e44806300548f28e0f1f96373c04280cf02064a84a5b402d8216006e00d8d85005a006c5d28031009200241739566809300240258d871a9235940248d8100be360c12e805d007635ba02ec0091aca) (ReplayFast.packedGroup 6 0x27143a082c12221001604d960710ae0e442c6812f2745000e00180932822010c01380050122000a013c01300ae0402002c107003e0e0c08b4003a8221204047803f0582004c001800500aa033c0748e35004e557c0924055800a00fc0628107022e023c160955f0191001601f806d00ea4c2ca8c808f000a23fc88d802a800b3f4401880f3011d000e03681bd00ea120403b8027037a023c01f82c1002601b460a805523be23fc481891f1382022c07180fb018e03dc663929b0b924f6c0028003013e027450791bb0b420dcc1fc885f0132244c61181128133477c48088ff0582004c4be9003202e0e5c26d864f23b6034417b82448117120401381bd00aa44bc0644077837a023c01f801300da038403a812d01360644a418fb123bd01d61a1809680e7470401d40578902009a019c103237202f2013c11b004e00ca026c04d020e00fc08180be8067023c03980312822041c3689411261601dc02b803d0b26022c0198039011a06448978923120601d48ef82b722ba083c10691d11dba0244052408d815e02b2045d30b01b5015e062808b00ae03a471a91dd004a052c0944077818a010c01a804d261650443689265018a01b405a8c15012e3a4c07680c701de06448d485e100ee039404c89bb07220a9c152820f06224da49c181f710521f142be822d0f4901ce01e806d0062435c01786d11ffe463404683b306124342013c0c500e603c48ee94a1008600e40138e9128220324a7a810681e74b0403240f1803e03141324073807a037c048801f282203140218107058600d403988ff1fa203b42b38e912a7205cc005806502ae07fc9fb40ed806a036ea7a80c881a30b0c8df91d6818b05e40838093007e00ac062802111fe247c06c80f10192026c9c8839101a2546403240d19fa200d404792c100621b4490582a68183175468640af815e477406040c5811e446c01f408f807a037a00bc08f01a1000608580870232040404280d9007e010ca088083028e131c2ed813900022e8400b8607109a1dac9648ba316f20be417b82ed17222dac0878b86802f005c2368b92817f007c05dc0650012096c01b8ea48173019405d8030815702ac8de80c4816b04d4a7a80ec80df012c08d403d809600f408d8063a3ca047201ec04b0236004c080803d023a548407e814f04ae1b4c05a403d820e014c08b803d007602fc0378035009a03cc01f80d504c6018c01880b902324c2c06d40b9807e00eca9080fd0302435c032828b028206a40fc80b901f21c5436c40f3812602fe037803d004200d408b80430076040c9b1838311fe240408c891f11ea46bc02880c904be276c032403d820e00f403780bf0239036e0b080c8817f045c0108035012600fc06d80c901364394b0388ff017e0e4446f803103fa1b5c15340db807e036c7d39507031a0e9c01840db807e02cc05fc8ff1fa20ab4aae807081674c2c018403d80de00d408b804326c60e0c47f8119123e46bc064803d022e00fc05180b3002900f60ba80db21ae00c401e8064816b417c9e740b3820606549b1900b289101be0eb801e80c301bc0bb820480ab015483340538202004e00980df0096046c030805301660714ae982ee816703cc05a803500a601840828065020e096c0848ea5016623cc018805b0dae49e40a780c9017e0462082c093022903ce4d3811c81ab1cbc3a680f280a7047409980d5016a0414051803500c201b40c08117007e032409e801521ca17344808903085a23d44e080090b3e121432b84d1086e1104aab80528267047498580d5016a04140518035134e00fc0188065002a096c3a6831c81ab047427e80b5009a005c23680610302041486b80d4820b024c03040d582820a2c09f8c0901a700ec30e8064816b00ac030c061008501be2b0812a80c301bc025801300c2037a059c03504b646847524061838e47940304063855a43aa030c10700c202cc082806305ce13f403684c70232176c0b184ad235a0324985817300622d8c15c948b179241e49a1925680c302cc03681170232065403040b38166018c173824c8167046c05a844100c613f4059855b0912053c0bd80d50ab612240bd8031055a034c09d40d5a49a4be401d80310e1e1c7c5cd82ad057230fa05ac0630266493405a855b091205ec004803101aa0ab409dc0090062005415c9386816b493405a413380c602cc2ad848902f600ec01882b900e20ab410340b5822e44fc00440b3804e041408b85cf238e539c0644071934e0192031c03f00c601be00980de80c7071c8f28091038e13f409c8107003e046c037817500c6036c018406f803e041c03880c880c700d401084fd000205d486b8065055e07fc65c800b16c23fdc099818d07220e4c14d80b312a2254c5b988f5120a57bc1da83ad242601bc5bf8b8116ea115405a406189fa18042ed8107098e04142568ba103062f9a009c0630086004c00f802700c232e408c4061a822041c0828013003e176c8d68343019101560c8805480270134009806d00c6025a023c2a72a820a82009c12700c2043400991e52c2604642ed813b0191004e009804721ae049c030810d009a018c27e813929e2269c00b846d028a131c5c98147895a041a0a2c9a70231011e0938061021a013403184fd008e15bc2ed813b0192584c09c84c7020e12b40b1817316c5011e03684fd008e)) (q (ReplayFast.packedGroup 6 0x4c9c2839d2436269c08d80d51052213c30280650172005412d80df07fe0c14375895f01a623d49b2804c800f006400f8103235e064c0ae8111000e3ecc1ff8119125e00540c5884f24de0752005c01f05ce040c08b800b00ca0aac158803100de046c98586d101be032406080150326057400381f102320a2c0c58395027e2d7c9298bae801700bc4d38119000e3a4406440078b9246bc0c981b48007015c0298055007e001c015806f00aa00fc003800d0316000c0004007802606ac2b3953c8007041c02a803f000e000c0218019003e040c009848b001a00ac08d8217001600c415580650022003c1d9932f06ae493c0d78080802300fc06f80310576004c24582170032007c07e952101d618bc973812b0076004437682630e7a2dbc8c28b88801f015401f80030086041c006802b02364f3c08c800b00620aac0328019003e040c03480130916085c064809b02ba03f4a90800f0022478c0199624802306bc24591930ac6137c008938f0b7d003e02a803f0006010c083800d000e00ac08d800b00620aac0328019003e040c03480df0026122c07e9521004e04ac366800f002e45d48c9915f047201cc7ca8034801f214c0448339001e0f0c3fb841c804f00fc06f80310576004c245821701fa11e42b1921f2746019c8f1823d109a214c8c29093171a00545c1888f1715002e009848b042e006407e9521034e1b4416685630242002cb0d835710a644f2005c0df0026122c00f80fd2a4241c40204003820e010c00c801f0206004c24580fd2a42002c064815d0136017c08c802700c6037c00180470062021c01f802b0236069c03d856300ca096c5b4828b00674d84abe80332a4a0052031c06f0056015a005c0430032007c08180130356159c0b9808702a600fc0058007238e2d840b181188007041c0218019003e040c00980c902ba017c08c8001010e000c01f8299124a4e42023c013000e011a001c0430192057400c801f0206004c043803f000e0aec0158b7116f2046c03e84af09522d940c78003126e549400a85f3109a2dec2b88b808007047c2f1895325823f0c03282010406000c130822080bf4f3c0c594de80af015401f405380ae004a003c01300be06ac2b3941900be001c02981750239017e003800d0056014a003c0070026015401f805782de06140064055810e004a003c013000e011e043803e800f006409c81070076007c07f80130916010c131800709ca25cc1ba844124e201648fe88f311ee247c49a800d09ca004c8fe80c901360b9c0ad818b02324b3ca929391031a00541c88f910b7248041f982550c72011c16e40078076007c13182e7020e008400980091776119ca2780df00de001c01882ad25762fd2029c11b02b6010c00c80ff01fa5484009941102e6062c08381390192046404d93610066549400a884d00a500ce00c801f001200dc01089311266016c46f88f503fa02ec017803280a704e43b5957d0be61ff49dc8055285e236a020c073229200d61ba8008805700340c5811c804f010c00c801f020e040c08c81010272051c5bc400d80860324013802b0232003401a80398e9a1d0403780de801b010c06480270056003401c403d97760cba01cc119006b005406c811905ce006400f80fd2a42435c42690a9000201948c985f304b655f41458bb4801b009c01581190032007c1ff803500de046c06f90d700d6504405c8065001a041c12d915d02060adca928961060500d6013811d0057006400f855b2a0a269c9e7858b0236019408085ef04b60ac408680150e9a0ffc2f389610609009e0ae815f0286041a001c06f01be046c01382ff05fa1cf4001803a804f01bc06f811b056e0aec09140038c5e0ffc63280148003000c00040198106004a00bc36306be0d6c1a7848b008200640f394048027000c0854005803e045c083891d0191000e0018119011e004c00289a700ca4374981801e8027005c0098116802f005c02b89a700ca0244013803900ae014c87a808f000a4f3c04984a7044e010c083801f0062242498580c8804f005c004805700a600f403695210126025200bc1150009004e00980630009004e00181190026040401a802b020e023c021803f0582005c01380150192158405b4035824e041c01a802b000a010c9b188ff123e023c8d780c902ea435c0328227016500ae0738057011e00ac00290dd00e1009e04d81b6802f009cac2400580ea046c02b803d0426004c036805f03160014368806b26f6003404b82a32a920b8c1b0834d00ee005c06e40778da201ac00682a300da00f4aa482e3069a0d849bd8097000601fc00bc5f923d24994129885701961634650901325be0f2a002c18b0426000c036807710ae50449c9814d000a01fc2fc858d0abe04c49d14005807a004c06e801701ea035c06185f9000901de15f805f8126010c01e80df23ca041c001806d042601fca908091031601dc00f8901006a040c47a8ea504be00ec3b6805e80ef01ac006807722ba0c441294077a152000c036821300fe4794a9080930122215c02f807706320e441e5808b01560b0c05891d71f9e47d40c8808c8117215c9c294551fee12f42f68c630675017e65c800b0316215c04980a1014e4e341b1835d0f323fdc02f81b880ef215c1e3812f06324ed203ac065134e015e001811880ab02a42714027920a) (q (ReplayFast.packedGroup 4 0x7424e8150801b001c038400b800e01944d38119090201ba003c013010e001c1098003094e010c009803f2616032400c801f0046096c005811b28221b44083800502ba040c04d826b2332006c000890f088223dc4b9804c801700fc0038019003e096c98580c90426010c158811d03164794083815d02062ec49868b60800f5044083802500aa00fc003806f023a010ca0881070062015401f8025000e006400f810304b601bc009848d00960aac0ff82130006129c07e95210316002c069814105162ee45b6815d0272013c03080c88017041c081803f00de004c246800b11e623dc02d8fd1126a466414b80c9056e01e402e8081022e028c0c694490029002e0838103002601340148058800f004c003803101be4b044a8893d0556084c12d80b904461cbc01c8f930c36005495f811a800f020c00f400380ae010c00c801f2822041c0818003022e004c173800b000e03240b9930b0062003408c8163001e0054008860116c214d42a48bc1251a2efc004803d084e028c5e280df05762ef4a028255009204da008c0432822041c006811902c6000c08b85c9000e03240b9801900162f0a007c0432822041c006811902c6000c08b85c9000e03240b98019001622043018bc2801b010c00181172822041c00380c926160064005801f05ce) (ReplayFast.packedGroup 2 0x26021400980430006129c00380650016037c017800d0232000400c801f00aa00fca189539020e03240028c1b020600848cc848b001e243c486800911ee24cc01b807300a2549412c8015019a0362007c04500024d841ba8639005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37141 : (runProg 6 (evenMask 217) (s37141,get4 s37141 0) p37141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s37141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3097,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z842 1),Z3866,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1627 u30 30),Z5366,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2483 u104 104),Z7212,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R Z352 u69 69),Z3264,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1033,Z4272,Z1033,Z1033⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5616,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2659,(R (R Z7450 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z570,Z3385,Z570,Z570⟩,⟨(R Z1225 u8 8),Z4548,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2225,(R (R Z6412 u34 34) u98 98),Z2225,Z2225⟩,⟨Z2813,Z7673,Z2813,Z2813⟩⟩,⟨⟨(R u70 Z712 70),Z3593,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1424 91),(R Z4964 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z6843 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u57 Z2918 57),Z7826,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3143 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,(R Z4064 u86 86),Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5394,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2562 u34 34),(R Z7265 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u65 Z434 65),Z3280,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1089 u69 69) u86 86),(R Z4340 u86 86),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u121 Z2106 121),Z5761,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2679,(R Z7504 u104 104),Z2679,Z2679⟩⟩,⟨⟨Z598,Z3445,Z598,Z598⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4612,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2241,(R (R Z6546 u34 34) u98 98),Z2241,Z2241⟩,⟨Z2850,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z753,Z3689,Z753,Z753⟩,⟨(R u94 Z1481 94),Z5022,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6874,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 Z3193 94),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z951 27),Z4128,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1818,(R Z5457 u86 86),Z1818,Z1818⟩,⟨Z2594,(R (R Z7333 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨Z486,Z3303,Z486,Z486⟩,⟨Z1158,Z4404,Z1158,Z1158⟩,⟨Z2159,Z5787,Z2159,Z2159⟩,⟨Z2695,(R (R Z7568 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z617,Z3501,Z617,Z617⟩,⟨(R u27 Z1365 27),Z4676,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2262,Z6580,Z2262,Z2262⟩,⟨Z2868,(R (R Z7761 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z780,Z3754,Z780,Z780⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5094 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2435,Z7075,Z2435,Z2435⟩,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3232,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1006,Z4204,Z1006,Z1006⟩,⟨Z1864,(R Z5505 u86 86),Z1864,Z1864⟩,⟨Z2641,Z7378,Z2641,Z2641⟩⟩,⟨⟨Z512,Z3320,Z512,Z512⟩,⟨Z1198,Z4468,Z1198,Z1198⟩,⟨Z2198,(R (R Z5989 u34 34) u98 98),Z2198,Z2198⟩,⟨Z2766,(R (R Z7645 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨Z678,Z3548,Z678,Z678⟩,⟨(R u91 Z1391 91),(R Z4906 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R Z6785 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2887,(R Z7797 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u72 Z808 72),Z3822,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1572 27),Z5270,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2451,(R Z7137 u104 104),Z2451,Z2451⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3101,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z862 65),Z3876,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1631,Z5376,Z1631,Z1631⟩,⟨Z2488,(R Z7230 u104 104),Z2488,Z2488⟩⟩,⟨⟨(R u72 Z384 72),Z3268,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1037,Z4288,Z1037,Z1037⟩,⟨(R u101 Z1998 101),Z5710,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2663,Z7454,Z2663,Z2663⟩⟩,⟨⟨Z580,Z3412,Z580,Z580⟩,⟨(R u72 Z1233 72),Z4564,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2229,(R (R Z6455 u34 34) u98 98),Z2229,Z2229⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7733 u34 34) u98 98) u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u94 Z716 94),Z3614,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1428 91),Z4975,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2376 u102 102),(R (R Z6847 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2926 57),Z7848,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3158,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z4080,Z924,Z924⟩,⟨Z1775,Z5401,Z1775,Z1775⟩,⟨Z2568,(R Z7270 u104 104),Z2568,Z2568⟩⟩,⟨⟨(R u65 Z447 65),Z3284,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1094 u69 69),(R Z4356 u86 86),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2124,Z5770,Z2124,Z2124⟩,⟨Z2683,(R (R Z7522 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨Z604,Z3460,Z604,Z604⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4628,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2250,(R (R Z6553 u34 34) u98 98),Z2250,Z2250⟩,⟨Z2856,(R (R Z7749 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z760,Z3694,Z760,Z760⟩,⟨Z1493,Z5033,Z1493,Z1493⟩,⟨Z2415,Z6881,Z2415,Z2415⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z3197 94),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z4152,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1826,(R Z5463 u86 86),Z1826,Z1826⟩,⟨Z2601,(R (R Z7355 u34 34) u98 98),Z2601,Z2601⟩⟩,⟨⟨Z497,Z3307,Z497,Z497⟩,⟨Z1183,Z4420,Z1183,Z1183⟩,⟨Z2166,Z5798,Z2166,Z2166⟩,⟨Z2699,(R (R Z7590 u34 34) u98 98),Z2699,Z2699⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3512,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1378 91),Z4692,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2267,(R (R Z6738 u34 34) u98 98),Z2267,Z2267⟩,⟨Z2872,(R (R Z7765 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z787,Z3762,Z787,Z787⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5106,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2439,(R Z7099 u104 104),Z2439,Z2439⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z3240,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1014,Z4224,Z1014,Z1014⟩,⟨(R Z1868 u98 98),Z5535,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2647,(R (R Z7401 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z534,Z3326,Z534,Z534⟩,⟨Z1202,Z4496,Z1202,Z1202⟩,⟨Z2205,(R (R Z6194 u34 34) u98 98),Z2205,Z2205⟩,⟨(R u38 Z2772 38),(R (R Z7649 u34 34) u98 98),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u94 Z700 94),Z3566,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1395 27),(R Z4937 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),Z6800,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2894,(R Z7802 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u72 Z812 72),Z3829,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1586 91),Z5285,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2455,(R Z7148 u104 104),Z2455,Z2455⟩,Z3070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3106 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3882,Z878,Z878⟩,⟨(R u94 Z1643 94),Z5381,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2519 121),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3272,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1041,Z4304,Z1041,Z1041⟩,⟨Z2028,Z5735,Z2028,Z2028⟩,⟨Z2667,Z7468,Z2667,Z2667⟩⟩,⟨⟨Z588,Z3427,Z588,Z588⟩,⟨(R u72 Z1237 72),Z4580,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2233,(R (R Z6534 u34 34) u98 98),Z2233,Z2233⟩,⟨Z2834,(R (R Z7737 u34 34) u98 98),Z2834,Z2834⟩⟩,⟨⟨Z726,Z3620,Z726,Z726⟩,⟨Z1447,Z5003,Z1447,Z1447⟩,⟨(R Z2381 u102 102),(R Z6857 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3180 u30 30),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u86 86),Z4096,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1799,Z5408,Z1799,Z1799⟩,⟨Z2582,Z7282,Z2582,Z2582⟩⟩,⟨⟨Z462,Z3295,Z462,Z462⟩,⟨Z1108,Z4372,Z1108,Z1108⟩,⟨(R Z2138 u34 34),Z5775,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2687,(R (R Z7526 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨Z609,Z3470,Z609,Z609⟩,⟨Z1331,Z4644,Z1331,Z1331⟩,⟨Z2254,(R (R Z6558 u34 34) u98 98),Z2254,Z2254⟩,⟨Z2860,(R (R Z7753 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z771,Z3716,Z771,Z771⟩,⟨(R u94 Z1530 94),(R Z5073 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2424,Z7049,Z2424,Z2424⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3201,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),Z4168,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1836,(R Z5470 u86 86),Z1836,Z1836⟩,⟨Z2618,(R (R Z7359 u34 34) u98 98),Z2618,Z2618⟩⟩,⟨⟨Z504,Z3311,Z504,Z504⟩,⟨Z1188,Z4436,Z1188,Z1188⟩,⟨Z2170,Z5847,Z2170,Z2170⟩,⟨(R u101 Z2736 101),(R (R Z7594 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3521,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),Z4708,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2271,(R Z6756 u104 104),Z2271,Z2271⟩,⟨Z2876,(R Z7769 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z796,Z3778,Z796,Z796⟩,⟨(R u27 Z1558 27),(R Z5214 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2443,Z2443⟩,Z2998⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3247,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1019,Z4240,Z1019,Z1019⟩,⟨(R u101 Z1895 101),Z5559,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2651,(R (R Z7424 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z548 91),Z3351,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1208,Z4516,Z1208,Z1208⟩,⟨Z2214,(R Z6204 u104 104),Z2214,Z2214⟩,⟨Z2790,Z7654,Z2790,Z2790⟩⟩,⟨⟨Z704,Z3572,Z704,Z704⟩,⟨(R u27 Z1399 27),(R Z4952 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R Z6810 u104 104),Z2341,Z2341⟩,⟨Z2903,(R Z7808 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z819,Z3854,Z819,Z819⟩,⟨(R u91 Z1596 91),Z5297,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2465,Z7163,Z2465,Z2465⟩,Z3076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3136 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3886,Z894,Z894⟩,⟨Z1650,Z5387,Z1650,Z1650⟩,⟨Z2537,(R (R Z7253 u34 34) u98 98),Z2537,Z2537⟩⟩,⟨⟨Z406,Z3276,Z406,Z406⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4320 u86 86),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u121 Z2093 121),Z5750,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2675,Z7478,Z2675,Z2675⟩⟩,⟨⟨Z592,Z3437,Z592,Z592⟩,⟨(R u72 Z1247 72),Z4596,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2237,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2237,Z2237⟩,⟨Z2840,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z738,Z3651,Z738,Z738⟩,⟨(R Z1470 u30 30),Z5017,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2392,(R Z6862 u104 104),Z2392,Z2392⟩,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3186,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z935 u86 86),Z4112,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨(R Z2590 u98 98),Z7308,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z475,Z3299,Z475,Z475⟩,⟨Z1151,Z4388,Z1151,Z1151⟩,⟨Z2147,Z5780,Z2147,Z2147⟩,⟨Z2691,(R (R Z7530 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨Z613,Z3475,Z613,Z613⟩,⟨(R u94 Z1351 94),Z4660,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2258,(R (R Z6564 u34 34) u98 98),Z2258,Z2258⟩,⟨Z2864,(R (R Z7757 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z775,Z3729,Z775,Z775⟩,⟨(R u94 Z1538 94),Z5082,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2431,Z7061,Z2431,Z2431⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3205,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z989,Z4188,Z989,Z989⟩,⟨(R Z1844 u34 34),(R Z5490 u86 86),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2627,(R Z7370 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z508,Z3315,Z508,Z508⟩,⟨Z1194,Z4452,Z1194,Z1194⟩,⟨Z2193,Z5851,Z2193,Z2193⟩,⟨(R u101 Z2745 101),(R Z7607 u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3531,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z4724,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2275,(R (R Z6769 u34 34) u98 98),Z2275,Z2275⟩,⟨Z2881,Z7782,Z2881,Z2881⟩⟩,⟨⟨(R Z802 u8 8),Z3799,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1565 27),Z5240,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2447,(R (R Z7133 u34 34) u98 98),Z2447,Z2447⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3259,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1028,(R Z4256 u86 86),Z1028,Z1028⟩,⟨(R u101 Z1901 101),Z5571,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2655,(R (R Z7446 u34 34) u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z557 91),Z3357,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1216,Z4532,Z1216,Z1216⟩,⟨Z2221,Z6332,Z2221,Z2221⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7663 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u70 Z708 70),Z3578,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u27 Z1404 27),(R Z4957 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u38 Z2346 38),(R (R Z6839 u34 34) u98 98),(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R Z2911 u104 104),(R Z7813 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u72 Z823 72),Z3861,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1614,Z5330,Z1614,Z1614⟩,⟨Z2474,(R Z7194 u104 104),Z2474,Z2474⟩,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z849 1),Z3868,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R Z1628 u30 30),Z5370,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2485 u104 104),(R (R Z7217 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3265,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1034,Z4276,Z1034,Z1034⟩,⟨(R u101 Z1995 101),Z5634,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2660,(R (R Z7451 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z576,Z3386,Z576,Z576⟩,⟨(R Z1226 u8 8),Z4552,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2226,(R Z6418 u104 104),Z2226,Z2226⟩,⟨Z2815,Z7674,Z2815,Z2815⟩⟩,⟨⟨(R u94 Z713 94),Z3595,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1425 91),Z4968,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R (R Z6844 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u57 Z2923 57),Z7833,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z3144 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z4068,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5397,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2564 u34 34),(R Z7266 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u65 Z437 65),Z3281,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1091 u69 69) u86 86),(R Z4344 u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u121 Z2109 121),Z5765,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2680,Z7505,Z2680,Z2680⟩⟩,⟨⟨Z600,Z3446,Z600,Z600⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4616,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2242,(R (R Z6548 u34 34) u98 98),Z2242,Z2242⟩,⟨Z2853,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z754,Z3690,Z754,Z754⟩,⟨(R u94 Z1482 94),Z5025,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2411,Z6875,Z2411,Z2411⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z3194 94),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),Z4136,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1823,(R Z5460 u86 86),Z1823,Z1823⟩,⟨Z2595,(R Z7335 u104 104),Z2595,Z2595⟩⟩,⟨⟨Z489,Z3304,Z489,Z489⟩,⟨Z1164,Z4408,Z1164,Z1164⟩,⟨Z2162,Z5788,Z2162,Z2162⟩,⟨Z2696,(R Z7570 u104 104),Z2696,Z2696⟩⟩,⟨⟨Z621,Z3508,Z621,Z621⟩,⟨(R u27 Z1371 27),Z4680,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2263,Z6596,Z2263,Z2263⟩,⟨Z2869,(R (R Z7762 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨Z781,Z3755,Z781,Z781⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5095 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2436,(R (R Z7085 u34 34) u98 98),Z2436,Z2436⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3233,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1008,Z4212,Z1008,Z1008⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5506 u86 86),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2642,Z7384,Z2642,Z2642⟩⟩,⟨⟨(R u27 Z518 27),Z3321,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,Z4472,Z1199,Z1199⟩,⟨Z2200,(R (R Z5990 u34 34) u98 98),Z2200,Z2200⟩,⟨Z2768,(R (R Z7646 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z684,Z3550,Z684,Z684⟩,⟨(R u91 Z1392 91),Z4912,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),Z6789,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2889,(R Z7798 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z809,Z3823,Z809,Z809⟩,⟨(R u91 Z1580 91),Z5273,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2452,(R Z7145 u104 104),Z2452,Z2452⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3102,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z3879,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1632 u30 30),Z5377,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u57 Z2490 57),Z7231,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z385 72),Z3269,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1038,Z4292,Z1038,Z1038⟩,⟨(R u101 Z1999 101),Z5714,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2664,(R Z7461 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z582,Z3413,Z582,Z582⟩,⟨Z1234,Z4568,Z1234,Z1234⟩,⟨Z2230,(R (R Z6456 u34 34) u98 98),Z2230,Z2230⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7734 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z3615,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u91 Z1429 91),Z4976,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u102 102),(R Z6848 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2929 57),Z7849,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3166,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z4084,Z925,Z925⟩,⟨(R (R Z1786 u33 33) u39 39),Z5402,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2574,(R Z7271 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z450 65),Z3291,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1096,(R Z4360 u86 86),Z1096,Z1096⟩,⟨Z2129,Z5771,Z2129,Z2129⟩,⟨Z2684,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2684,Z2684⟩⟩,⟨⟨Z605,Z3463,Z605,Z605⟩,⟨Z1307,Z4632,Z1307,Z1307⟩,⟨Z2251,(R (R Z6554 u34 34) u98 98),Z2251,Z2251⟩,⟨Z2857,(R (R Z7750 u34 34) u98 98),Z2857,Z2857⟩⟩,⟨⟨Z765,Z3696,Z765,Z765⟩,⟨Z1499,Z5038,Z1499,Z1499⟩,⟨Z2416,Z6882,Z2416,Z2416⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z139,Z3198,Z139,Z139⟩,⟨(R u91 Z970 91),Z4156,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1827,(R Z5466 u86 86),Z1827,Z1827⟩,⟨Z2604,(R (R Z7356 u34 34) u98 98),Z2604,Z2604⟩⟩,⟨⟨Z498,Z3308,Z498,Z498⟩,⟨Z1184,Z4424,Z1184,Z1184⟩,⟨(R Z2167 u98 98),Z5799,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u101 Z2729 101),(R (R Z7591 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3515,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1379 91),Z4696,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2268,(R Z6740 u104 104),Z2268,Z2268⟩,⟨Z2873,(R (R Z7766 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z789,Z3763,Z789,Z789⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5156,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2440,(R (R Z7108 u34 34) u98 98),Z2440,Z2440⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),Z3241,(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102)⟩,⟨Z1015,Z4228,Z1015,Z1015⟩,⟨(R Z1869 u104 104),Z5544,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2648,(R Z7403 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u91 Z541 91),Z3337,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1203,Z4500,Z1203,Z1203⟩,⟨Z2207,(R (R Z6196 u34 34) u98 98),Z2207,Z2207⟩,⟨(R Z2775 u53 53),(R (R Z7650 u34 34) u98 98),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z701,Z3568,Z701,Z701⟩,⟨(R u27 Z1396 27),Z4943,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),Z6803,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2896,(R Z7803 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u72 Z814 72),Z3830,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1590 91),Z5294,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2458,(R Z7151 u104 104),Z2458,Z2458⟩,Z3073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z3883,Z883,Z883⟩,⟨(R u94 Z1646 94),Z5382,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2525 121),(R (R Z7250 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z3273,(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨Z1042,Z4308,Z1042,Z1042⟩,⟨(R (R Z2036 u8 8) u39 39),Z5736,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2670,Z7469,Z2670,Z2670⟩⟩,⟨⟨Z589,Z3432,Z589,Z589⟩,⟨(R u72 Z1244 72),Z4584,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2234,(R (R Z6536 u34 34) u98 98),Z2234,Z2234⟩,⟨Z2837,(R (R Z7738 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨Z728,Z3642,Z728,Z728⟩,⟨Z1461,Z5012,Z1461,Z1461⟩,⟨Z2382,(R Z6858 u104 104),Z2382,Z2382⟩,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z88,(R Z3181 u30 30),Z88,Z88⟩,⟨(R Z932 u86 86),Z4100,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1801,Z5409,Z1801,Z1801⟩,⟨Z2585,Z7290,Z2585,Z2585⟩⟩,⟨⟨Z465,Z3296,Z465,Z465⟩,⟨(R Z1117 u30 30),Z4376,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z2141 u34 34),Z5776,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2688,(R (R Z7527 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z610,Z3471,Z610,Z610⟩,⟨(R u94 Z1344 94),Z4648,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2255,(R (R Z6560 u34 34) u98 98),Z2255,Z2255⟩,⟨Z2861,(R (R Z7754 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z772,Z3718,Z772,Z772⟩,⟨(R u94 Z1532 94),Z5078,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2427,Z7050,Z2427,Z2427⟩,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u94 Z3202 94),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z979 91),Z4176,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1837,(R Z5472 u86 86),Z1837,Z1837⟩,⟨Z2621,(R (R Z7360 u34 34) u98 98),Z2621,Z2621⟩⟩,⟨⟨Z505,Z3312,Z505,Z505⟩,⟨Z1189,Z4440,Z1189,Z1189⟩,⟨Z2175,Z5848,Z2175,Z2175⟩,⟨(R u101 Z2738 101),(R (R Z7595 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3524,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),Z4712,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2272,Z6758,Z2272,Z2272⟩,⟨Z2877,(R Z7772 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z798 u8 8),Z3780,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),(R Z5215 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,(R (R Z7130 u34 34) u98 98),Z2444,Z2444⟩,(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3251,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1022,Z4244,Z1022,Z1022⟩,⟨(R u101 Z1896 101),Z5568,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2652,(R Z7426 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z550 91),Z3352,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1210,Z4520,Z1210,Z1210⟩,⟨Z2217,(R Z6264 u104 104),Z2217,Z2217⟩,⟨(R Z2800 u102 102),(R Z7660 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z3574,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u27 Z1400 27),(R Z4953 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R (R Z6819 u34 34) u98 98),Z2342,Z2342⟩,⟨(R Z2908 u104 104),(R Z7810 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u72 Z820 72),Z3858,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1597 91),(R Z5313 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2467,(R (R Z7178 u34 34) u98 98),Z2467,Z2467⟩,Z3077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3137 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z4052,Z896,Z896⟩,⟨Z1652,Z5388,Z1652,Z1652⟩,⟨Z2541,(R (R Z7254 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z411 1),Z3277,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4328 u86 86),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u121 Z2096 121),Z5751,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2676,Z7482,Z2676,Z2676⟩⟩,⟨⟨Z593,Z3439,Z593,Z593⟩,⟨(R Z1249 u86 86),Z4600,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2238,(R (R Z6542 u34 34) u98 98),Z2238,Z2238⟩,⟨Z2841,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,⟨(R u94 Z1475 94),Z5018,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3187,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4116,Z936,Z936⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R Z2591 u98 98),(R (R Z7310 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z478,Z3300,Z478,Z478⟩,⟨Z1152,Z4392,Z1152,Z1152⟩,⟨Z2150,Z5782,Z2150,Z2150⟩,⟨Z2692,(R Z7539 u104 104),Z2692,Z2692⟩⟩,⟨⟨Z614,Z3483,Z614,Z614⟩,⟨Z1357,Z4664,Z1357,Z1357⟩,⟨Z2259,(R (R Z6568 u34 34) u98 98),Z2259,Z2259⟩,⟨Z2865,(R (R Z7758 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z776,Z3742,Z776,Z776⟩,⟨(R u94 Z1539 94),Z5086,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2432,Z7066,Z2432,Z2432⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3211,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1001,Z4192,Z1001,Z1001⟩,⟨Z1852,(R Z5491 u86 86),Z1852,Z1852⟩,⟨Z2630,(R Z7371 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z509,Z3316,Z509,Z509⟩,⟨Z1195,Z4456,Z1195,Z1195⟩,⟨Z2194,Z5852,Z2194,Z2194⟩,⟨(R u101 Z2746 101),Z7626,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z671,Z3545,Z671,Z671⟩,⟨(R u91 Z1388 91),Z4728,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R Z6771 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2884,Z7784,Z2884,Z2884⟩⟩,⟨⟨(R Z803 u8 8),Z3811,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),Z5251,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2448,(R (R Z7134 u34 34) u98 98),Z2448,Z2448⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3260,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1029,Z4260,Z1029,Z1029⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5583,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2656,(R (R Z7447 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z558 91),Z3359,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1219,Z4536,Z1219,Z1219⟩,⟨Z2222,(R (R Z6362 u34 34) u98 98),Z2222,Z2222⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7664 u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u94 Z709 94),Z3579,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1421 91),(R Z4959 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2348,Z2348⟩,⟨(R u57 Z2915 57),Z7818,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z826,Z3862,Z826,Z826⟩,⟨Z1615,Z5333,Z1615,Z1615⟩,⟨Z2477,Z7203,Z2477,Z2477⟩,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3099,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z852,Z3874,Z852,Z852⟩,⟨(R Z1629 u30 30),Z5372,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2486 u104 104),(R Z7219 u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z3266,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1035,Z4280,Z1035,Z1035⟩,⟨(R u101 Z1996 101),Z5671,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2661,(R (R Z7452 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨(R Z1227 u8 8),Z4556,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2227,(R (R Z6453 u34 34) u98 98),Z2227,Z2227⟩,⟨Z2824,Z7682,Z2824,Z2824⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z3596,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u91 Z1426 91),Z4969,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R (R Z6845 u34 34) u98 98),Z2371,Z2371⟩,⟨(R u57 Z2924 57),Z7836,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3150 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z913,Z4072,Z913,Z913⟩,⟨Z1765,Z5399,Z1765,Z1765⟩,⟨(R Z2565 u34 34),(R Z7267 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u65 Z441 65),Z3282,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1092 u69 69) u86 86),(R Z4348 u86 86),(R (R Z1092 u69 69) u86 86),(R (R Z1092 u69 69) u86 86)⟩,⟨Z2112,Z5767,Z2112,Z2112⟩,⟨Z2681,Z7506,Z2681,Z2681⟩⟩,⟨⟨Z602,Z3447,Z602,Z602⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4620,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2243,(R (R Z6550 u34 34) u98 98),Z2243,Z2243⟩,⟨Z2854,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z755,Z3691,Z755,Z755⟩,⟨(R u94 Z1483 94),Z5026,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2412,Z6877,Z2412,Z2412⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3195,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z959,Z4140,Z959,Z959⟩,⟨Z1824,(R Z5461 u86 86),Z1824,Z1824⟩,⟨Z2597,(R (R Z7353 u34 34) u98 98),Z2597,Z2597⟩⟩,⟨⟨Z492,Z3305,Z492,Z492⟩,⟨Z1178,Z4412,Z1178,Z1178⟩,⟨(R Z2164 u98 98),Z5789,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2697,(R (R Z7588 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R Z639 u5 5),Z3509,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1372 27),Z4684,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2265,(R Z6602 u104 104),Z2265,Z2265⟩,⟨Z2870,(R (R Z7763 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z783,Z3756,Z783,Z783⟩,⟨(R u94 Z1549 94),(R Z5097 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2437,(R Z7087 u104 104),Z2437,Z2437⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z187,Z3234,Z187,Z187⟩,⟨Z1011,Z4216,Z1011,Z1011⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5507 u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2644,Z7387,Z2644,Z2644⟩⟩,⟨⟨(R u27 Z522 27),Z3323,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1200,Z4476,Z1200,Z1200⟩,⟨Z2201,(R (R Z5992 u34 34) u98 98),Z2201,Z2201⟩,⟨(R u38 Z2770 38),(R (R Z7647 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z3551,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u91 Z1393 91),(R Z4922 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),(R (R Z6796 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2890,(R Z7799 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z810,Z3824,Z810,Z810⟩,⟨(R u91 Z1584 91),Z5276,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2453,(R Z7146 u104 104),Z2453,Z2453⟩,Z3063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3103,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z868 65),Z3880,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u94 Z1635 94),Z5378,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u57 Z2503 57),Z7234,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u72 Z387 72),Z3270,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1039,Z4296,Z1039,Z1039⟩,⟨(R u101 Z2000 101),Z5716,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2665,(R Z7462 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z583,Z3415,Z583,Z583⟩,⟨(R u72 Z1235 72),Z4572,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2231,(R Z6462 u104 104),Z2231,Z2231⟩,⟨(R Z2831 u39 39),(R (R Z7735 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z724,Z3616,Z724,Z724⟩,⟨(R u91 Z1430 91),Z4978,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2379 u102 102),Z6849,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3172,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4088,Z929,Z929⟩,⟨(R (R Z1787 u33 33) u39 39),Z5404,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2578,Z7279,Z2578,Z2578⟩⟩,⟨⟨Z455,Z3292,Z455,Z455⟩,⟨Z1099,(R Z4364 u86 86),Z1099,Z1099⟩,⟨Z2130,Z5772,Z2130,Z2130⟩,⟨Z2685,(R (R Z7524 u34 34) u98 98),Z2685,Z2685⟩⟩,⟨⟨Z606,Z3465,Z606,Z606⟩,⟨(R Z1329 u30 30),Z4636,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2252,(R (R Z6555 u34 34) u98 98),Z2252,Z2252⟩,⟨Z2858,(R (R Z7751 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z768,Z3707,Z768,Z768⟩,⟨(R u94 Z1527 94),Z5039,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2418,(R (R Z7043 u34 34) u98 98),Z2418,Z2418⟩,(R u57 Z2949 57)⟩⟩,⟨⟨⟨Z141,(R u94 Z3199 94),Z141,Z141⟩,⟨(R u91 Z971 91),Z4160,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1828,(R Z5467 u86 86),Z1828,Z1828⟩,⟨Z2606,(R (R Z7357 u34 34) u98 98),Z2606,Z2606⟩⟩,⟨⟨Z500,Z3309,Z500,Z500⟩,⟨Z1186,Z4428,Z1186,Z1186⟩,⟨(R Z2168 u98 98),Z5819,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u101 Z2732 101),(R (R Z7592 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3517,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1380 91),Z4700,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2269,Z6745,Z2269,Z2269⟩,⟨Z2874,(R (R Z7767 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨Z790,Z3775,Z790,Z790⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨Z2441,(R Z7110 u104 104),Z2441,Z2441⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨Z300,Z3245,Z300,Z300⟩,⟨Z1016,Z4232,Z1016,Z1016⟩,⟨(R (R Z1870 u98 98) u104 104),Z5550,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2649,(R (R Z7413 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z544 91),Z3339,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1205,Z4504,Z1205,Z1205⟩,⟨Z2209,(R Z6201 u104 104),Z2209,Z2209⟩,⟨Z2780,(R (R Z7651 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u70 Z702 70),Z3569,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u27 Z1397 27),Z4946,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,Z6804,Z2325,Z2325⟩,⟨Z2898,(R Z7804 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u72 Z817 72),Z3833,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1591 91),Z5295,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2462,Z7153,Z2462,Z2462⟩,Z3074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3118 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,Z3884,Z888,Z888⟩,⟨(R u94 Z1647 94),Z5383,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2529 121),(R (R Z7251 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z396 72),Z3274,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1044,Z4312,Z1044,Z1044⟩,⟨Z2064,Z5737,Z2064,Z2064⟩,⟨Z2673,Z7474,Z2673,Z2673⟩⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨Z1245,Z4588,Z1245,Z1245⟩,⟨Z2235,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2235,Z2235⟩,⟨Z2838,(R (R Z7739 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨Z733,Z3645,Z733,Z733⟩,⟨Z1467,Z5013,Z1467,Z1467⟩,⟨Z2388,(R Z6859 u104 104),Z2388,Z2388⟩,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3182 u30 30),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z4104,Z933,Z933⟩,⟨Z1811,Z5412,Z1811,Z1811⟩,⟨(R Z2588 u98 98),(R (R Z7297 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z471,Z3297,Z471,Z471⟩,⟨(R (R Z1121 u6 6) u30 30),Z4380,(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R Z2143 u34 34),Z5778,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2689,(R (R Z7528 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨Z611,Z3472,Z611,Z611⟩,⟨Z1348,Z4652,Z1348,Z1348⟩,⟨Z2256,(R (R Z6561 u34 34) u98 98),Z2256,Z2256⟩,⟨Z2862,(R (R Z7755 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨Z773,Z3719,Z773,Z773⟩,⟨(R u94 Z1533 94),Z5079,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2429,(R (R Z7058 u34 34) u98 98),Z2429,Z2429⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u94 Z3203 94),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),Z4180,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1838,(R Z5481 u86 86),Z1838,Z1838⟩,⟨Z2623,(R (R Z7361 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨Z506,Z3313,Z506,Z506⟩,⟨Z1190,Z4444,Z1190,Z1190⟩,⟨Z2181,Z5849,Z2181,Z2181⟩,⟨(R u101 Z2740 101),(R (R Z7596 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3525,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),Z4716,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2273,Z6760,Z2273,Z2273⟩,⟨Z2878,(R Z7775 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z799 u8 8),Z3783,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),(R Z5221 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,(R (R Z7131 u34 34) u98 98),Z2445,Z2445⟩,(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3252,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1025,Z4248,Z1025,Z1025⟩,⟨(R u101 Z1898 101),Z5569,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2653,(R (R Z7444 u34 34) u98 98),Z2653,Z2653⟩⟩,⟨⟨(R u91 Z554 91),Z3353,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1212,Z4524,Z1212,Z1212⟩,⟨Z2219,(R (R Z6310 u34 34) u98 98),Z2219,Z2219⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7661 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u70 Z706 70),Z3575,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1401 27),(R Z4955 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u38 Z2343 38),(R Z6821 u104 104),(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R Z2909 u104 104),(R Z7811 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u72 Z821 72),Z3859,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1598 91),(R Z5317 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2471,(R Z7180 u104 104),Z2471,Z2471⟩,Z3089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3138 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4056,Z898,Z898⟩,⟨Z1657,Z5390,Z1657,Z1657⟩,⟨Z2554,(R (R Z7255 u34 34) u98 98),Z2554,Z2554⟩⟩,⟨⟨(R u1 Z417 1),Z3278,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4332 u86 86),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u121 Z2100 121),Z5752,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2677,(R (R Z7491 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z595,Z3441,Z595,Z595⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4604,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2239,(R (R Z6544 u34 34) u98 98),Z2239,Z2239⟩,⟨Z2843,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z747,Z3658,Z747,Z747⟩,⟨(R u94 Z1476 94),Z5020,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6870,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z3188 94),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z4120,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,(R Z5424 u86 86),Z1815,Z1815⟩,⟨(R Z2592 u98 98),(R (R Z7322 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z480,Z3301,Z480,Z480⟩,⟨Z1154,Z4396,Z1154,Z1154⟩,⟨Z2155,Z5783,Z2155,Z2155⟩,⟨Z2693,(R Z7540 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z615,Z3491,Z615,Z615⟩,⟨(R u27 Z1363 27),Z4668,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2260,(R Z6570 u104 104),Z2260,Z2260⟩,⟨Z2866,(R (R Z7759 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z777,Z3750,Z777,Z777⟩,⟨(R u94 Z1542 94),(R Z5088 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2433,(R (R Z7072 u34 34) u98 98),Z2433,Z2433⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3219,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1002,(R Z4196 u86 86),Z1002,Z1002⟩,⟨Z1853,(R Z5492 u86 86),Z1853,Z1853⟩,⟨Z2632,(R Z7372 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z510,Z3317,Z510,Z510⟩,⟨Z1196,Z4460,Z1196,Z1196⟩,⟨Z2195,Z5857,Z2195,Z2195⟩,⟨Z2753,(R (R Z7643 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z672,Z3546,Z672,Z672⟩,⟨(R u91 Z1389 91),Z4732,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),Z6775,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2885,Z7790,Z2885,Z2885⟩⟩,⟨⟨Z804,Z3818,Z804,Z804⟩,⟨(R u27 Z1570 27),Z5258,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,(R (R Z7135 u34 34) u98 98),Z2449,Z2449⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3262,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1030,Z4264,Z1030,Z1030⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5601,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2657,(R (R Z7448 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨Z560,Z3382,Z560,Z560⟩,⟨(R Z1222 u8 8),Z4540,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2223,(R (R Z6364 u34 34) u98 98),Z2223,Z2223⟩,⟨Z2806,Z7667,Z2806,Z2806⟩⟩,⟨⟨Z710,Z3589,Z710,Z710⟩,⟨(R u91 Z1422 91),(R Z4962 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2352 u45 45),(R (R Z6841 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u57 Z2916 57),Z7822,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z830,Z3863,Z830,Z830⟩,⟨Z1616,Z5356,Z1616,Z1616⟩,⟨Z2480,(R (R Z7205 u34 34) u98 98),Z2480,Z2480⟩,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3100,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z859 65),Z3875,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1630 u30 30),Z5375,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2487 u104 104),(R (R Z7228 u34 34) u98 98),(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3267,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1036,Z4284,Z1036,Z1036⟩,⟨(R u101 Z1997 101),Z5689,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2662,(R Z7453 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨Z1232,Z4560,Z1232,Z1232⟩,⟨Z2228,(R (R Z6454 u34 34) u98 98),Z2228,Z2228⟩,⟨(R (R Z2827 u39 39) u53 53),Z7683,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u70 Z715 70),Z3613,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1427 91),Z4970,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R (R Z6846 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u57 Z2925 57),Z7839,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3155,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z918,Z4076,Z918,Z918⟩,⟨Z1773,Z5400,Z1773,Z1773⟩,⟨(R Z2567 u34 34),(R Z7268 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u65 Z443 65),Z3283,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1093 u69 69) u86 86),(R Z4352 u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2117,Z5769,Z2117,Z2117⟩,⟨Z2682,Z7507,Z2682,Z2682⟩⟩,⟨⟨Z603,Z3452,Z603,Z603⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4624,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2245,(R (R Z6552 u34 34) u98 98),Z2245,Z2245⟩,⟨Z2855,(R (R Z7748 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z758,Z3692,Z758,Z758⟩,⟨Z1487,Z5029,Z1487,Z1487⟩,⟨Z2414,Z6879,Z2414,Z2414⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3196,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z964 91),Z4148,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1825,(R Z5462 u86 86),Z1825,Z1825⟩,⟨Z2600,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2600,Z2600⟩⟩,⟨⟨Z495,Z3306,Z495,Z495⟩,⟨Z1181,Z4416,Z1181,Z1181⟩,⟨(R Z2165 u98 98),Z5793,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2698,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3510,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1377 27),Z4688,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2266,(R Z6608 u104 104),Z2266,Z2266⟩,⟨Z2871,(R (R Z7764 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z784,Z3757,Z784,Z784⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5098 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2438,(R (R Z7097 u34 34) u98 98),Z2438,Z2438⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z191,Z3239,Z191,Z191⟩,⟨Z1013,Z4220,Z1013,Z1013⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5508 u86 86),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2646,Z7399,Z2646,Z2646⟩⟩,⟨⟨(R u27 Z531 27),Z3325,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,Z4488,Z1201,Z1201⟩,⟨Z2203,(R Z6000 u104 104),Z2203,Z2203⟩,⟨Z2771,(R (R Z7648 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u70 Z699 70),Z3564,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1394,Z4930,Z1394,Z1394⟩,⟨(R u101 Z2317 101),(R Z6798 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2892,(R Z7801 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u72 Z811 72),Z3825,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1585 91),Z5278,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2454,(R Z7147 u104 104),Z2454,Z2454⟩,Z3069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z875 65),Z3881,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1641,Z5379,Z1641,Z1641⟩,⟨(R u121 Z2516 121),(R (R Z7248 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z3271,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1040,Z4300,Z1040,Z1040⟩,⟨(R Z2009 u104 104),Z5734,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2666,(R Z7463 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z587,Z3417,Z587,Z587⟩,⟨Z1236,Z4576,Z1236,Z1236⟩,⟨Z2232,(R (R Z6533 u34 34) u98 98),Z2232,Z2232⟩,⟨Z2833,(R (R Z7736 u34 34) u98 98),Z2833,Z2833⟩⟩,⟨⟨Z725,Z3619,Z725,Z725⟩,⟨Z1446,Z4988,Z1446,Z1446⟩,⟨(R Z2380 u102 102),(R Z6856 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3179,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z930 u86 86),Z4092,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5405,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2580,Z7281,Z2580,Z2580⟩⟩,⟨⟨Z459,Z3293,Z459,Z459⟩,⟨Z1102,(R Z4368 u86 86),Z1102,Z1102⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨Z2686,(R (R Z7525 u34 34) u98 98),Z2686,Z2686⟩⟩,⟨⟨Z608,Z3469,Z608,Z608⟩,⟨(R Z1330 u30 30),Z4640,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2253,(R (R Z6556 u34 34) u98 98),Z2253,Z2253⟩,⟨Z2859,(R (R Z7752 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z770,Z3708,Z770,Z770⟩,⟨(R u94 Z1529 94),Z5057,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2420,(R Z7045 u104 104),Z2420,Z2420⟩,(R u57 Z2950 57)⟩⟩,⟨⟨⟨Z161,(R u94 Z3200 94),Z161,Z161⟩,⟨(R u91 Z973 91),Z4164,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1835,(R Z5468 u86 86),Z1835,Z1835⟩,⟨Z2613,(R (R Z7358 u34 34) u98 98),Z2613,Z2613⟩⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨Z1187,Z4432,Z1187,Z1187⟩,⟨(R Z2169 u98 98),Z5820,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u101 Z2734 101),(R (R Z7593 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z647,Z3519,Z647,Z647⟩,⟨(R u91 Z1381 91),Z4704,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2270,(R (R Z6754 u34 34) u98 98),Z2270,Z2270⟩,⟨Z2875,(R (R Z7768 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨Z793,Z3776,Z793,Z793⟩,⟨(R u27 Z1554 27),Z5201,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2442,(R (R Z7128 u34 34) u98 98),Z2442,Z2442⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3246,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1018,Z4236,Z1018,Z1018⟩,⟨(R u101 Z1894 101),Z5552,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2650,(R Z7415 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z546 91),Z3341,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z4508,Z1206,Z1206⟩,⟨Z2211,(R Z6203 u104 104),Z2211,Z2211⟩,⟨Z2781,(R Z7652 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u94 Z703 94),Z3570,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1398 27),Z4948,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R (R Z6808 u34 34) u98 98),Z2329,Z2329⟩,⟨Z2900,(R Z7807 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u72 Z818 72),Z3835,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1592 91),Z5296,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,Z7154,Z2464,Z2464⟩,Z3075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3132 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z890,Z3885,Z890,Z890⟩,⟨(R u94 Z1648 94),Z5386,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2532 121),(R (R Z7252 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3275,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4316 u86 86),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u57 Z2067 57),Z5749,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2674,Z7475,Z2674,Z2674⟩⟩,⟨⟨Z591,Z3434,Z591,Z591⟩,⟨(R u72 Z1246 72),Z4592,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2236,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2236,Z2236⟩,⟨Z2839,(R (R Z7740 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z734,Z3647,Z734,Z734⟩,⟨(R Z1469 u30 30),Z5014,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2389,(R Z6861 u104 104),Z2389,Z2389⟩,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3184 u30 30),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z934 u86 86),Z4108,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1812,Z5414,Z1812,Z1812⟩,⟨Z2589,Z7300,Z2589,Z2589⟩⟩,⟨⟨Z472,Z3298,Z472,Z472⟩,⟨Z1148,Z4384,Z1148,Z1148⟩,⟨Z2144,Z5779,Z2144,Z2144⟩,⟨Z2690,(R (R Z7529 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨Z612,Z3473,Z612,Z612⟩,⟨(R u94 Z1350 94),Z4656,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2257,(R (R Z6562 u34 34) u98 98),Z2257,Z2257⟩,⟨Z2863,(R (R Z7756 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z774,Z3722,Z774,Z774⟩,⟨(R u94 Z1536 94),Z5081,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2430,(R Z7060 u104 104),Z2430,Z2430⟩,(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z165,(R u94 Z3204 94),Z165,Z165⟩,⟨Z985,Z4184,Z985,Z985⟩,⟨(R Z1842 u34 34),(R Z5487 u86 86),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2626,(R Z7362 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z507,Z3314,Z507,Z507⟩,⟨Z1193,Z4448,Z1193,Z1193⟩,⟨Z2188,Z5850,Z2188,Z2188⟩,⟨(R u101 Z2742 101),(R Z7606 u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3530,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),Z4720,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2274,Z6761,Z2274,Z2274⟩,⟨Z2879,Z7781,Z2879,Z2879⟩⟩,⟨⟨(R Z801 u8 8),Z3784,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),Z5228,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2446,(R (R Z7132 u34 34) u98 98),Z2446,Z2446⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3258,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1027,Z4252,Z1027,Z1027⟩,⟨(R u101 Z1899 101),Z5570,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2654,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u91 Z555 91),Z3355,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1214,Z4528,Z1214,Z1214⟩,⟨Z2220,(R (R Z6312 u34 34) u98 98),Z2220,Z2220⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7662 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u94 Z707 94),Z3577,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1403 27),(R Z4956 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z6823,Z2345,Z2345⟩,⟨(R Z2910 u104 104),(R Z7812 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z822,Z3860,Z822,Z822⟩,⟨Z1606,(R Z5320 u86 86),Z1606,Z1606⟩,⟨Z2473,(R (R Z7192 u34 34) u98 98),Z2473,Z2473⟩,Z3090⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3142 121),Z35,Z35⟩,⟨Z901,Z4060,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5393,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2556,(R (R Z7256 u34 34) u98 98),Z2556,Z2556⟩⟩,⟨⟨(R u1 Z424 1),Z3279,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1083,(R Z4336 u86 86),Z1083,Z1083⟩,⟨(R u121 Z2102 121),Z5760,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2678,(R (R Z7502 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4608,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2240,(R (R Z6545 u34 34) u98 98),Z2240,Z2240⟩,⟨Z2845,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z751,Z3660,Z751,Z751⟩,⟨(R u94 Z1477 94),Z5021,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6873,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3192,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z4124,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1817,(R Z5427 u86 86),Z1817,Z1817⟩,⟨(R Z2593 u98 98),(R Z7324 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z481,Z3302,Z481,Z481⟩,⟨Z1156,Z4400,Z1156,Z1156⟩,⟨Z2156,Z5785,Z2156,Z2156⟩,⟨Z2694,(R Z7541 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z616,Z3495,Z616,Z616⟩,⟨(R u27 Z1364 27),Z4672,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2261,(R Z6572 u104 104),Z2261,Z2261⟩,⟨Z2867,(R (R Z7760 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z778,Z3752,Z778,Z778⟩,⟨(R u94 Z1545 94),(R Z5092 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2434,(R Z7074 u104 104),Z2434,Z2434⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3225,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1005,Z4200,Z1005,Z1005⟩,⟨Z1854,(R Z5493 u86 86),Z1854,Z1854⟩,⟨Z2639,(R Z7375 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z511,Z3319,Z511,Z511⟩,⟨Z1197,Z4464,Z1197,Z1197⟩,⟨Z2197,Z5863,Z2197,Z2197⟩,⟨Z2764,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z675,Z3547,Z675,Z675⟩,⟨(R u91 Z1390 91),Z4905,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R (R Z6783 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2886,Z7793,Z2886,Z2886⟩⟩,⟨⟨(R u72 Z805 72),Z3820,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1571 27),Z5261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2450,(R (R Z7136 u34 34) u98 98),Z2450,Z2450⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3263,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1031,Z4268,Z1031,Z1031⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5604,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2658,(R (R Z7449 u34 34) u98 98),Z2658,Z2658⟩⟩,⟨⟨Z565,Z3384,Z565,Z565⟩,⟨(R Z1224 u8 8),Z4544,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2224,(R (R Z6410 u34 34) u98 98),Z2224,Z2224⟩,⟨Z2811,Z7669,Z2811,Z2811⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z3591,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u91 Z1423 91),(R Z4963 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2362,(R (R Z6842 u34 34) u98 98),Z2362,Z2362⟩,⟨(R u57 Z2917 57),Z7823,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z836 1),Z3864,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1626,Z5363,Z1626,Z1626⟩,⟨(R Z2482 u104 104),(R Z7207 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37141 ok37141)
