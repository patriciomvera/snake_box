import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s36669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 1062977069904625752) (lf 57349)) (node (lf 15503515811) (lf 963877534721294388) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 1144050653250650140) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 129757271015475) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805698697) (lf 3162411) (lf 10805698697) (lf 10805698697)) (node (lf 131404458745999) (lf 1080990367493259366) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110882003) (lf 9297996775047603634216) (lf 122610110882003) (lf 122610110882003)) (node (lf 1974385) (lf 8781343814799604269076) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 3375457) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515671) (lf 9371846792941266337816) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 9372026952319524274228) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 93469226123296) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 1080971123154092056) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 1026919677798285340) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 9150548947436481200212) (lf 15369789603) (lf 15369789603)) (node (lf 1153060609606910172) (lf 122057602613296) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 1116999922454822970) (lf 97318121824393) (lf 97318121824393)) (node (lf 127557845983368) (lf 9297969747952281223198) (lf 127557845983368) (lf 127557845983368)) (node (lf 9150666052579048063144) (lf 93467615510536) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686383) (lf 900803493189877784) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 9150611973642008690728) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419314353) (lf 8781442893991406600212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 8855473066865280729112) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 8486529196882861523002) (lf 53332690001951) (lf 53332690001951)) (node (lf 2039929) (lf 990910676015448096) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293661) (lf 131954482479132) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 954868679756480540) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070778040484) (lf 1112516660436992008) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358756543) (lf 1802300) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 163830319898658) (lf 1026930679290298440) (lf 163830319898658) (lf 163830319898658)) (node (lf 5839167571) (lf 9371846796239801221150) (lf 5839167571) (lf 5839167571)) (node (lf 16175177963) (lf 1071977666720940040) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136316053) (lf 3309885) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 9150296712871999160344) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 8412616113201252728878) (lf 66526963769369) (lf 66526963769369)) (node (lf 811059) (lf 8781623037976501747732) (lf 811059) (lf 811059))) (node (node (lf 119857371898002) (lf 3449251) (lf 119857371898002) (lf 119857371898002)) (node (lf 16711622809) (lf 1116979577059786780) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 9150539929242110165056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445854497302006923448) (lf 1071946878650122276) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1335331) (lf 1116999920575774750) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 1135017065582231580) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 12013879338) (lf 131407143297191) (lf 131407143297191)) (node (lf 70927023743041) (lf 140750776959046) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13490266249) (lf 3490079) (lf 13490266249) (lf 13490266249)) (node (lf 1941681) (lf 1035945575126450262) (lf 1941681) (lf 1941681)) (node (lf 134705007239381) (lf 8412499016312405999656) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203907735787) (lf 118756785979406) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 3342663) (lf 14429642899) (lf 14429642899)) (node (lf 134702322458773) (lf 9150395792063801491480) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762026697) (lf 9297996781644673400884) (lf 136903762026697) (lf 136903762026697)) (node (lf 1728691) (lf 118757591285786) (lf 1728691) (lf 1728691))) (node (node (lf 52231030448159) (lf 3506559) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738222026781) (lf 1144006672784883740) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025212065) (lf 9150539933640156676168) (lf 123710025212065) (lf 123710025212065)) (node (lf 1711438235534573684) (lf 108863060230186) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10773348927598900822020) (lf 1144021519011135528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459221260487163908) (lf 1035951066443415580) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 57731273269289) (lf 2023644) (lf 57731273269289) (lf 57731273269289)) (node (lf 141304359002305) (lf 127558247841886) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 286727) (lf 9482770506746634698944) (lf 129757943136360) (lf 286727)) (node (lf 1384489) (lf 1080971125033140276) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 8264898036627138740254) (lf 7047159881) (lf 7047159881)) (node (lf 128108608430249) (lf 7305577260705321746440) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11879587977) (lf 3309867) (lf 11879587977) (lf 11879587977)) (node (lf 8781505959783715651726) (lf 1117024662070427760) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 9298023796645367906344) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657395039200723048) (lf 990879888884105236) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 119307280507029) (lf 3375461) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466519) (lf 9150539907251877609496) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 8486367067296275890234) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 891800691847692320) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104910) (lf 107212987154460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 864793387331960860) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 9372063005305799114848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023726687) (lf 140749300564016) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1105927) (lf 3162383) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 954870336271843392) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794243) (lf 8486340030305348829214) (lf 1794243) (lf 1794243)) (node (lf 9150666052578913616040) (lf 108860778528776) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 1026904284635299864) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348761) (lf 7822230230848925761582) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153054011731837104) (lf 108861583835156) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825541145) (lf 756691601501437980) (lf 3825541145) (lf 3825541145)) (node (lf 1576312652513853470) (lf 9372026955618059157562) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 113643749955258445950812216) (lf 8781623044573571514400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10625756967207516225564) (lf 878294296917508126) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356260897) (lf 1035933474257109020) (lf 35738356260897) (lf 35738356260897)) (node (lf 1892455) (lf 1071955127135223822) (lf 1892455) (lf 1892455)) (node (lf 9445881521099733975230) (lf 15972810812) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452195) (lf 1135017070347386952) (lf 11745452195) (lf 11745452195)) (node (lf 14698602707) (lf 9150593953745941037086) (lf 14698602707) (lf 14698602707)) (node (lf 16980517101) (lf 7969687072256372719630) (lf 16980517101) (lf 16980517101))) (node (node (lf 116560313360530) (lf 3440961) (lf 116560313360530) (lf 116560313360530)) (node (lf 1482931) (lf 6862945483724127797272) (lf 1482931) (lf 1482931)) (node (lf 119311441764553) (lf 8486511175887282241582) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056437) (lf 1062971567783002132) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 3187075) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 810740295393411100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371950412022486253726) (lf 8412724209487914467392) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8523833403) (lf 14765293604) (lf 8523833403) (lf 8523833403))) (node (node (lf 11476967587) (lf 878300894658461736) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119024) (lf 1026937269984591900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870068535266164902) (lf 16577331248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70926889590849) (lf 1044956073117417542) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 148436083138566) (lf 3277089) (lf 148436083138566) (lf 148436083138566)) (node (lf 26941189349415) (lf 1144031966183538774) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269854716114) (lf 6862999535715749363752) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140203907735759) (lf 15838855182) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7895918115861830975622) (lf 3359063) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 7896044216647034552344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622395033) (lf 8855301945472603127860) (lf 123709622395033) (lf 123709622395033)) (node (lf 8121131109) (lf 15838953498) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882882575) (lf 878288798956634136) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860061) (lf 900815587817930780) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474265) (lf 8486529204579442917448) (lf 141302345474265) (lf 141302345474265)) (node (lf 1711436586065756220) (lf 127554758180906) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12148088997) (lf 900827139535339566) (lf 12148088997) (lf 12148088997)) (node (lf 1468229558448218118) (lf 1144037459110920220) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 66527500738633) (lf 16577790056) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358904033) (lf 15839592552) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 878307492936286266) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 9297915704756752678942) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 8781316786604770230280) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82814444134824463330082835) (lf 3211569) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695688745) (lf 1144050657881211000) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571270) (lf 8486403086197690269736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419363565) (lf 90169885884436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349909) (lf 3359079) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 9150548914451132366872) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 8265042167208377647162) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 108862389141536) (lf 991351) (lf 991351))) (node (node (lf 18144022470681) (lf 107214866432028) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 1008908577555300380) (lf 12953575611) (lf 12953575611)) (node (lf 13134604255219359170596) (lf 9150666050922397696102) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 115457138711704186634747966) (lf 1044956071641022512) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764803079) (lf 3293455) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 1035935129564659776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14966972615) (lf 7822284265248361283614) (lf 14966972615) (lf 14966972615)) (node (lf 15906726059) (lf 14765064200) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450153) (lf 1134990677302804504) (lf 1450153) (lf 1450153)) (node (lf 53332287332425) (lf 7084387489496965791790) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007733) (lf 14765162516) (lf 1007733) (lf 1007733))) (node (node (lf 32437539397651) (lf 3359091) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622761) (lf 864777994168942620) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 8265042170506912530496) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956283609) (lf 8560289137286418513952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 123705863954585) (lf 878307491057238046) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 1144019866924613660) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214755541699262988326) (lf 84670381785114) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023841401) (lf 129756868313148) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 79791760605869319544422404) (lf 3244315) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 1026937276360065108) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 9298194927933650157598) (lf 1744981) (lf 1744981)) (node (lf 69826572574823) (lf 1062939681542668302) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838675991) (lf 3178821) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 6862972505321892069400) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 9372026949020989390894) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056439) (lf 1062937483324686362) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962132) (lf 3416479) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 138001528610971) (lf 954855485616750620) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329633) (lf 8855464081656258527296) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980598971) (lf 130852890460196) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235113123) (lf 954870334661230632) (lf 15235113123) (lf 15235113123)) (node (lf 1153027619828400288) (lf 1144030862041055260) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500755045) (lf 974908) (lf 66527500755045) (lf 66527500755045)) (node (lf 70926621089889) (lf 127557845188696) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10671480967) (lf 3227941) (lf 10671480967) (lf 10671480967)) (node (lf 61026049810447) (lf 1117015865977405536) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269854716052) (lf 9150395800859894513704) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140203773452463) (lf 1062968268845416462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48930482233365) (lf 3490135) (lf 48930482233365) (lf 48930482233365)) (node (lf 417831) (lf 9150422813661565763608) (lf 417831) (lf 417831)) (node (lf 8265118743802991411352) (lf 9298059832039456702516) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389566549) (lf 8560262112390119358490) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 878304192119652376) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 1080959575597105180) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764448) (lf 8855473093253559795784) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067180253) (lf 8560262121186212380714) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1026919682362613922) (lf 1035935128356700206) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489772093634) (lf 1135032458745249820) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 2023660) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304224751841) (lf 17181802624) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 1008913531397734458) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127557845983430) (lf 8264952079822667284510) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803241) (lf 7305649318299359805448) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660497448) (lf 783709901133414424) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9076798001593970114710) (lf 9371846801737359360040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363505) (lf 8560054943508725055508) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119309428007061) (lf 3539303) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 9371954879332323426328) (lf 1515577) (lf 1515577)) (node (lf 138553297944788) (lf 8412724206189379584058) (lf 138553297944788) (lf 138553297944788)) (node (lf 2040055) (lf 127554087092256) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793625) (lf 117660831105052) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 1116994970222805020) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 891787497708085256) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358985951) (lf 8781695110963702595632) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 1144021520621748288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 7896107270340352737310) (lf 14966972559) (lf 14966972559)) (node (lf 15772442795) (lf 130851011411976) (lf 15772442795) (lf 15772442795))) (node (node (lf 83418980840616371454885892) (lf 3178813) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460905) (lf 6862900447727854010392) (lf 12953460905) (lf 12953460905)) (node (lf 48933972287513) (lf 7379562416274619760686) (lf 48933972287513) (lf 48933972287513)) (node (lf 974947) (lf 130851816718356) (lf 974947) (lf 974947))) (node (node (lf 1270046982634954770) (lf 3252619) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12953526425) (lf 1008893184392282140) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 9371846814931498893376) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445854497302812360920) (lf 9445498667844487168036) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15100813465) (lf 1008913529518686238) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268288241696) (lf 1026930672914726940) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777095) (lf 16577200160) (lf 131407277777095) (lf 131407277777095)) (node (lf 70927023808625) (lf 122059079008326) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13490004103) (lf 3490077) (lf 13490004103) (lf 13490004103)) (node (lf 1400997) (lf 1135023667417153620) (lf 1400997) (lf 1400997)) (node (lf 7852433429) (lf 7084333443002902364200) (lf 7852433429) (lf 7852433429)) (node (lf 1648379043718676526) (lf 9529950222) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10671562903) (lf 3342661) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 7896017195049270280216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043033) (lf 8412553066105004310580) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056419) (lf 8560081968405024210970) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454295) (lf 3383707) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126004372998078618) (lf 1035920280117379100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450662432) (lf 9372026958916594040896) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846250171) (lf 8781650068370359042084) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 696393) (lf 1117010363385823260) (lf 696393) (lf 696393)) (node (lf 62129454243913) (lf 13289021510) (lf 62129454243913) (lf 62129454243913)) (node (lf 116061638510497148122693696) (lf 15571058792) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 927837191354310790) (lf 3408169) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221903) (lf 1080989267981631588) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 8264979106917989695528) (lf 52232641372183) (lf 52232641372183)) (node (lf 8855513644349823500462) (lf 84672327663636) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84626873552489231146975240) (lf 3211615) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123072213014) (lf 9298023787849274884120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9150593986187708924056) (lf 8855446060660679245876) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 7852433461) (lf 8560289133987883630618) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 963877532842246168) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126696718364) (lf 864790088797028380) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6913040483) (lf 9372026963314640552008) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527069) (lf 129754183729200) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6912532515) (lf 878304193998700596) (lf 6912532515) (lf 6912532515)) (node (lf 8486466157489704943750) (lf 1135033558256893980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 1044953867785797683) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304224555201) (lf 129757137797208) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700960) (lf 8781695132953935151192) (lf 155653)) (node (lf 11745419399) (lf 1008913530995081268) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 6641584558137745408030) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 135805525540958) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1319049) (lf 3195179) (lf 1319049) (lf 1319049)) (node (lf 7010555477762724118670) (lf 1117019164512288870) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748167) (lf 7379562412976084877352) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856913457) (lf 6051252713483388846100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84628054252200188107194376) (lf 3440993) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2023609) (lf 7896161310237346398232) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 9298276004821570879540) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 96767761055776) (lf 16980549861) (lf 16980549861))) (node (node (lf 7010483411371519295630) (lf 1116999920173121560) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 1035926877187244060) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 9150593983432754987092) (lf 15772475619) (lf 15772475619)) (node (lf 1139548161054703836) (lf 127555160834096) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 1135014320964337722) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695939) (lf 7084387480700872769566) (lf 1695939) (lf 1695939)) (node (lf 8855486620552901755048) (lf 96766150443016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004465171) (lf 3522869) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783081) (lf 954846689523630104) (lf 106114751783081) (lf 106114751783081)) (node (lf 48934106603545) (lf 8855473075661373751336) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153054011731837160) (lf 9932603412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7969714099905612644488) (lf 3309935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543145) (lf 9150620972045170425880) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 9150611983537613340730) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926621024345) (lf 8191327234213792120864) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 53330676293657) (lf 136352529055772) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 963875879145439260) (lf 17114325151) (lf 17114325151)) (node (lf 1099005867797004452) (lf 806237801317482510) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 140204578824415) (lf 14898937916) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 163831125229611) (lf 1035937878545055816) (lf 163831125229611) (lf 163831125229611)) (node (lf 14430150867) (lf 8265096195010743402526) (lf 14430150867) (lf 14430150867)) (node (lf 16980484331) (lf 81373390077966) (lf 16980484331) (lf 16980484331))) (node (node (lf 98966248267922) (lf 3350935) (lf 98966248267922) (lf 98966248267922)) (node (lf 434227) (lf 9297870665461944008728) (lf 434227) (lf 434227)) (node (lf 66526426767385) (lf 8855337970971087274030) (lf 66526426767385) (lf 66526426767385)) (node (lf 679987) (lf 999920073488187412) (lf 679987) (lf 679987))) (node (node (lf 119859250970779) (lf 3473785) (lf 119859250970779) (lf 119859250970779)) (node (lf 9150449853405299277976) (lf 1134993975837704220) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194654) (lf 9371900858127027437632) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2056315) (lf 108862657576996) (lf 2056315) (lf 2056315))) (node (node (lf 2885984291) (lf 1135014319085289502) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 1144024264971190300) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 16577282090) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70927023611969) (lf 990910678565584966) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 1941669) (lf 1080981571400237142) (lf 1941669) (lf 1941669)) (node (lf 121510599237781) (lf 8486285992607378423848) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192090799) (lf 14765113358) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 3391829) (lf 10671546503) (lf 10671546503)) (node (lf 828761849185206420) (lf 9297969744653746339864) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307448473) (lf 7379562419573154644020) (lf 119311307448473) (lf 119311307448473)) (node (lf 9224480056518695862450) (lf 14765211674) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915351) (lf 3539327) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311931) (lf 810743593928343580) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490649) (lf 9371900862525073948744) (lf 141302345490649) (lf 141302345490649)) (node (lf 14020102025499227619388) (lf 118758665027626) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10773348927599102173188) (lf 878300895061114926) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 1080987063388209180) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 14899634270) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358969585) (lf 15839510622) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 286739) (lf 9482770504547611443392) (lf 1071984269427851368) (lf 286739)) (node (lf 26940786663433) (lf 1116999922052169780) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 8412471989217083588638) (lf 5973286921) (lf 5973286921)) (node (lf 136905372803301) (lf 81372987424776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96767761825928) (lf 3326251) (lf 96767761825928) (lf 96767761825928)) (node (lf 8781505959783715618958) (lf 1135039060579942512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 7822320299542938452008) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380161132323209264) (lf 8191075026037589147668) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 119307817394327) (lf 3391845) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564839) (lf 9371900836136794882072) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 8855301948771138011194) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 10737909792) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843072142) (lf 107213658325020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 900822184887795740) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8855473108646722584676) (lf 1876069) (lf 1876069)) (node (lf 70927023726655) (lf 990910677089189936) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 1006706695) (lf 1006706695)) (node (lf 128105521225897) (lf 963877535526600768) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925315) (lf 9150422816960100646942) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 990900778800037896) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029701) (lf 3473719) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607919) (lf 1035911484024258584) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882121) (lf 8264952088618760306734) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153054011731804336) (lf 990900779605344276) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8120639529) (lf 783713199668314140) (lf 8120639529) (lf 8120639529)) (node (lf 1576329145255452702) (lf 9298276008120105762874) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 113643491687329514818043960) (lf 999920074293493792) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756967207516225560) (lf 878297595452440606) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356162593) (lf 1080969471201902620) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 12013699092) (lf 61029942616135) (lf 61029942616135)) (node (lf 9445881518900173848766) (lf 17180917820) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740061028098481635332) (lf 3522841) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550791339) (lf 1144024269602144328) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 8486529181489698734110) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 87970459942926) (lf 16980484325) (lf 16980484325))) (node (node (lf 116560313385109) (lf 3506497) (lf 116560313385109) (lf 116560313385109)) (node (lf 1532083) (lf 7379454317788934766616) (lf 1532083) (lf 1532083)) (node (lf 136903762043093) (lf 8486529190285791756334) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007267) (lf 1062977065341222932) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 3219847) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 837761893560287260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8855446067257749012544) (lf 1843297) (lf 1843297)) (node (lf 17114833147) (lf 122056797306916) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 878304193193394216) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119008) (lf 1080980466318344220) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870067985174806694) (lf 135804451422256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70926889525345) (lf 129757137649734) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 148437156880390) (lf 3457315) (lf 148437156880390) (lf 148437156880390)) (node (lf 26941189349391) (lf 1026943873429831776) (lf 26941189349391) (lf 26941189349391)) (node (lf 990910679573217428) (lf 7084360464600666636328) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140203907735727) (lf 130851414065166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8264979098121896673304) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930329) (lf 9150449850652492824628) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131093) (lf 130852219371546) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030431759) (lf 878294296514854936) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977629) (lf 954858784151683100) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890961569) (lf 8855464086054305038408) (lf 123709890961569) (lf 123709890961569)) (node (lf 1711438235534524476) (lf 15839084586) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 15369314469) (lf 954870335063883822) (lf 15369314469) (lf 15369314469)) (node (lf 127008023060679) (lf 1035953265466703900) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 1933363) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304358904001) (lf 130857453863016) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 900827140340645946) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125705) (lf 7379481342685233922078) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899561) (lf 84671522357256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3244337) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 1144052856904466556) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 8855337967672552390696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107185) (lf 7969732111551181389844) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307817394325) (lf 3408231) (lf 119307817394325) (lf 119307817394325)) (node (lf 2023591) (lf 8412724187497681911832) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 9150485882748046737466) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1040503) (lf 118757993938976) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749213) (lf 107215269134364) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 1026922976333217820) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 9298276032309361573990) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634616894) (lf 129757137469488) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 1080971125838446656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040714439) (lf 8265006123018195828766) (lf 16040714439) (lf 16040714439)) (node (lf 16040943843) (lf 122054918258696) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581233) (lf 1143997876691763224) (lf 1581233) (lf 1581233)) (node (lf 66526963769429) (lf 8264979110216524578862) (lf 66526963769429) (lf 66526963769429)) (node (lf 958563) (lf 122055723565076) (lf 958563) (lf 958563))) (node (node (lf 10404224882845128286226) (lf 3391859) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 900806791724777500) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 8412616123096857378880) (lf 123710025097375) (lf 123710025097375)) (node (lf 141303956185305) (lf 1062971568588308512) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12953329823) (lf 900827138461597726) (lf 12953329823) (lf 12953329823)) (node (lf 70922862469153) (lf 954873077803057180) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118569510) (lf 12013748250) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70927023841393) (lf 127558113624124) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740205152083657170950) (lf 3277083) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1053944579064422562) (lf 1035944475614822484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5973385299) (lf 9298275992726942973982) (lf 5973385299) (lf 5973385299)) (node (lf 62129856897071) (lf 93468018163726) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838659603) (lf 3195205) (lf 5838659603) (lf 5838659603)) (node (lf 33538930286629) (lf 6862999526919656341528) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509721) (lf 7084387492795500675124) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023651) (lf 90170288537626) (lf 2023651) (lf 2023651))) (node (node (lf 1279055281669775386) (lf 3441021) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 138001260044443) (lf 963862685005709340) (lf 138001260044443) (lf 138001260044443)) (node (lf 70925010280481) (lf 9150611986836148224064) (lf 70925010280481) (lf 70925010280481)) (node (lf 17114816747) (lf 140748495257636) (lf 17114816747) (lf 17114816747))) (node (node (lf 8338730055520019054755) (lf 963877533915988008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630403) (lf 1008923970718318620) (lf 1630403) (lf 1630403)) (node (lf 57731273498697) (lf 2023484) (lf 57731273498697) (lf 57731273498697)) (node (lf 70926621089857) (lf 15839461464) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11745353871) (lf 3260709) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 1135030264486920288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 9297969753449839362088) (lf 1761367) (lf 1761367)) (node (lf 131407143362735) (lf 129757137190926) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 31337759285257) (lf 3539287) (lf 31337759285257) (lf 31337759285257)) (node (lf 516135) (lf 9297996766251510611992) (lf 516135) (lf 516135)) (node (lf 9150593986187843240088) (lf 9371846808334429126708) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389566517) (lf 1062968269650722842) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282395) (lf 878307490654584856) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658630518499585720348) (lf 1116988373152940060) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564941984) (lf 9150620998433449492552) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 1044956071238369322) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 1080971124630487086) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1144039658134208540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129453998121) (lf 15972810803) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304224751809) (lf 140753461313646) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 106663500726406) (lf 3383707) (lf 106663500726406) (lf 106663500726406)) (node (lf 89464347826477860678582280) (lf 1026927929907249210) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118760746303624) (lf 8412526032412612132894) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789159081) (lf 90169080578056) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161240211) (lf 3391797) (lf 14161240211) (lf 14161240211)) (node (lf 1369155863667154990) (lf 810731499300290584) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1777753) (lf 8486511172588747358248) (lf 1777753) (lf 1777753)) (node (lf 141303419347177) (lf 96766955749396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307817394313) (lf 3162479) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362543157) (lf 8486529178191163850776) (lf 4362543157) (lf 4362543157)) (node (lf 138553499295956) (lf 8486511182484352008250) (lf 138553499295956) (lf 138553499295956)) (node (lf 2089207) (lf 15839002656) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293663) (lf 123158389325852) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 1135009369000722460) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644005) (lf 12013600776) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358985919) (lf 13288128572) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 954873085252239432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714383) (lf 8265042151815214858270) (lf 16040714383) (lf 16040714383)) (node (lf 16846250155) (lf 140746616209416) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371656237060) (lf 3195197) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607913) (lf 7379409281792660979736) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426865689) (lf 8855301942174068244526) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007715) (lf 140747421515796) (lf 1007715) (lf 1007715))) (node (node (lf 1270046982769172498) (lf 3375481) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16711688377) (lf 1026907583170199580) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579599) (lf 8265096213702441074752) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445854497302812360888) (lf 96768029491236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454617) (lf 1026927928028200990) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288176160) (lf 1035937872303685660) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407277777063) (lf 1044923081459916832) (lf 131407277777063) (lf 131407277777063)) (node (lf 70927023808609) (lf 127556637229126) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110511187370119) (lf 3359007) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906201765) (lf 1144030866671910996) (lf 15906201765) (lf 15906201765)) (node (lf 12544308436063486623764) (lf 7379481348182792060968) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1648386740367253550) (lf 129751902027790) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10268893319) (lf 3162439) (lf 10268893319) (lf 10268893319)) (node (lf 93091568007182266614972436) (lf 8264952076524132401176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622493385) (lf 8486340042399976734772) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056403) (lf 10335256602) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 3408255) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126002723126591642) (lf 1080956277062172700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585337444088872992) (lf 9372062987713613070400) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 16846119099) (lf 96768432144426) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773132748219717271556) (lf 1080971124227833896) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 827465) (lf 1135024762163740700) (lf 827465) (lf 827465)) (node (lf 62129454243881) (lf 16577511494) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304359002361) (lf 1933532) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1171593) (lf 3424553) (lf 1171593) (lf 1171593)) (node (lf 131403384971431) (lf 1117018065000661092) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 8412553059507934543912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762365821102) (lf 990876590349172756) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84628054144109948558278664) (lf 3244383) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1515699) (lf 9371810764144247308312) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 9150593965840568942644) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 1062977065743876122) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 1008913529116033048) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 900818886352863260) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 9372062992111659581512) (lf 6913024035) (lf 6913024035)) (node (lf 9445872513900345131228) (lf 108863462883376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6912598055) (lf 878307492533633076) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 1117024657037197340) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 127558113624115) (lf 128108608659657) (lf 128108608659657)) (node (lf 141303956250849) (lf 1153042465382465624) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171700928) (lf 1071986468182671448) (lf 286725)) (node (lf 15503581351) (lf 1026927929504596020) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 6862945487022662680606) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 1112519965414375528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1450121) (lf 3244331) (lf 1450121) (lf 1450121)) (node (lf 8781505959783715651750) (lf 1135033563021803622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 7822284270745919422504) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926084202545) (lf 7305631310497920057364) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564851) (lf 8265096191712208519192) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 8265006138411358617658) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 8560081971703559094304) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191075032088930599054) (lf 1135014318682636312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 1080962874132037660) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 9150593984532266614870) (lf 15504007331) (lf 15504007331)) (node (lf 1153060609204256988) (lf 15839133744) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 172037) (lf 3293449) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 1144021520219095098) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794255) (lf 8264979101420431556638) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 990888684171952136) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 963853888912588824) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348809) (lf 9150620980841263448104) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464107210014896) (lf 120956211658772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362543129) (lf 9298194924635115274264) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 9150620990736868098106) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943320) (lf 8560262115688654241824) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10625612834976808796184) (lf 138551552344092) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9371810785588751483038) (lf 1008911876090232860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 12013649934) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9445881521099734106334) (lf 15570108476) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 163831125205026) (lf 1080973874818842696) (lf 163831125205026) (lf 163831125205026)) (node (lf 14698586323) (lf 8265105202209998159902) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091621) (lf 990873291411587086) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116558434312338) (lf 3375425) (lf 116558434312338) (lf 116558434312338)) (node (lf 483379) (lf 6420223625954293252120) (lf 483379) (lf 483379)) (node (lf 103972048137830297449857048) (lf 9150485876150976970798) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 111830139851395718072385586) (lf 1044956069761974292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 119859250946194) (lf 3506553) (lf 119859250946194) (lf 119859250946194)) (node (lf 1531963) (lf 1144001175226662940) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 8265105220901695832128) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8523849851) (lf 8781541981979301953572) (lf 8523849851) (lf 8523849851))) (node (node (lf 87650737709102135901454371) (lf 1144021518340046878) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 141300197630113) (lf 963886874261880860) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 1071955129014272042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 70926889590897) (lf 8560262136579375169606) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 900812294652502150) (lf 3211553) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 129754184630436) (lf 1117010368419266646) (lf 129754184630436) (lf 129754184630436)) (node (lf 134704738771093) (lf 9150368779262130241576) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735783) (lf 122055320911886) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3490133) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 7084387477402337886232) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762026649) (lf 7822284277342989189172) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007157) (lf 122056126218266) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 3309953) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 837765192095219740) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025179297) (lf 9371909869724328706120) (lf 123710025179297) (lf 123710025179297)) (node (lf 14020102025499227619388) (lf 14765342762) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12148056227) (lf 878304193596047406) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 1117015860944044060) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 16577708126) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304358969569) (lf 130856782774366) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1161947396767268868) (lf 9482761497348356702400) (lf 130857723199598) (lf 1161947396767268868)) (node (lf 26940786647049) (lf 1135014320561684532) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047028745) (lf 8486258965512056012830) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 7969660047360073564168) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3457327) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1144046259834699888) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 7896107275837910876200) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577380161132323209264) (lf 1062937482922033172) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 119307280507017) (lf 3457381) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564823) (lf 8265105198911463276568) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 9150449853951027707962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443416757) (lf 1044923081459990560) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140077751713934) (lf 107214061027356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 954865381221548060) (lf 8523341871) (lf 8523341871)) (node (lf 7047258211) (lf 9150621013826612281444) (lf 7047258211) (lf 7047258211)) (node (lf 70927023595583) (lf 8191327243009885143088) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289417) (lf 1008913531800387648) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925339) (lf 9297996769550045495326) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 8191246156226359771144) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3506487) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 1080947480969052184) (lf 16174686383) (lf 16174686383)) (node (lf 48934106505241) (lf 8486313017503677579310) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153054011597586608) (lf 8560181044298291658772) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 810734797835190300) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 7822320312737077985344) (lf 123710025195735) (lf 123710025195735)) (node (lf 113643749955258445145505848) (lf 1044956070567280672) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10625756967207516209176) (lf 878300893987373086) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 1116998268757737500) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808136231) (lf 16577101844) (lf 61029808136231) (lf 61029808136231)) (node (lf 9408965512754617893054) (lf 120960775290940) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205143286557491204) (lf 3162395) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550758563) (lf 963886881576763476) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 9150611968144450551838) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399416036) (lf 7969714093854136991758) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 8486258962213521129496) (lf 1466531) (lf 1466531)) (node (lf 119311441764505) (lf 9150620984139798331438) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025429) (lf 3375485) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 864783491727163420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 70925010329689) (lf 9150593972437638709312) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980599019) (lf 127554355527716) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476983971) (lf 878307491728326696) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231053472) (lf 1117009263874179100) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1908841) (lf 491571) (lf 1908841) (lf 1908841)) (node (lf 70926889525313) (lf 14765719640) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 148437157003279) (lf 3178789) (lf 148437157003279) (lf 148437157003279)) (node (lf 61026184060971) (lf 1035951072684589152) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098997070630109332) (lf 7379508369780556333096) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140203773485287) (lf 140747018862606) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 48929945346057) (lf 3424599) (lf 48929945346057) (lf 48929945346057)) (node (lf 516153) (lf 8412553050711841521688) (lf 516153) (lf 516153)) (node (lf 136903761928345) (lf 9298023803242437673012) (lf 136903761928345) (lf 136903761928345)) (node (lf 8121131061) (lf 140747824168986) (lf 8121131061) (lf 8121131061))) (node (node (lf 86440483642843358226989070) (lf 878297595049787416) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311925) (lf 1008901980485435420) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 9150611991234194735176) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224768237) (lf 130853293113386) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229469349) (lf 1008913530592428078) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 1080989262411497500) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731139051561) (lf 1933491) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304358772929) (lf 140753058660456) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 954870335869190202) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147913) (lf 6862999530218191224862) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 87970057289736) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 3260721) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 711652306021744664) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076770979996205891734) (lf 9150485872852442087464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363561) (lf 8781388850795878055956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094446217) (lf 3424615) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 9150593950447406153752) (lf 2023575) (lf 2023575)) (node (lf 123160135155924) (lf 9298059835337991585850) (lf 123160135155924) (lf 123160135155924)) (node (lf 974951) (lf 14765260832) (lf 974951) (lf 974951))) (node (node (lf 53328528793629) (lf 109964249595932) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 1035930175722176540) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 1466487) (lf 128108474425509) (lf 128108474425509)) (node (lf 115457138711701987074490430) (lf 8560289146082511536176) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134560903) (lf 3391763) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 1116999922857476160) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165199) (lf 9150449838557864919070) (lf 13893165199) (lf 13893165199)) (node (lf 16846282987) (lf 127552476479496) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371656237074) (lf 3440955) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16174817457) (lf 6198817661073102192664) (lf 16174817457) (lf 16174817457)) (node (lf 53332287332377) (lf 8412553062806469427246) (lf 53332287332377) (lf 53332287332377)) (node (lf 958547) (lf 127553281785876) (lf 958547) (lf 958547))) (node (node (lf 1270031589472165906) (lf 3424627) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 16711622837) (lf 954849988058529820) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 9150485886046581620800) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956185273) (lf 1062977066146529312) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100813471) (lf 954870333990141982) (lf 15100813471) (lf 15100813471)) (node (lf 96716463925156082222497824) (lf 963880277192015900) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407277777123) (lf 16577151002) (lf 131407277777123) (lf 131407277777123)) (node (lf 70927023841377) (lf 118760544075846) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205152083657170948) (lf 3293467) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450155) (lf 1080980471888609364) (lf 1450155) (lf 1450155)) (node (lf 7852466261) (lf 6641611585233067819048) (lf 7852466261) (lf 7852466261)) (node (lf 69826572574767) (lf 96766553096206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838725143) (lf 3260741) (lf 5838725143) (lf 5838725143)) (node (lf 33538661720085) (lf 7084360455804573614104) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043081) (lf 7379535397975390371892) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023635) (lf 93468823470106) (lf 2023635) (lf 2023635))) (node (node (lf 1279055281669775380) (lf 3539325) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 855786745484361882) (lf 1008898681950502940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585337444088922200) (lf 9371972915721065496640) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 17114816731) (lf 1062968270321811492) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351717) (lf 1008913530189774888) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1026938369496236060) (lf 1728707) (lf 1728707)) (node (lf 57731273498665) (lf 14764441651) (lf 57731273498665) (lf 57731273498665)) (node (lf 70926620958785) (lf 130856380121176) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13892837519) (lf 3309861) (lf 13892837519) (lf 13892837519)) (node (lf 131403519221927) (lf 1144037463741677664) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232775721031) (lf 7084387486198430908456) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372026984762366017742) (lf 8560289127390813863950) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 48929945329673) (lf 3227993) (lf 48929945329673) (lf 48929945329673)) (node (lf 516119) (lf 7822284261949826400280) (lf 516119) (lf 516119)) (node (lf 9150562459341049888920) (lf 8265096207105371308084) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 7852564565) (lf 1044956070164627482) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 900827138058944536) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658900736126696767540) (lf 1144009971319816220) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1153045214564909216) (lf 9371981927318366765128) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304224719069) (lf 129757137420330) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154452519) (lf 1116999921649516590) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 1080990361923141660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 15973376110) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304224686305) (lf 999920078051590232) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826477860678565896) (lf 1035935129162006586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127556839325832) (lf 8486313008707584557086) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835670185) (lf 7969732104954111623176) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155863667154984) (lf 837753097467166744) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53332287348821) (lf 8486529186987256873000) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057856689) (lf 7969786154746709934100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428072601) (lf 3211631) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639465) (lf 9150611964845915668504) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 9150593969139103825978) (lf 1826911) (lf 1826911)) (node (lf 2023655) (lf 130852622024736) (lf 2023655) (lf 2023655))) (node (node (lf 35736342732825) (lf 125357412614172) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 1144016568389681180) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611234) (lf 16577003528) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358887647) (lf 120959567183932) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 963880284506996808) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 9150485867354883948574) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057873125) (lf 990910674404835336) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 99516071190675) (lf 3244349) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686377) (lf 8412426949922274918424) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769417) (lf 7822320302841473335342) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007699) (lf 990910675210141716) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 1035914782559158300) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 8412670166292385923136) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445854497302812229816) (lf 990888686051000356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15101075617) (lf 1035935127282958366) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268019740704) (lf 1080973869248479260) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608413863) (lf 12013830180) (lf 128108608413863) (lf 128108608413863)) (node (lf 70927023808577) (lf 15839313990) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11342651529) (lf 3408159) (lf 11342651529) (lf 11342651529)) (node (lf 1941675) (lf 1008923977362178134) (lf 1941675) (lf 1941675)) (node (lf 121510599237843) (lf 7822203205952626606120) (lf 121510599237843) (lf 121510599237843)) (node (lf 13503584177088541540398) (lf 108861181181966) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14429659287) (lf 3211591) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 8412526029114077249560) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 8855274923874838855732) (lf 136904298930389) (lf 136904298930389)) (node (lf 1859795) (lf 108861986488346) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 3441023) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227823600260169882) (lf 1116985074618007580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212121) (lf 9372081002112122585152) (lf 123710025212121) (lf 123710025212121)) (node (lf 9372081034554964132026) (lf 8560081977201117233194) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10773348927599102173218) (lf 1116999921246863400) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6778691657) (lf 1144031961552699420) (lf 6778691657) (lf 6778691657)) (node (lf 66527500755017) (lf 14496981080) (lf 66527500755017) (lf 66527500755017)) (node (lf 141304359002353) (lf 15973711982) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1319055) (lf 3457321) (lf 1319055) (lf 1319055)) (node (lf 131404458746027) (lf 1135032463510175844) (lf 131404458746027) (lf 131404458746027)) (node (lf 103367511405016791359471638) (lf 8486340035802906968104) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372026984762097385646) (lf 8191048004439824875540) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84628054252200188107210772) (lf 3277151) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 7822320290746845429784) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 9150620987438333214772) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 90170691190816) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592731) (lf 1026927927625547800) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 963869282075574300) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 9372081006510169096264) (lf 15504023779) (lf 15504023779)) (node (lf 1153060609606975724) (lf 118759067680816) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 1144046255204073500) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 15839494195) (lf 128108608659625) (lf 128108608659625)) (node (lf 141303956250817) (lf 8560289168072744091736) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 129757272047710) (lf 155655)) (node (lf 8486285992611741450374) (lf 1035935128759353396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 7084306415907579953182) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 78074452492296) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1450145) (lf 3260715) (lf 1450145) (lf 1450145)) (node (lf 8781442908838841073806) (lf 1144040762276560998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 9150449844055423057960) (lf 122610110881943) (lf 122610110881943)) (node (lf 70926084153393) (lf 87970862596116) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 84122774184073) (lf 3514795) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466535) (lf 8855392002071987912728) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 8412580091001303466042) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 1062946279820492832) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104918) (lf 1144021517937393688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 1116991671687872540) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 9150621006130030886998) (lf 15772442787) (lf 15772442787)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087)))) (node (node (node (lf 303109) (lf 3326217) (lf 303109) (lf 303109)) (node (lf 101716168319113) (lf 900827140743299136) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925327) (lf 8412553054010376405022) (lf 1925327) (lf 1925327)) (node (lf 9150666052579047833768) (lf 9127297032) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 1008889885857382424) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 9150666016837537234984) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587504) (lf 129752304680980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120705081) (lf 9372080980121890029592) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255452758) (lf 9298194943326812946490) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 113643749955258445950943288) (lf 1062968270053376032) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10625756950164884652056) (lf 139651063988252) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 1026926274868150300) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611172) (lf 16577052686) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9445881521099734106302) (lf 1933372) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 22541666164743) (lf 3473689) (lf 22541666164743) (lf 22541666164743)) (node (lf 1342104577880973346) (lf 1117002671837872200) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14295916691) (lf 8486511167091189219358) (lf 14295916691) (lf 14295916691)) (node (lf 16175177957) (lf 84671925010446) (lf 16175177957) (lf 16175177957))) (node (node (lf 954862087250813074) (lf 3408193) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 123709622509781) (lf 9371846805035894243374) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023669) (lf 129757137240084) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621714) (lf 3539321) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064422427) (lf 783718697226534940) (lf 33539064422427) (lf 33539064422427)) (node (lf 9371954918370892693662) (lf 9371909865326282195008) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8389615675) (lf 118758262374436) (lf 8389615675) (lf 8389615675))) (node (node (lf 11208532131) (lf 878297596123529256) (lf 11208532131) (lf 11208532131)) (node (lf 869299194036617376) (lf 1008922871206674460) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076843046387410583718) (lf 12013928496) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 70926889590881) (lf 8781623065464292442182) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1171471) (lf 3244321) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 9297942731852075089960) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192058031) (lf 127552879132686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 3539285) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319124) (lf 7822257240352062128152) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930377) (lf 8265006135112823734324) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599349) (lf 127553684439066) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030431771) (lf 107212584484888) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570860085) (lf 864786790262095900) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490593) (lf 9371954905720602493000) (lf 141302345490593) (lf 141302345490593)) (node (lf 1711438235534573628) (lf 122057199960106) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 125906229436579) (lf 878307492130979886) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468220762355195910) (lf 1135030259721961500) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129454227497) (lf 15570722920) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304358969537) (lf 140752387571806) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1071986469256413288) (lf 1204359)) (node (lf 57727649128485) (lf 1144021519816441908) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745161) (lf 9150341752166807830558) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388457) (lf 8559955857719852957704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 1135043458626453624) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 8412616109902717845544) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 8781370836397368541204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954912905) (lf 3539301) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 8412679151501408124952) (lf 2023615) (lf 2023615)) (node (lf 139103322218715) (lf 9371810782835944980538) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298276040562678857908) (lf 129753109987360) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1318945) (lf 107214463729692) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 963872580610506780) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 9150666049822886068324) (lf 7047258149) (lf 7047258149)) (node (lf 115457138711704186634747998) (lf 8560262124484747264048) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2617319431) (lf 3260687) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 1026927930309902400) (lf 128105521160329) (lf 128105521160329)) (node (lf 128657491869890) (lf 7379562407478526738462) (lf 128657491869890) (lf 128657491869890)) (node (lf 16846266603) (lf 118756383326216) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460905) (lf 1116976278524887064) (lf 12953460905) (lf 12953460905)) (node (lf 66526426882073) (lf 9297969756748374245422) (lf 66526426882073) (lf 66526426882073)) (node (lf 974965) (lf 118757188632596) (lf 974965) (lf 974965))) (node (node (lf 32437673631771) (lf 3539313) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 837756396002066460) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 7896107289032050409536) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956283625) (lf 129757137338400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805829785) (lf 878304192522305566) (lf 10805829785) (lf 10805829785)) (node (lf 70922862567473) (lf 1135012667535654940) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118798886) (lf 792718204798894106) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 2105473) (lf 1044953867785797692) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152082650513412) (lf 3195163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15771984035) (lf 1008922877850550356) (lf 15771984035) (lf 15771984035)) (node (lf 8043744303020015894674) (lf 9150620975343705309214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 9150341748868272947224) (lf 1466515) (lf 1466515)) (node (lf 123709622509769) (lf 9298194936729743179822) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007219) (lf 7969714100451206758426) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477269) (lf 3391869) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911211163) (lf 900812289282998300) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 9371954901322555981888) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980599003) (lf 15839035428) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235080355) (lf 900827139132686376) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933327044768) (lf 1135023662652096540) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454243941) (lf 1466428) (lf 62129454243941) (lf 62129454243941)) (node (lf 70926889394241) (lf 122060286967896) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1215997190170861574) (lf 3195173) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026184060943) (lf 1080987068958376032) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653364884) (lf 8486313014205142695976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 131407411994799) (lf 8191327224318187470862) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 3473751) (lf 18143619751945) (lf 18143619751945)) (node (lf 466967) (lf 8486340027006813945880) (lf 466967) (lf 466967)) (node (lf 9150593986187843240136) (lf 9371810779537410097204) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8389566565) (lf 8191327230915257237530) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550798358) (lf 878300893584719896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 1035923578652311580) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345441441) (lf 9371972920119112007752) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304224768221) (lf 140748897910826) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15369412773) (lf 1026927929101942830) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044231) (lf 1117018059967332380) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642313) (lf 1933431) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224751857) (lf 15973843054) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 963877535123947578) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128107668906121) (lf 7084360459103108497438) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803273) (lf 990879888078798856) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3309873) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430824) (lf 756688302966538264) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798002144061472918) (lf 9298059825442386935848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192074417) (lf 93468420816916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307280490633) (lf 3457383) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361316282518) (lf 9298167903037351002136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138553499295962) (lf 9371846811632964010042) (lf 138553499295962) (lf 138553499295962)) (node (lf 974935) (lf 122056528871456) (lf 974935) (lf 974935))) (node (node (lf 35736342749209) (lf 116561319460892) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 1080966172666970140) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 806234502379896840) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358985967) (lf 1062977067220271152) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040845519) (lf 9371810767442782191646) (lf 16040845519) (lf 16040845519)) (node (lf 16040943787) (lf 15838806024) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 3506491) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1974449) (lf 6641539518842936737816) (lf 1974449) (lf 1974449)) (node (lf 66526426865737) (lf 9150422825756193669166) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007735) (lf 15838904340) (lf 1007735) (lf 1007735))) (node (node (lf 1270046982769180699) (lf 3539315) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12953526441) (lf 963857187447488540) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 9298059838636526469184) (lf 140202699612375) (lf 140202699612375)) (node (lf 136904835801273) (lf 93469494558756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12953329817) (lf 963877533244899358) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268288241712) (lf 1008916274136809500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608643271) (lf 12013797408) (lf 128108608643271) (lf 128108608643271)) (node (lf 70927023841345) (lf 14765572166) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10268778631) (lf 3391773) (lf 10268778631) (lf 10268778631)) (node (lf 15906250923) (lf 1117009268907638868) (lf 15906250923) (lf 15906250923)) (node (lf 5973385237) (lf 6862972514117985091624) (lf 5973385237) (lf 5973385237)) (node (lf 69826438291503) (lf 1062946278612533262) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 3293509) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 7822230218754297856024) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441666201) (lf 8264979113515059462196) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023603) (lf 96767358402586) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078634) (lf 1026913080728420380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450662432) (lf 9298239982621621616704) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17114816699) (lf 8781623046772594769956) (lf 17114816699) (lf 17114816699))) (node (node (lf 29139809902627) (lf 1026927928699289640) (lf 29139809902627) (lf 29139809902627)) (node (lf 1859779) (lf 1080981565829988380) (lf 1859779) (lf 1859779)) (node (lf 66528037642343) (lf 14764924988) (lf 66528037642343) (lf 66528037642343)) (node (lf 70926084087873) (lf 14899970142) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13892968591) (lf 3375401) (lf 13892968591) (lf 13892968591)) (node (lf 131404458762415) (lf 1035953271707844708) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641470535) (lf 7379535391378320605224) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762366017710) (lf 1062977064938569742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48930482233353) (lf 3162463) (lf 48930482233353) (lf 48930482233353)) (node (lf 319511) (lf 8265006119719660945432) (lf 319511) (lf 319511)) (node (lf 9150593986187843141784) (lf 9150539922645040398388) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 129757137289242) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365609119) (lf 954870333587488792) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126696767516) (lf 837768490630152220) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1153045214430691488) (lf 9150666034429723279432) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141304224653533) (lf 11811651632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6912548903) (lf 1135014320159031342) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 1117019159478976540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 17181335680) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304224686273) (lf 1044956074325377112) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 1080971125435793466) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 9150395795362336374814) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052579048063176) (lf 990882087102087176) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 1450159) (lf 864774695634042904) (lf 1450159) (lf 1450159)) (node (lf 48934106603593) (lf 8855464068462118993960) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419347121) (lf 1062946279015186452) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119309428007049) (lf 3260783) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639449) (lf 9298185917435860516888) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 9298167921729048674362) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023639) (lf 140748226822176) (lf 2023639) (lf 2023639))) (node (node (lf 53328528777241) (lf 126456924258332) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 900825483422728220) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 1044933528968298504) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358887615) (lf 14496235580) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 13355901063) (lf 13355901063)) (node (lf 1342104577880973346) (lf 1008916280780783688) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1728595) (lf 9298059819944828796958) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 1044956068956667912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174817457) (lf 8486213926217247342616) (lf 16174817457) (lf 16174817457)) (node (lf 53332287234073) (lf 8265042160611307880494) (lf 53332287234073) (lf 53332287234073)) (node (lf 811091) (lf 1062968269248069652) (lf 811091) (lf 811091))) (node (node (lf 102265185853586) (lf 3424633) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622825) (lf 1080950779503951900) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 8855392024062220468288) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9187586568371679461560) (lf 11006345252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1008911880453079192) (lf 1080971123556745246) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228420168508112928) (lf 1117002666804314140) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143526599) (lf 16577232932) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023743073) (lf 130855172161606) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13490135177) (lf 3440927) (lf 13490135177) (lf 13490135177)) (node (lf 1450149) (lf 1026938375871692886) (lf 1450149) (lf 1450149)) (node (lf 121510330785941) (lf 8264925063722461151272) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192090855) (lf 8560181040999756775438) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671546515) (lf 3227975) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025301) (lf 8486313005409049673752) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622493337) (lf 9150422829054728552500) (lf 123709622493337) (lf 123709622493337)) (node (lf 1859763) (lf 8560181047596826542106) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 3473791) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 1134999473395925020) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490653) (lf 8855392028460266979400) (lf 141302345490653) (lf 141302345490653)) (node (lf 2072701) (lf 11408998442) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 1135014319756378152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 827477) (lf 1026943867054456860) (lf 827477) (lf 827477)) (node (lf 66527500754985) (lf 1802419) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304359002337) (lf 17181671552) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1450127) (lf 3522857) (lf 1450127) (lf 1450127)) (node (lf 131403384971407) (lf 1144039662764933220) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 9150422822457658785832) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372022478413690945710) (lf 1062934184387100692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252196339615170568) (lf 3318163) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515687) (lf 8412616101106624823320) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 9150666023434607001652) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 1062939682750627872) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218043535) (lf 1035935126880305176) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 1008905279020367900) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 8265105231896812109908) (lf 15772459235) (lf 15772459235)) (node (lf 1153060609606975708) (lf 14765391920) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15503532199) (lf 954870335466537012) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 1135043453861691420) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 15839494323) (lf 136905372803303) (lf 136905372803303)) (node (lf 141303956119745) (lf 1062971572346404952) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p36669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4626382877ca30f02543c251858c6e094a8c1c0952303141c0a0517f8e3e1c6c2a4517d8e3e1c6c29f517b860e1b7c2e248539242214a8bcc7330d2a20328bbc3c107860c5a8bac2cf059a006a8b9c80d0cd6201a44bc8ff112d45c67ef854d1fad0456117811500c945be318842ea2db07dc8094547867a04a22a1c547084a150a8b5c427085a15028b4c6690cc210ba8b3c0e1092542c638d839d21611ea638d87a886ab1d443be42e585960b9c172835503ca025400d51658e8a1c4c3d986550f21456e165915aa2c701a40268829905245864a4881ca2bf0c0417e818ca2bb158428b515b87360d528acc3970791455e38c84e708e145562768740a2a724e441047418e320cec30b8740a1eb1c643a04957a1ea255a827c719209d42ce85982d8a2a30d04827514f8dfe44fe30c913ea29b0e5c3f583ce86970b14097834aa2970b141a5514986020bf40c15147876e233646688cf228b25543b15143918a45064ac8956a27f1c6419f873aa27b059409a48d39296234a238c61d08e144ee0728443092944e646f8939105944de0348007026944d646688cf12a922764a0889ca26702b416c48b192b222c2898c39f05050aee15d912f837a0f32301c603225b07fc2e3511b8726446a895c2b9079d44a615783cca24f0c34090511f8e0a447a892c5930dc5448e06a844108f9448686d82d8a23f14443bf511da17a0b6288dc1fd05460a0a88cc7190c261cea88bc6851fdd42a638c90a8a0ff0b141c3812f0e220cb4067907ea22b19143565113867a444602e8120a21f117437150dd8e220c8486e510d8226030a885c719067e1bec30c873aa213186485f510785920cc438381e905c944161d08678a1731c0c85c5103866e0e5c15d83c8a2031c4437590350e5623a687a88e8a1ff0e5c1e5507f82de0be483f885e914707d487248199032228a16cc2c305b143f638d874b0f49238e4a888e2a1f743ac07f50f9857e0f3287bc39507954326164832f2191229617c872b114a43d64ac893aa1cb0cac38890e490fb24b443e48498a6a2122879c32f079139ee057812f1cf543c6464893f928224fa877c2b3079943b608090eb902e2512175c2c905d543a630686aca1cf19ac14350c585964312872c21b0e56438e43e892d12854386164832f05cd437e32381f0a1bb1cac16b90db913624f286cc3a30305062623180c8830b06141868188a1af0adc35650d5883a13ba869c6490ef94346383877ea19f206446650cd872e0f3a865c2c921931c1c17350c78afa1672422c941108943161c88354a18719243c048ef91de245e4968916a1831c6437e90b505fe1cea85fc7190e020cd439d50bda16e03f2498c84101f9206e40d89310d8942ee84e8840a17319143be50b79136210a85ac57d0b8d42ce463889b92a2226a858c7570f5142be40d88a505f142b6464887b928221ea488c9591221383e0248e0f07fe3822855c0fd208b0be48228840a1531bec39d492b925a24aa423c3290436040443e892d108d429e3a586e2a14b105c08d8064909303a418b4817902e2122851c2cb0e361d5c37142898e2a15e414450a185920b92174c2c905d1427e08b806486930b141a4509d92b223a284dc74b0f4d0a261f285b0850f0a1c1858288824f0cf406e812691ab071c103483d91aa248441e5099888611b23c2c50102810b8e16482e28f031e143648780a12f2d34635836518e94256165875106b5424e193832118d5424638f80dd0886124a847c2cb06a942363828782a0ef0ef4722c2f9208a23122d3c71920ed168638e82010b0a17121e8c5a10d96169a095c4571c89048e095830102450f361e882fd079908de19e8129062208da845c7090b3942263f683970f51421e19e8238a10b12141f9508386160f2223fc71708fd420619d8740a0ff250445443f587a60fd283ec71908e30cfc3a0423b84760c343d5446b88d61b34238488d8d921b6c23442738e260e343ca827312be24b44464b15867a0374094423b8e36124c36d87a4846b08d417f823a96230cfc39f4b0d961a2c24588849d162941ee060846ca0f30d043a0507786821cfa586d075161a12845825075894e12cc5815073840a15f42e25071867a40c2829c40720a541be4a48880a0db0cbc1e5506b82b641a601980689113007c108804e902b205444450678c5610ba832c10f018521d647f8874a0c7140c3715061a0760902441c94b1105417e015806aa0bb00cc82dc26f00d54166035903ba076220a82bc507085d4156013820d0802414e018804ea0a309b4120504f8df61cf2826c027041e163c0ef504b86720f3a824c9511265236e4a488daa08f0be444c904592b22292821c03300d540ce1d1874b206541064a48828a07f2524426503d909e40ee4a5882a90e324e4438503985de0bd41dc50378de21d92482c907120940d6220847aa0671c6c29a87df0f5140c638e81ff062d40be1ce875706b140b621d8078a0570cf406e84cd092a406409384310072018c1fa5029867206dc09446718e3619c4813c2050b9540968128d910bce3292812c5cf0baa329a811c5cf0ba635da810c1ff0b89407e26b9018a03b124424c80dd09f1406e2e785790b21406606e8492845708ac11183169b0f1c5438b8d86a02f00fc1fc501586360d7c1db50138af216ba392c7110e49404618d832515c1) (ReplayFast.packedGroup 6 0x11d41f3520b8386482a929d25303b5496e8ff86e30c5e10ba92cc5e916b9495e241844ea38718ac219868f238549561f491392085494e16880caa4a3070c79f524f8a121b8a926c91311ee1642925c64d23df1de43b891ff23de1b8a924c5970b2647fc28b85150ee2443a923c16500d1491640a883ea487131c23552418ee61b8a91fc7770c9948f6406880b0e961eb291dc39d0eae1eb2892c597224948e62be85c4a46f09ac821523584e2417a919c91710d548c62218492a45f236c40e522d87f6102c1f884851f3d48ae3ce853ea39715bc8e552298eb60d62913c31701bf037c071801aa44b41040345223811e04d2910c173028a0d5c48386db0d92145c28c856b08d9487e830806ea43b070c120521b8b720fc2051c0a303b5415e21b9056a43300e400d52178666428290ac81d11b60f9a909c26b20b243728c5c4372315484640b8100a41f00ac82d518d83964632905c2710481071e0e3801aa3cf16ac1f451e1812a05028e1c5b90cf146ee0158068a33b10cc1f9518d8b2a16d42c4517b9282102c7cf516d84da3d7a8b3c4fb0a8211cc20083e6a24710d401e8078a20316ec10350dd84d6090a842c22900c941fe21b84311f5241747cd507b82ca44f40038068a0eb16e41fa5035a05e094a815c03907a6482a811c2cb2375407636891e0a02b110c81550138e3e40724b2c19120fd256637690dc92a31284880494f8876479a4a5c7172245252638a916c928310c484249398e1a41ea11dc71b047524de2609074926b1c5480945b18e2a16c22d9c7150b6516be38a85ae869b0b141a6447b8e2e11ea499c71720691ca638887288e5b1c4439647278e221c9a395c7110e5511f638b847c8f271c4c3c947958e261e523c7c7130f1d1e463898790925b174481142d785860b5a16dc2c305b5246e1be9014920f0b2c8ce48cf8876470a461c437231921fe467887e9097233c42548a79282229a41ac9411069222e461888a9067230c419400d92960032437c94b10dd23c648388f091cb241c4724859920e21620e2c92d03892436496890c92172544499409192a2024247fc951129d23de4a8890a91672544459485792a2215a42dc95910b523d647f8964918323fc46048139272204a46fc93911e922b649c88de901f252440748ab9292246a454c94911ed1b1649b86c4914f24d436242f9915a0be2435c8ab05f120d645482f89023229c17c41c590d60712048c83501210036408800c9027204c006480f901e00328aac7fd22a9454638c91508e831ff43a044718e3211c28b2c38d22c944b638e912c8c071c7430151198896459a84dc71b2135442e19f9118a18317e486050b58e3a42d2881c7eb2205422638d9088a1270cac84950798e3241e2840c71921012c4638c8b10a0e71c7483943f987a60fe21f8c3d307e1405e1e990168f4b1c6c3d25011864e40421aec2cb06b90d6e165835a8f5b1c6c3d647a78e361e9a1abc2cb06ad113e1ea844e8e7f1c6439f473b8e321cea39cc7190e711eae38d87aa813b0b3c04e473d8e321cf2173c2c905cd171e38e85c6a04f1c7481345cb8e3a172a2e1c71d0b85408638e90208b8b1c742e245c98e3a17221fbc3d307ed0fce1e983f28b130f5c2c441d3859a074a80fc71f203d406638f901889231c7c24844998e3e1262249c71f0925125e38f84968daf1b5c8bd50918fde442a6c3c4cd212124863888d86923f114428a48fd923e0b7649088fc849b0054126814482230c5c08882dd01854836219842ea3ff13fc8ff520b8392006a904c4250a29248e47f8922a40f1e2432d4037806a00dc18b5205803a03d402648279186209a8f6c03123d9412617c86c52092229a901c7030f0548061978339018547fe27e86e2a3fb08bc18b51fb902a21528fcc267052d22be17c88cf115d472e39984f8909f252c42751c384fe472a434d1c310d147de78a814b1dc547d619b83c6a34b18e48d2507189f218a4838861ea3e718a4313857d0b9547c61098052a3df0f5421751ed81ee1014026502f859640ba8f5ca2d14721eec51a51e98eaa1ea28f3c79f050219ea8eec39523ba062a8f2c339237e04821acc2cb07360d628f1c0f70099478636c86350b8e19fa24ac71f0886132424a51df85960d628eec301078d476e38f8494a3b31b8c8d883d7085d475e8ca81a4909b21340598949106d47561d6829aa3a718ec371518ba31a462a48ac941122947462ae84630a29473e2318f9ea39b084c829493392661b128e5c6370cf5472604a80c8a38f3bb41a38f6e90c3241c43051bb86ae46ec37151c58296053c73c51c39242208a8e0c0f700a520e640f8055929620e2029c0550002014a8dfc30d078d208614e88211272224a8dec34506e544ee38f913a907724e441d4903927e240a476c94111d946ee1eb8639085d46e60d291b7909a252443151b58d2a1ccc401515d89f645728d9c42f236318d431986e2a35f0eb40d451ad865e0f1a8d5c1f105ba0c5a8d4c08f0161469e07580c4a34b074412951a38d961b643c151a18f3a19ea8cfc9890366264a8cec75106ad466e217919987ae1b8a8b0c637085d22ee4a588ba91034584440519786720f1a45fc921117d46564908868a32722044a4888ea32318dc1298019085d463627d879d2319463e27d918d8abe15128c5c56109f6151428a85170f46)) (q (ReplayFast.packedGroup 6 0x3c2c7d38fa1010a3ddc83f8fa302be4186131825d1e7e3d7c13581c320c201b283fd05f1e1600b40428f771d4600946e78dd304c6097479f8f5f04d6070c1208885102a20ec418907f00d6466c00392c2a36710cc8d9521584de01b28bdc507006648dc82d80691ebe3ea40ab863720ae005c0a04dcda0be3734785516d845207c28b3c03907a6104c4a04dd1838609ac83092369b9b152c2b492bb03512ace19087268cdb021412e92b08b0720ac427813484ff13ec242827f085e160c1fc41d7811e00940eb427f890a4b542e283f883af4a3441b903f026900be6e680b2805b075c13f803d086a0f4c7d0905f1e163a8c71380ef1b9e374c0168edb0a0210bc017817b1f4619b41fd840b081a0fd41f98f9f1f4a16dc24190751f52247c263856909a614647d590fd0f122aca48fc5170a2a1c143a686e28cdb075c0168edb04fe3e84280843507a610bc017817900fe3ddc01e905f1e163a8c71380ef1ba23e7c48f8fa90c6a18dc1ab8145011a19b4029922d1f4a408e20890749ba3075c82f8f0b1d46389c0778025242a2194433805522a64a346e6c0070099247e0eb8fa1005a3b6c13f8501086a0f4c217802f00e601fc7bb905f1e163a8c71380ef123e014c40f866d110602340059051028a09447af491f80fe3ddc916820d1f4a3cfc208825922da2da2336cea3004a207c4118055232a02cc968891e805f00f421a92b7028500b60eb827f007a3e847138ea320be3c2c047802f0cda3e8c9288851207e454c41d8863005a0fec20690751f4919b627d92791f4d058627d84850aba0fe4336853e805f3a8c047905f1e16389c077802520463e8c9288851207e454c41d886301660f64016cea3004a417c7858e2701de02cc22c81d71b9a37440268053005a00bc9168161041a459a811cea3011e075c13f803d086a0f4c7d08e272046207c96b83fb22f54b5e0eb827f086a3e841e984fb085e3a8c047803d20be3c2c71380ef004a01340298009245a3e9496a8f9f251a20fc41b8815207e3e9c09a863102ae3d7c03c826704814b561e98411128148b6109916780fe3dda811c4fb20be3c2c75180ef004a015494680b31f3e1144242855d0a7e144c2a083a321361ddc7d3427f9f363e840eb90231f4610e427d9167245a05ec0a18785001e005c03c842f050209fc31a8356a45b3e6c8118fa309f6075c82f8f0b1c4e10047518031004a49ec40e88db103e213c02a8edb011e4a347cf855d1d463b6c047843907ce11cc9165023a0be3c2c71384011d4600c4012927b1046465440f884f00aa075c0778dd323da3e7c9288edb0a0201fc7bb92d10a2a145c228845d08c202cc0468fa70f0a05143b8817900ea408a968d05f1e16152c2b492bb0359494604792a6a2cf389c018840120be3c2c751802524f6207446d83e708e6207c42780551f42075c21c84fb24a23b6c0bd9167028615242af92cf8eae4b361ce87a6a4a33e8427d81d70872417c7858ea3004a023c9468f9f0aba48b62a081570269075e7d092cd1f36389c72c802b20be3c2c7518025259e0fec2068fa525a23ea421990750b72003c01f922d1f464a3c0eb882b1db64944280818b25a70e6c0a252d19c4e3964015905f0116095412f8f5f1e7e09c482cd0592415075e2068fa508163e7c1fd802b20be3c2c75180ef004a023c0ad91bb105620b44178055109e00348a99195016602c489e81c10096069c22882d11f4608240eb854b086248b42428f3f09de17e40f852cf9c4e3964015905f1e163a8c01292c924f63b6c40f881d24a241040ab91baa59b389c72c802b20be3c2c751802508024b2493d8edb103e207482091bb02ae3e84928ce271cb200ac82f87850116023412a825f001a49447af52cb84e2487a964c01d005649ec40e904125254ade1288759256e01e2963c08d068a0512962d29900d94b0e9468f9ea583157428952bf81ca125a8fec22523f9047e08f810d062d466e27d855d0a2a145c230845d0ee249a48cd52bd8e06167a95dc3b31f554ae619982e6a56f0e641ab52b587ba28ba959c45f24d14ac67bb90511ebd4abe22591daa55b02540a25215a0be3c2c0ab817b034e153c7d151eda3da00c423a9214a55705143ac8356a553025c245844e83cf079c00d416181de02c4029831d05ae226444f90af10fa058410a83ab03494a9e0ae8134a54b15a428948eb888211ec22d88e311d54a8e1ce875706ad4a868d89056a53f19ec2fb867ea53b09c4905903b00d9478e20591e2a4f30f4c93c529b82be153c94781a7253346544175297903a4104947528d88ae4a3294ac041062d4a4e0ad8068a523023c059528f82be01a2946c0f101654a2e04a928988c6045c06252878ef2119c28c52858c56415a941d05f1e16055c0ad91871db549f60e88588a0a70844829527b81de013282fd05f24f941d62199074a0bf3e9c0438f770106389c01582631e7e083493d825d1ebe09ac0e1905f105620b4437800d22a6076c046804b05a203ac93f80c31d45417e041905f1c4d4a06135806aa4ff070c0ed80a1102549f603e8e58a4f73e9c00f82631e7d49e6315920ca4ef020c20e52758b7a0fda939c70124e30cd439e526f82ca01b2936c0c30e1a0312935c56d0a2d49a6317862d0dc5499e06180c524cb1c34850526382ae1e12930c3e924bf099c2d48678a4bb) (q (ReplayFast.packedGroup 6 0x4c6698c931b1ad617ac6bb531b8bce17c46b65319992632542f18c8ea62f00f44a0531580660fa27d1c1451f460502989c7890a554c4623a930f80660f9a910d22102814c3626d8418a61700c41f35309801e140421781450f0a145c1cd8251120d42b619190ac962318742708b10a60f1ba43925305880238ba844c52f21114c0e068831f01fa2104421909d113611ec35a82d8a603141c0a152ff888613348ed50ad843642b41de52fd819e0664080474f8e9a1d3c21752fb835e01cc0c552f9871a1e4297bc5d112694bd61368242a5e7105401c9074a5e31bb439552ef8722477a976c7450f214bae378832506da44ca974c7dd074219ac84d52e78dd612ec07e92e5a1d61ca2971c7070ea2477c84a82fd04b64282970c7b725bf0e0c1dc52dd8d921b342978493061a1ea2963c6650f554b0e1c083b88dab128449946c78d8e1b5423652b189661ca2955c0cf09764a0e05680fca45748ac64a8c910ba2323a915d22b0bd6177c6b4522b9ae617546b652258702485e3e483270e5243c41dc51ed8e961ea28e7c4fb086e10ba8d9c3a30f5945ee2b48e26a0c3109c82fd16b0a7e0e8c3d34fa990fa227a7d2d2d323c121e610a88790b213e8e1cd89068d871b0c23d40a389f6028a47bc5010a2921e647b88789f4310b428a4f9f8abe3c2a7bbc01d24f53d7e22e846124d13cfe1a2811d8a020512085c11d02160c5a785c43724553b6e912881c9d4705d48f04e598eee15b428b842d0c9920460e1800c812302444084e278eee144a439c1c303bd028e21c854080ef4104447402da56201dc1fd8f5f0146389c439803907a600b482f8f0b010a01ec7bb8e5904d63e9c1318f3f1d463e9483a8fa9241641bc40a888f106201b40ad815f03263b6c7d1829b0862141c342842f1f563e843218f9b8abe145a751cf5f1f4e098c79f81c30146389c0428f7700f63964135807710e6417c7858409209a3e7c436916720823e8c65fc15f00d919b61e991b28b7b16f418b407780ee19b265cc43107e919b67af88730146389c016905f1e163a8c0a48edb1f421404042807b1eee39641358fa704c649e479f8fa9050e070c3368885102a21c4418904d00da3e940af8195032610547d18cbf1972157c1e6487390e63a8c03bc0a31c4e01dc72c92c320c1374e00780649b9f141c0c54873a562028c713802d20be3c2c7d080851eee3e6c03b8e591b9e20ac44181491db614040198f5f04d600947d382631e7e070c4394077814601da6e7c0a31c4e00b482f8f0b010a3ddc0a48edb00664a3c8bd8fa2915318dc82b4873847e4b1c00640a3a562028c2008f9b07f6485c01e840d1f4a41d47d4807f1eee00847af8fa704c63cfc10681c310e5028e95880a291034aac21740a39ebe485c440843500fe3ddc0108fa125063cfc132820d0386028c029881f10de220c82681df20a23e942c58fa90d1e16e493c862b0c9a19e433a84ff09f61ddc14087a88147070c90b802d014601fc7bb820d20be3c2c7d08435004203ac0ce819f032203dc7cf91d108c63e8c06582d103b621b4438906f1152224c82882410a560a747d482670f0e1a04315867a91034ac47d08f5f1f36028c90b802120be3c2c4408edb012a41fc2808785028a3e8c0bc890723da473c28c48819f3600c490b802d00fe3ddc01092831e7e41540e1881f001a220c09882448147485c016905f1e16373c6e98ea3029203bc76d8fa10a02028c1e9803d086a10bc44083fb081610341f983f51f3e3e9424185b70b72250448f8fa91f46131c26985690a323eac87e874d0f121b8c58587030e0e0f740578adc91034ac490b802d00fe3ddc051905f1e163a8c0a48edb1f4214040778f5f1f4e098c93c8f3f1f5208340e190511102014a051c0a31d454ac612e8fa681473e6c2008031242e0084016905f1e1601fc93d8f77103e21bc9418f3f041a3e9c12e8f5f0386028c006528384c63e9a90bc045256141fe0bd918280eb109403a91e09b9b1c2c83f402da50600b403bc07b1c4d00b6941802100ee00f421a8fa704c63cfc03f825d1eee3d7c10681c3005a0fec20683f51f4a16e47d48873a0a20f6c442887103bd00b67d3802d04c637347cf88731db602547d084630a0247240629287242d37367d382631e7e09747af81c3250601fc7bb820d00ee10d401e802120be3c2c07b8053103e21bc441904d03be41447d2858b1f521a3c93c862b0b7219341fc86790cea1d3c14085371f421ddc3d448739f4e098c79f9283005a01fc7bb820d00ee10d401e905f1e163e8423191d11f460574439841107ea2d3c5d985fd07be2ee2439c02d25063e9c1318f3f00fe3ddc12e8f5f1f42118c0e1820d008a3e9411a858f209a2d5c439864b232a373428d525f8012013a03bd2831f3600c42008fa704c63cfc03f825d1eee3d7c82a80770386207c40e886f1106236c82690511f4a3ea4347862b07d2497c1204077a50600b482f8f0b084a10e421d807500ee3e8c7d491e104da3b6c0ae8b2aa5b70d5c3ac842ea5b31d448ef52d7880a47b2968c8af128d4b0e82f8f0b02b64b0c76d5283a5063e82961d05f1e16055c0af91e10a0e3e8a941d2b1005a396494190619f4e02148308f76a56f098404552b1a0be022c1308fa6a3a313ec8e8522d90664a3a83fc1ef214100b683f807b005941fe72c802d20be) (ReplayFast.packedGroup 6 0x13ba06bc04d26be1c1c3bc87050eea035c28a84fb0a0200b438387050e061bec1698b8517422e9c5d490ef19cd2ea61d883af0fa63c1c15b8cf8974f1b2437286cd06d60d948778d3b1a9234141ee922923be42c46988c33061a0bf46a7805f203e04a46a2849b1a692e8667d836b21de35325c2c7070df62e145d090ef19d61f5c0d083af174e33fa5d0c36b06ca43bc6869229216230d46ad81950a463cca5c2c7070e0a1c0c36486cd0faa1eec3e88b8505860d941908ba1079a2ea46a18d551a1e0f749148d39186e407c0ca8d470a423cca5d4c71123da42c487e837b07420e8c6858d071962308c3278665032a34247998ed103f64bdc0b1923297432e845d490b1056e342a5d4c2b71ab12e869bb92ef057e0e5c6944b85970a0f349bb82bf072e34025c2ccef23da42c41d18cd3182e04bc0ca8ed085a71c1c37d8ce505a62e1c3ea87d116f243e45c242d397521c1438186fb05a62e843eb87d507620ebc5fd8ba7856e3c1a5d0c6fb0e062e843728ba721de2eb25d3c3210f761f4416d8ba7113624f49784ba98aa615347994ba78bd617445d38bb117562ea433290fc974f0f3415f82b916b52e8e25e85e90e550b4e5d081d905a639fc1fd87d526d92e865f787d50fa22e9c87c8bec85a70b4c37286cd03b2163c73f87d50f761f44753901f1742129c5d14ea7a1de2e7a73fcb5d21de0ac45d683b11e1d2e863ea87bb0fa21cac49e88e317462f5c8778ba097af110422d4ba396a62e8c5ee910317ad339638387050e061bec37286cd17ca2f7c5e38b7f06420f745db901f17a61284220845b11ce238c40c893d05b6163c9784af59f520b6a06bc0cb0a2a3a3475383b109f614047648e7f0aa2052c0ae8ba516720e540c38301079501369af87070ef21c143ba804d15ea4cec06b80cb1d6d035e04283cd01ae33949b88f0f875e3c1a672cf0f07663de206bd36101ae02a46725371829e0ec49b0533b81062bd63828707009a032c9af87790e062bd40de856b1d6e021c99d536fa6fa3f4a99dc02d1c6e3e147e983af01ea035a672c0a719c9035e06b8a9ea41b0f4c906504981de2c5616a8a9a95eb032c57a8eb71e362c5455183df15512c560778e3695eb032c57a8eb6841717ac10588a495eb3c6c0acc14f0059035e56a80af15e9013637d87750e061de4383935f0a1e1b94382936f03724dcc075854b0d92013427481230a8e15d420d842126ee10c458a8c8501ae4b7406e83eb0a6204a48f0831923be3f4c7d38def1bd63ba484b814b17422e9c5d88b3117122ea4229838f02b21d240fb85792091035e7e98fa71c6e008406b886722a6478c0158e6920fe3ba40a58bad174212845d140d7835606b40ab814b23c23ba2026c7750e061de4383935f0e0a4dbc9b9854b01ae15742698c8501d63e9c71b8fe300424cec9b8886310ce41048a9928f009a39a42008fbd243700f490d5371835606b40ae9370a67700a401580311cd23ef490dc43507e534d62928d3381aa23aa697c4332435035e3bc935f26e6035c642c3b10059035e3ba81b90dca1bec38187050ef21c1c9af850f26de151c9bb80d70246027c366937326f232146998d352676338c6968c830656076416d889b127a4bc42508d2f203214c48f08fa71a7b052c7744c85a6f6339469e8d41190a0c740ec85ed05b6226c49e92f126fb102c71b537b87ba354c25b8fd2a6f32e7c5d083dd174d4dde19c83caa6eb03748ed4547861a0bf409440d783721dd438187050ef21c1c9af936f0246151c06b80c8a6e706e478d50178062497258ac6090a8e2c5480b536f83723c6c02f81b926e64dbc0165373805a052c9b8c14f1d6e4724774536f87624db69b690ef174d4db68778b9f07ba2e829b5c1d906f1449e19c912707954da6837823ea6cf0e6c1ab5365802a07c29b1c37d25a14d8654f8b79015a2e829afc7790eea3fc29aec16523754d6e25d86eb0e511dee28887050ef54d662759150a64f14d473bc3a30f553946728858f1ced32e68ed8cb90925325624d8493126d32469938c950bae324276dc02b1db6013a0c4c2c9059e06229abc5b90cf20a0c01e83f907ea1044249535588023ed29a9c2c306ca256281ed03d26a338d42058fd0a67734d469985eb1905435624c90d49dbf030499d4e5f9cbe059476f534f987630f42538c38a69b0f947e240db81b6035c00d534b85920b3c064534984f609f418b507ba07e410483d5347841e0b540f152e5a5ca04029a2c32d015a4b9a9a1c87110a14d062c991fea67f038400d533d8b7e0fe299dc70d05d14ce63ba87090a354cde1cf839b23094cd63a292ed0eca23fc4ad46c590321b12999c51f12654cc6019806e9a2b0dc41b28d14a65f2fc45c08367172539c67ff81651ce14cb60b28fe2a63b05946c15319a63a4c62995c42d0d221932559c6ed15654ca6379837105b21dac40c895497eb177c5fa53278be2176c6b953258bb217bc2f98ca4a6471c7438d8674a64300ac027531f807e0fd289ec14d005940f681e8403080e38ba81ecfb5081e38a26c2c60509c21cfa6c1cb43165a0d9c5974d81811e05346bfd26f161b40f489e4937961a24dc6bf84a90946360a6bfcd81096a361249bc4bb126e12bc6bf50b58bf642d298ed31d263e17cc2f28ca0a63f4c7465385ed1b1d4c762f785f50bd2327a98dc03700c9)))) (q (q (ReplayFast.packedGroup 6 0x8c9a353338df24dea973c32d25cd4aae18f92aaa44b1b9c91252138066484a946c025251905862188160a3c700848f141d78292075a80ac71f2029436e19090daa58b1f149624ba38dd22e8a992c40b26a94c161fe9304a5f712749994c91a64a3242958c6eb25610b1e1cf92fa838b0b1c0e24959858625629bec49d26f94dce2e79372a5070c849415111870644427bcc3891ef116c62ea85b099a71bb4669533d88664cf26c2c6ff1b094bc619092f0929317544a453598fe24d6293ec63924f93b7e1998edea5ff037497f518d8c66463288cc71f2231442e37e910aa767140490653b18a02145a9d7c39305154eb6409882c891b0374244848d19f14416936846892830f4c4a05021a20a19d22fec57d0bfa40829d5c5610a294ea6209909ea74f21b48378244a58313ec96053a5800e219402a80b2a747047c0324e57822e395a0d3c0f1034d4e86218842ea73f21c4442539d817a006a287c50f085d34be24284111a5d4e6e01e9022a73300ac9475397807a4b528ccc3d523314a5e015929723c5472604a850123c247240a280c50a321c1c1cd8907066609648505251829249428b5c3d3086a13ec2ae8485085e45ac29f851302c2060484d529182924a4239cc6ff0e71305e60b881ca72b21c444952298a6a1ea2751c5071d4504f609e9228a7270834015801f27234e34027538f88024c3a9c6c81d27174104940538989a6406233ec24b0732241a33bc67d084e19da86dd28321b62aca9c3c095027d071e1e98041038d133606e84cd02494e163a29383919a4b829c0c6ef23cd4dfe37b82d8a6fb1484081537b815e2f5a9bcc70d01824ae29b9c1fb0ca624d29b8c6e90bd64db61958726a6b70cb49ad5361865617c4396535f88c60b9a787c3891e1d4cee7db83ff1fb1232e46589050ab5451e1b79146a66f03940c6532d81a203f298bc8b11131451640c914496231bfc58852c58dce17c439352958de60b6283ec61920f94a0e37682d6a4f70cbc93ac707214148b63f9833b209d485e37991e78e8e1d928acc4c1160b1bb458251438e8e452a893c3a10f5544463db90998e8a1e4a83cc3990cf541ce8a08790a0e3450c9615053a0de090a7d8c76511fe24f27d3c6e7242d3de63a487929ddf057c7774f3386621c2c0f682e89e1f1d2429187929da31c047684f07a08a0402779c33505cd3b4619a873e9d930cd438090a09cff21ec10a4e6f8732423a726ce7f1c9a05747374e7f82ca056c7914e7187a60f549ba48fd8fb6413a32ec33b0fce4562293c65d11fa149a72dc1ff0465395e6e992889c4f01b46b0c0770535354e0e190509aa3132c84c4d49807a006a6a3c1c304893516907826f1a7d35061b0835f017134fe03b82989a7701140454d35885619fa698c179012a2202694c3d3262d343e047884f0271343618882309a130ccc1714d07868e0912682c03323cd340630683d099ff10ac00d4cfb89d641e267cd26d08d203122d0c0110b420fd2492c01f20a5222e445892499ef00e41fa405180a220e40584cf582b64b140d44171813205c40a04ce786620b8a672c03d20e9334e19082da99630b141c388ae8b6307dc2d84c49871e1e522d8c5790b61310e0af8eda986f10ec01e85bf07e930d631591cf23d210ba60bc0332082236c930806a97534c44019922d11c118fe216863f0a310fa601883e8974f131c2494ba18bee41ca585c4fb0abe389a584c4fb22dd2c1e18f92828207035449940fb82060bbc07d478f8e8a1e3a582c3210e5124de99b818a8a9b010493a43eb807e4a521f3cad71e35035e1d18146809b1de402680851c6d013604383eb0ef23f4c37d87050ef2013406b854d126e3c6c0a780ef26be0ec458281ad008a027c381877507ce13cc8938b06960b219c8a98f7700562c12583c3b1160e1f446a983df1a812c1e15b8d5107be34fa1f3c3e7160b01fc73443e788e60094015927b103a410446d928f07ce3ef42428fe295cf251c39549378ef23e9a2a6c02d01ae1bec3ba87030e0a1de49af804d07d624dc2a683b11609153637d87750e061c143bc935f009a035c1f583fb126e2b9c1ff8e371fa63ef404484f922ce3c6c02e8ad70a9a4c62573c6fb0eea1c0c382877926be013406b83eb126e1b3c5738b059c6e022478d4ae787f6027c0c78fd31fd20adc27c84ef01ba41c431482fd2221153615f854c95af15447f1493787f6027c0228401010e3c6c1d88fd31f7a13e42779127090a3f8c2a8854d9a920f7469d43eb81ae01349af87070ef21c143ba86fb07d600b42a68457079a06dc0d98937160a2c2456b8aa30f761f441b28b0b160e2b9c354918b21612c162608cf7014e2f3249bccf5160a029c5e3454d88ae126c7c28515075e13ec2a68d3a87d71c143bc935f009a035c22b83eb057200b449b80871e350fae37d87030e0a1de49af804d01ae0fac5d049378762154c69d43eb810a126c04f842108360adc31083eb010e048c49b4ba188ae2e847f482b70c512e8639184091ac12e160db805f0245041627d84310a7d035e3bc8eb701ae1c1438380cb035e06dc0828113009a4d7c3bc86cd0a2a472403e808709f6124c5c2854d9fc615347e94b858e0e1c1437d8ce5170a2e84774932d1cb6395c1d78d4d1a7612846a24ba19ce23bca5c2cc331886312460c8c4506d612847d842d3a026) (ReplayFast.packedGroup 6 0x3a9e8ed8548839307241294d0f8fc2426a5c4c2cf0592030a433d37905ce1c1c28d482383fa08ca2dec39307910f9e38c84f6838f1c6427940b3a4ea032a014c3e700f600a47c24053829603bc16a91a8805300a478d402f875e3c7a014c0291c6e02cc7f18fd30a9e03dc0178eb7038e3d3c1068053104646547ed802d075a16f40d58ee902ae461a0e3c0211fa64b5c7de8435005e3adc1e9854f1fb600b412c8f6b038e3ba4336c14b277646dc2de402f80423f4c2a78457005a03dc1d6814f0c762194433805522a600ba059ce37005202ca0d6d05123265022059cfe301663d3c7ed81ad1d6e0834010846323923ba40ae802d075a052c336881f1046213c8ca8135034a02348d3466d80a6013c0758009000e494c9a192a6835b083401080ef00a6207c02a886f005a0b540a781db001602c2059c0b31d6e3f6c2318ce504b200b47748f6b075a05740a583472776215481f88c110c60dcc0d282d101d6032a059c02101de3f6c01683ad029e04e477482591ed606b447b84510cda207c4118055232a02cc0d2808d24c519b60778f7700a600bc0048031042620fc7de8fe9102a4e6c8288fee835b15a41e68ea709d22a7a09cc15d23724942059c14f0165028e07b80ef1d5d00a621c8e371e3600a47e980f702723d3c1068053103e220c7ed80a31dd205ec9ec8785001e01e4133824b243a3daa051cfd301ee3d3c1068053104646544128897087213ec01683ad02960a5c0d281ad04ce055c2a5912300f2028c28a803b06ef110c8ed427f88ae4a4209cce371e3600a47e980f7087204e4774817b20fe3adc0918fdb27b200b412c92a3075a053c8c783cd153d04e67e98f1b02723adc7ed812d1be237b478d802d04b20eb40a58f6b068e09fc22f84670cda3fbc13693dd20a61a1445c8ff128520dda336c4fb236219b48e7841b132909fe27d85150a32157c84a83cd171104e60a4808f251a20dc81f802d02720d1c0b0c2591ed500a671b80211fb63c6c2ae91d11d6e03bc0148fef02c23d3c1068053103e207402a88db04fe3ba40bd80a308e612149858fbc84ff3c6c8e88eb701de05240478d0f016600c4228827f1f79058621c816102f64f8a0b0d1d11d6e00b477482591ed609b41a393dd20a61a0c40e8fe91eee4e5c0188fbc8053474475b80ef0aba37c46f680291eee207c411919502c23d3c1068d0f1dd205ec47b878508c2117400b92a09a1f03bc0a4808f00a20b540164161a3a23adc21c82591ed600b41d6814f034a055c9f18d0f1dd100a6014803102c23ef2a15c801079918ee078863aa8531d7c7cd54278ad2145aa12c3970f55508e3ac835a8a57057429554218a26132c401541f8b820fe2a0ec14b27770d1c9dd540d996223ca8b5d40d084109fe27d8435007a0f4c242855d22d609fc08280a30a260c4417f87db02424f0292fd25f03b5506e16a81daa833072c2c4416187a60582a0bc3ad281150562408f0aa827118c2b493cd0a2950461a3814b1711503e3ba85129a1f0d1c6874f9b89f63e6aa06c48507f1502e2dc83f8a81309b414d416182c2473a926c579249a16ba485c90b12262522a03c911280b24ec3955403875a052c9f584b50349421620b9084a8030db486d40998132006a9ffd0e30e4d4ff68718218a7f70b2416681f0a7f307a46734227820e024c062421f844e087c18b53f7882e427a9fac4750a514fce20b93a2a7e3041c04980e8a7df032402e93648b7b05749f54115882a04542de83f4838307040f853ed8a7a201a9f5c14b235d06060c0828122454fa61d08393100d4f9e6ce84011bb54f0e21a93c287cf37c41f353e59bb20ffc6f343e79bda0f9c03d93e0a60b4c949828e28a7c7141c2ae93d90a8a096495153e19f7a100471b53d7801e01c43c25101a79615a43b78775221e23da672c463239122ae06c80990f0907360e69100909b0ecc2a881a88cb3140428c463b829e06b21f3c8ab00f60f9c01e92d526dd0f9e21a83fb007a0fd42db85a907e611cc67283d326de120c1f382591e9e18ec7ed8ee91f0a38dc1068fe31e364dbc01083db07b2196475b8463005a052c5e485fd16a1196607792510292023c426463b807a0fec21a83f309060fd42d483d31fb63e1478d802d075a3f8c7f793d70a023fc435483cd085e445c3c4863b0cb246cc6ac43e79fc63c6c9b78fef1f0a3dac1f38ee9005a149e0a5834725ea47ec9dd43e79fde3dac7c2826d1fc63fbc7ed93d71fe2445c1f387890a4d14a60ae85288cb301e41338658a7bf38e42058fd4a7bb0eb41a3829b20a6223a9edc09501894f5e28093d6a7b314040a153cb8ad24f2a9dcc50727714f5e2b493d5923e10ba9e9cfe907fe3ef29e8c395078d4f3e9e783ff081a38a29e7cfbb080238d2455c07b279e3fa232cc29b0cb222ac44753cf881a38da9e6d3cb0eea47fa9e5c5170a3611848ff41c78a02071a9e4c50125594f1e1d881a8a78b109428c84db0a2d4f0e38e871f007a0fe29e0c5350a7a13ca0bfc03b02fe121c049810901d14efe38e83f8974f110c5d353bd8c9a10b428953bb82ba04da927c2cf05960512698c70908d91c8e285924e838f34c48c3411182e6071c08844c58e4613129dcc095028d4ede38590a0a76b1b2436c85a2a70b1c7c0728316901f203c40e537b81b20492246c0e109194d563db9384a68f)) (q (ReplayFast.packedGroup 6 0x535606c94d38a6a061aa68c5db19413be60af815b1df1533ea6794d1193e174465154d18bd6177c6c554cf8be2175c2f18c9c9dff163c77f54cd8c0e44b24afc6510b091a3636c85a487df446400d83ef01ce125a2c2c7910d1a24ac4af4201840216140e954cb8bda53260ec8f4ca5b70c2c17e823082fb141c8f092ad02fa096496d54c79d92032aa62d0bf09f14c461fe9310a9631184960502d850240b29c0c447088a051289ac7cd06c60edc89a9380a80317ac0ec94008ed707f4a5847678ece1ac43b5535fa4e60cd49af50778bc64c1a1dfc715064607dc83b43bb83d23b22176c3bf05da0eeaa61c7e3296942ce18d90b325bd52960de83c697fb2dd41488bfca9371bb48908ab2a2e345c47e65499841a4a9e1098f4ca42f0d9c90b427b88c64a9a0e6c27b03994cce24e9332a613004c98453f1867652929abc4d329353e9604a8fa49ab71be46ad52a9871252622bdc503255107162bd81c4a58b00d49f852af86564b12163c0d9058d2e9e0728ba681c30384957420b88664d5a028c7110415007600e8050923f10b448f5017880a405a0ebc15b03ad52b607794aca4ab19ec33a82670b52495208ac03902294ee60be834f2771530626f8570a97f007c106804ea4b7164c92d54bd80fe00a23cfc4110f3d52ee33a902123d1305e2008c16a973008420682131db5475e8eb882ea3e310348f84ba18cce2e8295ec645257952de0728146974f14c45d3530f88ae3aaa89cd139261d52d633583a10f4d52ce1cf828aa9630e7c9c254af85460cdc2de4d3f9a7e01aa03bc26b00ee4a020d3c54f034d52b60af9162a45f10140189017245e4812935c77724d5509e3bb94268b3f4edc326457f8afe167a9d0c50720770f4c9d04247a076091aa55c8970535414e0ba878486e70d1c82988b906e552a610085850b8d529e16c815110b22282a52c7fd0c161cea669c0a719a5528e2f88ab2a94313ac939549f8402006aa4ec33b0dfa1ffc39e54018f925002a4dc1bb067203740924d8985ae3ea410c4d5b863e02b416d490b8e2a15e44854d4f8dc21b3c2344d4d9a9e356c6a687c11b11356e3df87d71ab5353e3e987d10f72353a89dc62d0b113c2e27d8f0b2276230aa4cc7490691525e22580e10139525637f873ca9270e5c1c8875ca92300f421a83f4a91f044ca46c4630195522e106939180564e428c9c4110b72189a6a4c2cd059e0f4c6a4516d8c56473a6e2c2cd059216648b640b1801202c26d4c631286d0a668c982989b4736a4136826f1b4501de03b82969b5336a41358dc4a91300ac94051758c961692038c2cb059e04fc9278071085245d2a43c3ad13255216a42819903222e92a42caf7032a2a7aa41c1c303c3008c0f054818252030a6e7c30506120b2c167813f1b9e493aa3fc95d11da11f290cc3d3059a0b3c90c547988c651e2a3ec2fb061251ee2748128a8f3045c95054778a02493a09ec13d2245496e2cb925aa8eb0bfc18583caa8e70fd480f83f8a8e30394249546f8e161b8a9a0c59726814ef6212851881a7070c06948678666219a82fc17b00f11206213855d0902417a7afc5690eee4ef47af864c9a8f10e458440d3811e0d1c40988851a8d02460698090a6d71d7c9b5546d8016091a92ec32b042923ee38382ea8a53037424b41e185aa078209ac54f08ea0574294814b11f223ec42788ad24ba04d2a35cf4d07fe3d0aa34d1fb0265519e06c9266a8cb03640c35463884a48248c48516a8c30ce4092545f88be025c0624d77992235dc6b885df192551762e79314a75300e49d4545b8762154c0d44bbd977a179c5a754599b9e0512a2bc4571d8d515622b8ff8a8a71ddc7cd545186220bfc0925367a6ce1e1292ec00724b9513e04d846c8163076c0038047016151361b68b7a9a0f070c68353ab89f64eaaa25c42d0a31512620a83f2a627059498948ef91de4df2a23d2730e7a1bf40f85445872e19ea121d03b048509d61cd8140807709d401d52a1859e4a829eec71d0e32189a8d5c41727b900ee13b831680234fec008803b2355488e1649222a88745043c954418d424f72a1fc347048a002c099543d8fe249caa1dcfc1080238eaa1cd39f10e550de16582cd04a550d6286842ea86715bc20d54319bb210046cd4e3d9c7a102c2008fc2a85f3ee41fe8fcea85b0c2c2e54ff79fee10241ff8fc29fef3fdc1fe8fc89c3b38741fe8e1887ef00e41fb527d889e003c1f94da18b6e49f26cfcda11b3e0c5aa14c4bb0e55458e0159162a8131c6c33b40b38226118c05981f8822314040b8850123c20254088531fa63e10241ff8fb4a63f3f441fe8fbaa0eb1c6438d880a8b4f1bfc27285a68f3f1a8421985b920ea4c7c3cf822aa0eb1a8483a53f59cc20ff472e53e3890a10c42a053dd8e6618a283ac4330b7241d4313931f00821cd418b879f84ee1e7c33b53bb8c52189c2be85a4a21f11848874e3d9c7a0ff471551d384a646948e9539b8a9e4fd29a8c34527914c2e1cc824b050907e62b584630a3507160fc81c4a54f044c2b5851b037e49ec06552918226118c0624feba5223faa0e5c3d70396006a950c2c9018d4a461ff8fbea51b1c0c2d2526392ae1e42929c11708c613e2911c32f062d46e639b84f6a36f3b841fe8edca3534d44204840d1c5d469e04b8468a07f0d1c97a402980fa00a27bbc14d2445) (q (ReplayFast.packedGroup 6 0x135c59b8b53179a2d045ec86f51a652d4e37485eb16a22ca46998b529777173404f8d0905c2098c5e48bbb218e32842274bbb9776362a5e4c49b06664de427484d7166e37345f78b3b17922fc45ea86e71a6534262e68333276e387c5ab4bdf8b9a0484199805b0566045c7688bdf276e08cc650805f089d328665085ed24b132865f785f516ad2f7e090811729660c3c9bc922329ae072a090c24f059252cc18791770f5e027402d94e706660484022812509360b9c38587010d961b9468481d52226079402f805700360f4c4c689a313160fb40fa872506564ff2127d4b3072a535c127842d02850fb62e685c71941093e159824f07da2ede0dd942a87db0fb419994d729660e549c382e70e164de402d92231ad22fcc77d8bc717be0f745db4efb8a462cd459983dd16752fce5e88bc307ba2fca6b4d4d729660e540a1850126023f5a496c1b70799176639289571ef1113e6b48bb887db535ca59839506664e1c02f94d0849f539ca6b94b3072a050c212813f001e0ccc9c382e70e161c0436585012192488c159867b0c9a06dc1e68125100613a426983f30b96187c227900880b752cc1ca94e724460acca6b833307da06ec1e688010ffe016c9c3813f02860b9c9ab8125001e109421685010d961c2c274867b07e6172c30f824e889f24b42ec424fa2264c6401694eb1e59016e9bc83ed056606ec1e687f91df6512c2158333296637342278d0900b64e7412794e480b706ec1e687ff1002016c02b92db29dd3bee19982b307da06ec1e688010ff21ffca598dcd0c9a172401685690a8e40a402e862926323cd40a58efa889f0ccc6e6937929ae0acc91183ed03760f3440087f90ffe52cc18781e503d253bc274805b017a04921f6d4d729660e54a769387056606dca73937907da146c22783d32246022c01c85c92657098c12e94e48b9300b4797814b1ded113e0db94d729660e54a7683ed05660f34911844f06660c3c6e685c9011640b40148013265639322e4c3331b9a4e1c9bc851b022e017c02b805d0b921a544018ec903ca02f22e4ced1194e3284a5485c707ae4e72227c3ed29ae52cc1ca94ed270e0acc0db83cd061e488c19985c91b9a113c9bc851b0666098c8508ec900be017436588030b961a6c6508ca6889f045c9bc83331b9a53cc0e5c1e500ae02f617080bd05924e740e58429085639c422754f38666428476486cb1006172c353805f29e3017431245c9a6f20fb4a6b94b3072a53b49c381b724460acc199851b079a022c6e6802904c64b6c2e48ec9100517263fe869b194e10742e48ca087db53b415981b726f20ccc93a826307da51640f29025a73a015c3a6d4bd01150fb6199927503d20ccc93a870704c61e0c3a691a307d9364603c808a87db0acc0db83cd0fee1fcc199927529ae52cc1ca94ed270e3734a77805f20520fb420886210116253c2e543ed86663734a7781e5194e40942e383ed1b2153be98c8629194d53b60db8867005a3c54a75c14f1d6144f689e8ee2a9d30da4a674ffb89661f1c7fd54e785660ccc1c994d8a9cb0ccc68490a1273a1b2c0e954e387f2188420e409d866602f404e54e1931a07d44c5541f808210cca0f502980be40a2a6fcb8d173212cc5c854dd86663732a68c1b70241533e3e38faaa8f7140428954598852145292bce13068e3882081c52502053ece3ff851a9ee71c6438d88029deb0cac06a852512a1329e7d98ca71e5935de77a8fb3068e3dca653c14b1de9328e2e69319218e32466538d77192217742fa8ca297eb495c5fa8b590bae2d6a5fac5f117e9495e5ae8bfb0bb62fda915c3951b1d35ce089810f08412eee5dd85dd0bea2d625ddcb4f0bbe2eea02dc05b1ae5113e227875d0dc5488e38d83972445364605e81cb273a0f4c2e34ca79aee32446c885e1194d363ea2c81829b172efc5ae85e117ed35ce0dd947a9ae310cc33d842d24ae46c2496c92d29ba35cc2f18d709adb162ca6894ce9ad32d3c2f58bbe99433284915409d85ce1b3404e4ca19942174c2f685e9194932866b485dd0bc232826b4cc9d0bea36322eccd690bb2362c2f78d8c8bb317742ec8d8e9ad335b46b485d71ad553762f285e91b21536e5fb85d516b95166a2c813ea9a317ac2f189daa99f277454485e714f54096a6790251b1e53446c654d9836e0f1aa6bc391296706dc19982b3078d2f7615483c6966f2cdc5ee8bd30a4a2fa25eec5230a422f7259bcb39166e147c5a253e3a03e0fd424c41e783ce4eda9d2c1fd00e652ca686c33d22260174686529b82be4a6c9d281a682ef0ff45d4410b890a25049f181770215495623193aaa37340848f6454d80664952085c54d07d6042c8dc533182be4852971c75125c61df2996c4af26594a9e2c0801aa4bf422c36e846ca1b31ba42f18726a0cf0d947c8c0a726fd3cf632a87b9071a1c9c4ab87949ddf1d4c3d24ecf83fa0a2a726c43b20cd39263bb851a820b157427d848512824f8c082803f21b11e863d0839f0a8938fe7268ecf1dde3922712c6ed1f622aca449c01f1122224c437915324bd078e00f804a83bb078c00281dc9c3f389479e92a71c3d38967128f91041a38fa712c20f04223892123c24726612156a0e8855102a341a95fc58103a514c629892bea86b1b7436c850c9dff3bfc79a468d8d921a322c3c01903a61b7436c85872869) (ReplayFast.packedGroup 6 0x98c6f641e1978a1a4c36b8dc7059a37d45dc8307060a019c137828b1bbe37b43498df50d021a6c6e28da91bee36f46e081c320a222144418871123a481c32d8de303c2114422b8ddd0c924b020f0cda91b82070c04f86cf0dc20b240f081d9195219242368caf0aba1ed465541e183c200b25dccdc70dae1a4c6d58bbf1b362ee46ef42cd8d4e0b346f34bbf842608346f38dbd27f616646f64bb9a8f237745dc82cb279236cc6fa8307060a0c2416482cf010601ec0618db700be0a2c6d2818304de056c6094bb987fa2ed690c8dd897670b2416790648daf1b5c6e34b9d918e0bb2562c1d5047a099236bcded0d2637d45ce869b1bce1b5c12e8dc08daf1a4c34d86d70f5e1b3c183830505f60b2c164823d04da0a1462a8c5718c619243238c6718c21bbc1b387470ba617443b18c5b18ca254c3fe873f09da138444e8c59158a4bac62e4b9d8d261aa46fb8dc7060a0bec16582c9079200b432483af18d631d41b38c888d271a045d98bbf1bda1a4c348825d1b36098c6e38df71b82379c5dc8dbd003e2e746ec8407124a522c4128da5112e0a741d9807d1b6d2e766f68bb3176a37b45df869304c636f45d98dc71772379c34882fb0d9e1cec18382391b3609746a4801f1b82371c18383051b4a2e74141948b18c217a46324bbf978e2efc6f64bc78d022f140339219010636dc6ec8b9d208620c444b91d500592f1603d8da4977f1a4c6e342cd859a0b24104820f21be36f25ddc5dd14f52ee6a4c8307060a0bec1848d9f041e365a5dac6df0d9e098c2d14bb38d1e37b25cec2cd0596099c8c28da504d637025cbd043075e35825c9c53d074603943d486db09312e3e1c580cf215d2dd633c87a68c7b0f5428b846e8aff18f42bf4b738eba4662110c30b04420f3a5b0c30b04652d469dd83d080c7018c3738bce968b0e4c15483ce967f0e4c15583ce966f0afc8a64b358e161692496c3970f5122ce1cb87e7079d217e3aa906290bb0354290816f10be217447688b308f61af41a54903a08220da433d3070bb3240c2ad45c58852006a2d0c6292062187a02dc3330566016c18594d886970e1c1a544b18a460e3c84c448586d2479a227c4b30e4a240c2ab443f9322265c4d3899b13461bac04e4273933a006a127c9950035085e10b94db17dd085e0f28b570ba22d620f2c5df0bd62faa0e5c4231a6904a632a92f8817b02f449e412192b602f647f8760813b12cc3dd85d880c71bac3788bfe80b706dc03182b326f20f3404e805b0fe63eca04ec7f7176e146a02dc33300c6539c02d824f013a0acc1e687af1b9a02f49bc94b3072a0dec91194d7024215a42af87f9025240a4a2593bd0a32017402b93190c5219ec27e807b0852006c0f290190b423f441e693790396397c23a8bc517b212dc5da41e5879a3ff40e58f311df239d2090c51b17222fa48838749042d02f603182b326f20ccc2a588670a36516493a81b703ca098c812406380b652cc1ca837b29ce488ca6b93790666018c383927503aa098c3c087830f5e1fe43f987f70e86441c10b80bd02422cd45b58bd1179a2f2c5a88f0f03ea0cac14885f11cfe257210bcbe916da2f1c5f28be316aa1bac32a926303cf17c49b6412180c61c1c199927504c61e0c3a186db0f021fdc3f987f9059252cc18791770f5e468c0ea90c900b60e541bd94e724460acca6b9379017a441c0f3843f042e1bac2598120842f2d046008b7317f62d74787865503ea0a444ae827310f6019c69d8216887f147459b90190932045c891808a83cf093c04e805b29660c3ca73922326f20b242e68bf51946171c2e28d7120510486392893b1286450443e8f7916ea2d845fe81f524b902f65978b9d29be2e645cb85230f26257449f907726c22e4c0f68b4a80c70acc496805b29660e541bd830f29ce488c15994d726f21ebc090809f089e121408b8063017a2cd45958b4516861d2437881cb03ce1c945a08ec91da21ff41148b3f16521954148858483cf1bc45a2893b127a4504471916521322cfc28e8bb7166e406421f845a83974de459a81cb00be2cca0e5c4b709622d043ff8b38817b488c02d824f059252cc18791770242113c24281cb29ae0acca73837b072a02743d78063022e0ccc02e805f00ae02f40f3801b03ca4de419990a11d921b343728bf3171e147429285230ae240645e94b8f9ef2257449f8b8f16a22d745a784b70e492e3e9b68bbf17de0f745e640bda6f2006421580bd171b094c13241cb822e4de41318ec900ba015c9958e71132e268c4d3898b1dea2662031cb2f1322018c02b932a80c72e6c9bc8b8d0de22e7408b83331b9a072c5c9825921423b243668b99171e42644ae893f0e4a4dc425b8b4b00c62e2a5c7c51d0a4a40645c741cba6f2045c0e58264890b0ccc159848503d208c2242c2c929660c3c8bb83330252113c9bc824f00b60e54a7392230566535ca6e8bb31772150c24284d909ae200c3a6825d0d364f3c6bb8b8a97730ccc09493790e9a098c8508ec90d9a200c34d808b224643525d9c80109d2134c3ff86290116448c9e78bb317862efc5a78b331dea2ed2227c12106660b24a59830f22ee016c1ca9223056617345ef8129210e113c76484eb09b2150c59b8bba8be72d5c5dc85f317d92eee131900696a717942f68b5a889f126c04f93791776162c650844f09d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea43d3864922ba098c041868f1c3d05be15f87eb072e43cc32e910321de063c0de81b707920c64a5a87a70f5214740d98c290c9e2a5455e871b03c21984132918b0d5a1e048c6816f22d200648cc859b1f6505be2e681d503ee0e1c16287150a3a1c6c29b885f15821b942cd816f106a033c857889905b60b5c053932e906b2c7c5548b13163a1afe3e383711f5505be0b78adc8cc307dc1c386610c9e4c0421b851d072e1fac1e48319031e1974879871b03c208f412991a5232200548c5853710be030c35687810b9a2b0441a816f15b22b6c5708a9b15c6129c097836910b905be1c382c50e2a033c45782f9123223cc43085af02de1afc0978b7d16fe12a423d4835870e0b1438a8acd019e22bc17c88351232251c43088b50b5e05bc35d812f06920d9c5f38bff17b6129c9784acd870e0b1438a8acd01aa22bc17c88351232218445a85af02de1aec097834906ce2ac2566cb0f154a1c2473d8b02958307dc38a8949123232c406780d515b217540fb81d90dee493255ec387058a1c5455e8ab515822d746328acf03f6033c823906695830e1c16287150ba22e5454b8b4716aa033c26081fb18f92af65a48ac718e22af462a4ab5956a00b255ec1fb12c92ad61b2836716be42e45ab4a95952a2ca46078c0318122ad41b28fab16361f1c2e88c112172302a54aca95159a2af45608c4d1682029c85c836518a62d0e5a19294957b177c55e8b9516712d0e4508b3d90b2055255ecabd167642e4561cb431b06533a55ec3651f561f1c58d8abd21722b0a58dc6ed0982029c89092f0959b307c60c8c1b165a42e455bd4e918412a562ea89491226244444d893b152a2adc60f8c190dd22afe260872a952b1bdc0ec82d706ca2ce45a08a9509824bc2555c7a70cca1ea4980851d296a26f45558c4f157e30346238c1d167a312c2f584c103b24d4a555caab19362d646378ca5159a327426080a720ce033c85e4aab95be2aac6c68b1b19962bbc5f54aab870e0b145558ccd17ee2c8c0fa8365025e419c0678db1208d2aae0ec85eb16de2aac5cac36500592dbe3888387058a033c5ca8be116de13040fa8c7da5a24bc25cac36512ca25640fa84c119912b7e6568cfd17062b7c577c1f512c926f64de8cdb15de34945ca8c7d1a36033c26086ed014e342407e87c71086349c44d874b21720b6c0ec8d2098531d5c858902f0f4e4604283801722d126f64de8c290eae42c4951902f11521e9a8fac0a70de60dc4a5351d98c1a10628d1d14927a1081633a82050cf54686a5485c707ae006a8c4c62b0d1e19d222fc45f08ce47620d6c3af0359453e01394391aa545360138ef2a2470c7c91950e789e2453c27b43e78e3e0f9a86fd0191c9935866b0944aa1ab104c2df8cf69cb349ac34d8e58a18f19944034e59a682396285bd1ff27a90fc638f871d07e1042e2b584fb0215419636d86c90eb611b428c505b86020bf40c55031815e0b62814c7c7242d0276375851f0139409606c83a32061406627e842524b53ece197833703e13cc6190949a9e5b1db43b99198923b098c12e8ec92546247451a4f0fa5b647d269dc20d003e34ea77dc74f231108e618582fd04713bd62a893129de7163c43945398a7251c2768c1f50522497273ac1fb0cae24d272fc0ad05860344196871103ea0be445790af102e251c44c8bcd25e208446ad4df781ba4f8a35ec395031500461cc820306ae0a0c36880108d6307d4147821488fb11f449d87290d621ad4a3f879088fb450484e87910d7a11f26fac2130e59371626e943c9b530dfc7d341058aba041496a84312611367e01c841500c9365e22485370a19362e3a3834a9aef01cc8734583a6ba059404785829ae335449904d69909e04da6b0c42d250e4aca1fac68304263512020c0410b820fd260bcc1726413546414806a85330a646a94d3b80564c84414905a81b7036c0924d358842486a699c4370d224682684c4c1014e03f48758b0491cb0dc44724caf86e212cc472c0af11c932ae3ed91ec99531fe488f4ca3864e32860c992c291d306747d341038dd6128408188e90e5131ae19386eb032e4aac85b913298cf067405484bb0f923e9c17a92e698c70cec39d4c6186761ffc5e84c5d83424e0a62dc39f244d3166379836d05ad1ce6270873898271bfc1a084e50e79300637f84cb0e792ff66ad90b7160d2fee282853e97eb0c6c37c933306d6239c40c82d897e71ac435e845a97e312b45f6c0d102012fa619e8d0d00ba444c0ea831121b6173411c49618a4a0e3c081909911e225825f2c04901f12f8e1928843118e40e407c46d786821b5a5efc7011de52f66039818497ab1ba4261872a81cf039c99f4bd18dfe137439e435d84960d725e7c4b5019e06645834bcd81a2128c07f4bcb81a21104056847d217603fa5e4c6ff1aa12bd637b81d915ea0862472c6f105b2228440c88e512aa116c35e8764978f37b41308dc6978b37741fe8dd883bb162c0ee4bbf89c22ee626d880c8d3b10d401e921b0c020fe2349c5d5299107860f086930d3a37b2349c1e104c22ee434986a29773078434f8dec923b1ec451c46d789d61cf2166c87f128e4db20f0c2cd1b8e1a4c6fa81e104121a046d2826f1a7e00ac0198bb51b350b360f0830705f601ec1188263005107866e386d703c2366c10682cd1b791b861d7829a859b) (ReplayFast.packedGroup 6 0x68465082ed077231041bd837f06fa331c68b80d9051a292c0d7911300e60b1c64c8183052a35e412582870cc6415a557caa70dda1f541939159127a226c16c80a7178523ce95893711ac635bc0f78ede90cf03445fe44cd8ff64422028c32b051a0a441478d791a72217c1978d671b9a35bc2f586e9099a43cc1e6837b07220e540c781b71a2e310458082c5019e130402886be899b0a3c69c832f1b9a35bc1488d7910be359c14687af10ce0f1c18684cd00b62c02433c7af051e34e42f5818f036e2c042608866899b1304388832907220e4c1ca8d17198e310416281f5171e210449d8df525f90abe19b82af078d02fe1908a4b160a4ac424d84c1094e358c5808d65099a4bfc38f80dd088602fc1f58317293e32e244fc37f076d0a8667981d91af617ac374832b280235f455382d721b6227c3d787d310fa35e447986b11aea331c33382a1155719243544aa786d62f0a552c327077a43c486c4a958d6226f668b867d198d25660fb821a921f1bf49f848f3864615e40ec86f705ae227c4868590916f13ec28b485f837a20048774151a286054442c88b690bb0f9471548358e2e0be4478847e8f4725543b44753916e21640a946bf898243b455f466980920712330c46f08d24b148fe93f68a770c7c94a4537815e02a44b7444f9316263c0ec899c838b1bdc0ec8d8882df12a498140ab836e412a050cfb10e4d011e15f83970fd643cc1d390ef07921974881818f037a06dc0d982ff063230a40b7874b0a6e113c29d8661008e335c5c88d1f06e200b2023c7150d0219a45bb8b9b153a2d2c16186ed0f8e130406781f70bbe3e243938fab106a24ec4a180ab01420b545c7887d04322d9414d80470cd60a14448823d038a0032334c6690d7e2b4a330c661180919a626080cf0cd231a467085df0dce1f1c2ec872a8cd313040538d09106a1f1c2ef8c808a77337c5788b991a56029c1b88b42889f14dc0b7874b0ea61d5436486db057e0e5c3f590f3220643bc0db81b307920c6418081bd0cba113c29d94250cd210bc9068517002e29c424c80c322e218f4279453b8e961e8c38a86a90d56191c2e6853b16ba2d045f78b87155e07dc0ec85790dee259448785908a7700b41b483651a05113e29b82bf072e1fac88190f307920bfc0b787550ea61d2c36486db21de06dc0d98319060206f432e83a710ba509428e8c29031e113c29d84390d521aac14586470b9a217c479802d06d20d9457148f3952e2aa45528ab1154e2a6c0ec84a706ce256242fc2c50e2a217c47984c115860e1c06789bd215e24ec39592f10dd22e024dec1f703f62d1a4b2c0cf196123ce38a8b6d17a62ce45bf81fb171e12bc49d92f090bf217c4b288f3183231141b280a7095e4c0a479cab710c30d9458d485f85ee07dc0fd8c5f18aa13040538834889f147438a818f0a8210bc1e9801723b6030c24d863d0d521aac32385cd10be113c47981f713be262c43089c8889f25f44c289770dd21f1c22748f391e6270c8cf8861135923ce06789651962018c573485f937227544cd897b03ee259242ec74b0ea61d5436486db0cd619a43d1842f241a145c00b8499018618f42798c9510ba45c450189b912f627b452e8a4f070e397a42ec9df13aa3fec4e84537857e0e5c3f5910321e60f2417f816f0db21d543a9885f0e9643bc0db81b318520c640de818f0cba14dc4de885d0cd210bc54189d914ee17ac479485d857e0e5c3f590f30cba440c877818f037a06dc0d983c9063230a417f816f0db21d543a9885f137a1d2ca12851d0d561734479842f08720a2c54a885d00592a5660e8adf18dd23ce4cf8a8314da2a144bf8a0710c30da458d485f8cca4b1c81d85ca8a6f0afc1cb87eb21e6440c87781b7036630a41e4831905fe06f40c7865d0a6e26f433285f7247114de323816f0e961d5415f87eb0d5219948b4899f150a0da4016416f857e0e5c3f590f3220643bc0db81b318520f2418c81bd031e19743d494b50f4e1474332816f137a2aac2c590b90a6e217c67e8bf71646313c6c9885d0de604bc05394a690bf217c016836906ce2e0a42fcbf918a2333c5778b2490bb0d941b38bf88a6f2ad4637416f857e0e5c3f590f3220643bc0db81b3185252d43d387a907920c640de818f0cba1c540b785370c8e42e4874885f18ee30145648c7f18d2315c2ee81fb10b9217e38a81f70cc2217c6898cdf15e2347465b8049097e0b0c067838b1e0d217e0fb87150bbe217c66a8ad319c2130c02480cf0dce43b4395485f90ba2bac54e86bf8d7e2bca42ec2c3019e217426092f1106a24ec0538b8f16c921765c88d11014e130c41ad2f121d603f2330cc15185630945978ab9185a177c1b88b1a8a6f193c41a8537182a30ac6138b2f157225240ec89131136334a29bc66103ee1c5432785371a46337c5788cb712920b0c067885e8a6f193c29b8cd715a6336426089490dd2501a29bc1f70e2a193c1618537019e217468c8cb31292217e1c592328a6f07dc38a864f15da2b444b88949071645a448c8537115e0354574485d858607dc38a84c125e224ec4888b8f129232d241ac715180a2b2463c8c7f18f631a462b86ed0982174416181fb171e5012330c5df0baa348a0b7c2bf072e1fac879910321de06dc0d98c29296a1e9c32787a90a3a0f2418c81bd031e197454a8abd02de)) (q (ReplayFast.packedGroup 6 0x23be3a586fb0fb61df217ac51f2282427484c82f525f5216e49e88ff11c6250c48687af0d02178c4068761065e1aec5f98591013e0754171485785fa0bfc039905b05161474327878e908f1d2c65442ab855616f240cc32721b243c444f478387260aa437bc1b7232d1b061b7836b19c11ade3a887828d5f0d841b58cdc8aff1c2492f43c593ee1f244fa421d8dce3e9c39482f521d902669ff821c806b00d404c438786560c84639434d814e0dac16c88a11136205c463903901f90bde18f86f703b217b416d8af511420bdc40b8be484731baca14421981a212bc4234195819e0e04857416d86521ba42f58abe82a70ca410c8fa91ab5042637387c70e51004601682b302a600440848b0106760f341e387ff072a359c0cc8c4082a7004419d82b3078e0e541c88d1718822f0c1b48365025e35f46798ecd270e4322008c10916020cec2bf818f032a126c0d98011078a054c0b68d1707221d4448383c904ae1df20b6cc41019e2f0c1a282c506ca0e1c0978cf32192441c159809f270e32642de8329198e03f40fa88411162216c5c7816d0d6e36bc135834c82a70f142bf801102122c040d98c41019e2f0c0ca849b031e08e467990c924f6027c3578d17025e054c07e832903d232620a9c84310ae054a357c75125c6461c868423982122c040c7819509362f0c0d98c410022033c19d82c3063e029c07e88411086226c16c937f0d5e0acc6b78239221632621e2c33b178600446be83c502122c040c78195093606cc62080cf0d7233cc0de8d670afe2f7c7d5809f03f21f2c6eb8dd51af244fc15f8c99065208e449843c586d2345c1598391079100460848b01036631040678bc3032a126c0c7833b0afe1fcc3fe83c1078a35f46bc86b919e62f7c764802d002207bc0f48d6f0bce326235cc31f014e1bcc1b8911c84730f242de837b198e07d4857419597860cec2bf873d07821ebc9168d7d031e0424580819519e61bcc1b8831f014e529c29d812d036620646208955025e1d9468b874323bd065619d857f0e7a1ff46bc873f0b9a0f141e0922d1afa042458090e11d9206cc620802d0023075452583691a2e07bc0f48d6f19321bbc1948011198e07d4148821510f221dc35c86c1171d00460f481ef049600441724109836e15fc4798d67047233cc02d8bc301b2037462085431aca14840ca88ef09ca0424864851b1e5523be2bf88f31ace08e46798bc300b60364620819501ba359429085431e4612749bc8d62847308e4163c2b3232d08e611c8c99063a15fc4798d6706760e4c1ca8391198e310468b81f511de1cf460984d9058e358c6b2937d0e2e5032477c3911a2e1fcc6be854786ce00b211cc33b047215fc4de8d7911e6359c19d8c630e7a304c885860709b2358c6b78d751aca44ac1c98395198e310447793728473017415c83c70a8e1ccc11c49bd8ffa44fa479c7ff0dad22763e68295076d15fe37e8d6f0dfe0f7c6b1457d894603445834333856a1ab2163c0cf01aa2c0426c8d64817f191c1e84051805a014469c8d7b11e635f45e1836106d6345c67987510e0e02fc2888d630dd60b1c6bc87f521a50b1e1b08d170cfa331c1b58cf3220e3264147837f064e1f4c0f38943128e21f486782c7077a067458040bf91e635f41b08d170cfa331c1b58cf3220e3264147837f0ea20c9c05f82a1024e35e46b790d9154a250c0ce887d058e2c02150c7f52185049e3259202817f1ebc3e987810c9235e2028cd7b1a7202fc6798127128621f402882a1137a0b1e1998dcd1ade0c9c8839275178632640ea83610bd62a52150c0bf19e601441998d7b024e24f442b8d391ace0a843838bc305ce068404f8154854335ec69c8d670faa2ae2028c2c7054232646b38d391602068c6bd80bf19e6049c4a390cf0faa0c9c2bf889d00a2331c5538d1706c615f46be4aa78cfa26f66be88f386de2f0a44ec3bd1f120dfc14f8cc68aff0b1c1508c991ace34e458081a31af602fc6798127128e433c3ea8327100e15f41de837f06fa26f22bec051198e19f468b836117850b1e6b38d391602068c6bd80bf19e6049c4a390cf0faa0c9c1dc837f06fa331c68b867d15710a8605f8cf303d202fc67983311ace35ec85092750e1a35f44038d6309f2146c7fd41279a72359c3ea8327024e2c0426087290dce1ba46be8d6f0542326419881ed24e90a8619387290dd235bc3738d7d0e5a17349b085df1af235d42be81ef2579049e69c83271ace1f5409388f31931049e69c83270faa4ac46b180c11e6635bc37487290936129c0938d64817f35ec69c8d670faa0c9c16380bf2562358a05fcd7b1ace34e43ea82c7160a129c6b2871f09362abc5808aa70dda0c9c2218d8725fe10c405f82a11932049c04f82d91786226c0d08b9c824f017409342a19af62acc2e686ed05a20c9c52582a12946177c6b78d791aea1c242be81e117421b8c6638505113e232444e82d703aa15fc21740bf9af634e46b38aaf16021f541638b05094e35945598aa70dda0c9c55b889b118e02fc0d08bc29573201c7d54ab7851a173452582d705b20754107809f19320cf472d9014817f0a3469c8aaf16022a9c3ea832725860ee4620837b06fe0df46638d17059606bc03980bf05fe2ad61258282858f35ec69c8d67155e2c0455386ed0faa0c9c49e89471136433c16c809f1786) (q (ReplayFast.packedGroup 6 0x4bc4e09327030a52f403d868f279d1da61b7891d0f920e9c21483d707aa0f4c57485170a3231c458f8bff14163194161831b0de6029c5f392ff09be299423687170d921c24a5a8a7b078a0dfc1da8b6d0c060cf45ae81fb189a42bc4578899129a24645c7858f0ed224d43a3864f259a2882626c0cd01aa04940d889c0876b0dfc38b831b058607640fa828f171e226444d90af118e033406a83b51382063c1d194d295d30dbc48e87cf0f9a2ba46408c95189a326650180af149d313629b83d318a21b5c2758cfb0dca1bf483e85cd0bfe326422b80af189a3f0a64cc3d314a227fc51d89d114a60c6c71e81d903ee01146c44ae98f920e9c5f58a0b014e02bc5f38ae914ad14de29b89ff014e25da64aca55015e2822640cc2909ba11aa63fcc0f147228dc3da8a2c98fb315451c87bf146531e600b93591b8a0312639cc13018531c621483d50a2e146437f84dd08d931be6378a8b0fae29ca637c7cd0f9e29ba62ccc5923d531a626f893898cb10a400b8145183e05025ffcbff0f921ef45494c5f87ae1bf4305859c98ab31543eb87c114e92c7662f8b1d14dd317e3eb87d51511316662c8a750f7a29c262cc7d50f862a4262aca8d0f8629ba629ca6b0faa29ea628c3d30c2e313e273841897430f541e98ba0989b0f541e98a03141e281c4fe83e517422802625d3271385311e1eb86fd0b49311648e842907aa005c28b89a50a321f244d18c4189ba304c93986ff018611b2616ca89151a1ec45454c2b8f762a22614c4290dfe18f256ec0190e062b72612c42b08460e4ca224c21825e06447664c1f8a6a42c260ec0170186137c0644be187ae0f4c5f04c1b93be292453e94cb14192b9e6b68ae69833306460d8a750f6229ca60dc7bb0f8e2a4a60cca8f15221ed45384c17885610a41ea830f072e0e443ae9124982b0e4c142466787ae0f4c3339026982328dc48e83d507a62c7c51990c10f961ecc5188a2d14720f945d08a2a96472c8c5244c0f981e2a4c3e18a72981f1f3c3db8a7497d72fac54787d514e5303600990a498171c142344c0989422972601c0190b3207c25ffca910f6e2a3a5fec3a321352fe648e8beb0f921edc9938a9097ef247451b8a350f621f1c51c932714592fce21586190c2619325f7c9a30fa626825f5c7c90f9e29c25f3c9830f9225ca5f2c013084606cc03c4be18cca170a5edc2ff21052f4e1eb83d3146244b44e64bc3837a0f3a2f6c5ed0bea29ea5ddc3d707a629dc89689d6974313442978490973b2a0c2f18a7696eb06f459c4b0183fa2dd24f9cb0113e62a225cdc5cf0baa276a5ccc71b0e9646625c8ca350ba228ba5c7c31b18b12e1ea57910303952dfe5bf8bbb14812dfe2e98b7e8bc3177c2f08a4697070f4c030841c878b0f144f34b6d96da277a5c0c6fd0b452dfe2e88a4693e7177c4ed47c593e627d43e289f696ef0bec367873a96df291c2f889ce96bb2d745424b6d939a1f244ee4b5d95061f245184b59a79e2d565138a470f922922592cb25151a2a243de8a329693276c0ec8a08968710ac214833b29260f2a58fcb1f15162a243e48a3296732ce45388a730f8a29ba5a0c9a513421f144d14b3996722a2c3e88a8e96731f2c3e38a88964b2c943e087d315212cbe59787c10f9a2a4a597ca8d0f6e2a2a592ca390f7228d2591c04913092c7e58f8a370f8a28d258fc7d30f9a2a3a58ec7d314e12c6e4278883287d2c4e19b8b44894b2c4c25e84a514c92c4e52384a714792c3e4ba84c1148d2c0e21484230a8a2c0c2a44199833226e40d189b09607134c7384b018bae176c4ee4af583fe172a56ec70703e124767f8826115ba3c7c2148423002e3e2412e8fab079a0eb44c9814b029e3bb47ef8ebb028a05047d1851719ca4a8c0ab857520fe2472579cdcd0c992bc6508899315860d9488389fa95df1c341754aed93f60d9c5084aeba56a28a2574c4df08d52b9e53c89d70be229ea0ccc199032e28b2571c9af143206644b84ae18e3a0c3c189871b15bf0a0c33f4add87a62b7c56e807d1cd92b7e041943a95bb021c7c483d315ba1734041841d1fe2098c11a8f53041e273a56ecadd010e3e24215842307a63f047f68ff3010638ec0108adf1ea608347f8868f182d2b760438f8915ba34ec7a98adf84c63fc256ec0831c752b6e195809895b328fc24e84b515a728f4738897495a31bac3924acf949e295c566c3d507a61304253897726ea2932564c7030b39043e1ea8017021e33e2561c99314220da451b491d88560f4c1e6825d04c600b4564891d1c9e3bf479b8f53076609ac51c8a370f66389a48ec26304ba10ac1e683d3005a2b241a2808b123a2b0c566864f04de3dbc14383af13cd2b0e016834508560f4c12e891d159a3dbc7b08f6d1ec60ebc1fe8ac2959b070c566491d802e0f4c72593f51cda0ecc5138a3700be24740614acd87a609ac123823f1f8241bc1d7888f053628e43d98a3695933c0c79d8e551eb63e247be8f7b253a0ec41fe8f871587289c2a6868f083103e6067819701f12b06068832d095e43ec3944abf8072512255ec5490a8a131c8ed4ab98a0249e2034c03302be01a494c91ae956f032c8d380c2955f124c9d091da954f1fcc6314aa588ae3ac254ac315031524c6906841c922b0f5c95348f3828a005412948a78c921fbc3c042f18af2245445382f11269) (ReplayFast.packedGroup 6 0x71458f8a8f047229f415385cd0ba22f845ae42a782a22a4c48e81c517d60e9c5478327047229f42d98b550d66299c58f86e907aa0f4c153866b0d260f1448c891110fe24ec395849b095e128420c898514b2186c49c8b6d141a076435842a782a22a4c48e81c517d60e9c5478327047229f42d98b550d66299c58f86e90e220f541e99327259e270c5118381058a035415388af128e1cac24d84af0942106c20c898514b20114300861b12722d745b6819314190a9e48e8b1f07ae0f4c0f986a50b962db45ae861b03f61aac15383c48d670f541e9852f099e12422d9ca8f123a0f541e985e907ba29642d9893b128e244484e8693264e270c9678a230d66299c29784c709211ace38884ab01aa32c448e83d707a607cc2e58b5d03f60f941e2847f0a3a449a349cb1f0c9e19ac33283c516ba07ec49a45b38bd21ba41e98bd50e56261425592ff14cd08e62d9891d074e07140a88a93163e252c5ae8beb151e0c9c349823916da1a945aa83a10cd652d43d593270eae147429789c31446299c1c082c509560f9406a88348b6724741d381c502a22a4c58f894b16ba2fac54783270d2608e45b686a516aa17d41e2828f160e086c2d9864f12c916ce43f894710ee24442d785b30d660ff43954b0787a6100415b8f7a92cb191c15b86a8929717dc5f046a5963e07dc0fa8b5d0cce0f1211cc91d163e0f5c1e9860f0c062d7411c81fb078a19ac15386470d4908e6547891d16aa2c7c1eb83d30c062d74307823912962c1c52c494b8bba1bac25b872b1276244484e896509a6299c1f285b31296193c625496587a639c47e283e514cd08e6547891d16aa2c7c1eb83d30c062d742ee860f0e2226142618b0714b208e44a3896514ce13d49a6496587a614bc5c990b1138625945114b078c1e0f5c39cc64721151a4e0a881c5151e24745f583a7163e2a4c1e9860d23b22f8420e849b09d2133c26d8b5d008a26145338a5901a21a4c5c18b6c8d271bac19385df03ee08e48728945076648420e2c151152624741eb83d507a6071488586fd21822ba44ef90a3150a31bc5458323052a07dc51187150bb62e8436b82c506fa299c4c280d1215e21dc10d8b230c22313a0e2c151123a29f40e28c6f151611c452c86f507ba2924627915709ce173430289df24e62a14191829503ee28342bc81d910f111c61ea8017188107160a88a7d07aa005c0e28a7318a229241ee8c4114b107160a88a93167a2a1453e83d707aa11c430c861713be29241ee8a5918261bfc4c290a303460714511447182a22a4c59e8a850e2a42fc50682c306362d64524873914b21a4c238913f0936135427686c914ce2614a6180d1034627dc583837f03f64112349ca0d14fa00644ef81f10d252d6685f8a7d00320fec1ee8a590dfe44fc0f88c1a967b17fc5f049958c2e1ce20e2c1f70e2a0df41628c13130a0c940248193141a49cc2658a6701a241145f841938baa07dc1af81c482a324743e781510326266a42cc90b14851f365258a7f07ba296a0c9c151032624743e689a0832705440c9801907aa004c00b8c51188a2654574827307ba21644cb4ae98c8e317a42cc6ff09ba11a23e4c9ef07ba27aa233c9bb07ba26d21dac3d707a6290c30189ce832724743e489a282ab0d8c0164151923a1f3c3e483a7002e0dbc0aa809f076a2ba458f8beb17fe31940c98983018a40bc192819d14420b141be815113820e8c5fc8ba70a6a4b1c3358a6516ba24841e280d108ce21640fd849b2155064e48e87cf076a2ba45f58bff18ca1f240d889c10326027c1b7902f14420df40a8c12f02a12ba600b8ae91826032493994a109da329451f4ae9813e24741eb83d5002e030c93680c524e6126c26e84e10996303c637897b21ce297485185ff064a06744ea871701a2286453681f701fa0b141be9044876b005c1da8ae9217e31ca574c3b5013e0dbc48e87c9074e0f5c1ea8b1f17d62ffc5f08b5d0e2a119c42c849b08ca137c26390a3130629945108325033a0344162837d01fa210445890af1b1607ec4e083c50cd62fe2233c715123a2fac5ff8c65074e2c7c04f836f0f920f5c1ea846721462884162837d15d203044c18325033a054409789c117f22e9c3358a65078a03440fd8b3d05f12ba604f836f002e282c061831b252a22644588d8b138206c61d181b129a9216638a891d17fe2fac1d38b1f0f920f54234888d0e1a4b74a5a8a0b14ca0f14161831b252a0dfc0fd8899215e03544e08769874648a21dac91d074e10a400b83d30a32032406290bf17d60ed47fb841916a90ed61e9811709d22d620aac36f08521da464a8ca9123a2fac3e48cad02aa2ba45054155923a2fac5ff8c65074e2c7c1b787c907ae0f541e982c306364a5444c815517ce4bfc26f8a6508da1c5c3648709296a29ec1e2837f076a2db4301833d16ba31340fd90ae82ab0dbc18d9295114221640ce8154995b320423592431416126c26f8a651306067406886b8995314647524ca5923a31bc527860b193b0f745354c9b94f20f7452a4c958ed231c41b78ea4989f0f4c62747698ed22f7c48e87c9074e0f4c5f58ae91902295c0548be725721c2c53d83dd16aa13a420d80830aed32061ea870d08dd2ba648e8beb17fe31941d38b1f08520f5c1ea83d30a321c34851846d144215ac2ae84df09b6260c5aa819d1d9a)))) (q (q (ReplayFast.packedGroup 6 0xa9c28c85728ea70f541eb80ed02a228e425c90a305ee28d448e87c7145a264c1e9852f17264e244d8857d032225ca2bbc3d31f3912e60a8821505ee28d4373891d0f8e28b44c980ed147210a4364870d0e161da45148519145e26c41ee8b550d6615cc2bb8a2b0a3a126c27480d511d602a44b942f782a242fc48e84b9145a1f2c5198617144e0fec0a88993066a0854214801315d20d048848a2f12e6273403283dd009228a45e88a2d0a2e067c70b421581da054448e842907a6063c10a875314721e1c51687cb14662cf4518834112e606fc28b8b9305ee28ac85f92732212185c60689cd144e012442e434195d228bc1a08c1314520f74513861709da43d217bc9fb123a1f2c5198ae9145e005c4b982f71452031c1ee84b5015a289c75e861709aa3b14515858f10cd0bde5748a2f07aa1bfc4ca846f227e289c04f89cd00920bda3c3c75302a208542388a290de203b451c8ba11456063c21485190372264c5148441002e0f4c4b980c50152128c755845b1d7a239c273884b144e100407d4753842a03b43a98305072e0e4415a8a250e02151c50747538566085419d83c88d8b005c21481451412287c4d08a551cf626fa361ca8d0f9629d210ac91d042a1f1c0c780ed02a21b1458f8a39145a1d4c3ab90b1259e307ca5a851d0a5e159433289b1078a28ac5ae838b01aa07ec3c386c3037225ca361c711065a12bc0808841213a1b0c857478787a60114992841b16a91d4e48e82150f8e05443628a2d036a1b140c7857d82a226c4508874713262b0c2be46c5923a06f460c804716711ae60de899a8d63183c32381eb07a108560768151146a2a441cb821521e6054451a891d057e2dd210ac151146a0acc50582150b670dc44d14215941608542d989830a761a9605389a28b6705440db8a34842b054451a80ed15220e5c10a80ab130508560768a9107a6085406780d113822e4c532421581d6228440b8151146a282c0de8a71031e10a400b81b31382268c28b80c3179e1ae452b849b08d503b60a8891d0f0e03b460c81bb185a08543d88a350b1b06f487c43cb865e0e441e5457d869604bc3a942b5885610a4187839116e50a9e1ea8c6884430f4c986421581da054451b891d0f0e06ec616885f183106ee3dc87b3151d03b648e8019054e06ec10a8471044212e415a8a0d0df215f4840949d0b9a29f41ee80ed149115f61e9849b09a2139c2758a67149226141ee831f14fa442c86089df05b62a1225cc4710d490ad648e87b303760854238822107a6282415a849b09a2139c2758a63148a260464d831f221643044ed8a8105b701241f28bca856b24740dd821508e2088437887b3054e0064840949d0b9a326c52280eda2ae18140f880ec844329643d98a5481db1e1c211842b0cea24740768a7d151628344ef8a85063a076432889491eae244c22b889b05b503b63c38423085619d438987b30e8a282453c89db15020b0c0ec857903ee03b47388a630882206c484859081db282418e82c308a21c4c00b80c7130202b46ad81531d2a3a4c44c878b01da42ba10ac2150f661ed4537421595161efc53941bb854e1e1c2148423002e06ec10a91550e82314430b8995130a135453990bf14b2144c533853f141a031c28f80ad1d85085657481bb14fa0a9c19d87870852004c21183d314920f745ac8a59044217fc30c8c13180229cc54289df00ca2c8c533853f0a3e0f9471641bb95d20a9c19d8787123a10ac21183d30f6a0854535847118a21a945288a41056a06ec2758cfb167e39c42ff89ef0cfe297c53b8657093e0f947e342b595d228146288a4108e22944009801707a625f406384b9015a0ad42ff861914ee01944eb80491c1a382426883e514bd0ad62388a5112fa02b418f8a4109720f4c84084d114be0ad45dd83e51796103475642b580260f4c10480651c1d08563a2891d0f6a0a9c3898429002e1bbc10a91550e82314430b899512f6135485f8a4f0a26297450180c7088202b42c68ec4842b24743da82a706761e1c38984290026108c1e98215055608845278c130dfe30044bd8c63137a297429f85ff13aa01940688a6d00920ca41f281f70b62366471689190f1a22ba110c2a706761e1c00c83d308e21a944ff8221037613ac67d8b3f20fa39c4a2385ff039627ac4e88a4d14a6195c0ec83e51e89088623889ff067615f40ea81d913a20ad430c8233046a06f4110457d88e20cec4ff857d09a2293400b80c715d20f5c1e985b313a218643018a530ba60f947568537132d16ce4bb89ff0032004c1e98209009207c40328e1929960f942ff8a528afb25dc00c801307a641f4a2389d100ca07640248e1c855728fc2388a3a842b24743da82a706761c4c1ea83d308a20f7451f85b30b9a17fc30c8a43139e07dc35289fd05860c740ec8215147a13448ed8e710a6203344ba89b31ab60e3c823421583b20c740fb891d0f6a0f7451f82ab10fe15f410a8975051a2eda352c01729421a4e0628bde8557246473a82ab13d116ce1ee86ef210233ec85f849b09a225d44fe8a3d015a15f44738bd68afb212c2be818f21f11636161858f0b1a1b146ad42a78f0e054448e8a3718fe1ecc2388a33047328a45748c51145e0f745134151923a0e9c0a887870f6e31fc5ff8b2f18a211c45748a49038b29641ee8a7c82a30e9c48e81511526) (ReplayFast.packedGroup 6 0x246e2888c0a838f1c7c0e342d786360d7c48d92a905ae0a345624c4b89362cfc6058a248ba3295c52985d114a1281e1eb83d302521e444f1864f0ca2409c5034c4587a613c4620c733083930b61af802c98573b5c1a38f5a983f217458287290dd627fa604c3d70c8a169258ecb1d145a28d43e88a3290ef21dc62a8a2c8967126c42e88671ce212cc6044c199456147c51c4ba197422782605c3d51815304e00b920098230f5400b846f221a11a2607c303061e0f1a600cc010f7e1ee45384c01985629ba5ffc6fb17312fe63828b9897ef10047194bf59932266a5f3cc7921912f5e3dc87d114e92f561eb83d316da170a5e7c75116e5244e5e7891315192f3e32a865715012f2e1ca80d91b1d2e865d0852313512ede53d85df14ed0b3619581f70bbe0b3410d4ba18a3a147c59b89d2973b1474291851f13862cdc5334949922219444a44b8187aa1c342344b3583de2cd25bac42b15e521fe43f898a93e727cc4ec8a810be22a0a10ac21513e627625b9c39106ad2db621580130846005c1e98205234219d259ac3d716692d7612592a296b30f5c1ea82c928dd2cf64b989fb146a28ac59e8a2895db105c2b8490992122bb25aac7190e3620125a1ca8914c626045048b3d14a92bd657a8a8915ea2a042e88a7895eb2e742e785d714f503a60c280e8837706ec1c4874924c62aca4b2c61312c926ae76b8f871caa3e040b289ab1097212c137826d1ca5212e4258e5495b30f5c1e98af4909709c47ad46b583fe18242e3447b81a22104425909d128e11ec35a8b2e90bb219c42e84bb096a29c242ec49b12f621744c14a2595b225e4512897695b32b6451284a9149d2b6652e84b51499129e2538ad914ba130453244a792f6260c2538978967f10a41ea842307a612448ed80e50a892cf60568ac0966f0f541e980e509312cbe1968728960f0cb41928a348de71bcc3738a0a95b312bc2548a70944b128c24e897a920306c43d78a2d14520bd448085568b5b06c43d78a5712ee0c9c51245ab8b5a16ac6dd90ae959f2dfc5dd8a430bd22a0a566c65725f12a9e0fe93ae944b1b9c06892e4937b0c9c1de88c9127e1c9c37386e914f926560a883d507a603948ed84990ac64fb20a8c151036228da076c1b101da2a4a4b2c1eb116524e6329900e9233011487249178a4229a2489c653150d24261b6836313f123c619188f1119223ac4848a210436438c95748eb864623aa484c32305e607dc44e8363143923c649f887b255e086c0fb8a8291d70df41b1889c8b0b17340d887af07ae0f4c813864f0b09239e1be8363076d22d653c85db14ed22ce1eb8b80842b08544f985f1150121fe4d185f11341120627e848090f310b483042b5872e0ad243bc54b18f921ae24d8ad890cf126c567485d89662b3217ac7b505e920d619e90248f971be481847a38be23b423c6c2ad1aed1e2e18f91328f0f0dbc6334769815e2fd2031c72100c51d4e196932c8e831c349af414981e20522258c7b509611b0e21990d48cd70da46c5435d87320d72334c33b1165174e15293a48afb1bec5534539889214e2020c4330081151e1cb8d0e83631d7c0d840b190e249fa000c001016112e62b4942089031b6c24043cba7ba47ca13fc55f1e150446a3b811080a7007c0294149804a09fa09cc14902710f16a3b910086830f5c1e994cc863b0f4c274805f083508561eb83d30b9a27cc2e38a82836306c415981b1042a0f3217cc33b056622ca17bcc9d149d00460d8833b042a2474076801121fe1b0a11cc4e1292900460d8821501da24742148423002e08e417b82d105f229d400891550e8226544c384d50a26296c06380ad0a7e3a242a88ec285f30cec59b42f783620cec17b80ed141e0be430b90be85f32ba40f0871903620854076842b08521f3450786ff07962dca17bc1b1042a2cda11cc1b1042a03b411c83fb15d20cec37f8b370f9908e60d8821503c21c645a1919883eb07d40fb89f0836303b40a8891d07ae0f5451c81b113f60bdc11c8a2d0f9628cc5748b3d068228bc5188973063e0be41ee85d314521bfc851913f142227341b381f70cd10be60a882f7123a08e451687cb14660d044b981b113f610a400b8a27132a28a428980c7015a3ac211cc2f702a206c44fd86f3123a08e451982f9144e313c8ab86110b9a18144e68a2f14620c740ec81f70af221e4342924c85f3054411c80ed14722e84515847114520f7424f8a2f22161bf460889cd0dae0c744b98049179508e6238823885ef05440768a39036227ec17b90b105f10e2e0b28ecc85ef054448e8a350f8e28b40d889fb06420b0c0768a390a3a14bc29a8a2b13620bdc17cc54714210bde06a8151146a1c4448e8b1f01da28e41eb83d50eae428c96794b50c9e19941e28b5d071607ec43582f9122e23c497b86d5145e1c2451441b181da054451c871b123a0f5c1ea82c905ee28d43e38a2d132612e48cc90a30e8628445618753145606c428e8535136215f41a580d5032222d44b988ed054e1b5451441b182a20f541eb80ed147212e48518a11058a085417b8a350dce24743e38a2d15861c6c16491990e8631943888b1f0ed226c45fb83a3036219ac332818712e60f145ae80cd065a0e140fd88af0f451da61ea83d701da054451c84b92146085417b8a35123a1f1c51689930852055c2be819112e6)) (q (ReplayFast.packedGroup 6 0x17343938947219e0b0c1e785990b2e08c485181fd142627a414988e6879f0aec52284770242291c15587df14921fb451386e7064e1ebc2e68727127a226c16181eb166a34344fe809f06da0b62161ca470dce0c9c2e68727128624ac161433f8242291c15d8a4508ee0aac3f68a27064e1f7c52486e70f5e0cfc51d83cf0b9a1c9c4a1892b0586048452382bb148a11dc15587df14921b9c3f68a27064e1ebc2e68727127a23fc1eb83d50e12428c509836323cd0f3e52486e7148a0f5c1e9912d1486175c393893b1286244448683cf14821c240f585a2879f0f4c1eb912d14864dcc80d89e903aa208a19fc975144e29243d78a47148a10ac228935b0976250c49e892b11364bac4fe81ed1482193416185e31e6a40040cb84f5132a26ca161ca4507ae0f4c2e6861f0ce22b644f4864f05261a2a0f6c1ed276d0aae48e87d3144e0ae40de8337219904862a5812114961f940d88471055629249ac8858824311dc1a08a430e2a0cfc15d8a45024229249ac87f1209e42a44ba891d221613442e687c1148228f451380d1057206f45898be7079e27a44fe837b03f639d4161912282430aec23b8341148a290c32881b10f661d144b287ff1482289c377838302424bb223bc2bb148a273c23b8a47114a29240d887af0ffe1f945138a4b052a1d141c1858517aa290c2ed895e8b0b11dc52388a5149206c43ff8a270fca292c1c18745139e0aec522829506461ebc4a4889d118a45048b2879113d219442c28a42929322945248477148e06c43ff8a270032004c00b8c94914b11dc52389cf057629142a5842b0846005c9ac87f112ea247423882ab10b2292c3e08a27037a0cec5f38b4513fa031c33d89e9015a195414882b31d4121664ba86fb17320b2495089fd0be302b46d54477939e0aec52280190e4217c423b86291482216452488a5123a1f4c3dc8a27149606f41cb906d126b27f40f894c8914b29143d787df26e2292c5ea893b1292290a42cc2bb148a17c4215875f03624abc3268947219e21643f68a27052a23ac7cb8a130eae0e7412a835690b329145258bd516da290c328900e88ef11dc15d8a45123a06c43e987b91492289c5258703037a0e5c5cc82fb0c4b2f1c14683ce88ef0aec52289cf0f5e11dc51387f90fda292452586e7255e1d1449d893d228223fc8b2862513d1206e1c78525213118961c982a9149218943b145bb87ae2d442ce82590c4e0a0c2dd82868c4b292400c8013002e529419789fd06e2093a23bc7af139e0cac15d8a450be20f5c1ea8295178e11dc52487030fbe292c1c185df128e433c1db86f51e5a1b8c3b78625166a27f237aca450856108c38e932327ba38143288a428c4b1c0c1af8a130c961ada2efc7270e5a1bac24d891b147511de1d3832b0e4229141eb801907aa004c00b875f255e2d54402893d128e226c86788eb14261d5c8518b590e1227f451d836d0f96093a15dc2bb093611dc4e785df148e0cac31287af0fea1fa45248a4b0dce1ca449e88ff0e8a291c37387af0ec1189623b82bb0bbe291c48e81b11492326415b864921ae1aa4312866514961ef442f8a268bbf273c2a587fb15d213441558a41147a1bd422082b70362292432481b114921c640f083d707aa1bec371875114260b143a18ae914821aa4356864f0bfe216223bc477148e1fec84881b1149111de10483b5057a0aec24d872108ee06c45248c9914822dfc64e86e90362292448e8209076a0af419387bd0e56292c49d92e9122227a40fd89350c9e2aaa23bc209076a126c1ea83d30f5e20043fa87e90ac6289c5248a4b064e1b9c3a283830e5224ec49e9141113644443c88acd0c9e27a42e989b30a4a28f426984c7093225d451d80cd032e4bac97389fd013e4fe215dc477139e0ed463e8a4705761ebc40087f50fd2289c5248a4b0e8a206c56685df13d10aee23b89cf18fa291c1da871503c224740d88a4919320aec5208b7f144e1ba419387bd149640cc9748b99136627a4382870725ba0e040fd8a3b13fa28f456982c301aa229263ec7fb20f9206e0d887af0dce04822efc3830e8a06c43d783d507a644443c8851d0c9e12442e98a3d0a4a26ca15dc7f5057511de63e8a4718fe0a342ef847714921fd448e881b193b44bc513481b8f7a0a3c52592e913d111de63e8a47148217ac374871104120f541e981b10f5e20043f49371144e292c49d828f0e8a24448a089e92222199c28e8625148612442bc85b1147a11dc23a8df91035177e64c8a4903621ebc40087e9144e292c147874513d2199c3238a43166a177c4fe836d1c4931fe63e8a4706560064009801718fe326452481b110021fa45138a4b193a093a652c647166932761c1874503621ebc3739146993307843fa8703123a2e6452587bd0b1a289a63fcc7d148e290463f8c991236292264cc32b0032004c00b81b10f5e20043f49371144e292c4a38383219e0edc64ac36f049d31fe63e8a4714762b4c15b8f7c95a7128425d8ad298fb08242a5801907aa005c1e987fb08e22ba493982ab036229044fe81f1149207649ac904f018e25d418080ad23b63a4c2518a3c98f331bc52b4c7393460dac5054c6f948e0f7453d4c6992ea0f744be4c678c8a18342ce4c638e061c1c5024b918b9a28d45c88a2f0bd62f4a35ac3d707a61ad2626c3e51c512b1616487070dc5) (q (ReplayFast.packedGroup 6 0xb0e15382c300b6048451f8a27148a1f5c48e880d20ea10ac1eb83d5051a0a5414989cf13d20d044b283a11486290432685cf00523b3c3cb86e30e621bfc3978a3b10d64002161c05b024228fc5138a450fae2474406842b178e0a544e789650c9a37b2153c2c3178e0a3415342c380b6289c0908a3f148a1f5c48e87db148e0064009801717321c0c3838a4113fa30b45098b5d13d20a4c1db8818854f048451f805b144e29143eb891d0fb6291c1eb83d305920b2c17d83070d9e2f1c4fe8a13052a0a4c1af89cf13d20cfc33890db03aa08cc8ba861e80b7048451f805b05660b0c1cb87e1008e291415382fb07910b0e159805b024228fc1eb83d5002e292c16181e10fee24743dd8a470e324244916833b0afa243c37d85ff0dc61d4416390c9079a4a4445342c7942629044e7801913fa07c40ec8a431496006400980170b7a093c4f481cb06ca195c7a042c394960acc02d8121147e00640098017148a1efc48e87f3148e0b0c16482fb060a27f437b83c7064225d40c781b31366093c0678d088587016c5258121147e29143df891d0fe6291c215842305860b1c4f4867b0caa0a444e7833f15b2441c52189fd03f62acc49d8911228216bc35d8128858f016c1598121147e29143df891d0fe6291c1da82ef148a0ed402d8121147e1efc48e87f30566004c16342c380b6292c0908a3f148a1efc48e87f30566004c16183b5067a0b1e5b786f51e5a00a43c182c700ca0f0c04543b587ae0f4c3278651204e290a19eca450f7e24743f98a4705df0cfc19b82c78726291c3c183c712ea2c3c0d9832d0e5a26cc49d852322823122161ca4b148a108c159842b13d219ec32a8f86854f1f845cc891d0df61f44523405b8566016c1538121147e0b0c4f48a4903621f9c52387eb148a0f4c1eb86711486175c37383970f5e0f5437b8975161e2cbc49d88b1058e0f1c18082ff066e1264313879d1fd2097414242c380b629240d882a70fce291c37387eb148a0e5c3d78121147e10ac21182670dee25d45878b2f127622c416383c705fe0cdc1618215139e189c521867905220f3a163c4290032004c00b81b31366093c0a0866b205e284a161c3d707aa0f4c18082ff09320aee3ce85ca80b70a9c090839700b6290c15d81b7058d0aee1e983d70ce227a452481b10fce28fc2528a3d0fd6291427b82bb139e0a441598f7c857729240d88397147e10a415c833715b20f1c3ce81b30575016e52481b1054e1f9c0908a3f094a28f421183970852016c15c8337055613dc1e381b30a820aee4d985170a423fd2155c2b90ded016e52481b1054e1f9c52387eb148a175c2d48121147e129451e89cf0c4e0aac290805b13650aae2d48a4903620a9c3f387eb0c4e273c5238121147e129452285d7084610a47f0854100b7016c27b8fd080b707dc52481b1054e1f9c52386e70f5e1fac52285d70e4a24f447f893b1222036402d82ab0d7616bc329878313d10aae4fe8a4903620a9c3f38a470dce1ebc00c8013002e093c1b88764854f29240d887af024228fc214842314961d1415389cf057614fc51e851f0586290c1778a471006178425286e7057e1c9449d9141159a206c84c89e913660dec15542ef9486292c51f851f0856108c3fe8a450cea19447f242c3949628fc15d8a3d0a3e10a4211853f149206c421582c30ffa2f542fc864d1fc50b0e5258a3f147a147c524874503621ebc5238803094a0cac333810913d224ec1c6944285772924525874503621ebc51f8b3f09360aec52182c3148e200c1958667021227a449d838d22821e4c258851d166e26ca161c7fd0e662f5215dcb3f149629240d8842b0852108c2d482bb0ffa1ccc52284b90cea176c328900a85772cfc24d8a4914961d140d887af147e291c40185e10dce0afc392893b22822b3425889e913664fa4155c1b310ae0f1a153ca4914961d140d887af024228fc1048337054e29140f087fd076a291c37382ab167e126c15d893b22822b3425889e90ed626ca15dcb05165e27f44ba80dd00b50aae52386e703621ebc2528a3d0a3e0aac4ae893f11da04243928b05165e0bbc5bf89fd12ea4bec79980c114750aae3a281b10f5e2b3440d878f13d226cc32785d2854f292c52481b1024210ac211868110060d044b28a430cea19343288fee82430aec52284770242291c1558a4b0f7224741618327065a0c84513897513fa1fe4153805b149228ec06e80d9147a26cc25089608587291c5228a4b0f72247419f82c3144e0ae40de87f9066e29243738727127645048b289e907260f1a161ca47148a292c3dc891d067e0e9c40285df127624f44a388b12282226c86782c3067a00640098017076f0dac127434986be0cf688389fc85870e0c3dc92df076e0a4c4f491070cfa27f450986ed25060b643a48f790692452c3c88d5323f64942155c2bb148a11dc0908a47067e0064009801705561ebc3ef87ed1492289c37383270e4e24f44a3889b219e0ac42c282c306620cf44fe897506da14ec053824e8b0b00640098017036a093c4d9836f19410cfe1eb83d30b9a175c8968a4285870aec52284770242291c15587ed144e10ac1eb842307a60cfc02e82c3225a421c52181fd0bae19e44f48293079f194c7cc42c388ee0cfc02e8121148e0aec52282ab0fda289c19387df14921b9c3d783d707aa) (ReplayFast.packedGroup 6 0x1c244fd8a29064232bc4c942f3946e32944fd902914210a9e0908a2d00b628d425e81e1145e04241ee8a2917f205443d79307127a23fc1798a2d097a07841ee8a2917f205443d79307127a23fc15342f383c22fe40a887af146e28d437483d707aa1c3485182c394222b0c8f342a783c22fe40a887af146e086e4fd876703fb0dc44c9412183c2016c1eb83d5051224743ee812114e229cc19386e704360cfc0848a6b0e4e0f744a38a4f219e239c50c90a30e1a280c1b69401113e27544f682bd03fa4c2a10dca71123a1f7453986e7064e078438d894b14da17741538727127a251c44d90cf11ce28643ab8b5914060db45fa92948243086c09081a11345086e09081a30336068402d81e1051224743ee818f0e360f5c1ea8327097a03f44a1894710fa433c16182f3067a0e8c1a487990dc61c2408483bd0d421a6c014808b1efa011427b811f00ba07cc10d898a877b1c6c5f081e100b6006400983d31f064f3c98f82bd055a0194103811e86930e8c02d83d707a60d241db908b0d3e3e0c1ff8f7a876f004c350869b0c1e00a4045818b01b201921a4c3a300b610a41ea833f24761eb4364810906921a8434d80290316061495680d909ee11b21a4c2b71f0504262e685f502110cfe34a86990cca3e0c2fa8ace867b0c9c48e87dd08520f5c1ea84231386150447389af214648ec38486950d3226ec2f48f8285e70f4c4ca92ff12d10b0e02d81e105120c9c07e8945120a12f448e87dd08520f541e98513058613bc809851d0aa90b0e16186a11ef90b0e1e98ff685132fac5cc8bf90e06314c1ee8a4f0faa295a090c1e100b6048453883270512252c53685dd054e293c25986eb0e56251c86782c317d60bb63818b9885870ef41bf837d13da2d7450c42a794e20c9c1eb83d517f21c245f58a7321461b9c50c872721e2239a144ca71064e078453583dd0dd217a45278bf917d626f439382f307020dfc49d89b913da24444ca866714ba0a24536412183c204845f587d517321c143818c78824324743ee812106460c9c583831b13ba2a3c4c18a0b049e28843a3836305da231c47f903714ae07a476f424f8e360f5c1ea875721462d643868c78824324743ee812105da0ef41bf824f13ee0dbc4c6424f80b624743ee812105da0ef41bf837d049e03f44a28905097a45cc152923b14460dbc4c842a58a3a1562127c9f516ba2882090c05b119224fc07e88cb093612fc2528e71130504265f08ace81fb24743ee84bd174604243968a7d0bba252c542405b824228fc02d8a27054a093c19f8a470faa0c9c48e80fd076e1f7452482a70586232449f8109093639c425242c38032004c00b8c9505d90a9e1618a2681fb289c51f833f148e1f5448e80190026005c40382a714960e0c51f8a470faa0c9c0f083bd119224fc9588a3b005a0cf407e433f944e0ed452587c307060d2448e87ef14920cfc1b6896313fa433c1dd82c3139e0c8c1de43b583c20f3a127c2a503c2016c09083b5049e0f3e3f18bff02a1093e0908a3f00b6289c15283b5148e1f5448e87dd14920edc1e7832707a64bfc2528109127a23fc00c8013002e093c23bc36f0ecd0f3e5238a27064e28fc3ea84290032004c00b8a3b0a264ac449d8945213a24141538a47096628ec51f83d507a6155c28e9013147a13bc9be8f21035e26ca1dbca47144e28fc3ea891d0fba292400c8013002e25d41db8a3b0f0e093a1dbca27147e291c3ea891d0fba29241eb83d5076e0db41b189fd14261c3485143b7947e2c3c5238a270faa24743ee8a490dce25d45978947219e068c19392251b520ee44d989e906fa1e341258a12876b289c51f8a4b0f8624741da8807005a28fc52583b503c20eb407e833d085200640098017049e14541b5836113fa284c38386490d6d0cf600c8013002e4de4127836b13f903f65238327147e292c3e183d700320f54009801712ea2c3c1db870501fa0f9c3718751067a284a07eca4b147e0f5459f846d147a027c28f80d108f603f21dbc975148e292c51f8a3b09f24d6c59f893b147a427428f80d10da90ed63e1891d0032004c00b87ef149232541a4c7c3123a1fbc524833f12c6433c4ad88ff0e8a00640098017206e28ec1a482a725c10d261918325139e25d430c85a6867f4444258851d0a3e26cc59b8a3c854b016c5138121147e10ac2118a450fae247415288091496202c1c1833f052a0a4c4e789e906820ed433e91070cea284c4fe85d30e920d2418d89b30f22066c838433f824228fc02d8a27148a1f5c48e82a51012202c37d907507ae00641ea8013002e2f1c3718751142600b419ec361049d0b0e00c8013002e0a9e0d0824e854b016c0908a3f144e29143eb891d08560f5c1ea82a71492203416182a50c9a259437e89cf21460c8c509836311ce0bbe46382c791fe1d9a152c2c300b6048451f8a27148a1f5c48e82a7101a29241eb83d5054a259437e859d188e273c85185cd0bf207541918a131486239c0fb8e7f11910a9616182a700b6048451f8a27148a1f5c48e880d14920f5c00c83d507a6290415289cf0646179c7c282c7148619c44f4837f226a284c85187010e5e24d2163ca41148a273c2f3842b084616a4311829f13d219e449c42a5854e2914161805b024228fc51387d7123a20341a08a430b9e3e1415289e926e6194c48889270d15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c263856f0052022c0228065079e0ffc9e985cd0c3e089433885cb0f2e1b8c386846503fa28d465689a283fb1bbc3928947219e11dc4c989a1131e2634808836d03f911de3778725127a23fc44d847713f625cc19083711f210ffe5458a8f146e2694533898520ee0c9c068819d21d90f3e53e8a2f14f625f44ce832706de067410e43bd80b603f4084812108561934127c3d3049e3f4a15dc10901fa016c1eb83d3263e4c142b886290c3e089415d42a785920bec18286cf178e0a34153833f07730f4c5e2433f87aa15a460e846e854f2f0c0a841218e9604843ef911f02421f7c48e82a7021203f402d8c9b0fa631e2090c2a7074e042407e805b163a247419f834917f20484016434981fa042402d83d707aa0f4c184830727ca18a430f85cb0f3a126402d83d31bb20ff42008ddd1b36017427b433f854e1c6c3a5837f021203f402d83d707a6281450483dd13fe2fe45e393e50526187c33889e2854f1c6c3a5837f021203f402d833f054e28144fd83dd13fe211c3f0834912390dfe1eb83d515890d2650487d114050cfe0848c79146a2fe41cb87e105f62f1c14683c8854f1d2c08480fd00b60a9c5fc8c9b15d60e5c3f0891d0fa20bdc844833f037a1f8408480fd00b60f4c98f93050c5208b41e6433f837a4ddc27a42a786421bb402d80fd043604241eb83d3060e0a9c3d787e1156628cc4a193e51256187c2e5864f0d110a9e5e3828d0d9e0c1417d80fd00b624741e4821b060a1d2c1ea87af163a1ea4819852f0a3a26c451584ab01aa1cac4a8893b128a28a484e88170a22353c23f846f09be100404f80ff12e5042608482ed0c9637b210dc3d707a617342fa85dd0bde0d244ed41fd8526227a084c10904360cfc0fe8a37054e00b20fec33f005a0db40fe4349a25a2a0219fc7ed037a43ba10dc10901fa016c59c891d101a086c5478a73097a0e5c168801705661bdc4c289a501860cf405384f91d5d086e084821b005a0dc44cd421b8212086c2d9802c8437016c25e821a867b10a41a4421b81fa2ce448e880d072e0424016837106ce0acc37b899101fa2ce448e880d07ae0f543ab90a325de1c24a3d81fb89f23f32084c0fd00b607ec0d887af04360e5c3f6810914121bcc5018a0b097a17bc3928945120a06c43d782b30dee25bc4c7819f0ab50426084821b83f606c407e871b04360cf44fd42ef8e160f5c1e982ee843707ec10d81b101fa1c6c19ec3d707a62d64385879705df07bc6e685a305130bfc19883ca843707ec016836f131d02863738327014107ee07e8a0d02121c2c1eb81fb03de37342d183310c4d07ee38d8b5902a21e5c1eb83d30b960bfc6e64109865e373207ec04703c2016c1e980fd0fd205449748b9917f20bb43728c7902122bac193821b14a227ac15b86490d52193c3328a5303f64bdc488893b0e56093e1fe8fbc8437016c10d83270dca0f7425b8c630e5624f444d87cb0679086e383821b07ba04844ff421b98c604861b5833c81fb016c090821b01fa0db41b1836f0e360f5c1ea898f13221d5c8518b590e1a0cf207ec12100b6078410d8289123a1f74127833f01fa266c1778a0286931c2431e42ef864e0bbc65089b9132a297425582c7160903f602d81e104360a24090824f067e0c9c07e82c7858e24f219fc42903c20a2448e87dd0a2e0f4c53889a31416068418d82ef19420ee44e0837f132a27d4532866715060f947ce42c3a76a1a6c346424f8586048402d81e104360a2448e87dd0852145c19f8a711346093c5108c6f14f606841be8a570dde479c06089551306433c58383b8867f10a402d81e104360a2448e87dd0a2e0b0c09083270dce04243938945128e241486783bd06921c3419f833c8693078438d83d707aa428c371874306910cfe02d8017096613e4062833f1d7a25ec0548a4e877b0c9c214851700b6030419e8ca108ce12cc4ca84ef1f590cfe25e81a10ab50cf64cb83dd13390b0e090805b03c2086c144891d0fba1c6c21483d50026108c4a58b590e861e643ab8517067e0c9c37383491bee0b0c19e40c18182320219eca6d067a29721a4c349143225ec4cd837d098623a21a4c6e7064e0b0a19fca71134628840d0837d067e260c58382ef07710cfe54183d50026108c6fb8a65067b0f942bb42c39f6203f2090c05b03c2086c144891d0fba04845478a73064e03f449e89471136433c161833d067e288c1be83b90342269219fc327123a1f7438d83d707aa1d5c8518b590e12283452c87cb13490cf63ee871b067a288c3ab8b59054e283219ec35f194a2832161c05b03c20a2448e87dd151e29cc19380fd128e433c49e889b127622c438d83d707aa042453e83dd14b20b0c506870d21461b8c51187430f321e6c19e836113490cf61be914b077204b40c7819b0346270ca32898485870c9c48e87dd051a0a9c9418f3103b2027c4ef82c307720dfc1be89f716ba288a161c18f03462fa44c242a786d6269210dc1e100b6086c51b8bf905da2baa10dca2d00b628d425e875f0dce1f1c1538a2f02124c1c49e88ff058628bc1ee8a290f8e0f5c1ea90a30e1a086a179c1fd13f50a9e51687c70dce1d7c25e871b07ae0f544a58a310bba0bca090c1e10e36016c1eb83d5024228b451a84bd054e252c51885dd05da054451b87af0dce0bce392893d11fe0bcc3ab90a316b2) (ReplayFast.packedGroup 6 0xf3c1ecc64b0b390f3e48e83a3164a06f4215842307a60f34154929f28ea0f2a1dec2fb060a18920fdc0c101fa03b43228781018203f4076870307ae19142ce860f123a07ec15b83cf079a0ef41a443cf80b6004c1e981b90ad6019498243bd818203f407687030c8a302415b81fb002e42e43a8811d0a22096459a80c9077a00a401691c51e02392c7668f03068e484a1dec3d3077a00b40a78ea8877b3b34742814d1e110d264d389a30f7a264a0fdc0fd123a316415f80fd123a316402d842908460d2429f83cd036e06cc27b837703f5030602d83db01810d2648e8349074730045488bd715190d2621483d508460f4c15f83cd0366151424c8301061a0f22116c545093104263748ac081f72c74405891c81830ef411680c10e0a03f41eb83d514f60f3c48e80fb08da11bc4ce85110ede0424149910f06fe0b2c5028b9514350a4e38e94f107cd0426060822d0e0a0f5407d846f0a2229ac07e8a7b079e11b424d899d00b60e8c0848a2f064e06842ec872c821303f411680c1077a29ec1e7891d0e0a0f5407d846f0eee10ac21187f70c52187c08482b9066e07fc33d80290462096488d40fb81fa03041de8a7b079e24742158423002e03ec3fb8629021219ec3c19107018503ee1e9805b01f64c1424d809f01fa08b406083bd14f60f3c48e8a7f074628bc1c183270e5a251440b834912fa0a4c3fa84c70212297c32780d108fa100407f429387a62474149880a86930f4c98284df0226202c350834881f7027c07e822d01820ef453d83cf123a29fc02d83a30852108c1e9804507b228bc19383ed0fea29ac25e872d128a205c07d897d25fe045c29f8a5f0a3e50ba07dc1a301f50fb653d8a2f064e011448e83a30c52202c02e851112fa302c26184c70e5a297c4a280d1102e03fa1ecc3bd0182005c3fb862900ba08a493d80c2879f29fc3d787bd0f761ee45178a6b0b1a29e21dec22d01821c1402d83a301fa0f5c1ea801307a64c7c9e793e5093601146f486e30e861d441de8a1b14fe29ec1c483cf08de027c84f8117041225f45dd83d9065a1cb449d89452282205c3c88acd01fe193c4f780cf0ba626ea1ecc3d307ae44b43d787bd0f7228bc53c82b9170e1aaa1e7c5110ede29ac3dd891c877b0f6c02d43a387ae0f4c2e685ed16fe2b3c5dd912d0bd227721bbc37714ea245c4e2437786ee26e428f89b686ef148c2928a5c857b29fc52f852513750306060802c854f0e445c6410f94ea261c23b89c4818303f4076822d00b610a41ea842307a6043c06082a7100a0e8c1de82bd06920f641f6869b0d2a08a411780290ba60f3c9328ecf061a0e641bb8abd121250bc5498a670a4a270a1f6c05b01fa03b408782a7100a0e8c1de82bd07ae0f4c3018209018208b498f8acf098e15a47c18f19075a2f4c51583e51f910f6607e80ed054e201408783a3077a0af41eb83d30c060824060805b03960f645678feb1f063c641d68bd31472195c4f343d98d36093c1e7c5691fb50ef602d801307a6019498293cf28820d221d1c0fd01da0a9c40280c1045a016c1e984df263e1a6c12742a78182043c07e80ed045a016c21583d31002193415980290746022c26f805d054d0e8e1eb801307a600a4045806504120cdc1e3830b184a04242e58acf1fd1030602d80fd01da043c4018807057e0d24116842b08520f5c00c801707a6145c1d180c10f06017437b81f106160e441f6814504a6099434d8ca7089e51aa1d1c4290a2e03b44018807057e07841ea80130846005c1e98065066e0f1c1868395056a1514936849909ee11aa1a4c3d3279e0aae045869b2979043e07e80ed045a016c08788030106016c1e993cf05271a6c9f0410f87a615bc2b6846b021e4c12116c05b07b6016c1ec8a5083fb0f7452641fb87a650ba090c429084614fc2a28b3f035e13e2084c62915b2187a07ec05b01fa042409081fb07a610ac32693d283f707ec08481fd18f2016c07e8c9b0bde04841eb801308460f4c314861f0ce208b403c846705561ebc3f68aeb07021f2414989bd031e065c15d805d077a022a15dcc6912ed0aae0a883cf072e0aaa116c0fd021218a40fd8121074608b43d78b1f079e0aae15c8bc2845b24740fd8535166e06d408480fd0c3e18a40fe805b07a608b427a805d286220d2116c1fb03fa04842148519057507ee08481fd18f203f40908429167208b428984b3123a20341cb82ab03f507f6084842b01fa0484326871b00b60f5c1ea83d303fa2ce448e880d06920e5c116833705560ffc2e6861f0b422b6432787970dc61b94386824f27c2126c27b804501ca11ec5388a6f0e4a250c495868888f711ec5448a0b1382260c344831f25fa2114494447b8e4a250c4a2892b102e1a244c089bf08ef0cb497e43ff81fa0484084842b0c9a016c1e993d2845b042421580fd0242193402d83d30c524f4a0fec121021203f402d81fd123a06c40a88a8b151e29f41cb81bd0bde1ba41e78bc3168a0a3415c822d0f8a277c24d84df1646228a1e7c1510362006419b832f1f6618a460d41fd83fa004c11684df077a0ac403243bd821203f402d83d3077a4f3a116c10901fa016c1e9822d207a0ef61588628845b042407e805b07a64c7c1168628854f18a498f41fd8fda1ebc02d80fd02120484153842b0c9a1c6c1eb83d500260f4c1de849b0ad2)) (q (ReplayFast.packedGroup 6 0x1cd43d780af0032021403d825d050e081c18b839b06a20dec71f89c3131226c44d6831b26510b0e02d83d305ae4c7c031842b01821a6c326930500262fcc032872f0e6a02bc38c842907ae0f5400b8469019204949bd8309061a0504371808500f609749fa847b211e1e64161942e85af018c38c805b07ae0f4c39993e527964cea060c05b07a64f4c060806300b61ccc12742d385e628da161c02d236e043498e41fb8a7e50bc0c28376818307ac03140af80c6016c1e980af279e4c1439980c103d703b417c81508183018c1e9805b015e4c149e78733002e03040f581fb17be1d0406241fb8e661e020f5c0630852139427585150f0104863e187cc81fb1ccc9e940af80c602bc060c2631d9102be0318013015e0eec03240af80c62f7c02d8117049d018e06081eb056e018c3228b35015e04840f581fb01820adc031864507ae1c0c2ce860f0fea03f402d801307a6019460681af167e2c0c1774121815e07ac0fd80c1056e018c1eb87030fea078407e805b07aa0f4c98293e70dc61dbc60884ef0242404a057c1eb018207ec15b80630c8a0f5c381859d0c1e302401486950bee17343fa87f703c203f421483d50026108c00b83d30e9a09640328fa3050e425446a80af061e0e9437183b70ede147429f92ff0b9210fa086d1f7005902be0f580c103f60adc031864507ae1c0c2ce860f00261d3403280290fea078407e84290846005c19f811f021a1c7c8be8d8f06ee380a031c1eb0182191c07e80c103f60f2c25b84b90962004c014874d00ca018c05783910ded02be258801300ca0f2c24d81fb0f5e03f440384df015e28dc51a8a2913f60b4c4c940af83f61ebc1e5849b09620b5c19180af1416295c54788e5134502be0fd87af0796126c25882d7064603f406084b900b617d4396893d11fe02bc5078a0d13fe263c3a281f586de40da057c32303f61ebc1e5849b00b617d4396893d113603f44038563096202bc52c89a506d61f2a057c6ed064607ec3d7805b0bea1cb449e889b03d603042148017171e0db40ea82d905860f442fb83b702820d740fa83db08fe0a3c057898c85af27744ef89c913a2262c169d09311c9018e07e80c103f60f2c25b84b90e9a12c40098065213e00a407e80c103f60f2c25c849b03d61ebc02d8429002e051416988070ac6137c269818508fa040c25583230bea1cb449d893d128e22c444d90cf097a263c4d3899100c60b5a25ec02d06c21b02169c3d5002e0f4c4008bcb067a2c0c16944b9802e15bc40381b709f2030c19e44b781822cd4060864703d512c60f586b101810f2e06081eb0c8e093c02d43b783d607ec0608429002e0edc969818486f70ff47bd8f611e223b7401685271f7d0cfe07e842908462cfc29f81eb03f6030402d83d3263e50bc1db837685df0ddca1742b59316264c14a89a0854f0c3c1828f2c84370c1415a41eb81820f5c10d87030c96169412f80fd054e03ec06083d704361c0c32585a503d616749ee8b3503f6016c21583d508460f4c177830d060a0c2c37183cb0ede19ec1cf84a5067e0dec2b7808326090cfe19f888c894b10a41ea842307a6158c753437b8182086c32582ef01fa108c215870307ae16742d281eb07a60c2c1e5867b073e0a0432781fb27ba0f5418286e30ede1d0c1bd830d054e03ec2e681d5166a1ebc24c8103011615c4022849b08fa0c8c255872d094a24ec8398a5a895731cc01644a595a21bac49d8adb22820a543c88a8c88fb12944e84103946a28a45158a39020626c2177c0fd054e030410d870307ae192c2ce85a503d6189c9ee8b3503f610ac009842308fa019417780fb037201ec3d7842b08520f5c00c83d5002e0f4c81385cb06220c1c371876f0ea2094c0a28d8f16061264a6089ab094311fc25284a115122a345318103137d12964ee89d313c226a4081d09302051286148829513cd11fe4e88a29051e27aa23ec0fd054e03ec060821b0c9607ec02d83d3297a4c142b7808a85df19ec06083d704361c0c32585a503d600a42dd42a781820f5c10d87030c9616940f5859d27ba2cd40fd80fd0856108c1e982b300520a9c1e5867b184a16ea153c2b300b60f5c1ea801307a60c1c17f830b0dc61bdc1e3876f00ca30448e59304843707ec06080fd085600644028803037a0acc10d82ef055e07ac1828393182e0a9a177c0fd03f6201440182b307da086c0de8c0f018210ac009842307a6189c1778065079619ec61294a505f611dc23d88cf011511ee215842907ae0f54847875d0dc644942cd826488ef10a400b81450282092c039913087db0bfc18594a485df10ac1eb842307a61e0c8cb867b2859086e07e81fb100a0acc40181bd0182016c215842900262f545b682ef07da0f3c64880650f06465c1c883ff060a0ad43ae870904350ffe5b68bd515222a2454189dd13ea19441488f98879f0cdc15781eb16c1086e10d8b6d100a0acc40181bd085610a400c8013002e01943c19197061a0e541c883cf1606051c12983ff1f1e3dc47d790031e4a3bc42938ffc87ff005c21488050566200c0de801300ca465c1ca8391028e4a940dd43ed87a64f3a0ddcbd525de329c4d089a7133e26444c7865103750f9e19f86c687b724643a643cf87aa0f4c24d84b70956476c52641fb81fa24740fd8b25074606f489480fd03f60304076870307ae) (q (ReplayFast.packedGroup 6 0xaf44c7836113f10af61b5835f132109a66398a3483fb126c00b80c90852039426b81af028240bc0e681fd141629945388a350ed2268a0fecad11276251c84e90cf03fa09a44c789fb135a0d8465142698852005c0a08c2d136239ec4c941fd935e28649be8a16839b27fc50a8c2d145103961ea83d309e606fc07293c1093105be0488ded173104c604888ef012202bc024813102de01843a5842b07ae00641e9877d0f021c143818add0c420994338825328b23194817416f812204c43a5874d02de06cc2a3892d23161e020b7c04907a6106c048874d123a1c6c3a5837f163a05bc26d81b9183a14dc75b413181220a345e387810e361d2c026919882371abc51940ab98ca40d2048c261015e01241e980910d6a018430d861d083602ac38d8f2d123a1d2c1eb842b084647bc08d82fd066e1e9c8f68b1d0cf231942b2867d026105be4d089a30fa6264a098c02d23ee2fbc578411b84c610ac211823125b62c02055c2fb060e098c1184091815e01241e9809117f20c2417d8495014a02ac20b8ddd11fa353c28884a6815701240528bf907a602bc38d874b06fe300c6de8bc707ae0f5438290a30b9a106c6cd864b09c2136c10689cb139227544b589dd063e218422740a587a6017c271841a812302bc38d874b06fe300c024842908460f4c08d805f083613b426b84e9012236f479680a50d1e43f45fe85408123046c02483d300be106c27484d709da1c6c3a5837f07f60f5c00984230c961924a718671014a3cb40488bc6814b247458e839701550246013842b07a60b2c1608d951bb2366ca1b8031297e08346e0881f139627244e989d113ba271c0e1800d064211041348385089e029409880908237192c08d4121969229e208dc71b0e960dfc08d8649002e031c21583d708460484925877705f60c145e38dab123a00b41e482d5075e27ea090c71b0e960dfc00b80c705e6113a08dc71b0e960dfc0578c0308560f5c2118dbd23de3d22057c0af0fba041e32490d6815f1c6c3a5837f00920f4c20e805f170602bc0838bf923322b741768ae71e9a046c176871b0e960dfc8cc8add015e2b9c7a6801717f2031c3bc811f889e14dc762411b802e031c7658537089d041e009801707a60c1c0f091a1042a379a057c6fb0fb62ddc5cc404987a6016c03186fb00922e640b793e48093018c37d8719015e016c1e9811b23321d4416193cf260a073439b81210aca4d645e881b509a203f4024860b08ce1f3415e852503f9012600b83d300b64f3c03181cd260a1cdc5e880c5015e159407e81bd036a15ac2148145287610ac211811f020e17e4309867505ae2a344c089db0f12012216bc3d3279e184c2fc930509a21cdc5e8943b09360b5c174859927c101260248e4085af14dc16b898713c229a451c8a8714b6283c19282da85af1e243e08e81136204bc5084121802e018c37d8719023646643a883d300b60b0c9e781cd28764c14057812101fa0b5c43b8c55036e06cc1bb84cb28b2031486482ef05e714dc75842efa33e1ae429189a685af016c1e980fd039a50ec9e79305015e018c30c860b0bfe0b5c0d983770996119c3e6852305ed0b5e16b81bf09b20dda16bc18f035e2cdc16b897b14ba286453689d514ea0124194871701a22fc4162838903ee411216bc3d3174230643e1898714d22a1c0248c4c8243018c02d842908462fec2a284cb036621dc30581208587020c057411b815e018c02d842907aa108c1e98309178e50c40408bb305864d640d7811b0a8a476c17742c3851a07841838305059210ac009842300ca0d0433a828b286e368c4b6898d13c6029c6d5416f80c6071437d80af0e32016c1eb83d507a61d2c3ed8b9921460dfc17d8305178e50c439e8cab051a046c606851d0aca0d0432e81e1123a063c1e981bf172605bc52e8a6d07ca37620b7c2c3132625cc4fd8a111456029c1b2816e85870ebc3eb89a114c6260450480a702dd048617b812115d5071605781c502a2020c0e64195832a21020fdc311031907ae21484230f3214fa0e6c06300b60f4c0e641c5815e018c02d83d3038a020c0e6d3cf0e664c120e2c429002e02bc0d98141037a145c0db80630e32016c1ea801308460f4c0d880ed14e6270c1cb81c505921c0485f9273039a132c3308a670a82148407e41cd802e1a4a0e2c9a50852145c03183d707aa005c0618a0d1852071452c90a31cf6288a0e2c06300b61bec37e81c481fb2fdc7dc40c1951628dc14a89de815f018c38c805b08520f5c1ea801707a6030437d80af0fb61fc40e686e31e5a1d440a280fd0852108c1e99305167e01ec0fd41cda7ca1ccc5e240af83d637b487780c100c61bec5cc81eb123a004c05788770dae11c408f8c47039a442c03241cd84be1d3208fc05b15d6326c3e087cc815f03040f580630e321bec1eb83d50dc61d44057842b0032004c89f8c5f03e20adc3a686a90d5a099403281cd04a6454413e811e83d70304161864903d50b0e48e8429178e0ef46db924f1b660ecc4c9814b005907ae48e806301821bec38c842b08520f5c1ea8423002e1b8c5cc91ef0ea20514877810d020f26844c987c1134d030603181eb00c610a416185170fca10ac38c805b07a60b5c98f872f07ae0f541dc86e30eba030434d864d0bf2108c8c48f9b285e1ffc982801317e601946388107013e) (ReplayFast.packedGroup 6 0x24407d83a3123a0a9c0838f2d0566303a083c2fb178e0a341e3408180760244024842907aa108c1e980830836020438f84d5020e192407d83a3036624742a28f2d06121262040c03b08520244211853f00fa020c02483fb020e1924131825d010204241bb8e331cca3d2c08dd3931ecd04261e9841b036606bc43b80fb123a138462240818102021c7bf41079fb602061e980490106106c01d80910852108ca2c870509c2132429f8107123a02041d183770c923f8a083c04907a6106c3b787771be20f5c6f6910e810324742148423002e0f4c0d9887718b2078430b873b0262135420e830105fa1d4429f8081028a063207cc96713462664084899c81d3017c6258061008a259c4d0898b065203a420b8bd51fd2176c4cf40e99336269c6058b3f132e266428f80d117da42ec499403b80920f4c07c803b0ade0226041841a8077005c01d804901d21c1c044831d018a0b9c181837f0ea203e43b791070fea0bac0f78ae705923cb417e83010122004ca5e825f1b1e022c2528571210a3fa207cc03b0092022418e801701f2031486540f9923a00ec02480e901121c1c18e80910856108c00b82ff05fa0cbc5928107056e1924062860100521aa4175867f04b20a0a074c70709ce1fc493840af8c362e0a055c3d718cd022626d891a8077012418e8091002e0f4c057803b018602ac3a88089132e263c4c989670df20af418d878b015a228444d8817127a03a402280f9179a26244cc84cf0a6103a61e9841b083a139c2e689a306922aca055c03b0092005c06180890a6e02ac095891c815702ac02480170186022429b803b0ea21b2405780910f5e10ac21183d31d360adc158829f164a19ec627861109ce3ae4302841b0e7a244c022831913ce271c4f789e513c6064c4f840ab8092005c06180890a6e00ec3a88743015e0244146812b123a03a462880ab0242049c08d83b3036a3a1a074c91d0a6e108c0748b250d0a313c75b8eb90c0a4622095c76f1d61049e51a89fb142225cc375832106ca1e2c25d889b127a1cac2e69115172104860908a3513f628444b986eb06ca0d2c98b878a82430b0480881210f7a283c63589868243282c51086f905b24c5c1a5411b938226c43de89c481d314dc00c8a8d143e2824519811b1302295437c831b05b2067485988990f5e2c944589157189e18441a5812103e226fc0da8e828077012400b803b01d2030c04481270a6e36aa093c0170186265c4c785f112cd03a602f81b928f9022626d851108d500ee057809100920f4c098803b123a2c94044841b0c920adc3a6856b054102260578091026200ec48e8b250c9204c401d877b012202bc48e804900be0d2400b80c3011102ae52d8a570f7a28a2044c04900be14dc048891d164a022415b8e9e8113012402f8091123a2c9414686ad082e3abc0418e8d076628a451a84bb12e500ee09881fd015602bc048804907f610ac211801707a61ebc3fa8089264608145b6867b0cea466479685cd0c1242d437287050eea0734064803b00be01ec20b80e905ae0b6c15a40e98856108c1e9812b0a9a4c3a01dc013002e0f4c20d856f09d2133c2b1874d068600ec13c80e881131ebc09881fd015602bc048804907a6022418883130616466479687050e061dd4093841b083a15bc26785630e9a061c111833e824f1fd40488049002e018403d8ae701060ba46c78bd5094a2bb2044c7f50f5e04c4057809100920f5c1ea83d30b96049c0da85670ade15b404484910836302c176806101021c0c8cc830f1b960a2c250412787ae0f4c2e587f5009205bc20d8569099e049c158874d1e5a098c1818230824f012409880130846049ca71416f87ae0f4c2e587f502620124030821505d2005c024805f01861c0c8cc83e7061e1c7c03087af026207f40578091024e01ec0b7833f82060be6160802c85ef1c0c1eb83d885d31fd4055804900320bb40f886210ad23d34653844e83fb02ac048804908560f5c009842307a60b2c09881fd123a1fd4174835906ba19ec03c91df061e0c2c8cc85cb0e061dd457a82ed0ade022c03091ab194e054a176c3d30832106c030862085d302ac12a835a81130f4c044943283fb0b2c09880af01222c9415b8091059604c40578b250f5e012433e864903f902ae0578091009210a400b924f028a05043a8839b026219f47d1825504ba00a4055816f123a2c940fec1070d5218040e5416f836a1dd42af8a95233102ae00b8049085205040da8091015e493c0a287510cfa3e8c12a813104ba1d3402f80c300c2011412c80ab211a0a8435b8781164a2b9c37281530a6e05bc8d58eca82df2c940da83d30a6215c45a18b3d0a3a4044016826906d6283c79e89e282a72b9c4c789a11346262c227898d1566438c3d141318e321bec8cc40af837a1fe487740ab87ae4a32048c091015e1c6c3a5837f009210ac21480190262078430d87dd0c1a4ba415b8bf903e21e0413280ab0a2904c609887db0fc21f7c3d78091015e173438d874b06fe01241eb801707a605bc37287050e061dd406481fd0836011402f806110ba188433882d708fe0b6c227898b131e53840a9896685b714dc75e42d7808a005c064802d04d2424c04c8537010a3a7204cc44f0132262a0fec5cd082e07f416b807f0e990b5e0458255254600b4161c2c113f628441b289928583)))) (q (q (ReplayFast.packedGroup 6 0xc341ca84a4823f03e401d80ed0ffe018c18e811e81f703e401d80ed0ffe018c18e8801037a10ac32685970bf60acc10d91ad01f6105c08f8017018e10ac2118675134626844b38997134e263c4cf84bb015a1944760411f802e031c01d84290a6e146475840fb802e03e401d80ed0ffe018c18e842b10020acc0de864d0b2e086c8d680c7084617ec33a861507a6106c24d8569099e09741f6828505e6268c4c58967132e269c4c7898d13320e3472f40f98076071401d80ed07a603e402f81b7083a0244401869b02dd03e601d84290a2603b400b83d301f203ec1e181b3078203140a08083083a173408f82e70d92477c093913d1d61049e1d382ef087d047e1ea83d30852108c07d81b30a8a00ec28980f9002e0314041841b09e6126406680ed031e1ebc179810f9346259c4cb9345131d03ee01d80ed01f2200c15f83d301f60aac20e40fb807610a407c812101f6086c0768803057e02bc0f08423002e0f4c8708c0f078e466418082ff063201ec087814108ee416c29f8b3f082e40743538647023d043e0768803057e2174214851307aa108c1e991a3021d047e00c81f1007610a428987af0026005c1e9869b2342049c08f8f4c824f020410b89c913be14dc9944121802e031207dc03b01f203ec19780ed10060afc42e84290a260f5421183d3078e0c341ca810f8a8a126427983771fe903ee364803b01da10a407c8803057e0f54211801707a61c3c306841909e601ec07d8d0104b22dcc0a291a30a8a1264084c301237d03ee01d86470e1d03e601d80ed07a6024404180f90e621cbc20c40f980760acc19d821b078d03a645a89d681573c9c0778ebe813b0f541e984b310ce2174538849d26ea299204cc295077d02461e98c41083501260248ba101032edc2f585d5150501265358a710bd6275201dc03b012202ac07480fb056600ec04880ab01d203ec07c87af0212020402483d30e9a0114030809d021e0f1c8d6812705fe0c644c789a310fe262c3768099059a42d44cf410f80c2017c07d842907ae0f5421183d3061a0c2c1ca8c250a8a172c24c89f3094e0ddc7ca84171f190276040803b012202ac07480fb01f2303c02481090e9a018402f8029024210ac21483d700320f5421183d302620c341858395072230941c9810f0a8a172c129849913e609942538add23321dbc0c68ca7082e02746058ab705b506364d0898b05222632098c049010204243a6806100be011407c803b012202ac07480fb00521ebc1e391ad05fe0c64093899b1342268c4c789671316528c2608291128a263440b847725fa468c4c441278076024405580e901f602041e38c1305fe0c0408491ad181e01243a6806100be00a4090842b07ae108c1e981270ea219f48cc867b0e0a1c0c2e5853715ce1884765412788520f54211801707a605146c7854509320ddc01681271d9a05347454127829e052c73e41218076024405580e901f60204081c305020d03a607c80ab0212020401d80490852005c3f980e905960c241828bc7249e36dc6d9828d0e9a00a402f80611b4a363c09582b502b6067c4b440e981f20204214801702621d443b78145021a03e4098876f0ea21fcc0558109010200ec04880491336264c4c881030e9a017c07481a312cd040e12f8c2d1d92263a07cc0ab010200ec048812681570424048804908460f4c0f080ab0df6185c3f781310e761a8c35682ff055a4072055c08100760244055891d21de3162055c109010200ec04880490852005c1e987af024205bc022805f00f6040c383837f01561d443b78145013a10640c6809f018a13242e480f8831b10a41ea842307a6320486584f306024524116409d80be312c2148017028a108c2e6841718162cfc062853f2196457c71f89b5137227044e289af013a26da0b7c3d3083a1a843a641038242078401d804907ae0f5400b805f0186040ca2c876f0eea443c23641038092017c1ea87f7010200ec048842908460f4c081830d02de0e7c1cc87a109320ddc795802d058252144d8416f82060c2c024805f0076024462580170212004c1e98fcd082e46840e582b70d4d043e2148017028a0d3c7d141038092017c01d8091189602bc3fb8343002e042403d81e107ae1ebc04084290032004c21183d302062cfc264841705ee07c4087851d0a8a121c9c28d8f0d6e1b9433e82070b86193c0b78eff14f62814517827312fa424c1a6416f82560634016826902de424c4ab8c1e831b269c0d08a3882df1e541d4838d13cd043e00c81f10092024401d8b3f082e132402f8c4b002e042403d8045010210a41ea801307a62cdc24c8141062246840b7802d04d2424c60f893b128a450440b810f1ef23cac96c8ae282df10a400b814102de3b3477f8e4b02ca26ea0b7c12b174204347ec81e5134504ae4cd897b033a28b2081c04900be00ec0488c4b002e042403d80450fee1ebc05780810852108c29f810306ee06140a28751211a13cc7e641038852108c29f8c4b002e00b40818185028a1d4484684f31f9d040e00b80c30852050408186e50d921c1459e91df0581040e1ea86b708de0b0408141218076042404080910852108c8be830f062a1c7ca5e818b06ee3792084c649010200ec04881090242049e48e90ef10ed048638c808108521ddc3f98f2d178e493c6db810d290e00b2084c0810076) (ReplayFast.packedGroup 6 0x29cc008872100c6032405780a513be261419584c101da03ec53e816d12862514486881701fe18045428579020e2e0464089a50992027c0cf875314cd041e01d89df14fa17ac3748a0d03b2164207fc0a5130a0f4c20c841d099201145338bed033e269207dc3d701f3183439c40ed8076011c214851681931c840318047002200ec2148a8b1672032424d84e3130a0cb407c851701d903e639693610bae277c35a8a8481db00ec008872100c6032427189850992299c0238a73128a205c0768a0d1902269404f819f0ea503b601d872100c6004406484c914ce138c4c280d1008e2ce453989a5065a067c68440c9807600440238a730e42018c59c891d1006031c50683210dda2a2c39083d707aa0f4c20c80a5083617344c2804500c22acc26089df1286251443e881725fa270c0648a671582027c23687090c4229f433881d90f4627da064c3d507a614f424840c78852145c5c040478022011c386803b019102b63a28760808f00ec0088c6100c60f4c26d841b00c2217c023831d015a06c437987af0fda031c5078a0912de2724505874503ce12bc49d8a0122822e9c503838f1359031e01d801118c2018c42f8047015a06c43f680ed0566031a076c1b10f5e1bcc18e84db01da2a444c1874501f2451429d40ed83621ebc1e984db083217341638ab2818f00ec0088c6100c60f4c42f8047015a0c740de8371021212544d18999095e259a056c3d309b6106420d806110be173418e8c61037a0f545458a8f130a28341c384af0dda299c35991db09222a4c180830d0a3a3cf45ee89f6808f0044630806307a6136c20d8061008a0c7401d804701da02b45448a9113ba260c19480f9018e318407c8a8f037a0f541e9870d1702086c2af849114ca034407f8841228245944fa82a9235903e61ea809f08da1c343528a0a815b00ec0088c6100c6136c18e83d30832173402380ed0f5e106c03081bd08560f5400b80ad0dce1c9449e88ff01f2030c063846d0e12193400c81f10ece3c9c7aa814f089d03e601d80110e1a032610d832f05665292063c01701863aba056c03b0022318403184db063a0f4c02380ed0f5e2a2c20d806113be4d8449d9141130a2a4c0de8429002e2694056814514463de43a48c210a3a04a44e18bd913ed02b601d801118c2018c26d831d07a610642e6804701da1ebc545841b00c2277c9b0894310fa2614196804507aa0e4405680c70bf61c24542846d12b2304c14694a4818f277c54585cd07ae0f4c3108a7d204e172c37489f703e60a4487240ad87220044630806307a6136c20c803b0856108c33a82050cf617ec154864d00522ad2023c1bd18c21fb448e81b10aea261429a8b4113860644789401181f20acc00881bd01f5004615980c9008e00442e680f9072e1c6c01d84291672031c087885d015a0b24197810714b2295c5278977132e1b9c392819f127a251447f8905090a155c50a851d0eae4a8c91d91df078e05c49a4410781f2004402380c9007610a42898b39123a043c42e8121015a3ac42e68459020e26944d189a115a2216c4ce870b21c1041e59c80a9130626045688985127a23fc4c1891d07ae0f54378885b12fa121438590a312e102b607c83970566043c09080c910ba0f4c1eb80c70ce200ec0238b39123a10a42898011005a063408383c706020cdc31081bb1d7a0b6c05689968377018c38d83d507a613cc0dc8499036f1e64892418d824210a428980170366050481781bb1d6202b629b8967015a263a087c2b301f20e5c37b40c7856603e41cb86f7019200ec0238b39123a10a428983a7002e06dc063818f078603145ba82f3021d031e07c8011036e10ac023803b0c9a0324031861510ba10a428982b3072e004c21180c7235a063420b81311b21063616d818d1f1506de01d84290a260acc07c842b0032005c0db81b317ca03140a0802d205e094c7c98ec71eea3bdc739814d04d626320ddca59132e0da450a41b7819221741598063002206dc0dcc4170e9906de01d84290a263fe2098c4f327822cda064c0f905661972023c04701f1004607c80c900221fac1994011856600ec07c80c9002219741cb83c7065e0cdc21483cd0fda144c00b801307a60bfc8d08215232e031c0db83010856108ca5e825925460a0c915867902621b120dbc42907ae0f5400b83d11e9a1c3c22790a3028a329a098d0091f261a0c8064011807603e40dc8429002e06cc0a0902f036e03140de87e717be004409840c981f20acc32e82b3019206e60c98062821f467c4b380cf021d064e1e99276826310a400b81410a2629644d28a23138639ec50640c981f200ec3348063170619a41cb84290026005c1e98047235a03ec12e8513232e0f1c95180c905fe05148d089f3194e263c4b38997015a3b1208fc2ff078d03ee3f683cc81f300ec1e980ed01f206f43ff880100c603ec20e8b83083215a42b18131023e10ac3268bd513e62db4214801700f6098c12e8c0f23ba4ed4143814116b206ec1ff413187a6021420e411f81f200ec07687ff00c603ec5c1880117aa27cc7f440fb807603b407c87ff00c603ec0de82b30e9a105c08f831d0261031e00b91ad018d04c601d8429002e031428c89a312ce265c25d94551d7d049ea2a94571d7d047e15984290076146407d80f901da1ffc03181bd0e9a105c2b8811f235a)) (q (ReplayFast.packedGroup 6 0x18c0098011007628dc52c8a7313be2a3c4c28a7d0992068c2f583230dd2299c06886be813b018c1e9841d00be1064008803b02a2201c228813109e610a495280450936004c3d7809d160e066404f894526b628d44ee8a7113822a0c04092fd0e2a07dc6fd8194813f241440b803b002205443d783d507a6040406680cf09320a944dc409d80c60f4c20e805f0832004401d815108a210a49528013130625f44b585eb1fb1022603183d30032107402f80450832126c0578013007600440a887af07ae1fa4110856f099e02244bb898312e626144c3897d12f225ac3788711064e011c1c18745127624f4488914111fe4444976864f0b8625fc2d882cd0ec611e41d685aa8113018c00c803b0442004c0448a5907be29f2044c06307a6006420c8011099e088420e805f008a126c0448a29149a16b40ce89968113004403183d30032106420e805f0076054411085690ade022451a8017018a268c0ce80a91d11022603183d30032106424d841d00be0884044893d11fe1bc401d801102a21fa43d780ad0181022601d801102a21ebc9ad804714b10066031803b0022054421486a10d36006404f809d017e022428c85708113018c1e98088818328e45488a5b134e1e1c4c340bf807600440a8856f0371027601d801102a21a54031809f00321a8434d8029100e48ec04e81b9082e004401d8151100e10a4289806307f60394731803b0852144c00b80eb028a3f5c7188ee3004205948b1409d813a3f4a052c55f1fb5027e00c803b0022054435080630d3610a400b8519013e05bc0dc805f018a3f347588f1508ae03c44bb409f885200ec28c8063002205442b3809f08520f5421183d30a8206fc26b9374813f004401d8151100e26540d78131094e3f3200cc03b0022054435080630d3600a434a81e10852108c052809f0372136c26488070e3602fc00c85410f3205d48cc870d205e031a00cc42b0852006400b923b04a60e8414581bf028a07ea05fc01100760544031809f09b61a6c35086950852145c0148287005a3f7442580c11319027e03180a507aa005c04f846924da11aa04fc063007600440a886a10d3600a41fd809f100e15b42af80be8183004401d89f706de279a05fc3d31e363f8c7de8e6917523f4a04fc03b0022054421487e90a2d004e05f80130c1618340314013817e00ec1ea80130e12032423680c101fe027c07c803b151600440a887af07a6018c4068a89063a1acc20d86e71302298c0228ac0819300ec00881510e662ee403140c187ae004c38483d501fe428c236809f017e173401d801102a21ebc1e981c5014a106c30a86110bf6011440686b30182032408789dd13a6041c4b540c9807600440a887af019228d2087c29511e10306008803b146e277c5478a67150a03044c289a503ee067410c40ff817e00ec0088151100a03e630881c4817b295414a8a28802700ec008815116aa02fc1eb83d5038a185430885fb101a201418e86b31242004c3858b5921461d0c07c80bd146a2774544898314ca2884541832301a20b14475837d03ee391205ec0bf0076071430a85cd002205443d780bd139a272c050c363014102f6373803b017e173400881510f5e02f49b640f9924200ec00881510f5e28dc52c898513be2a3c5338a8514460c9c37584bb165e03440fb82c526c5004e01d801102a22d5405f81c50c2a17ec308880d100a0c743598343018e2d741ce82cb085600640098423002e19e410388492475031e0168011058502fe01d801102a21ebc1eb83d3018e22cc2d183d100c61b94384870b017e2034402831d0d6610740228b3d05f200ec0088151100a097495140bf818e02fa064c6e714562b044b940c78076004400b842907ae09641318b35005a167416986c905820d5c13a835a809300ec1e984190389011e01d801102a21ebc3738b2f0e520c9c4b9401187ae004406481b101fe1ff403180f907a603240d880ff0ffa018c063841d002210642648047015e1fac01d84290a2e020c0878377024201247ec4121808e10a406481b101fe1fac21187fd00c600441e98419099214fc15f83d70b8e170c188869100521af2087c047085200ec28b83d3019206c407f87fd00c6031c02384290fd6108c0088419099214fc7eb41078dce2b02063c011019206c407f87fd00c602943f582bf008e00ec21484230d36145c06384c9037214fc0d983771fad031e2148517002e031c061846a81ff004402380fb020e138c01d801701fe0cf40618c131b9903fe21480470076145c00880fb020e138c264849b019206c407f8803085619341cb81b10f5e00b408789991346259c3738b2f128a205c090902f13220acc1b3898f190246b404f818f0ea504861cb81b10f5e10a41eb83d5002e05140a090a303661c345ae82af02a5043e016842907ae0f5400b8371021e05140a090a303661c34501896f033e3cba087c02d06d210a4211902f0b92285c50c81b30a8226bc2909006820f00ec02380fb002210a400b80c70a2e11ac05280c281ff011c008803b08520f5437f84e101db145c23440c9808e004401d842b085200642118a7301922a3c37f833b01da2a2c07d823909c2361458887e70e7e031c54289df167e2a4c29f86750c2228340f88b9d0ca229f40ec8f5881f700ec0e240ed8076004419d87fd04720712064c03b008e) (q (ReplayFast.packedGroup 6 0x714127809100f60f4c7de8e691e362ea47f140178076018c01d801102a201243f28081008e10ac00980190846027c00b8981057626144c3897d12ee18143a286f108a619d404e897e802f00ec008815100921f940408017008e1ccc2e680190f5e0f4c04489b514b202f452a8a2914b614c43a28383149a12b402d860512be294a044c4a30131020600b8047007600440a880490e6610ac00980190c9a108c1e989db13ae26a404487e50a6227844e9808113a20f7402d8605063a19d44ec896b0ca2128c8024081807600440a8804901121f944f089df0026275c37789cd010225ac4c58325033a0dbc9aa40898076277c00889cd0032011c0a880490e5e0f5c1ea88092146028200bc047007600440a880490e5e00641eb83d50112202485180170152277c050c1551395005e05280a10112005c023803b0022054402487330856004c00c864d145228b4040852112e612a47ff40a98032022400b8047007600440a880490e661cbc21483d5015203b405e40a98646029406a80a107ae00ec0088151008e012439783d50032022440490a301f618145aa87af178e46643a180a9058a02bc1b180ad11ce1bbc46640ad8702004c01d801102a21ebc53580ad14ed02be1c0803b002205443d78a8514e602b60cd83be81530e0406a842b002600ec00c864d002205443d78a19143a066c2908e01077d0296023803b00220544024873307aa0f4c050849107ae1cbc00c80891012428c0098a631456299c4e98a5f142e0a541c0832322690286008803b00320544044880902ae011c02487330e5e2d5421483d508460f4c2a0879923b60c248cc4089802e011c01d801102a20124399872f0b9a10ac00980190c9a2d543d783d507a61f9407d8605063a02446f68045233202843a1838f0112124428e855f0f2611a44ae89d1017a28a4529887b06462562044c03b0022054402487e5008e029407d8605063a024402280a1071e173400c87af14c628ac4e98a61011225e2052c03b0022054402487e50852108c0ab84730a92011c2158013003219340e280910c0a0c7402280a10a4a3f8a050c0470b9a006401d801102a21ebc51c8a8d13c22a1c4c3838101130a540fb81972159005e04480170132027e21580130076006432680470022054402487331fa5026601d801102a201243f280470e6610ac00980190c9a0f541e98099014a124204cc45508a6012402385cd0032004c01d801102a21ebc5318a6714be29a41ee87130e8a016c3b0860512a6298432882f0802f02242288157008e00ec008815100921ccc397842b002600643268b550f5e10a41eb83d5002e0f4c07d88090a26181485181471bfe37f477b91990f3212448038a631456274c530816302ba059c04c409d8ca237cc485408988e61144023803b0022054402487330e5e10ac00980190c9a2d54214801707a614640938dff1ff23f2c0629199093e11d402d9007063a07aa040c047007600440a880490e661cbc21483d508d2145c031c31d0389012600c8047002618842d480490102018c00c803b0022054440683fb0856004c3268e3700f639a4019931511c220cc7ed80830abe3c6c9478fe28103006401d842b002619341e98fbc8093006401d801102a2203403183d3008a106c2b4842b002619347ed40478856004c01d80190c9a00440a88429008e016c0248bbf254a02042738ae720110206024803b0022054400c8b5500260f5c1e9880d10121cc404480810b8e170c18387972331022601d801102a201242148019008e016c5df92a50856004c3269008810303a45cd8a810bce2762023c03b07f6071200cc03b0032011c04084e1038902060408048808f0224040801100320ed438c81e1002600ec0a887af07a6071420c873123321d0c04e804714b629444e88a591452265c37783230159011e0088047013a028400b80eb018a00ec0a880190ff6078438c81c507a6020420c873123321d0c21483b50846135429f85130f5e02a4378809f145629a44cc8325015b0dbc62e40a9952626945ce80a91d8502860cf81a31325027e04e81e100321c6401d801102a207141e9808108321cc48cc8743083a011424d84d5008e1fec1da87af013e28e460c8900813f0c945f6884110860bd447f81f5134d027601d801102a200643fd83d3038a020420e80450832126c26a804701d61ebc5168a4f025629cc52e899b0de211041b780a908b6238c5f14089807602bc0e24047808e020600c803b0c2e0712023c03b0022054400c87fb076a1ebc1e981c5083213b426a84e1130a25ec4c3897912ee1bc417a8745129a1d8200cc1e1002600ec00881510f5e0f5c1ea83d300c602bc00c8419083a011402f8089100e1c6c5f0809d013e011c4bb898312e625f44b585eb280225bc38690a3233225c43a180a0808f018c05783d30032106420e804500be0224008803b02a2201c5f0809d013e126c5838081146a28b4514804709922514515881717da067c4c9408180c602bc1e98019083a017c0448011007605444038be10102068c095408180222c1c04e83d300c610740228419002600ec0408995099226d45288a57149e174406786e90d7d02060088b0700c60f4c20c841d008a017c04e809f093602b4031801313ba02040c98f18815b00ec00881510f5e011c10e894506de205c5f68998813f) (ReplayFast.packedGroup 6 0x3b4c0ec8ed48373020c1f182b500ce3c5c6f18ee50346056c0dc42b580ce020c1f182ad056706e43bb81a30ad2040c8bc41b9805a061401783cd03722cc4157d1c51d9a053474342ad82be0e2a11fc405080e3f420fcc41d0ad607e4a47811308c61ddca6240d99b5a36ac37140bb812a499a058c0b11efe098c7a480d91cc602ec718827b0066076205dc27b01063c5406c8e630066098c7a4802d250209ac0e1882b105a213c44188ad03ca08fc771834501fe02ec7eb93111f990366016843b00fa3c5403d8e3101b2098c7a4820d00620eb4347862b08024154412881d112e236c93082968557153c7e6404b841a4a049c6804b10590aa68fe93f281630aa47bf826301623d22098c199026102c612e8dd11ec9012e058804a85533dfc7588e6304c63d2403d8e3120aa083440f886f004609747b281c3283600b2153c07b1c85036606c82a584c23dfa150cf83124a388a14cc033251e41ac772428b8046094a142c08301fe0a2c01182531ec63c041428f6685173abc7438eb3050b100c5d440d99fb2098c06c8f49004e094c13dc25d1ec907c60f89280849f3d4c79b83af049d09ce9da827284f314342c3844d003509cea1a850d0d9a168a04bc097012a1432134c0950035099e2c7934684a7083c019928104d620ac416886f115a21cc69f85e528b9093e019928104d601dc418882d112e22b414d85db2629088e33c9021050503661118e628123193406c80910efd088e1118fda813b1a1c04e4245903e21bc8a6402f805e00b2116c22d048a38d2118cc83192e0dbc5a7402f827600bc7814223844608c2122c22d1c46083c70d42399e9a3e0c71a8f691d6a3c64773820d004600c40e180ef011e203c0f14231820218ac21d83e304ba00b411c826300f610749e782351fb238c4118822d129e01f45a7810d0a160d5c63b836106ca320c8d68c6c846308d4718822d0462192c06c877f0df64c6211cc3e30d22098c03d841d279e192470f8231846a325c03e8235005a0f345a7836f190505e607f87a902f240b4007813e845b52647c182111e75088e03f8e6284434a8c405421d882e1ccc2b49252843718ac3488674837b1a440de4219a2a647320e6c62f0399085e83d886c842b230c04f815708e644e483442078ad2392205cc08f029a02e2102c08d0f0907f63b6880483f718ac69941478a16051a0fbc5010c86145a0fac51724921c1422e87711f461b8c00a814083e320c413594aa81c3414c2b08175260203849518542828f0d4c0a341ed804620420f5d4991db1031e01980c683cf48dc0e193ac836b01f48c391c9012a14040418171035e06d406185171f460964126926500360bfc02141e582b60d1c0a5813683c3097479b40b3a4aa09ec8af80b283b34e3482a4199886e06620e6c5050199072e21c905e82cf10e40b341998a0a18d40664183862a0c3c0c1917e82db15a434d819882cf157427d917d019a05b40b18166838b10dc27d917d01aa18d422f8fa0837b18ac91f41bb8e321864303902123f906e62318417022e089ca46945f09323b2427a41b7829e01a20d1c68f0eee15a47b981a28363053c42641a39ebe46d42c993410f2e443c8bd419d893213c20cdc62b0d1e026421d932283331ddc7b98f5e832f01140cac0670115064e1d6863a832309b41b9413b827632147c4418d89f610e4066418b8c8635820bec02301a505be1368d531116481a0b6c7792961059e240926882c715743bb8b0b0d361ccc7b9880308ba06dc7af4147a0d2410c0ab8267028e00548c24155865e0b8a0a9c15b1c4d054604a8fa501a1051600f92d6828316d489d413b875a4aea098c4372646418c0664035829a3b32008c011006904ae00890b68253004477d41278022143a090c01118b5039e00880e681b7004406d410f80220fba083c01102f904060088e4c81ff004494240fb8022351a07cc01122d903b6008925a81d3004458440e5802230d2071c01122c1037e00888a881b300443a740d58022473a068c0111101033e008916e819b0044217401b8022006a064d03f25ea4d4476640c7961a491a062c26b0179030613f8514817f4f2c9e6876f221e145205ec34702ca49bc415884f110651b409d40bb812a045c9c3905b24cd02d6a348244815f1d6c1ad40ad8d3648fa054c83b00050266008862b1c9a1a3c21d916d013240642da864d247e46e48c440a58e3a5022050c14d0b05027e27d8f9e813b0ebc14e4099802218ac21d90df24950246366850c811309b4106829880eb140403a40818762052c5d240758022025495681411f4a062c82d80d901be038c93680c3049a0b92031c4df0245000e05d80030169016e0088501012a3e8c7d291871102145c03a8533036a416ca33818a80934e1c8f0850b16e5011e00892cf22da42c201dc33103d900665ed93ae802f0ae47874013a18e2032008c03b002e011c01d81c5003200ec0088151002602444064013802e10ac009803b003219341e98b8308360ac405f404780c2071200bc03b0022054402480fb002e017c0484017802200ec00c8151002e202402380490e661cbc21580130c9a2d541ea83d31bda46643cc849100b628947e9405b807600440a8804700921cbc1ea80170e6610a40764017808e00ec008815100921ccc397842b0026006432683d5002e11a42af856d013e))))) (q (q (q (ReplayFast.packedGroup 6 0x378490c8433007206a442681a50a960aac7ef80eb08261b0c0328cf700821b8c11987310ee60cdc00940b190ca218c437904103be002405841f981063c520fac86510c6213c8209136836f09740db41ed882646720f2ccf707f2104c2468aae836f0804134419b810600340cd868f036e03e40f281e784ba3d820f2ce5d1f723c440af80851ef600b41d68f4304d602f40368edd105620c4417850100ea21bc44b919501a63aa414b82d5029e520c0d38209165a2de42c58fb52356416c87b41d985aa06e60a78b78833709740cd41b7801a3eda0cdc083001a02147a18e5d1ef63d847dd8f11041e09ac0cd81b1852e0eb4016419b838622440c4c86f20990506135815f1c4d046e348862b241a10cc139864d0eda09e42868449283d0426280810081b31404910400d84c20032058cf15251e3f5a021c551278d0036131800d0161007608980950176030c18082ff0e6e0cc40218269257e0804310400d87c6003400e850101fe040472a8da71b4a393c06c814103110366280810101fe39947278e5507c6020c03a8e4b054e00b416a83ad029e034c5bc90ef0212509c24b8e6108ea2df2069c2eb0e1a1de428c401d801a00746e38f3b1caa066c03d825d1f0608b415082451eb50076006862b01b2035412e801d1c3636f47278f4b1da63cdc0cd8f4d00fa008477e91cd103e213ca0e802c803b0974315800d01b203541f1811b0312040427f802d036e0d6c106801d1f9e378c7728f67080a066c1a38235083e31da00ec3e301b2003412e862b01aa046c0c4807d036e083408084ff06b600b427e8491003a06c40cd8235083e08fc0698c8d08ea3b820d8c2cf05920c2417d94808313381c7328e610062405c20288e1104e52fa08dc25d0c56036406a83e30236022c08084ff005a0d6c0db8189041a378c7728f670336068e1a382350361062606c825d0236022c08084ff07c600b41ad81b7003e083400e8189033608d40698ed51dce473440f886f1de5034e0cd83e301a60d1c5a5814b1e32101c0d140d383360f8c7808f690296101c069401d87c6036412e808b036e0834016801d1b6a36cc7668099238a08d49e780d3883a2d3a00ec3e301b20974045802d036e00c4106801d003e034c7438dab1b5a507404c8851043208e200eced51b82370c74b8f010132023c0a682d501de4f3c00e41b7820213fc1ad802d1b3a366c7098e2101320d1c11a822d03634f3c0d1c41d18ed046e12e800d01b201f47038e530062007c723802d0166034c72140d9801a0f8c315808301aa00b412e807b1c96393c7238e651ca60364336854f1cc103660168e4b1c8e394c0ae82b3038650747339343209900361f1862b00ce00cc0068f3b01aa3e0406c8501019a046c711801f03463df496b922f1e0606d474d41a39b92371c0a0c08b04ba14042b581a303ea23da08dc5011f0237246e3806701063c0c03a825d02be4a3c74d802d1eb620ac417802303da053c16a81c310de465404681db034e1e1408e8fa304123df482d839b0a2e14649e284df26350366006862b01aa3e0479d803300ce3b5c923882b105a213c45680d91c46007c80b8f7d005a09747ad941d01a63c0c0598e9a81b3020c781802d283a031e12e8f5a801b031c06c80ff001a046c0198067036201d40a041b180660f8c0da814184ba05040d88f46828306dc91b882d115a405c0a041b79c4248bc74b41b19c5e3d8c15d8eae82834c44717400d81fe00347a5825d1ba23d9a006c0ff00ce020c03a802d001a3bf474881411e8d0036016825d00ce03fc03a862b001a0a1478c8fd11d6a05062a781b6801b00b4280800d0eee02b428c859708da026e36d938101364d9a06cc62b018e036406a8141023738cc7a58fcf080a046a0a0c0c701b20974016803303b2491c41688ad018a3d8c80b8e2081b3031c041802d02820ab4834882f05ba097406c8dd1026d0506016862b01aa020c7728f170532056c0a5825d10562c6c7b340d99e023b549cd8f62818f019c1f180c701fe03640a0808b034708b411a85010c5615ac0fc85150a2e118449893cf005a0bac6368b4f06d60d94641825d179e31da0a0c5012516020c12e9427005a05040068fe11d660a2c7b3414187c63d34a35824e81b3031c03381a3011651dc280803307c615ac28a81b50a2e1174230877104ba3e8c00a864b0282443c06c8dbf1b860aec6ce41a38d1e031c3158501019a03fc0198417251606c47a58de31d66068c0418fe71e2e09741d9802d079a3d9c16a814f04d601dc5bc8b6704122f7c33986268363031c945850101060974a13802d001a3bf47a98e910aa206da006c027006606e4834882b105e46540d881c304d60034123808d1e7d06c67808e9703623dba0dcc03302ae057c3c28f01011a079a063c62b01aa0ad431580d50106031c7728f17053220ac016884f03ca09747b340c78372020c016825d055a41a44179195105a00cc1f18137004e031c23181172512517ca638227011a126440984f30386152c78093eb1da9031e15682af018d04de15c8ed2818f009c0638ed504a63b9a063d069105621bc42780c7026e002c0478347209a3a620dcc0f903720ad615a8e331e96100408dc25d02350ad6016825d05690aee00f804a856b00cc0ec9247105a454c15a82b9818a3cda15ad0551ba238820ecc0331c26) (ReplayFast.packedGroup 6 0x3d0c0098e291f760844016803f0212040412e807f1dba02bc0d18f60803b006c0068f61002638a472e8f4327264c94106802d00561a3c00f807700960eb4754801d1e2100fe0068fb7003718ac2199279009203e427e826100361a3c2dc9189204201c401f401b80260124130822d046a18ac9d980f924f200b400d8e131c66388c0398e0704ba059471080af24ae30141358c5722620e7c99b941e80e700b4009801b0092098431593b31c2608b411a927904ba02bc92b8b4b029601f470a401b80260124130862b276603e493c801b04ba02bc039822d1e9a3cec7278f37004210349c84073805a01cc04b8081012205342068eb4812310347734081812202040a68e4327263a5a04bc02d045a08d495b80b3084246a400f808118ee0d1c0978edb1ca501ce016822d046a01cc5a580971dce10340404097868e394c74b85831ecd020676b8ed52726391a039d2b7016610848d48b4e803700b4009804904c208b411a862b276649e412e80af00363cdc76983471696052c03e8efc803749e4315804927660974057802d00260984116823500361b3c36f8de71b6637042d1858f068e31ea00dc62b00924ecc12e803d00e602041fd8041186e486c0e994970035020603e808081233a6c0a68ed6810300b4315804927660abc0098261045a08d45a7842100260124130822d046a02449e1803d0eee4f2c10384c9267901ce93c862b00924ecc12e80af278600b40098261045a08d407c843300fa01cc04083fb081a46a461b8ee71e3247bca09814b027d0206024807d24f218ac9d9825d015e00b40098261045a08d4219809701ca10842318207005e0f3463a909706ca0da48e38ec91126322404e8c87053a049c7738f190fa20202072d3c3086618ac61b8c7723de0da464b4097969e10842318207012101ce7c08ed71eb6215478140498092098493c8073026e00f40e740738d1e10cc31585b9204249e4283850900e601c6184830704ba082a024c0131c623d24130804904ba077c7318f7f27263d92024c03d0026025c024807107f625048d4409780fa098412e817e812300bc1e68b4c80e309846ef93c3002608b411a9279086601f40248199030204c428181b7005e0f342e085bf19061b8c08c84208093012403e810d04c249e412e80af007a004c048811b033501266ef807104c206f4009822d0092097404b40bb805635c204bc097003e10347338f691f06039475a4097803e398c990881f10de3f648a68f64809349e42858507005a004c11682350c56025c12e81790d22192407f938700920d5c17e80bb022646a207fc43315c2141c0d7817324da02ec8f4872305fe16fc56f4049a70e01241ab823105fa35cc05d4071a4f2004c130825d00fa05fc03880fe83bf10347ec417f9eca3dfc0e18fd9209a21d478a8eb1104a03bc8f840b18eb60d5a039c0730162073a039d279007a01cc09b4179812a1424285843302f2077c9c381af220a4f6a098c69102610466232817f062e0b7c08c80ca839f49e4219862b23861a3c0e740b1a4f2142428584330c561a3c2dc93232976449412e80b10c99077e951907906ad02c63b980b10e4505e62199323012a044c93692670e460bfc2df822280e749e4284850b04ba4f0c219862b23861a3c2dc9125050219348c4835702f249e4348825d0c56192c3b98072839f16e409b820304ba088a0dec013011504fe09f8b5e836f00f48b5949083370f3411a86490c8e066ca4c821103d600b47c48f051eba0ec4a08419b96be2d5c2c7813f879a2d2c5a6813b06c63c3209bc4330b7246241fc87551b2d04c693c8433002618ac3ce821b0b7e04c43b9864d0dfa200c2b1852d1a69024612e803d24f210cc31582730236024207fd3c3007a1424283843301fe1c8c61b933d0842407c26493da81ff14242858507012e49b42e2820128e50396015804a816310cc2df8589039e088a039c4332646142c3bf8723129e16fc2c489070cf20054039813e80df009c0e18ef3068e4e9a032c00700dd00fe315868f264603340729341037900ee811803f07d608ac39b9192802701ec0cd80131572021407c802d0076393c7a58f3b04ba04da01dc013005a01940cd8ab925e602c407f814b007503fe07c802d010a399c7f08f8304ba03147b4403b83364bcc0098ab900ca03e40588027005a02142c7803b1cca395412e820f1ca621cc9a1941c8077163c041819b25e6004c55c806501f202c40c2927909fe10cc01c815b01fe104c67b919d0076525c2e2825d040100ee08b93a9167600eca4640ff81f2021412e815b0b1e00b41ad80ff1f023d9c1d6820f068e308c60283cf184d03fe0ad802720f607d443680ff1ec63df41078ef281ff153c9f588551eb502c6013802d010a391c76b8ee7075a163c107825d1daa09ac4399395052d01960cd801315724bcc0418f191c963bf476680851e0600b410780270b1e097478081c310e609ac1a3936910d9004e0cd92f3010607e40428e631e923f647bf80270b1e083c009810d1dc6056c03291671f9a102401683ad03ea500ca2d83e11fbe235c0fd889723f10196086862b241a06141398b3a8027066c315920d03f210cc01c8509005a004c0a78eb1036e0792009c0831cc63d24013819b25e63f642c780851efe083c0fc80ff005a02c47eb815f075a18ac90685090a16)) (q (ReplayFast.packedGroup 6 0x10c40dbc4fb019906ce441920a81730b5405c41af88c2503a0d6d20b273e520a0bcc17901ee03d474741799d8203bc7944071886a01c2007c00f223246740bc842083530f340dc41a784c6097402d4129886213ec066862d039a1584935887922fa069a05ac50102a1001e1a3815b1ad220ac9498009000e02d2088c50127923e940548357087a1b44088410987f218041f94043829e010a04fd15d27561c142b084fb086e03548be81292362027c084827e80df0844037409f81aa18cc21993ab0ac2457448f81290916027a0d3c48b123d03e6218919a81cf03e407341a581aa06642ae8633221e23da029c053248a341a09fd119296e124a06bc17527b102c61389206815702ac07b813e81530d5c3ac80b0812302a4442403b9a5e10cc01d841107e100ee34b85b90866408c01d879f001e09dc04890210cee10b406b41a38f5e1a5407f411588622afc247841519ee00e408a8269277208020b9ce6b1c9e394c0b8c58f041e453a0b5d02b069e525a0b4c6ad001a1aaa0b0caa51f9904f621880e882431a0c7f440ff81023e12079c021252d02fe01c81ec816f1ccc9dd40998ad202fa020c21f008102060148fdb1fc63fc473480991e36057c05b8ee90e9a020409e802d029606046bf854f011a023c7e992891d6d020601480b7030a3ba47348f1b02be00b40c0854b0a9e3f4c01683ad1dd2052c7a78df11bda00a459880bf0102099436c863903a2162c2c792ef0b123fa48d285b501fe46aa05bc0291cd23c6c0af8df10a0201d475b80250e9a02dc09e8259005a01b41d6814f105620c44178e2711a6225c8ca8297035206940d382090a9603ac7e9851711ee0f147d184510346374c7f483fb0bce0f8205bcf4f005201d475b8e691e36057c03a802d04ca0eb40a782d5016e416c8ee82e316f102de9ec8b2d16620d3c8d640999fc600a47348fdb010638dc04c8ee902ca4d74415882d109e454c05b813d04b200b405e8f6a816f3ba47348e3700563d3ca5f936f016600b47bb8eb6813300a47ed8fe31fe2020c71b856d1cd237b447b93b1016e3d3c12c817f01e6055c0b981b329723fa43998099247903ce3b7856d27b204845e784e5037d02de7f8802d0ada4ec43af88f708a2020c71b80211be2083405b91bb1db620ac1fd93e126de10344378463078a3fa475b85b70e660b540ee861e816f08342808171005600847f8856d1bde37ac6f88ded02ae05ac0b491870f0a4f6475b808d068a0b5405b80eb01e606fc1d3917706ea07cc45c88bd117e22bc8209153112a24bc90794bf053a103434440b783c620e405b40818ad202fc36c86cb0dba00b413283ad029607445988b3b25de0f448e98733082e02043c1816083471ccc20b82290b2a18a20c0c14b0301066e1148d9e830307d49f5412196e60882040d21925e600e420b8733043a15a4132818126722d442fe85a5045e089467b83f70da618e42c08915084a0204a4b834f27b204844794181882e1ccc2b482931b4202fa0bfc56d0a0223dc9d887751f460254a2740998132463405f41798866502a0b0c4f902c213da087c415157e33dc100810e82c3110c039413f81ea3a32040c039010104e60778138827b09ac0b0413b9e920b54758413790524812093c14f1629046e07880a31c5d020624482a880ef0054040407184a2092c09e80cc80331ebc006801900e209847f28f171f021a141d98fd7005a0f3403b82631756097402d814f1d6501de0068fe504ba3b940168f6704da0d1c6858e6f197501c600c87af001a01c403b8261005a0f3409d81270a02098c12e805b01a604dc3c4811b1e76076474d41379ea2076475c41278f5e04ec0168551001a0974093878902363b5c615814b02ba14ac6b488f8824f3e1c775866d1ed9046e3d786851ab21eac91d8eef023501de038855100321ebc006857304c2049c7ee86851efd01c600c87af001a3c743c482611e061a1401683cd005e356403b87ab24763bbc87e8f0105fa01c412d859e82633bbc3d287550199049e1e6813b1a95046e87e82fd15e601c203bc28d04da049c8938d5917b60a3411e826d182a334200cc07d001a021c00c8fe51cca3e0413186851e96020c0868e328033021c03b811b0d0a1e2400c812f84ba212a00cc7af001a00b41d78127224e00646ac412799a2509465d411b80ee021c72a82631e76009c7bf80831c4600ac12e8e5510963d6c0e1920b243e22140ab81651026081476b4077810e00347c38e6b04c63d440418e39005a00ac10683af00ee046612e8f6c8217042c6a9410d841a3512085c88b0cb502c605880cc8213158ca0a4105884a52ea080c3350511039e20880e680271c6c00940ff85462a9a07cc4110215039e694810481cb1a140d6409d863e47d204cc313061e0a0c05240978be62d4c5de4091a1620e6433b4071875e01c2040c44b00e50036131800c80e7039c24c4041886600e400e841300824e8a038cd0b19d20d9c6ab404b97622ebc3d88bac807f00fc68a8cd506d233c2024cbc1289a2e7a01fcbc117160d9c5bd401d8e3e4efa00dc1fd24822012009c705214d003612e800d0036376c6ec803f0026026472e802d01f23ee47b082611ef609ac00e80bd1db9004e006801b007e03e47dc80131c523d0c00f8fbb0422012472e840d18863c440438f7b2726079a024c00d0036) (q (ReplayFast.packedGroup 6 0x2a645b380599156518202bc84b006e00b4425864f050e0eb402b805904ca01946d98ed51b6a4a746e8818b02be3b740dc8ee480cb063c0ad814b1656468c5b340599096193c143818f238a2d9c8d18b2b02b63b540878e7880af3cdc0038ed2806f3cec7ad802d243a221c40a8853106200dc02d810f1d3500de76b8c2b02b6052c0324003810a063c327802d000609747c28f4f1be237b413783ad012e3ba4280824d230e01d404a8fa504d2055c08a803700b2015c71380c30d02040204bc0271f0a0eb4137815b0222052c67a92151c4e12d42a984bf105620c43408ff101fe22ec46988971f360f849b58296800700b40e683ad027a09747a78eb701e2115c0a782d5012e000c0ab883f27b223048de413d84de47140a9813d04ba3ada09ec3ad04de03c422b82d501c2025c0018ee902be20dc7729041027a417476e41539d220384769409182be3b92004c009012204a61318e6882230eb40ad814b012d0246048818f04be022a048c09104c63fa2048c2630121025e8eb921481230214048864f0d4e00b41d68111012e3ada088c68304de389c0ab815b0217461c77440978d0609bc016864f029e09641438b708123098c7c24009812e0024733864f1caa39a412e81728013025c0c7808b012e042c0c7864f005a00247a68f831bd23f446f3826f02523eec0488eb50316069c12e81b91dce0a1c0c28ef902962caa048c02d01e2115c048811082533e0c7a6905d1056220c6a9811184ba3da2004c02d02223df47a3826f0d060022088c02d0c9e044413786830252002610791d51a7e22440048188825300b41d684090252069c0a98ed2825300b474880f1029e09741438b6715322e145b44111805a371c79d8dc90b1e1024094882b11ba04447bd81ad1d36062c0d3825d03723b5c425926f1f0106b601380f1029e0b5422b83e1107a000a094c8832416031a085c0971fa63fa432786a707a23d3c7c28683041e163c2048d6b00c2327a04bc261012e021472783d11ca2063c7338e071cc21084108840f01ee323c11b8afe812f021404b40ab84e204a204bcfd308420f4412a80ab056e0ac4016805b1fd234f404b40ab84aa00b47a7818f1c6e3adc055810b1ed5066e75b81d71dd105267b180071dc104a60158d5123c504962a984c4800f052c003411188063412087c0f10217115c04840e182b60524481806c8123053c16a8091241501960328132819303247318f15010e3dfc0418e3101c2483c41588831aa609ec7ed40e19e92098c7ed40c9837a038408581110192022a074c20d1df903260888e4b1e0609bc07481291e2e01d476682ad24de20ac441810f1dfa096478080c90059043e94e81ce81d3392c0888f0304de3a1c0748f17021e09640cd802d1b023b34455812505fa416c9ec83570ea24192087cefd1e3600b412e8f01021e070c0d6842701ca162c0568f1e81d300e408881c11e0610c40dc8abf19ee06fc77e8f1b01d23c04100802d038633fc07294971e3e157c0fb41299b6e36e409481b88383105404541119c963c4c0428e150816021470a802b1e2607040888e8700ea0954766802d03a23c020e0cdb9051a2f1c0dc81111d0e04a60c58f1a822300ac902881d20823c6c035825704e23c02085ce4b1e263c440e98f0304de022c78d802d07fa41744158831105a220c4698897115a042c98a85a902520ff408882291dfa37440bfc25d1e0104a612e80c91e010446743802508ae0f842c5825d0c423c045ef8dd10482070477e410b805a3c0c340869b0dc23c7a070c1bd01c2020c0bf811101064c141318087021604a4907882b1106102c7a38d5304ba3d8a094c40b1ef9042e13180870106193c6ce8d9b1c46386c72c812904de38ec0858e3282ff020c9b741119c0e102c73040e1837a020c07080870222098c12e802d034e212c0bf81df1b4a369c72a8e4f1ca639640e180e51cd9077e015806b1056220c0ef8d3b1e6e40fc76941df9e76482c7ad417f9b3a366c7118e1b1c4239640bac1c301ca38ea088ce690c9e38dc0ba81df02fe096401681111fc63ba40628f6a83bf483c41588831d4605fc12c802d1dd240fc7b5417f9a763d3a0bac0871f0903860708e071b4a369c0438e551cd2098c72c8e4f1cda1a14044813784ba394a070c1df00560384043826303ca3df474d9205103a4104097806a81c3077c327808701c23e14907826f03ca20c412c8897005a04dc0bf86a901fe0ebc342829a81c34eac8ae87051f0a079412c802d026e038406b817508624a8c8c78354826f483c415888303d604dc770903f1ec507ae73c903f1d2d079669d8e91026e3d1a0efcd9d1b36077c7198e37010e098c72c8e231c3638ec137810b8d0a1e2408581e384ba38820efcd9b1b3a193c71b8087025239647118e29005a38ec13781dd8d0a2e5a0e8c271068e090c0354137805604dc90741bd837a3c640e8808b03a7098478d41d1810a3c0c0e881bf1df907460b881cf9e02097478d41bf84c63c6a0dec083010e06f41318fe91cd238dc1fa8f84837b021c0418235045a06fc7038e611cce3954727840f02e2394c12e81bc837f020c04381bf1f0638d47a691a91a7506fe0418087037e00ac1fa8f7d1e76103c444881f1106482c7ad81cd84ba3e120dfce231c3605c4710825d1c6d06f6210864f0d4e324c3418f848373) (ReplayFast.packedGroup 6 0xe67f180031fa637b401080451e364e64a56882b27c210344278fe924a23ba401c803b1f0900e61468196803b051ca31400f801e38da008c04d11ee18d4319910e801f003c0428fdb01063adc7c28fbd1e3600cc00e8f4f002210dc27d80e31ba23daa008cf4f01063c6c7c28eb700ce3f8c0af928f1056213c9288ee9005a043c132814f075a0b5459691dd002100766f880031fa600b40a7801d04b2047c02b401d9f0a00b41d68fe300d22b5c07f868104b205047b54011805a053c0338501021e09345bc801105aa24dc7a5815f1661003e00e8e3708664bcc0079167010a020c75b8fe91f0a3f8c7a78f1b0b1e3f6c13280e3005a14049a3814f042e3ba201ac091018500960a78034803b097c71b8433007200741f18bb5001e02fc2448041004a18dc13e816b0391009675b8433082633dc3619167007200740418f1b1ed63f6c7c28fe304d600b46c0814f075a3ba49d983c50cde43bc5b3400f9fa6000e0078003010238e4030849b27be00947c380971ea24e4c08c409784c60182012c08700490206041802480c30294007c00d1fb600946f6809f004a021c7c280831c6e008424d936f1fc6003c75b806104b23d3c1068edb02ae05940854061805a021c7c28f6b00c20314774400f9fc600940418e370042126c9b780f5245e458c7de815702ca003c3c28ee880cb508c05780cc80c306d421980b480bf020c71140258006009478e8025001a3c6a026c50101990096026802500ce4ada026c025010a017c026800300ce05e412e8eeb005a3db41438051875a0142026c05f004a000c02681a71fb9013602f80610006017c02681070936048c012826300063ae40808f50809b017c026806180063f72026c025010a017c0bc825d005a0eb4026405f801a0092028c26b00c901360018eb9051a126c03382871eda09ac04b402580063fbc7ed8067009a0a340458025009a126c03380d100a210dc27d819901aa017c03081831fe2154c774815b0102517c5c4845f2362146438380ca81030ecc07581ab10c641048348fbc80c3019c030405f89f6157c0604051804a0134001849b00ce01d4048818500a215d406d8fe702ee3f02028c28d09361ebc09380810832037c59980511876068402f819f1575017e61d849b0a5230e49a7849d0b4e1ff461840518f5e1fec3fa88010fd230f40288c3f00be30ba06fc49b263d0346012804d051a48642198039003a034427d819901aa038c22f86330af6146437187030e0e09949f780ca81b70ecc2a990ef18650346033802500c202440268fe31dd2153c0c0802c80c3054403a405f8dce0eb41d5933480bb111c222938104ea0342012ceb7004a01340798e370336037c0158115271a3daa012cfdb009a01749798fbd03ae0ff40128ee9042a037c7f88f6b0aa648dc4179195032600b202ec05d08123fa202ec04d03ae009406a8633086e13ec071845701e2126c0338fe91dd23dac0b0826b00be01747de8215246e3fc441688df0249017601c8cf707e6197c337805d1982330c5e485e31989017e030805f02b22aa454c8a970baa179c331866f1641009622b80251fc605640d2405d851a2bf46af945100ba322c1488295197a34b419c839301b60924141417980063e1a0b0c57f15921962026cf85009a02960018fee809b3f6c5e38161086e13ec0cc8179038a0a7c15b855f014a117c28c804d0ef905e6042849b0246066c24d8085006e097c7a781011d6d05ce7198e1b1c4221547094161810a03ce71b80f31fc5054621b850701be054208ac02b23c5041e24d817901e23842070ce9103863a5a001c00300ce126c0644003822a09bc07081730c9e019c0018107050e126c2358eb102c200b40a78b6a822b05cc7bf800380ce126c0d1800281c3000c0b9864f00ce03840838287022a3dfc1378067005a3b8c0a4c3ad00c9045624d80670345041e12e800281c3000c0b9814900ce069c12e82631b9e4adc7b28f7f1bc23d246e88171253a3edc7ec815f0229000e0b981490c9e126c03381ad04de3f6c001802d020e096414383ad09363adc07080971dd1041e016806704b23dac0038ee9020e01d20d6c1731f09041e12c84fb230602540838fa30a664ec2036c84b00d90696078929a8347098c001409182b6024208ac1151fad0626046918082e70984033849b1fb6097c001415390a650720a4c0670936063c064413d8d02445c0404127801a068a08fd4770349046e2b481ae81030a340404105885a0412088cf3b241e386a061c2ad1e2d01660c7802d021e04040a782d5075a01645bc405b8192000c061805a81570eb414b405b831e3d1c0558ee100b63d1c0c78123006e3abc080c02d021e049a055c18f02b6022c12a80aa81873d1c08880c3230e055c08040c3810a3df41378f470c9e3abc0c7802d021e053c16a83ad16f2030c5b14101a53a04047b14111805a0524080c25d1fa502ae94e8f628007032400180aa81874ebc1c9811e8157063c06180ab00b7022c12a805a8157063c045818f024600b40808255021e002470580ab1d2d043e17587070e1a1962080c2611e9d030e0c7808b04aa098401680579ed6001c77440378146046c705400981e2049a001c0090c9e02140018287109600dc02b802d075a016c13280971d223a5c0e1929d01ca057c75d94531d65025e0c780f1029e)))) (q (q (ReplayFast.packedGroup 6 0xc0a7800d1cd609b41d6837305aa098c727400b800600b40068e6b010a020c7258e552516474472385271cc9001e06780a8800b000c718807b1cc5000e002800704c2002c00e8f15001e3f740018fcd1efe007c718802326624174028402380163dfc0078fdd1056220c6a9827a803f003c0058fdd04de007478a820d241e20c444b81b0803b003c0058fdd04ba3d940438f7f0106354c0348e3080170974016800b04c2003c0ea800300ce00747ea8f8700763db4039802b003e08340e18eb905aa076c9c5886c803b002c1308067025e007402f8f5b0056416200ec06703aa002c02d807301060074011820d241e351441586851106354c7b7402382ea388200ec06703aa016c2b58777040e3e6c9d88451004620ac00e402380aa220c6a981eb1daa008c05c401da41e0184719400b8016098400780031e3a36dc6dc8f131e063c0401681710386039478c8f1f02da4d04a13400b84c2003c0ea8003031e00b40058501034e043c00e8fd51f0e3ae4a1383ad05aa06a2013c3cd16f10076033818f005a003c143805b025e509c1e6802f16ce053c74d8e9701c2039475d400b84c2063c016800f000600740058eeb1dc236cc76b81c301ca4a740b88eed006a058c773401d82b6063c007800300ce052c005801d00864a740468fd52512022a00ec00b001e056c021929d011e3ae2005c067001e0a1c7b6884b1eb6052476a4007801e00147f780071ed6002c0d9882a8017002c71b800f1fde001c91a8f6a8017001c0418f1b00163f8c0af8f6b001e3fbc94e80048017000c7e991671f7a00cc01680031fa63f6c8e88eb7000a009c0038f6b0386003c7f7920b02fa22149658ee91026055c0c440079fb6000c7e9800f1fde00140ea82551f0a00b4137800701063c6c1d680571062225c14b91d504121a0409e9117024213ec7f88417023602da003c2551f0a000c7e98ded001e3fbc6f88fdb000a38dc1fa920f021a3fa4416813d22a6039c82a8fbc800b007412c800f003a098c7f78f6b04e2001478d8fdb005a000c7e9806704be0a1c7c283ad000e015c774882b1062339444188971d6e022c97a9417052e053c1a2812104122d9c9ec811d082e0e5437b8dd2800b00741318fdb005a003c7f780031fa615ac04180871c6e09647c2802b241e3dac41580551106437481f9051068a3ba4002800b2792035c47b8eb7027a11446a081f080a33f5c8b38fb68087056c033800f050e0d1c0998853105e010c0288f868087019c036401d803a3d3c1308043001e000c7a38f491ea215740168efd1e760eb48e88e91029e13ec45b94271ea60f3434286491755010e6de8dbf001e000c7a380671e9203e47a1802d09f63d440438f3b025e509c0ee8f52803b000c033800f1ea236f47a78f4b1e8e36fc7a480430ad6021c0418f3b1c360444418892300e63a4400e8ed30a0223dc9d881f7284e0334230845d0ee23d4c21e86e307ea1a1400c80b11e9a19146d08f3680e7069c05940439e92000c7a38f4b001e3d440338efd02be098479d826f266220ac417884f232a0b740218e9100ea3b4c77a807280873bf49288ed30a02509c01680431ea501ce231825d040e3ce405e8faa80d708340554069902a20c4907406184de483c90a926f1c26020c1564057801e3fbc907826f1c6e000c7e98cbf20863f8c8b38fbc8083120c27e927c8077020c71c40399c163aa474881451d6500561068e908023398403f802904c63df47ea8f4700fa3c4c12e8f63002201ec71740119aa641bc447826d041a06c2007c00f000600347e9400f8022003c8e8803a802300440078083001a019c00a80391fb500ee0068fda8073044c5c4948f0ad6118c059929128be0b8490481c71f4207bc0958093283246342df841d03390056007800d012a4a447ed4011801a004400791d11fb500460068f1b0022011400781951fc600b403393991056213c00a8ee9283a09547b5401580ea3f6a008c00d00223f6a009c551076630ca008c067001e118c03a801300221d3408b9289002a105c209816900ee15a428d87ef09e50056231811701964a2472b91070a3615a486b84cd25e601dc27a401380ce003c231807500221d3407f81170f5e004c1fd84131dd23c6c07f87af1f7a032c168906b105620b445d88ad262a16a408285190ebe00b4017814b06f1004e9448015022e517c23180cb044e4d2c72b81e90662441c28c93bd289604140ff823325e606ec03984f48023021412f82551c2a05cc016400f801a003c75b801100723fa4206801280733adc0018fd31a5e01149f080139bda004c0018fd31be24b247ed811f1dd1004e78d809f1fb5004675b800f007200447f4840d0042021c7c28213264202ec40f826b10de3dac12c802d04ce3d3a008c00f1d6e00e47f180131f7a10cc7ed80031fa637b46f8856b002200ea009cfdb001e3adc7f1801300773ba400ec0a10059004e0078eb70072000c7e9856b08023f8c04381271fe23e146f68df10042004447b93b108a21d7c01d83e10b16004c40e9041291200747b5401380063f4c0078eb7007215ac47b846108ba4ec404381271fe23e146f6802100564c84a5f82091e9e463412c80131ed603640169365075e43845ef8d4d03e100ee20080210056235c46888d911ea410446d8827237601ac9c793210a421494148828f0fb1) (ReplayFast.packedGroup 6 0xe6a5e800a806f4e5c005403580463c0a019c0231ef500a60118234804f10d40054025807a002a00dc01b004a2c9c3e78afa804b1ed43e18af8804701fc00540218b1e08445ab401b96322c5c3db8af6802f00d403e801d1c29005603e800b801600ca008c015001601f478180c7001300145e38001000e00b4005800900fe098c6e48ed71e76062c683818d110e054c7c04009854a0016005807d000a3c54005800100fa001c0028ecd005a003478e903f20de223c44288711b6e36e40c58263001201ec70a40099dfa003478e826d051a008400d808910e60a5c340858b247e00ba002c02d000e003400280091dd600441318ed2801300b40028045051a08f4005807d000e052c1a382630012040c7878c0f218a005c1068b4a802f002c000800d005a3d442938f4b087200ac7a44009805a0eb4a088263005a052c0028045075a0a3411e8007001a002c032915b211e0e6421c92db16ce09b47a88fe5041a0574603400184c60974003802d0012008c00b8ecd1dfa3c040128d0705aa05f4442883b10e200040078e1480470024743801780fa002a004c02d000e09740048015000a3cec7ad8ed700a63a6a004c00b005a001c12e818f004e00a40028045007647141468023002e303c1e691e5000a01140c78009152e0264116862d0b2602b2011c02d04ba00141d6828d0016001c0c7802700520034022803b238a2a7c0918d0d169a08b41068167004500a60028045006e03bc74b8e7900523a42011ce911da604e47a54007801601f40038f15005a001400a8007001a3f747bf825d04c63d940088f48803703a4781401580fe002a003c00b00fe069c01682630a02034c005807d000e00543248777003200bc1e68f1f1d7607647a94015801601f4016800704ba069c131850101a601ec32c93b10136006c6988014800f002c9eb8501087205ec0e581430732001a00dc0630a020034a1384db09ba131c01783cd2436006c0238e7727b1006e00d802319c633b46778ceb0f6250ea011c3711a6e357457c943b01fa029c3c48eb880370124025943a802b069c005807d0cb201ec9d88063005a0974131850101a651dc9eb812d001a1b1c2ba8023086a013402e862f0c5a190423686ff007e4f648d9801b074e005409f801724360fec9ec81570cb2069c0068003001601f403d93b100c6152c01682630a02034c01c8005014606ac43491c080733a1c77e8e1505aa03d45634015802a3c0c77e820d1c290056002803900b6005201fd2a316e6006a011c41b260a00fc832835707320e6c96d80790046109c056822c807736cc6de8dab1b3636dc0298dc080472d3c64b8acb18da00dc04e400b8016008a015c18b036d008e0068050801700cc130803b0066002c01a802304c6010c027818f01920154280942700561a14044805680ab00cc131804f00e604bc327805900aa008c005803504c6010c106802d05aa053412e8287168e4fe45b1404f8016022a018c03100420eb4410804e8013016c00e8e911d3608340048a9680b700e41d6801d008a048c051814f153e0f347878a9702aa2a6c02d83c707220e4c54e8a9906ce0a4455887f71559016e01c801d008a048c0a780a3075a2a7c7878a97041a055454d813b1e8e022c1e682fd297a102c3bb8aa11562106c1b38435153a09740544039803a011409180a31efa3a6c79d814f20922bbc22b8aa280130074022808b0246339c00b92db00720eb47be8e9b00123cea01cc01d008a028c54f8ad5029e47141b8836502763abc9eb8af915ca241c038867d039600e2014c00d003a341c029806f110e36ac75a885302ce50747594027805a00747588ee31eca098c0298f48803b00b4002c00f000a016c7114005801e00d41468029000a098c70d4013a786376a002c005001e38dc00981a7003a07540c78037024604047054013801a38e401a8d9d1b36384c0a5805b1c460eb40098e210a4e064471982d5087213ec705818b0199004e02d8e1302960074717803503aa03ec71980131c524c1409a40139c2600d407d8e3302ba10d40678013046a08b459485391a69004e01a8435019e03ec71986311c4636746cd818f2682368492580ad0d3a38ec2ba83cd0a72004a00ec005004e118c007803523a201fc7198e2300be0034103825d1c7238ec00e8e2080bf003c0304027800a07540c7800f006a017c71183ad004e043c47d82e305d60cbc5778e1306020bf436492c10052477c0c38e3304ba057492b8c22804f003c02f8e23075a382c16a814f006a00140c780271c2601840068e390322078a030c0290069009e28080270051017e007805b80fe00d2013d427005e009a02bc25d00ad00466a9826d20de223c03540038006004202cc0031c8d015e0018e5280ab000c7214051800639aa021c0031c9d00ee0018e62806b000c7034033800639a2015c0031cd9008e0018e54803f355469c83dd1a850076342816e801f01ec005c003010a020c0058e63001e00747238e690006393c7308e4b1caa069c72180f100b100760168003010a020c725800f003a394c001825d1cd10076001814b1caa0eb4096823d068e000c132800d1cd60a1c4258b67218a2d92007c0030251002e0018e69000604dc001800d010a08f41438e551cd609b40418e4b005a0eb4731800b1c86053c0078e470a02509c1e68b66801f)) (q (ReplayFast.packedGroup 3 0x1c208801308c6010401b801500720034004800b00224d2c12e820721de00140768f6f1ece3db401781310f12007a009c0390026004200ed231092618fc22480cc8033001c004800b000a00ac0c58019019a09747b793410159004e002827a800f00e40078017002a00340088007005a0014131825d0052008c7b68ed51e023da479b868302962d6c323802080130024008803880130054009801d007210040068035041a4154412881d112e236c004802d00d600c412e8f6d0ca60fa201ac039006a098c01c4035802a004c00481e0802700d401c800502fd002e009800a8047008c116402f804600ba01dcd490015) (q (ReplayFast.packedGroup 1 0x240058027004a005401c800d0026007c001800f002e00ec015801104ba001400c8f010d36042400e864901ee15d411d90ef1ede037400d401f804e) (ReplayFast.packedGroup 0 0x39000200e40048003006600140f34003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36669 : (runProg 6 (evenMask 217) (s36669,get4 s36669 0) p36669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u66 := (R u86 (R u72 (R u70 Z285 70) 72) 86)
  have u78 := (R u86 (R u72 (R u70 Z287 70) 72) 86)
  have u102 := (R u86 (R u72 (R u70 Z289 70) 72) 86)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s36669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,(R Z7827 u54 54),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z4440,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z1822 34),(R Z5191 u78 78),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2679,(R Z6677 u54 54),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z384 72),Z3517,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1194,Z4696,Z1194,Z1194⟩,⟨Z2197,Z5361,Z2197,Z2197⟩,⟨Z2859,Z7186,Z2859,Z2859⟩⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,⟨(R u91 Z1381 91),Z5020,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z5649,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),(R (R Z7415 u40 40) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,Z4108,Z770,Z770⟩,⟨(R u27 Z1559 27),(R Z5121 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z5793,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3208 u94 94),(R (R Z7662 u40 40) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3353,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1021,Z4504,Z1021,Z1021⟩,⟨(R (R Z1870 u98 98) u104 104),Z5245,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2695,(R (R Z6810 u40 40) u104 104),Z2695,Z2695⟩⟩,⟨⟨Z462,Z3569,Z462,Z462⟩,⟨(R u86 Z1231 86),(R Z4911 u78 78),(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2226,Z5405,Z2226,Z2226⟩,⟨Z2903,Z7236,Z2903,Z2903⟩⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,⟨(R u27 Z1398 27),Z5047,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z5693,Z2389,Z2389⟩,⟨Z3052,(R Z7468 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z793,(R Z4176 u78 78),Z793,Z793⟩,⟨(R u91 Z1597 91),(R Z5139 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u98 98),Z6016,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3247,(R (R (R (R Z7706 u40 40) u46 46) u94 94) u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4568,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R u57 Z2067 57),Z5276,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u86 Z2783 86),(R Z6872 u46 46),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z501,Z3603,Z501,Z501⟩,⟨Z1254,Z4934,Z1254,Z1254⟩,⟨Z2242,Z5545,Z2242,Z2242⟩,⟨(R u57 Z2927 57),Z7276,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z3861,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1430 91),(R Z5070 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,Z5722,Z2430,Z2430⟩,⟨Z3103,(R Z7520 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z830,Z4244,Z830,Z830⟩,⟨Z1642,(R Z5155 u78 78),Z1642,Z1642⟩,⟨Z2639,(R (R Z6418 u40 40) u104 104),Z2639,Z2639⟩,⟨Z3273,(R (R Z7775 u40 40) u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3465,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u86 (R u70 Z1137 70) 86),Z4632,(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,⟨Z2155,Z5334,Z2155,Z2155⟩,⟨Z2834,(R (R Z7145 u40 40) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z554 91),Z3651,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1353,Z4988,Z1353,Z1353⟩,⟨Z2263,Z5596,Z2263,Z2263⟩,⟨(R u121 Z2944 121),(R (R Z7370 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z734,Z3885,Z734,Z734⟩,⟨Z1503,(R Z5087 u78 78),Z1503,Z1503⟩,⟨Z2465,Z5758,Z2465,Z2465⟩,⟨(R (R Z3179 u46 46) u54 54),(R (R Z7597 u40 40) u104 104),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨(R Z908 u22 22),Z4312,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5173 u78 78),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2657,(R (R (R Z6608 u40 40) u46 46) u104 104),Z2657,Z2657⟩,⟨Z3294,(R (R Z7808 u40 40) u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3314,(R (R Z7837 u46 46) u54 54),(R u1 Z10 1)⟩,⟨Z989,Z4456,Z989,Z989⟩,⟨(R u34 Z1832 34),Z5201,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2683,Z6755,Z2683,Z2683⟩⟩,⟨⟨(R u72 Z396 72),Z3524,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1198,Z4712,Z1198,Z1198⟩,⟨Z2205,Z5371,Z2205,Z2205⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7196 u46 46),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z595,Z3775,Z595,Z595⟩,⟨(R u91 Z1385 91),Z5026,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z5658,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),(R Z7435 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z774,(R Z4124 u78 78),Z774,Z774⟩,⟨(R u27 Z1566 27),(R Z5127 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,Z5851,Z2537,Z2537⟩,⟨Z3219,(R (R Z7666 u40 40) u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z88,Z88⟩,⟨Z1031,Z4520,Z1031,Z1031⟩,⟨(R u101 Z1898 101),Z5253,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2699,(R (R Z6848 u40 40) u104 104),Z2699,Z2699⟩⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨(R u72 Z1235 72),(R Z4915 u78 78),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2230,Z5512,Z2230,Z2230⟩,⟨(R Z2909 u104 104),(R (R Z7257 u40 40) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z616,Z3828,Z616,Z616⟩,⟨(R u27 Z1402 27),(R Z5057 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5704,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3075,Z7472,Z3075,Z3075⟩⟩,⟨⟨(R Z801 u8 8),Z4192,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1609,(R Z5143 u78 78),Z1609,Z1609⟩,⟨Z2594,Z6162,Z2594,Z2594⟩,⟨Z3260,(R (R (R Z7710 u40 40) u94 94) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3437,Z161,Z161⟩,⟨(R u86 Z1069 86),Z4584,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨(R u121 Z2102 121),Z5295,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u86 Z2794 86),Z7061,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3616,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4940,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2251,Z5567,Z2251,Z2251⟩,⟨(R u121 Z2931 121),(R Z7284 u54 54),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z672,Z3866,Z672,Z672⟩,⟨Z1469,(R Z5075 u78 78),Z1469,Z1469⟩,⟨Z2434,Z5732,Z2434,Z2434⟩,⟨(R u57 Z3118 57),(R (R (R Z7540 u40 40) u46 46) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z862 65),Z4264,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R Z1654 u94 94),(R Z5159 u78 78),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2645,(R (R Z6464 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3277,(R Z7783 u46 46),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3472,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1149,Z4648,Z1149,Z1149⟩,⟨(R Z2164 u98 98),Z5340,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2840,(R (R (R Z7149 u40 40) u54 54) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z560,Z3716,Z560,Z560⟩,⟨Z1357,Z4994,Z1357,Z1357⟩,⟨Z2267,Z5604,Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R (R (R Z7374 u40 40) u54 54) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z742,Z4056,Z742,Z742⟩,⟨Z1510,(R Z5105 u78 78),Z1510,Z1510⟩,⟨Z2473,Z5774,Z2473,Z2473⟩,⟨(R (R Z3183 u46 46) u54 54),(R (R Z7608 u40 40) u104 104),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨(R u86 Z920 86),Z4384,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5177 u78 78),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2661,(R (R Z6616 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3298,(R (R (R Z7812 u40 40) u54 54) u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z4472,Z1005,Z1005⟩,⟨Z1852,Z5206,Z1852,Z1852⟩,⟨Z2687,Z6762,Z2687,Z2687⟩⟩,⟨⟨Z429,Z3546,Z429,Z429⟩,⟨Z1208,Z4728,Z1208,Z1208⟩,⟨Z2217,Z5377,Z2217,Z2217⟩,⟨Z2887,(R (R Z7207 u40 40) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z603,Z3784,Z603,Z603⟩,⟨(R u91 Z1390 91),Z5033,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,Z5665,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7453 u40 40) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z778,(R Z4144 u78 78),Z778,Z778⟩,⟨(R u91 Z1580 91),(R Z5131 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2563 u54 54),Z5863,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3233,(R Z7674 u46 46),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3388,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z4536,Z1036,Z1036⟩,⟨(R u101 Z1995 101),Z5259,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2736 101),(R (R (R Z6857 u40 40) u46 46) u104 104),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z480,Z3589,Z480,Z480⟩,⟨(R u86 (R u72 Z1239 72) 86),(R Z4919 u78 78),(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨Z2234,Z5521,Z2234,Z2234⟩,⟨(R u57 Z2915 57),(R (R (R Z7266 u40 40) u46 46) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z624,Z3833,Z624,Z624⟩,⟨(R u91 Z1422 91),(R Z5062 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z5710,Z2415,Z2415⟩,⟨Z3090,Z7479,Z3090,Z3090⟩⟩,⟨⟨Z810,Z4212,Z810,Z810⟩,⟨Z1622,(R Z5147 u78 78),Z1622,Z1622⟩,⟨Z2618,(R Z6251 u94 94),Z2618,Z2618⟩,⟨Z3265,(R (R Z7715 u54 54) u94 94),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z165,Z3445,Z165,Z165⟩,⟨(R u86 Z1077 86),Z4600,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2117,Z5305,Z2117,Z2117⟩,⟨Z2811,(R Z7092 u54 54),Z2811,Z2811⟩⟩,⟨⟨(R u27 Z522 27),Z3632,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z4967,Z1307,Z1307⟩,⟨Z2255,Z5583,Z2255,Z2255⟩,⟨(R u121 Z2935 121),(R Z7304 u54 54),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z694 u46 46),Z3875,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1489,(R Z5079 u78 78),Z1489,Z1489⟩,⟨Z2445,Z5739,Z2445,Z2445⟩,⟨(R u121 Z3138 121),(R (R Z7544 u40 40) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4280,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1658 u94 94),(R Z5164 u78 78),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2649,(R (R (R Z6503 u40 40) u94 94) u104 104),Z2649,Z2649⟩,⟨Z3281,(R (R Z7799 u40 40) u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3491,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1164,Z4664,Z1164,Z1164⟩,⟨(R Z2169 u98 98),Z5349,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2850,(R Z7155 u54 54),Z2850,Z2850⟩⟩,⟨⟨Z578,Z3722,Z578,Z578⟩,⟨(R u27 Z1368 27),Z4999,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2271,Z5615,Z2271,Z2271⟩,⟨(R u57 Z2952 57),Z7379,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z751,Z4076,Z751,Z751⟩,⟨Z1519,(R Z5111 u78 78),Z1519,Z1519⟩,⟨(R Z2483 u104 104),Z5779,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3192,Z7614,Z3192,Z3192⟩⟩,⟨⟨(R Z933 u66 66),Z4404,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1812,(R Z5181 u78 78),Z1812,Z1812⟩,⟨Z2665,(R (R (R Z6620 u40 40) u54 54) u104 104),Z2665,Z2665⟩,⟨Z3302,(R (R (R Z7816 u40 40) u54 54) u104 104),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z4488,Z1013,Z1013⟩,⟨(R (R Z1865 u98 98) u104 104),Z5240,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2691,Z6797,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z443 65),Z3563,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4907 u78 78),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2222,Z5381,Z2222,Z2222⟩,⟨Z2894,Z7223,Z2894,Z2894⟩⟩,⟨⟨Z607,Z3792,Z607,Z607⟩,⟨Z1394,Z5041,Z1394,Z1394⟩,⟨(R (R Z2380 u78 78) u102 102),Z5687,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7464 u40 40) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z784,(R Z4160 u78 78),Z784,Z784⟩,⟨(R u91 Z1590 91),(R Z5135 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2580,Z5993,Z2580,Z2580⟩,⟨Z3240,Z7683,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z4552,Z1040,Z1040⟩,⟨(R u101 Z1999 101),Z5269,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2745 101),(R (R Z6861 u40 40) u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z484,Z3598,Z484,Z484⟩,⟨(R u72 Z1244 72),Z4925,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2238,Z5532,Z2238,Z2238⟩,⟨(R u57 Z2920 57),(R (R Z7270 u40 40) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3854,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1426 91),(R Z5066 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,Z5716,Z2421,Z2421⟩,⟨Z3099,Z7500,Z3099,Z3099⟩⟩,⟨⟨(R u72 Z821 72),Z4228,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1629,(R Z5151 u78 78),Z1629,Z1629⟩,⟨Z2626,(R (R Z6320 u40 40) u104 104),Z2626,Z2626⟩,⟨Z3269,(R (R Z7771 u40 40) u104 104),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3456,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u86 (R u70 Z1127 70) 86),Z4616,(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,⟨(R u34 Z2137 34),Z5329,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7120 u40 40) u94 94) u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z544 91),Z3641,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1330,Z4983,Z1330,Z1330⟩,⟨Z2259,Z5592,Z2259,Z2259⟩,⟨(R u121 Z2939 121),Z7339,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z725,Z3881,Z725,Z725⟩,⟨(R Z1496 u94 94),(R Z5083 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2460 u40 40),Z5749,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨(R u121 Z3149 121),Z7559,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z898,Z4296,Z898,Z898⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5169 u78 78),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2653,(R (R Z6570 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3288,(R (R (R Z7804 u40 40) u46 46) u104 104),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3509,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1184,Z4680,Z1184,Z1184⟩,⟨Z2188,Z5356,Z2188,Z2188⟩,⟨Z2855,(R (R Z7180 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z586,Z3752,Z586,Z586⟩,⟨(R u27 Z1377 27),Z5010,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2275,Z5634,Z2275,Z2275⟩,⟨(R u57 Z2956 57),Z7388,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z764,Z4092,Z764,Z764⟩,⟨(R Z1526 u22 22),(R Z5116 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2490 57),Z5785,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3201,(R (R Z7640 u54 54) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z951 27),Z4424,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1817,(R Z5185 u78 78),Z1817,Z1817⟩,⟨Z2675,Z6637,Z2675,Z2675⟩,⟨Z3306,(R (R Z7820 u46 46) u54 54),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3311,Z7828,(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z4444,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1826,Z5195,Z1826,Z1826⟩,⟨Z2680,(R Z6680 u54 54),Z2680,Z2680⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z3519,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1195,Z4700,Z1195,Z1195⟩,⟨Z2198,Z5363,Z2198,Z2198⟩,⟨Z2866,Z7188,Z2866,Z2866⟩⟩,⟨⟨Z591,Z3760,Z591,Z591⟩,⟨(R u91 Z1382 91),Z5021,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z5650,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),(R (R Z7426 u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z771,Z4112,Z771,Z771⟩,⟨(R u27 Z1560 27),(R Z5122 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z5799,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3209 u94 94),(R (R Z7663 u40 40) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,Z4508,Z1022,Z1022⟩,⟨(R u101 Z1894 101),Z5247,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2696,(R (R Z6821 u40 40) u104 104),Z2696,Z2696⟩⟩,⟨⟨Z465,Z3570,Z465,Z465⟩,⟨Z1232,(R Z4912 u78 78),Z1232,Z1232⟩,⟨Z2227,Z5408,Z2227,Z2227⟩,⟨(R Z2906 u104 104),(R (R (R Z7240 u40 40) u94 94) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,⟨(R u27 Z1399 27),Z5048,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z5695,Z2392,Z2392⟩,⟨Z3069,Z7469,Z3069,Z3069⟩⟩,⟨⟨Z796,(R Z4180 u78 78),Z796,Z796⟩,⟨(R u91 Z1598 91),(R Z5140 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u98 98),Z6118,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3251,(R (R (R Z7707 u40 40) u94 94) u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z139,Z3433,Z139,Z139⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4572,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2093 121),Z5278,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u86 Z2788 86),(R (R Z7045 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3613,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4935,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2243,Z5547,Z2243,Z2243⟩,⟨(R u57 Z2928 57),(R Z7278 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3862,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1446,(R Z5071 u78 78),Z1446,Z1446⟩,⟨Z2431,Z5724,Z2431,Z2431⟩,⟨Z3105,(R (R Z7531 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z836 1),Z4248,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1651,(R Z5156 u78 78),Z1651,Z1651⟩,⟨Z2641,(R (R Z6420 u40 40) u104 104),Z2641,Z2641⟩,⟨Z3274,(R Z7776 u46 46),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z187,Z3469,Z187,Z187⟩,⟨(R u86 (R u70 Z1140 70) 86),Z4636,(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,⟨Z2156,Z5335,Z2156,Z2156⟩,⟨Z2836,(R (R (R Z7146 u40 40) u46 46) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z555 91),Z3708,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1354 u94 94),Z4989,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2264,Z5598,Z2264,Z2264⟩,⟨(R u121 Z2945 121),(R (R (R Z7371 u40 40) u46 46) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,Z3886,Z737,Z737⟩,⟨Z1504,(R Z5102 u78 78),Z1504,Z1504⟩,⟨Z2467,Z5760,Z2467,Z2467⟩,⟨(R Z3180 u54 54),(R (R Z7605 u40 40) u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z909 u22 22),Z4372,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1765,(R Z5174 u78 78),Z1765,Z1765⟩,⟨Z2658,(R (R Z6610 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3295,(R (R (R Z7809 u40 40) u54 54) u104 104),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3315,(R Z7838 u46 46),(R u1 Z15 1)⟩,⟨Z995,Z4460,Z995,Z995⟩,⟨(R u34 Z1833 34),Z5202,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2684,(R (R Z6756 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3525,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1199,Z4716,Z1199,Z1199⟩,⟨Z2207,Z5373,Z2207,Z2207⟩,⟨(R Z2881 u54 54),Z7197,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z598,Z3776,Z598,Z598⟩,⟨(R u91 Z1387 91),Z5028,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z5659,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),(R (R (R Z7436 u40 40) u94 94) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z775,(R Z4128 u78 78),Z775,Z775⟩,⟨(R u27 Z1570 27),(R Z5128 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,Z5853,Z2541,Z2541⟩,⟨Z3220,(R Z7667 u46 46),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1033,Z4524,Z1033,Z1033⟩,⟨(R u101 Z1899 101),Z5255,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),(R Z6850 u46 46),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z473,Z3577,Z473,Z473⟩,⟨Z1236,(R Z4916 u78 78),Z1236,Z1236⟩,⟨Z2231,Z5514,Z2231,Z2231⟩,⟨(R Z2910 u104 104),(R Z7259 u46 46),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z617,Z3829,Z617,Z617⟩,⟨(R u27 Z1403 27),(R Z5059 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5705,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3076,(R Z7474 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R Z802 u8 8),Z4200,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1614,(R Z5144 u78 78),Z1614,Z1614⟩,⟨Z2600,(R (R Z6202 u40 40) u104 104),Z2600,Z2600⟩,⟨Z3262,(R (R (R Z7711 u40 40) u94 94) u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3439,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z1070 86),Z4588,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨(R u121 Z2106 121),Z5298,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u86 Z2797 86),(R (R Z7074 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3618,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4942,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2252,Z5572,Z2252,Z2252⟩,⟨(R u121 Z2932 121),(R Z7287 u54 54),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z674,Z3868,Z674,Z674⟩,⟨Z1470,(R Z5076 u78 78),Z1470,Z1470⟩,⟨Z2435,Z5734,Z2435,Z2435⟩,⟨(R u121 Z3132 121),(R (R Z7541 u40 40) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4268,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1655 u94 94),(R Z5161 u78 78),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2646,(R Z6472 u46 46),Z2646,Z2646⟩,⟨Z3278,(R (R Z7784 u46 46) u54 54),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3483,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1151,Z4652,Z1151,Z1151⟩,⟨(R Z2165 u98 98),Z5341,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2841,(R (R Z7150 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨(R Z1358 u94 94),Z4995,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2268,Z5605,Z2268,Z2268⟩,⟨(R u57 Z2949 57),(R (R Z7375 u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z744,Z4060,Z744,Z744⟩,⟨Z1512,(R Z5106 u78 78),Z1512,Z1512⟩,⟨Z2474,Z5775,Z2474,Z2474⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R (R Z7609 u40 40) u54 54) u104 104),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨(R u86 Z922 86),Z4388,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1799,(R Z5178 u78 78),Z1799,Z1799⟩,⟨Z2662,(R (R (R Z6617 u40 40) u54 54) u104 104),Z2662,Z2662⟩,⟨Z3299,(R (R Z7813 u40 40) u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,Z4476,Z1008,Z1008⟩,⟨Z1853,Z5225,Z1853,Z1853⟩,⟨Z2688,(R (R Z6771 u40 40) u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3547,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1210,Z4732,Z1210,Z1210⟩,⟨Z2219,Z5378,Z2219,Z2219⟩,⟨Z2889,Z7208,Z2889,Z2889⟩⟩,⟨⟨Z604,Z3786,Z604,Z604⟩,⟨(R u91 Z1391 91),Z5036,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),Z5669,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7461 u40 40) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z780,(R Z4148 u78 78),Z780,Z780⟩,⟨(R u91 Z1584 91),(R Z5132 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,Z5866,Z2568,Z2568⟩,⟨Z3234,(R (R Z7675 u46 46) u54 54),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1037,Z4540,Z1037,Z1037⟩,⟨(R u101 Z1996 101),Z5261,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2738 101),(R (R Z6858 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z481,Z3591,Z481,Z481⟩,⟨(R u86 (R u72 Z1241 72) 86),(R Z4920 u78 78),(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨Z2235,Z5525,Z2235,Z2235⟩,⟨(R u57 Z2916 57),(R (R Z7267 u40 40) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z639 u5 5),Z3835,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1423 91),(R Z5063 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,Z5711,Z2417,Z2417⟩,⟨Z3095,(R Z7480 u54 54),Z3095,Z3095⟩⟩,⟨⟨(R u72 Z811 72),Z4216,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1626,(R Z5148 u78 78),Z1626,Z1626⟩,⟨Z2619,(R (R Z6262 u40 40) u104 104),Z2619,Z2619⟩,⟨Z3266,(R (R Z7719 u46 46) u94 94),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3446,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1094 u69 69),Z4604,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u34 Z2119 34),Z5310,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨Z2813,(R (R Z7099 u40 40) u104 104),Z2813,Z2813⟩⟩,⟨⟨(R u27 Z528 27),Z3633,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1318,Z4979,Z1318,Z1318⟩,⟨Z2256,Z5587,Z2256,Z2256⟩,⟨(R u121 Z2936 121),(R (R Z7312 u40 40) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z3876,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨Z1493,(R Z5080 u78 78),Z1493,Z1493⟩,⟨Z2454,Z5740,Z2454,Z2454⟩,⟨(R u121 Z3142 121),(R (R Z7545 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z878,Z4284,Z878,Z878⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5165 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2650,(R (R (R Z6504 u40 40) u94 94) u104 104),Z2650,Z2650⟩,⟨Z3282,(R (R (R Z7800 u40 40) u54 54) u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3493,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1173,Z4668,Z1173,Z1173⟩,⟨Z2170,Z5350,Z2170,Z2170⟩,⟨Z2851,(R (R Z7160 u46 46) u54 54),Z2851,Z2851⟩⟩,⟨⟨Z579,Z3724,Z579,Z579⟩,⟨(R u27 Z1371 27),Z5000,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2272,Z5616,Z2272,Z2272⟩,⟨(R u57 Z2953 57),(R Z7380 u54 54),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z753,Z4080,Z753,Z753⟩,⟨(R Z1521 u22 22),(R Z5112 u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2485 u104 104),Z5780,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3195,(R Z7619 u46 46),Z3195,Z3195⟩⟩,⟨⟨Z936,Z4408,Z936,Z936⟩,⟨Z1813,(R Z5182 u78 78),Z1813,Z1813⟩,⟨Z2666,(R (R Z6621 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3303,(R (R Z7817 u40 40) u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3341,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1014,Z4492,Z1014,Z1014⟩,⟨(R (R Z1866 u98 98) u104 104),Z5241,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2692,(R (R Z6798 u40 40) u104 104),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z450 65),Z3564,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4908 u78 78),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2223,Z5398,Z2223,Z2223⟩,⟨Z2896,(R (R Z7230 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨Z609,Z3818,Z609,Z609⟩,⟨(R u27 Z1395 27),Z5042,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5688,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7465 u40 40) u54 54) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z787,(R Z4164 u78 78),Z787,Z787⟩,⟨(R u91 Z1591 91),(R Z5136 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2582,(R (R Z5998 u40 40) u104 104),Z2582,Z2582⟩,⟨Z3241,(R (R (R Z7697 u40 40) u94 94) u104 104),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,Z4556,Z1041,Z1041⟩,⟨(R u101 Z2000 101),Z5270,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2746 101),(R (R Z6862 u40 40) u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z485,Z3599,Z485,Z485⟩,⟨Z1245,Z4927,Z1245,Z1245⟩,⟨Z2239,Z5538,Z2239,Z2239⟩,⟨(R u57 Z2923 57),(R (R Z7271 u40 40) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3858,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1427 91),(R Z5067 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2425,Z5718,Z2425,Z2425⟩,⟨Z3100,(R (R Z7504 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z822,Z4232,Z822,Z822⟩,⟨Z1630,(R Z5152 u78 78),Z1630,Z1630⟩,⟨Z2627,Z6333,Z2627,Z2627⟩,⟨Z3270,(R (R Z7772 u40 40) u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z176,Z3460,Z176,Z176⟩,⟨(R u86 Z1128 86),Z4620,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2140 u46 46),Z5330,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7125 u54 54) u94 94),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z546 91),Z3642,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1331,Z4984,Z1331,Z1331⟩,⟨Z2260,Z5593,Z2260,Z2260⟩,⟨(R u121 Z2940 121),(R (R (R Z7345 u40 40) u94 94) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z726,Z3882,Z726,Z726⟩,⟨(R Z1498 u94 94),(R Z5084 u78 78),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2461 u40 40) u46 46),Z5751,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨(R u121 Z3150 121),(R (R Z7570 u40 40) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z904 u22 22),Z4300,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5170 u78 78),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2654,(R (R Z6572 u40 40) u104 104),Z2654,Z2654⟩,⟨Z3291,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z3510,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1187,Z4684,Z1187,Z1187⟩,⟨Z2193,Z5357,Z2193,Z2193⟩,⟨Z2856,(R Z7182 u46 46),Z2856,Z2856⟩⟩,⟨⟨Z587,Z3753,Z587,Z587⟩,⟨(R u91 Z1378 91),Z5011,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z5635,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),(R Z7392 u54 54),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,Z4096,Z765,Z765⟩,⟨Z1553,(R Z5117 u78 78),Z1553,Z1553⟩,⟨(R u57 Z2503 57),Z5787,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3205,(R (R Z7652 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z954 27),Z4428,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,(R Z5187 u78 78),Z1818,Z1818⟩,⟨Z2676,(R Z6657 u46 46),Z2676,Z2676⟩,⟨Z3307,(R Z7822 u46 46),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3312,(R Z7830 u54 54),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z4448,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1827,Z5196,Z1827,Z1827⟩,⟨Z2681,Z6696,Z2681,Z2681⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3521,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1196,Z4704,Z1196,Z1196⟩,⟨Z2201,Z5364,Z2201,Z2201⟩,⟨Z2868,Z7193,Z2868,Z2868⟩⟩,⟨⟨Z592,Z3762,Z592,Z592⟩,⟨(R u91 Z1383 91),Z5022,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z5656,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),Z7430,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,⟨(R u27 Z1564 27),(R Z5123 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z5820,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3210 u94 94),(R (R (R Z7664 u40 40) u54 54) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3357,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1025,Z4512,Z1025,Z1025⟩,⟨(R u101 Z1895 101),Z5251,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,(R Z6823 u46 46),Z2697,Z2697⟩⟩,⟨⟨Z469,Z3572,Z469,Z469⟩,⟨(R u72 Z1233 72),(R Z4913 u78 78),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2228,Z5409,Z2228,Z2228⟩,⟨Z2907,(R (R Z7242 u46 46) u94 94),Z2907,Z2907⟩⟩,⟨⟨Z614,Z3825,Z614,Z614⟩,⟨(R u27 Z1400 27),Z5049,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z5699,Z2401,Z2401⟩,⟨Z3073,Z7470,Z3073,Z3073⟩⟩,⟨⟨(R Z798 u8 8),(R Z4184 u78 78),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1603,(R Z5141 u78 78),Z1603,Z1603⟩,⟨(R Z2592 u98 98),(R (R Z6138 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3258,(R (R (R Z7708 u40 40) u94 94) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4576,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2096 121),Z5285,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2790,(R Z7047 u46 46),Z2790,Z2790⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3614,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4938,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2249,Z5548,Z2249,Z2249⟩,⟨(R u57 Z2929 57),(R Z7279 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z3863,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1447,(R Z5072 u78 78),Z1447,Z1447⟩,⟨Z2432,Z5725,Z2432,Z2432⟩,⟨(R u57 Z3106 57),Z7537,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z852,Z4252,Z852,Z852⟩,⟨Z1652,(R Z5157 u78 78),Z1652,Z1652⟩,⟨Z2642,Z6442,Z2642,Z2642⟩,⟨Z3275,Z7778,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3470,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R u86 Z1143 86) u94 94),Z4640,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2159,Z5337,Z2159,Z2159⟩,⟨Z2837,(R (R Z7147 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z557 91),Z3713,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1355 u94 94),Z4991,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2265,Z5599,Z2265,Z2265⟩,⟨Z2946,(R (R Z7372 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z739,Z3891,Z739,Z739⟩,⟨Z1506,(R Z5103 u78 78),Z1506,Z1506⟩,⟨Z2468,Z5767,Z2468,Z2468⟩,⟨(R Z3181 u46 46),(R (R (R Z7606 u40 40) u46 46) u104 104),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u86 Z914 86),Z4376,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1773,(R Z5175 u78 78),Z1773,Z1773⟩,⟨Z2659,(R (R Z6612 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3296,(R (R Z7810 u40 40) u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3316,(R (R Z7840 u46 46) u54 54),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1001,Z4464,Z1001,Z1001⟩,⟨(R u34 Z1834 34),Z5203,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2685,Z6757,Z2685,Z2685⟩⟩,⟨⟨Z406,Z3540,Z406,Z406⟩,⟨Z1201,Z4720,Z1201,Z1201⟩,⟨Z2211,Z5374,Z2211,Z2211⟩,⟨(R Z2884 u40 40),(R Z7199 u54 54),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z600,Z3780,Z600,Z600⟩,⟨(R u91 Z1388 91),Z5029,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z5660,Z2325,Z2325⟩,⟨(R u121 Z2982 121),(R Z7440 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z776,(R Z4136 u78 78),Z776,Z776⟩,⟨(R u27 Z1571 27),(R Z5129 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u34 Z2544 34),Z5854,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3221,Z7668,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1034,Z4528,Z1034,Z1034⟩,⟨(R u101 Z1901 101),Z5256,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),Z6851,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3578,Z475,Z475⟩,⟨(R u72 Z1237 72),(R Z4917 u78 78),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2232,Z5516,Z2232,Z2232⟩,⟨(R Z2911 u104 104),Z7261,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨(R u27 Z1404 27),(R Z5060 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,Z5708,Z2409,Z2409⟩,⟨Z3077,(R Z7475 u46 46),Z3077,Z3077⟩⟩,⟨⟨(R Z803 u8 8),Z4204,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R Z5145 u78 78),Z1620,Z1620⟩,⟨Z2613,(R (R Z6204 u40 40) u104 104),Z2613,Z2613⟩,⟨Z3263,(R (R Z7712 u46 46) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3441,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 Z1073 86),Z4592,(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨(R u121 Z2109 121),Z5300,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2800 u102 102),Z7075,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4947,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2253,Z5578,Z2253,Z2253⟩,⟨(R u121 Z2933 121),(R (R Z7299 u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z677,Z3873,Z677,Z677⟩,⟨Z1473,(R Z5077 u78 78),Z1473,Z1473⟩,⟨Z2441,Z5735,Z2441,Z2441⟩,⟨(R u121 Z3136 121),(R (R Z7542 u40 40) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4272,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1656 u94 94),(R Z5162 u78 78),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2647,(R (R (R Z6501 u40 40) u94 94) u104 104),Z2647,Z2647⟩,⟨Z3279,(R (R (R Z7797 u40 40) u46 46) u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3488,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1152,Z4656,Z1152,Z1152⟩,⟨(R Z2167 u98 98),Z5342,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2843,(R (R Z7151 u40 40) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z574,Z3719,Z574,Z574⟩,⟨(R u27 Z1363 27),Z4996,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2269,Z5606,Z2269,Z2269⟩,⟨(R u57 Z2950 57),(R (R Z7376 u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z745,Z4068,Z745,Z745⟩,⟨Z1513,(R Z5108 u78 78),Z1513,Z1513⟩,⟨Z2477,Z5776,Z2477,Z2477⟩,⟨Z3186,(R (R Z7610 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z924,Z4396,Z924,Z924⟩,⟨Z1801,(R Z5179 u78 78),Z1801,Z1801⟩,⟨Z2663,(R (R (R Z6618 u40 40) u54 54) u104 104),Z2663,Z2663⟩,⟨Z3300,(R (R Z7814 u40 40) u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,Z4480,Z1011,Z1011⟩,⟨Z1854,Z5235,Z1854,Z1854⟩,⟨Z2689,(R (R Z6785 u40 40) u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z437 65),Z3548,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1219,(R Z4904 u78 78),Z1219,Z1219⟩,⟨Z2220,Z5379,Z2220,Z2220⟩,⟨Z2890,Z7213,Z2890,Z2890⟩⟩,⟨⟨Z605,Z3787,Z605,Z605⟩,⟨(R u91 Z1392 91),Z5039,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2377 u78 78) u102 102),Z5670,(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7462 u40 40) u46 46) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z781,(R Z4152 u78 78),Z781,Z781⟩,⟨(R u91 Z1585 91),(R Z5133 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2571,(R (R Z5923 u40 40) u104 104),Z2571,Z2571⟩,⟨Z3236,Z7678,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3403,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z4544,Z1038,Z1038⟩,⟨(R u101 Z1997 101),Z5265,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2740 101),(R (R Z6859 u40 40) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z482,Z3593,Z482,Z482⟩,⟨(R u86 Z1242 86),Z4921,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2236,Z5526,Z2236,Z2236⟩,⟨(R u57 Z2917 57),(R (R Z7268 u40 40) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3837,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1424 91),(R Z5064 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z5714,Z2418,Z2418⟩,⟨Z3096,(R Z7483 u54 54),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z812 72),Z4220,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1627,(R Z5149 u78 78),Z1627,Z1627⟩,⟨Z2621,(R (R Z6264 u40 40) u104 104),Z2621,Z2621⟩,⟨Z3267,(R (R Z7769 u40 40) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3447,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 (R u70 Z1124 70) 86),Z4608,(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,⟨(R u34 Z2131 34),Z5327,(R u34 Z2131 34),(R u34 Z2131 34)⟩,⟨Z2815,(R (R Z7110 u40 40) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z531 27),Z3637,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1324,Z4980,Z1324,Z1324⟩,⟨Z2257,Z5588,Z2257,Z2257⟩,⟨(R u121 Z2937 121),(R (R Z7324 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z3879,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R Z1494 u94 94),(R Z5081 u78 78),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2456 u40 40) u46 46),Z5742,(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨(R u121 Z3143 121),(R Z7549 u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z883,Z4288,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5166 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2651,(R (R Z6509 u46 46) u94 94),Z2651,Z2651⟩,⟨Z3283,(R (R Z7801 u40 40) u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3495,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1181,Z4672,Z1181,Z1181⟩,⟨Z2175,Z5352,Z2175,Z2175⟩,⟨Z2853,Z7163,Z2853,Z2853⟩⟩,⟨⟨Z580,Z3727,Z580,Z580⟩,⟨(R u27 Z1372 27),Z5003,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2273,Z5618,Z2273,Z2273⟩,⟨(R u57 Z2954 57),(R Z7384 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,Z4084,Z754,Z754⟩,⟨(R Z1522 u22 22),(R Z5114 u78 78),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2486 u104 104),Z5782,(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3196,(R (R Z7620 u46 46) u54 54),Z3196,Z3196⟩⟩,⟨⟨(R u27 Z941 27),Z4412,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R Z5183 u78 78),Z1814,Z1814⟩,⟨Z2667,(R (R Z6622 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3304,(R Z7818 u46 46),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1015,Z4496,Z1015,Z1015⟩,⟨(R (R Z1867 u98 98) u104 104),Z5242,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2693,Z6799,Z2693,Z2693⟩⟩,⟨⟨Z455,Z3566,Z455,Z455⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4909 u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2224,Z5403,Z2224,Z2224⟩,⟨Z2898,Z7231,Z2898,Z2898⟩⟩,⟨⟨Z610,Z3820,Z610,Z610⟩,⟨(R u27 Z1396 27),Z5044,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z5690,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7466 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z789,(R Z4168 u78 78),Z789,Z789⟩,⟨(R u91 Z1592 91),(R Z5137 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u98 98),(R (R Z6000 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3245,(R (R Z7699 u46 46) u94 94),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z4560,Z1042,Z1042⟩,⟨(R Z2009 u104 104),Z5274,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2780,(R Z6863 u46 46),Z2780,Z2780⟩⟩,⟨⟨Z488,Z3601,Z488,Z488⟩,⟨(R u72 Z1246 72),Z4931,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2240,Z5542,Z2240,Z2240⟩,⟨(R u57 Z2924 57),(R Z7272 u46 46),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z660,Z3859,Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z5068 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,Z5719,Z2427,Z2427⟩,⟨Z3101,(R Z7506 u46 46),Z3101,Z3101⟩⟩,⟨⟨(R u72 Z823 72),Z4236,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1631,(R Z5153 u78 78),Z1631,Z1631⟩,⟨Z2630,(R (R Z6370 u40 40) u104 104),Z2630,Z2630⟩,⟨Z3271,(R (R (R Z7773 u40 40) u54 54) u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3462,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u86 (R u70 Z1131 70) 86),Z4624,(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,⟨Z2144,Z5331,Z2144,Z2144⟩,⟨(R Z2831 u39 39),(R (R Z7137 u40 40) u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u91 Z548 91),Z3644,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,Z4985,Z1347,Z1347⟩,⟨Z2261,Z5594,Z2261,Z2261⟩,⟨(R u121 Z2942 121),(R (R Z7362 u40 40) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z3883,Z728,Z728⟩,⟨Z1499,(R Z5085 u78 78),Z1499,Z1499⟩,⟨Z2462,Z5752,Z2462,Z2462⟩,⟨Z3155,Z7574,Z3155,Z3155⟩⟩,⟨⟨(R Z905 u22 22),Z4304,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u34 Z1726 34),(R Z5171 u78 78),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2655,(R (R Z6602 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3292,(R (R (R Z7806 u40 40) u46 46) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z3512,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1189,Z4688,Z1189,Z1189⟩,⟨Z2194,Z5358,Z2194,Z2194⟩,⟨Z2857,Z7183,Z2857,Z2857⟩⟩,⟨⟨Z588,Z3754,Z588,Z588⟩,⟨(R u91 Z1379 91),Z5012,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z5644,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),(R (R Z7403 u40 40) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z766,Z4100,Z766,Z766⟩,⟨(R u27 Z1554 27),(R Z5119 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z5788,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3206 u94 94),(R (R Z7660 u40 40) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1820 34),(R Z5189 u78 78),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2677,(R (R Z6661 u46 46) u54 54),Z2677,Z2677⟩,⟨Z3308,Z7823,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R (R Z7834 u46 46) u54 54),(R u1 Z9 1)⟩,⟨Z985,Z4452,Z985,Z985⟩,⟨Z1828,Z5197,Z1828,Z1828⟩,⟨Z2682,(R (R Z6740 u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z3522,(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨Z1197,Z4708,Z1197,Z1197⟩,⟨Z2203,Z5370,Z2203,Z2203⟩,⟨Z2877,(R (R Z7194 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z593,Z3763,Z593,Z593⟩,⟨(R u91 Z1384 91),Z5025,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z5657,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),(R Z7431 u54 54),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z773,Z4120,Z773,Z773⟩,⟨(R u27 Z1565 27),(R Z5124 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),Z5829,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3211,(R (R Z7665 u40 40) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3359,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1029,Z4516,Z1029,Z1029⟩,⟨(R u101 Z1896 101),Z5252,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2698,(R (R (R Z6831 u40 40) u94 94) u104 104),Z2698,Z2698⟩⟩,⟨⟨Z471,Z3574,Z471,Z471⟩,⟨Z1234,(R Z4914 u78 78),Z1234,Z1234⟩,⟨Z2229,Z5412,Z2229,Z2229⟩,⟨(R Z2908 u104 104),(R (R Z7245 u54 54) u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z615,Z3826,Z615,Z615⟩,⟨(R u27 Z1401 27),Z5056,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5700,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3074,(R Z7471 u54 54),Z3074,Z3074⟩⟩,⟨⟨(R Z799 u8 8),(R Z4188 u78 78),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,(R Z5142 u78 78),Z1606,Z1606⟩,⟨(R Z2593 u98 98),(R (R Z6140 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3259,(R (R (R (R Z7709 u40 40) u54 54) u94 94) u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z149,Z3436,Z149,Z149⟩,⟨(R (R Z1068 u5 5) u53 53),Z4580,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u121 Z2100 121),Z5293,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u86 Z2792 86),(R (R Z7060 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z509 u66 66),Z3615,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4939,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2250,Z5550,Z2250,Z2250⟩,⟨(R u121 Z2930 121),(R (R Z7280 u46 46) u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z670 u69 69),Z3864,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1455,(R Z5074 u78 78),Z1455,Z1455⟩,⟨Z2433,Z5731,Z2433,Z2433⟩,⟨(R u57 Z3112 57),(R (R Z7539 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4260,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1653 u94 94),(R Z5158 u78 78),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2644,(R (R Z6462 u40 40) u104 104),Z2644,Z2644⟩,⟨Z3276,Z7780,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z300,Z3471,Z300,Z300⟩,⟨Z1148,Z4644,Z1148,Z1148⟩,⟨Z2162,Z5338,Z2162,Z2162⟩,⟨Z2839,(R (R Z7148 u40 40) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z558 91),Z3715,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1356 u94 94),Z4993,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2266,Z5601,Z2266,Z2266⟩,⟨(R u57 Z2947 57),(R (R Z7373 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z740,(R Z4052 u78 78),Z740,Z740⟩,⟨Z1507,(R Z5104 u78 78),Z1507,Z1507⟩,⟨Z2471,Z5773,Z2471,Z2471⟩,⟨(R (R Z3182 u46 46) u54 54),(R (R Z7607 u40 40) u104 104),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨Z918,Z4380,Z918,Z918⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5176 u78 78),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2660,(R (R Z6614 u40 40) u104 104),Z2660,Z2660⟩,⟨Z3297,(R (R Z7811 u40 40) u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R Z7849 u54 54),(R u65 Z25 65)⟩,⟨Z1002,Z4468,Z1002,Z1002⟩,⟨Z1838,Z5205,Z1838,Z1838⟩,⟨Z2686,Z6760,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z411 1),Z3545,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,Z4724,Z1206,Z1206⟩,⟨Z2214,Z5376,Z2214,Z2214⟩,⟨Z2886,Z7200,Z2886,Z2886⟩⟩,⟨⟨Z602,Z3783,Z602,Z602⟩,⟨(R u91 Z1389 91),Z5030,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2358,Z5662,Z2358,Z2358⟩,⟨Z2998,(R (R Z7441 u54 54) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z777,(R Z4140 u78 78),Z777,Z777⟩,⟨(R u27 Z1572 27),(R Z5130 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2557 34),Z5857,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3232,Z7669,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3386,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z4532,Z1035,Z1035⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5258,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u101 Z2734 101),(R (R Z6856 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3579,Z478,Z478⟩,⟨(R u86 Z1238 86),(R Z4918 u78 78),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2233,Z5519,Z2233,Z2233⟩,⟨(R u57 Z2914 57),(R (R Z7265 u40 40) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z621,Z3832,Z621,Z621⟩,⟨(R u91 Z1421 91),(R Z5061 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z5709,Z2414,Z2414⟩,⟨Z3089,(R (R Z7476 u46 46) u54 54),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z808 72),Z4208,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1621,(R Z5146 u78 78),Z1621,Z1621⟩,⟨Z2616,Z6247,Z2616,Z2616⟩,⟨Z3264,(R Z7714 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3443,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1075 86),Z4596,(R u86 Z1075 86),(R u86 Z1075 86)⟩,⟨Z2112,Z5304,Z2112,Z2112⟩,⟨Z2806,(R (R Z7087 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u27 Z518 27),Z3620,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4949,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2254,Z5579,Z2254,Z2254⟩,⟨(R u121 Z2934 121),Z7300,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z683,Z3874,Z683,Z683⟩,⟨Z1487,(R Z5078 u78 78),Z1487,Z1487⟩,⟨Z2442,Z5737,Z2442,Z2442⟩,⟨(R u121 Z3137 121),(R (R (R Z7543 u40 40) u54 54) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4276,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1657,(R Z5163 u78 78),Z1657,Z1657⟩,⟨Z2648,(R (R (R Z6502 u40 40) u94 94) u104 104),Z2648,Z2648⟩,⟨Z3280,(R (R Z7798 u40 40) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3489,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1158,Z4660,Z1158,Z1158⟩,⟨(R Z2168 u98 98),Z5347,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2845,Z7153,Z2845,Z2845⟩⟩,⟨⟨Z576,Z3721,Z576,Z576⟩,⟨(R u27 Z1365 27),Z4997,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2270,Z5607,Z2270,Z2270⟩,⟨(R u57 Z2951 57),Z7378,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z747,Z4072,Z747,Z747⟩,⟨Z1516,(R Z5110 u78 78),Z1516,Z1516⟩,⟨Z2480,Z5778,Z2480,Z2480⟩,⟨Z3187,(R (R Z7611 u40 40) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u86 Z927 86),Z4400,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1811,(R Z5180 u78 78),Z1811,Z1811⟩,⟨Z2664,(R (R (R Z6619 u40 40) u54 54) u104 104),Z2664,Z2664⟩,⟨Z3301,(R (R (R Z7815 u40 40) u54 54) u104 104),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1012,Z4484,Z1012,Z1012⟩,⟨Z1864,Z5236,Z1864,Z1864⟩,⟨Z2690,(R Z6787 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z441 65),Z3550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4905 u78 78),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2221,Z5380,Z2221,Z2221⟩,⟨Z2892,(R (R Z7219 u40 40) u104 104),Z2892,Z2892⟩⟩,⟨⟨Z606,Z3789,Z606,Z606⟩,⟨(R u91 Z1393 91),Z5040,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2379 u78 78) u102 102),Z5671,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7463 u40 40) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z783,(R Z4156 u78 78),Z783,Z783⟩,⟨(R u91 Z1586 91),(R Z5134 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,Z5974,Z2578,Z2578⟩,⟨Z3239,(R Z7682 u54 54),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z4548,Z1039,Z1039⟩,⟨(R u101 Z1998 101),Z5267,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2742 101),(R (R (R Z6860 u40 40) u54 54) u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z483,Z3595,Z483,Z483⟩,⟨(R u86 (R u72 Z1243 72) 86),Z4924,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨Z2237,Z5529,Z2237,Z2237⟩,⟨(R u57 Z2919 57),(R (R (R Z7269 u40 40) u54 54) u104 104),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3841,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1425 91),(R Z5065 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,Z5715,Z2420,Z2420⟩,⟨Z3098,(R (R Z7493 u40 40) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u72 Z820 72),Z4224,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1628,(R Z5150 u78 78),Z1628,Z1628⟩,⟨Z2623,(R (R Z6318 u40 40) u104 104),Z2623,Z2623⟩,⟨Z3268,(R (R (R Z7770 u40 40) u46 46) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3452,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u86 Z1125 86),Z4612,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u34 Z2132 34),Z5328,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2824,(R Z7115 u54 54),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z3639,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,Z4982,Z1329,Z1329⟩,⟨Z2258,Z5591,Z2258,Z2258⟩,⟨(R u121 Z2938 121),(R (R Z7335 u40 40) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,Z3880,Z724,Z724⟩,⟨(R Z1495 u94 94),(R Z5082 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2458 u46 46),Z5748,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨(R u121 Z3144 121),Z7550,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z885,Z4292,Z885,Z885⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5168 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2652,(R (R Z6511 u46 46) u94 94),Z2652,Z2652⟩,⟨Z3284,(R (R (R Z7803 u40 40) u46 46) u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3508,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1183,Z4676,Z1183,Z1183⟩,⟨Z2181,Z5353,Z2181,Z2181⟩,⟨Z2854,(R Z7167 u54 54),Z2854,Z2854⟩⟩,⟨⟨Z583,Z3750,Z583,Z583⟩,⟨(R u27 Z1374 27),Z5005,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2274,Z5622,Z2274,Z2274⟩,⟨(R u57 Z2955 57),(R (R Z7385 u46 46) u54 54),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z760,Z4088,Z760,Z760⟩,⟨(R Z1524 u22 22),(R Z5115 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2487 u104 104),Z5783,(R Z2487 u104 104),(R Z2487 u104 104)⟩,⟨Z3198,(R (R (R Z7635 u40 40) u94 94) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u27 Z945 27),Z4416,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,(R Z5184 u78 78),Z1815,Z1815⟩,⟨Z2674,(R (R Z6626 u40 40) u104 104),Z2674,Z2674⟩,⟨Z3305,(R Z7819 u46 46),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z4500,Z1018,Z1018⟩,⟨(R Z1869 u104 104),Z5244,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2694,(R Z6800 u46 46),Z2694,Z2694⟩⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨(R u86 (R u72 Z1230 72) 86),(R Z4910 u78 78),(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨Z2225,Z5404,Z2225,Z2225⟩,⟨Z2900,(R Z7235 u54 54),Z2900,Z2900⟩⟩,⟨⟨Z611,Z3822,Z611,Z611⟩,⟨(R u27 Z1397 27),Z5045,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z5691,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7467 u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z790,(R Z4172 u78 78),Z790,Z790⟩,⟨(R u91 Z1596 91),(R Z5138 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2589,Z6014,Z2589,Z2589⟩,⟨Z3246,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1063 u5 5) u22 22),Z4564,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z2064,Z5275,Z2064,Z2064⟩,⟨Z2781,(R Z6870 u46 46),Z2781,Z2781⟩⟩,⟨⟨Z489,Z3602,Z489,Z489⟩,⟨(R u72 Z1247 72),Z4932,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2241,Z5544,Z2241,Z2241⟩,⟨(R u57 Z2926 57),(R Z7275 u54 54),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z3860,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1429 91),(R Z5069 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,Z5721,Z2429,Z2429⟩,⟨Z3102,(R (R (R Z7514 u40 40) u94 94) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R Z826 u78 78),Z4240,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1632,(R Z5154 u78 78),Z1632,Z1632⟩,⟨Z2632,(R (R Z6372 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3272,(R (R Z7774 u40 40) u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3463,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u86 (R u70 Z1133 70) 86),Z4628,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,⟨Z2150,Z5333,Z2150,Z2150⟩,⟨Z2833,Z7141,Z2833,Z2833⟩⟩,⟨⟨(R u91 Z550 91),Z3645,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨Z2262,Z5595,Z2262,Z2262⟩,⟨(R u121 Z2943 121),Z7366,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z3884,Z733,Z733⟩,⟨Z1501,(R Z5086 u78 78),Z1501,Z1501⟩,⟨Z2464,Z5757,Z2464,Z2464⟩,⟨Z3158,(R (R (R Z7580 u40 40) u94 94) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z906 u22 22),Z4308,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5172 u78 78),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2656,(R (R (R Z6606 u40 40) u46 46) u104 104),Z2656,Z2656⟩,⟨Z3293,(R (R (R Z7807 u40 40) u46 46) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z3515,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1190,Z4692,Z1190,Z1190⟩,⟨Z2195,Z5360,Z2195,Z2195⟩,⟨Z2858,(R Z7185 u54 54),Z2858,Z2858⟩⟩,⟨⟨Z589,Z3756,Z589,Z589⟩,⟨(R u91 Z1380 91),Z5015,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z5647,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),(R Z7408 u54 54),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z768,Z4104,Z768,Z768⟩,⟨(R u27 Z1558 27),(R Z5120 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),Z5789,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3207 u94 94),(R (R (R Z7661 u40 40) u46 46) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u91 Z971 91),Z4436,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u34 Z1821 34),(R Z5190 u78 78),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2678,(R (R Z6662 u46 46) u54 54),Z2678,Z2678⟩,⟨Z3309,(R Z7824 u54 54),Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36669 ok36669)
