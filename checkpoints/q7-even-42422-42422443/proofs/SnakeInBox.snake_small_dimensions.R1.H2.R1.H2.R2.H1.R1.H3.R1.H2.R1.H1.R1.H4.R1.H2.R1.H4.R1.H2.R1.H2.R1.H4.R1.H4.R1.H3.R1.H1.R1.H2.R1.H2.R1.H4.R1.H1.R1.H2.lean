import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s27593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 6420178589958019465240) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575599) (lf 963875879145504832) (lf 12953575599) (lf 12953575599)) (node (lf 17114718439) (lf 990895282449776666) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1026906486276390940) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 6420241642551826022428) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531287650886656082) (lf 12013649934) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 974951) (lf 130856648556576) (lf 974951) (lf 974951))) (node (node (lf 84628054252200188107210772) (lf 1135001673426501676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 963857187447832606) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853203) (lf 8191020976244990836744) (lf 14832853203) (lf 14832853203)) (node (lf 1148555360443678910) (lf 1062952877964099632) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 999903581552459926) (lf 1144019867797536832) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001260044443) (lf 8486367059599694495788) (lf 138001260044443) (lf 138001260044443)) (node (lf 61029942616135) (lf 8560289127390813863950) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162411) (lf 129757137797208) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 6862999526919656341528) (lf 101716168319113) (lf 101716168319113)) (node (lf 70922862469153) (lf 1035933474257371200) (lf 70922862469153) (lf 70922862469153)) (node (lf 130857723297968) (lf 120956614869018) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14161191059) (lf 963857191004717086) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 9297996768450533867548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364884) (lf 12013830180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136904835801273) (lf 8781442902787499622436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 1116999921649516590) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 8486285992607378423848) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 103363220307976) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293443) (lf 8560289146082511536176) (lf 3293443) (lf 3293443))) (node (node (lf 10625756967207516225564) (lf 116557561462868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860061) (lf 864786790799114286) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755045) (lf 120956211429396) (lf 66527500755045) (lf 66527500755045)) (lf 3522869))) (node (node (node (lf 1105927) (lf 864774700667502616) (lf 1105927) (lf 1105927)) (node (lf 1342104577880973346) (lf 963853888912949272) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1630279) (lf 139646433230920) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 999892582073188384) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 878307491728326696) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 9371909845535072895004) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061472918) (lf 14496981080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114816699) (lf 1071977668599988260) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214830107) (lf 1135006071473012788) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 9371810772940340330536) (lf 1515577) (lf 1515577)) (node (lf 139652943757470) (lf 7969687072256372719630) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293453) (lf 122059079008326) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 126456924258400) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665309) (lf 9372062977818008420398) (lf 103916399665309) (lf 103916399665309)) (node (lf 16712016101) (lf 118757188632596) (lf 16712016101) (lf 16712016101)) (lf 3227975))) (node (node (node (lf 22541666164743) (lf 878294296783290396) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538393350181) (lf 6198817663272125448220) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532535098123534344) (lf 9150621006130030886998) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852564565) (lf 1802272) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 1144006673658003496) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1044943977214443590) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104127525053) (lf 118758665027626) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 9371972902526925963304) (lf 12953526425) (lf 12953526425)) (node (lf 13134604255219359170596) (lf 96766553096206) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162395) (lf 127558247841886) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113556504708) (lf 1135033559263707238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697964) (lf 9372080995515052818484) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16980484331) (lf 10335027226) (lf 16980484331) (lf 16980484331)) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 711652310450946072) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325087) (lf 1135012667535720512) (lf 12819325087) (lf 12819325087)) (node (lf 140203773485231) (lf 108861986488346) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671480967) (lf 1116978478823964700) (lf 10671480967) (lf 10671480967)) (node (lf 61026184060943) (lf 774704904257503260) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531287650886656020) (lf 129754385727502) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2023655) (lf 129757942186016) (lf 2023655) (lf 2023655))) (node (node (lf 119307280507029) (lf 810743599766863918) (lf 119307280507029) (lf 119307280507029)) (node (lf 134702859460757) (lf 1134993975838244894) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846151899) (lf 9127067656) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841401) (lf 122057602613296) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022470681) (lf 9328918600) (lf 18144022470681) (lf 18144022470681)) (node (lf 9224218816401005428890) (lf 9371909854331165917228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777095) (lf 693635708623208468) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359023) (lf 1044957174105440350) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 7822257240352062128152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268288176160) (lf 8486529200181396406336) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 958515) (lf 1071941382300352538) (lf 958515) (lf 958515))) (node (node (lf 29139004497941) (lf 1116979578335592478) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365801) (lf 8486367050803601473564) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 1112511165160472618) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9187586568371679461560) (lf 108862657576996) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1270046982634954770) (lf 837768496066019380) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1515671) (lf 6862999535715749363752) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 122054918258696) (lf 53332690001951) (lf 53332690001951)) (node (lf 3482023) (lf 108864268189756) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 1117009268907638868) (lf 2885984291) (lf 2885984291)) (node (lf 35738221912093) (lf 1026916379263565870) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500754985) (lf 6936714443421567451156) (lf 66527500754985) (lf 66527500754985)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 963853892469833752) (lf 2617368583) (lf 2617368583)) (node (lf 129205167055019) (lf 1143997876692123672) (lf 129205167055019) (lf 129205167055019)) (node (lf 1468229559387742214) (lf 1117019159478976584) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2056371) (lf 11811553312) (lf 2056371) (lf 2056371))) (node (node (lf 117110136348821) (lf 954870334661230632) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460911) (lf 1134992876326617116) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 14898937907) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072701) (lf 1071946879858491428) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 878307492936286266) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639541) (lf 1035920280117641256) (lf 8120639541) (lf 8120639541)) (node (lf 70925010280481) (lf 120955808776206) (lf 70925010280481) (lf 70925010280481)) (node (lf 3244303) (lf 13288603718) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436579) (lf 138551552344160) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021021) (lf 8486340042399976734772) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117020816129425576) (lf 15838904340) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375445))) (node (node (node (lf 9740205152082650513412) (lf 810733704162213916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511147) (lf 7895918118056491204636) (lf 103915728511147) (lf 103915728511147)) (node (lf 1925339) (lf 1144050653250650208) (lf 1925339) (lf 1925339)) (node (lf 16712114405) (lf 15972810784) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 810742500255236140) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 7084333437505344225310) (lf 417811) (lf 417811)) (node (lf 66526963769369) (lf 1071984266676387944) (lf 66526963769369) (lf 66526963769369)) (node (lf 1139548160517701820) (lf 15839084586) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636831121423) (lf 954868683447631936) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 9298275998224501112872) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681061) (lf 103363622961166) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178785) (lf 15839592552) (lf 3178785) (lf 3178785))) (node (node (lf 6912548903) (lf 1135043454868357240) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808193998979228) (lf 9371810782835944980538) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676909) (lf 6936714446720102334490) (lf 15906676909) (lf 15906676909)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582308) (lf 774702705234247704) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114325151) (lf 9150539929242110165056) (lf 17114325151) (lf 17114325151)) (node (lf 16040960177) (lf 127553684439066) (lf 16040960177) (lf 16040960177))) (node (node (lf 11879440521) (lf 756691608145297438) (lf 11879440521) (lf 11879440521)) (node (lf 131403384971431) (lf 6862972507520915324956) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007239381) (lf 12013699092) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926621024345) (lf 6936741473815424745508) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 119309428007061) (lf 95666840338478) (lf 119309428007061) (lf 119309428007061)) (node (lf 9002857885867424759956) (lf 7084324435803647606824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 1062939681140015112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023808577) (lf 11812208688) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53328528793625) (lf 126453166161992) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 9372062976718496792620) (lf 35738222026797) (lf 35738222026797)) (node (lf 127008828350631) (lf 990876590349172756) (lf 127008828350631) (lf 127008828350631)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 878287699444989976) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 8486340027006813945880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 869299194305118384) (lf 9372062987713613070400) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 811091) (lf 120957285204000) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 878296496611885096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681343016) (lf 85768350007324) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610110881991) (lf 93467078713386) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389615675) (lf 127554355527716) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073901723) (lf 98965375221812) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466519) (lf 8486340035802906968104) (lf 1466519) (lf 1466519)) (node (lf 1576329145255452702) (lf 9127854088) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 3178761) (lf 127555966140476) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 1026938372113596502) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 1026916379263762478) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139051561) (lf 6494019607249497178132) (lf 57731139051561) (lf 57731139051561)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 1035911486507892760) (lf 11208302727) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 963853889584152600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 126457193447558) (lf 1144052852273938504) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007157) (lf 96765613572128) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309074) (lf 1026913083346157608) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686313) (lf 9371972895929856196636) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769431) (lf 16577790056) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756220) (lf 1062946280491581482) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 121506572230805) (lf 102263910301754) (lf 121506572230805) (lf 121506572230805)) (node (lf 3825541145) (lf 1026913080728879144) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 90169483231246) (lf 6913040483) (lf 6913040483)) (node (lf 3178773) (lf 15839461464) (lf 3178773) (lf 3178773))) (node (node (lf 99517145063557) (lf 1117018061242564708) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557073053) (lf 9150449850652492824628) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906726059) (lf 990910675210141716) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 11342520453) (lf 864776899690758172) (lf 11342520453) (lf 11342520453)) (node (lf 130304812916909) (lf 6420223628153316507676) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 9372081032898448162936) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 108860241657888) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 107213927022636) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 6862999530218191224862) (lf 1466515) (lf 1466515)) (node (lf 136903762043033) (lf 5460875831733246869512) (lf 136903762043033) (lf 136903762043033)) (node (lf 70927023726687) (lf 8560181056392919564330) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 87421577519247) (lf 1026926277485690944) (lf 87421577519247) (lf 87421577519247)) (node (lf 94902964506261946789871642) (lf 8486285994806401679404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134706081079461) (lf 14765113358) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326241) (lf 1933440) (lf 3326241) (lf 3326241))) (node (node (lf 11342766215) (lf 1144052853146370172) (lf 11342766215) (lf 11342766215)) (node (lf 4362592287) (lf 9150548933142830039098) (lf 4362592287) (lf 4362592287)) (node (lf 1957999) (lf 1062942980882907162) (lf 1957999) (lf 1957999)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 783709902878392344) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738221944865) (lf 8486466149786613104704) (lf 35738221944865) (lf 35738221944865)) (node (lf 1941737) (lf 990910675612794906) (lf 1941737) (lf 1941737))) (node (node (lf 11812323464) (lf 837756401438113822) (lf 11812323464) (lf 11812323464)) (node (lf 131404458745999) (lf 9371756723147742019612) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269854716114) (lf 1112511164086730778) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643491687329514818043960) (lf 765702105196740644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972878684850667668) (lf 107214061436974) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 466967) (lf 9371720700947792756776) (lf 466967) (lf 466967)) (node (lf 139103053717661) (lf 96766150443016) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889394241) (lf 8191327243009885143088) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53330676293661) (lf 138547794247752) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 810743596881182766) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076843046387410583718) (lf 765693303332274196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 783709907374686232) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702001000833058) (lf 864774697781821464) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115490054320) (lf 1117010363385823304) (lf 106115490054320) (lf 106115490054320)) (node (lf 2007267) (lf 792726996127137824) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 878300894658461736) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381414440) (lf 1134992876326420508) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122609976533143) (lf 129754386006064) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599003) (lf 972867688056160292) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1035926879670681652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 8412580081105698816040) (lf 1368215) (lf 1368215)) (node (lf 140202699579551) (lf 81373390077966) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178765) (lf 8781623059966734303292) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1135024763170685014) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 8486529190285791756334) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608659625) (lf 96766955749396) (lf 128108608659625) (lf 128108608659625)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350187) (lf 1143997876692320280) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166964745) (lf 1135023662652194900) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121131061) (lf 1044938474622779424) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 1116985075893731368) (lf 1237015) (lf 1237015)) (node (lf 12953460905) (lf 9372080982320913285148) (lf 12953460905) (lf 12953460905)) (node (lf 66526426882073) (lf 2023660) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067049149) (lf 8560136020396645777450) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 120956816408724) (lf 1035935129162006586) (lf 120956816408724) (lf 120956816408724)) (node (lf 12416622761) (lf 1144006672785342504) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 93468018163726) (lf 15772475619) (lf 15772475619)) (node (lf 3408153) (lf 15571058792) (lf 3408153) (lf 3408153))) (node (node (lf 6641602578041397330052) (lf 1144039659006836836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 1135006070466150452) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772442795) (lf 129752305238036) (lf 15772442795) (lf 15772442795)) (lf 3539287))) (node (node (node (lf 1269899) (lf 963856091493089308) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025450) (lf 8412471988117571960860) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14430134419) (lf 129754385678344) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 118755846455328) (lf 16443416757) (lf 16443416757))) (node (node (lf 48930482233365) (lf 1035922481624170540) (lf 48930482233365) (lf 48930482233365)) (node (lf 93091568025198314593337380) (lf 9297996769550045495326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117012018962530456) (lf 8559928836122088685576) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140204578824415) (lf 8781695107665167712298) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606218043535) (lf 1116998270033264704) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399583387) (lf 9297969755648862617644) (lf 103916399583387) (lf 103916399583387)) (node (lf 1099005867797004452) (lf 130851414065166) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3424553) (lf 999920076843630662) (lf 3424553) (lf 3424553))) (node (node (lf 15503581351) (lf 7084252369413516525592) (lf 15503581351) (lf 15503581351)) (node (lf 8523341883) (lf 9150620990736868098106) (lf 8523341883) (lf 8523341883)) (node (lf 201219084509230) (lf 990888685379911706) (lf 201219084509230) (lf 201219084509230)) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 6862900447727854010392) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 105559559307328) (lf 12953575583) (lf 12953575583)) (node (lf 16040911023) (lf 8191201130125690634266) (lf 16040911023) (lf 16040911023))) (node (node (lf 148436083138566) (lf 1026927927893983260) (lf 148436083138566) (lf 148436083138566)) (node (lf 61026184060971) (lf 6862963500321660567580) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531272257522515988) (lf 16577052686) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974935) (lf 1044957166320730144) (lf 974935) (lf 974935))) (node (node (lf 84628054252196339615170568) (lf 1135014320024813612) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 86867861635102) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 8559955857719852957704) (lf 16846135515) (lf 16846135515)) (node (lf 1148555360443547838) (lf 108863462883376) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999903581552459918) (lf 1144021520621748288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7010609527555859234970) (lf 9298023798844391161900) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 108203214782563847118798886) (lf 999877191192526862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195179) (lf 120960775618648) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 810731502253277208) (lf 128105521160357) (lf 128105521160357)) (node (lf 96716463925156082222497824) (lf 1116998268757999680) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1007733) (lf 8781650062872800903194) (lf 1007733) (lf 1007733))) (node (node (lf 14161240211) (lf 86870747512862) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 864776895194464284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269854716052) (lf 129754385907748) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1121531563521933528) (lf 103365099356196) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 32437673631771) (lf 1135002772938129454) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 9150368779262130241576) (lf 1515699) (lf 1515699)) (node (lf 138553297895580) (lf 108860778528776) (lf 138553297895580) (lf 138553297895580)) (node (lf 3318163) (lf 1062977067220271152) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225560) (lf 1026937272601968724) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221977645) (lf 864786792409727022) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731273498697) (lf 999880487445200916) (lf 57731273498697) (lf 57731273498697)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 102816082665643) (lf 83569326751768) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687899719) (lf 1035953265466703944) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 1044928579017981984) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 92368305455144) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702697) (lf 1026906483659112476) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 16577658968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 8560289139485441769508) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378261) (lf 1135014320561684532) (lf 1946378261) (lf 1946378261)) (node (lf 4362543157) (lf 963862685005971496) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329689) (lf 693632416530776078) (lf 70925010329689) (lf 70925010329689)) (node (lf 3326221) (lf 127556637229126) (lf 3326221) (lf 3326221))) (node (node (lf 88253503491431971867082756) (lf 136348770959456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 7084387492795500675124) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241449) (lf 14765162516) (lf 15638241449) (lf 15638241449)) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 774704907143184412) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 6346391615862070296604) (lf 3288703013) (lf 3288703013)) (node (lf 1477237858288345096) (lf 1135033558256894048) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 7852564533) (lf 14898937888) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 1144021519011135528) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 774706003769131038) (lf 434227) (lf 434227)) (node (lf 66526426865689) (lf 129755661099078) (lf 66526426865689) (lf 66526426865689)) (node (lf 1139548161054703836) (lf 14765342762) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022454287) (lf 1144016569262653498) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711688377) (lf 9150620980841263448104) (lf 16711688377) (lf 16711688377)) (node (lf 13134604255219359170596) (lf 7969786151448175050766) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3195163) (lf 15839510622) (lf 3195163) (lf 3195163))) (node (node (lf 8412526040113757855876) (lf 1135033563021803622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697948) (lf 864793389479493690) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906726061) (lf 972862187813208090) (lf 15906726061) (lf 15906726061)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 6862945483724127797272) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325179) (lf 1144019866924679232) (lf 17114325179) (lf 17114325179)) (node (lf 1144045712696983726) (lf 118757591285786) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353871) (lf 1116999920441557020) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810447) (lf 9150359765465805717532) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510599237843) (lf 1071955127135223822) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023639) (lf 1071984262045827104) (lf 2023639) (lf 2023639))) (node (node (lf 119307280507017) (lf 837765197531136046) (lf 119307280507017) (lf 119307280507017)) (node (lf 134702322458773) (lf 1144001175227203614) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070875) (lf 90169080578056) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841377) (lf 127555160834096) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 35736342749213) (lf 13087014984) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227823600260169882) (lf 1116987273641721900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777063) (lf 6936669407425293664276) (lf 131407277777063) (lf 131407277777063)) (lf 3440943))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 7896044216647034552344) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228421268019740704) (lf 9298185939426093072448) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1007715) (lf 765702099425329184) (lf 1007715) (lf 1007715))) (node (node (lf 46731190542357) (lf 1134993976845107230) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622125) (lf 9150449837458353291292) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 1044933531249999914) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531562716496056) (lf 118758262374436) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 102815008792731) (lf 878304193998700596) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 7084360464600666636328) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 127552476479496) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 118759872987196) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1135023663659057236) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311917) (lf 1035923578652524590) (lf 68723839311917) (lf 68723839311917)) (node (lf 57731273269289) (lf 90169885884436) (lf 57731273269289) (lf 57731273269289)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 83572212629528) (lf 4764852231) (lf 4764852231)) (node (lf 6862972516324592599178) (lf 7896161310237346398232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044231) (lf 1144040757645852744) (lf 127008023044231) (lf 127008023044231)) (node (lf 1859795) (lf 972874282441244704) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 963862688562855976) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450159) (lf 1144000075715575836) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 14899634270) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227619388) (lf 96768432144426) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 4093911069) (lf 102263910105146) (lf 4093911069) (lf 4093911069)) (node (lf 4362543145) (lf 1116985074618269736) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450662432) (lf 78073915768846) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3260687) (lf 14765719640) (lf 3260687) (lf 3260687))) (node (node (lf 99517413531813) (lf 139647305891936) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138605) (lf 9150422829054728552500) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 130851816718356) (lf 16040960235) (lf 16040960235)) (lf 3391829))) (node (node (node (lf 10268778631) (lf 878300893853155356) (lf 10268778631) (lf 10268778631)) (node (lf 103915460059301) (lf 711654509474201628) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794187) (lf 1144052852273938528) (lf 1794187) (lf 1794187)) (node (lf 16712114389) (lf 1048608) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 837764098019508268) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 783713201413275678) (lf 1482931) (lf 1482931)) (node (lf 66526426767385) (lf 130857722863726) (lf 66526426767385) (lf 66526426767385)) (node (lf 9335178535360133824700) (lf 130853293113386) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 52229017165839) (lf 963875882702389312) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 9372062974519473537064) (lf 1531963) (lf 1531963)) (node (lf 134706081112293) (lf 846754803861651470) (lf 134706081112293) (lf 134706081112293)) (node (lf 3211553) (lf 130857453863016) (lf 3211553) (lf 3211553))) (node (node (lf 6912598055) (lf 1135043458626453624) (lf 6912598055) (lf 6912598055)) (node (lf 1564735) (lf 1144016568389795898) (lf 1564735) (lf 1564735)) (node (lf 16980484269) (lf 90170288537626) (lf 16980484269) (lf 16980484269)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 9150359763266782461976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9371810785588751483038) (lf 9298113881832055013440) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1958121) (lf 15838953498) (lf 1958121) (lf 1958121))) (node (node (lf 1171593) (lf 774706006654812190) (lf 1171593) (lf 1171593)) (node (lf 105015105904783) (lf 783712103512260636) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510599237781) (lf 16577101844) (lf 121510599237781) (lf 121510599237781)) (node (lf 113643749955258445950943320) (lf 93469494558756) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119309428007049) (lf 954858787842981934) (lf 119309428007049) (lf 119309428007049)) (node (lf 9002839869819446395028) (lf 774711499716657192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766869) (lf 6494019600652427411464) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023611969) (lf 7969885249331675054128) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53330676293663) (lf 126456924258376) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 9372080991117006307372) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407143297191) (lf 8559982885914686996500) (lf 131407143297191) (lf 131407143297191)) (lf 3260721))) (node (node (node (lf 2483101701) (lf 711652313336627224) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 9150422813661565763608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115624304824) (lf 9372081002112122585152) (lf 106115624304824) (lf 106115624304824)) (node (lf 111830139851395718072385586) (lf 999889283538255904) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980732527781374738436) (lf 783718703467708456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879528) (lf 1026906483658915868) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122610110881943) (lf 12013928496) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523833403) (lf 15839035428) (lf 8523833403) (lf 8523833403))) (node (node (lf 6862900449933387776138) (lf 963869285632622644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 9297996775047603634216) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 8560181037701221892104) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 15839232060) (lf 3211529) (lf 3211529))) (node (node (lf 15235080355) (lf 1035945571368353878) (lf 15235080355) (lf 15235080355)) (node (lf 68723570810909) (lf 1116988373153349678) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500509225) (lf 93468420816916) (lf 66527500509225) (lf 66527500509225)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 1116976279800709144) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 9150548914451132366872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035945575395639430) (lf 963886874932985940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389599349) (lf 12616957984) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 1026927928699289640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460909) (lf 9150620974244193681436) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348761) (lf 1933363) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438235534524476) (lf 792727001495896106) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 121508719730843) (lf 107214866743354) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639529) (lf 1035920280117837864) (lf 8120639529) (lf 8120639529)) (node (lf 15504023779) (lf 1062939681542668302) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 130856380121176) (lf 3227925) (lf 3227925))) (node (node (lf 125906229469349) (lf 1117018065000661092) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472877) (lf 9298023803242437673012) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040943843) (lf 8781623037976501747732) (lf 16040943843) (lf 16040943843)) (lf 3408215))) (node (node (node (lf 11342651529) (lf 85771235688476) (lf 11342651529) (lf 11342651529)) (node (lf 130304812884133) (lf 6862945485923151052828) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 666607519627640840) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 120960775290912) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 954857688331354156) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 837756398552432670) (lf 1482805) (lf 1482805)) (node (lf 136903762026649) (lf 6493893499862860808200) (lf 136903762026649) (lf 136903762026649)) (node (lf 115457138711704186634747966) (lf 8191327239711350259754) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105014032031887) (lf 1026927930309902400) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 9150368781461153497132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008067021611234) (lf 122055320911886) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3195173) (lf 15972958318) (lf 3195173) (lf 3195173))) (node (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 8523358271) (lf 1035930175722487866) (lf 8523358271) (lf 8523358271)) (node (lf 69826438291503) (lf 765696607638601754) (lf 69826438291503) (lf 69826438291503)) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 783709904489005080) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862567473) (lf 9150548936441364922432) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906709681) (lf 8191327230915257237530) (lf 15906709681) (lf 15906709681))) (node (node (lf 1204243) (lf 864777999202385950) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 837755299040804892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990910679573217428) (lf 135802302988320) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113643749955258445145505848) (lf 96768029491236) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822186296669536392) (lf 1026916381881040942) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516119) (lf 6862972514117985091624) (lf 516119) (lf 516119)) (node (lf 138553297944788) (lf 7305703361494888349704) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926620958785) (lf 8781623053369664536624) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53330676293657) (lf 138551552344136) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 837765194645454894) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 846758097832902676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 810731505138958360) (lf 11074084997) (lf 11074084997)) (node (lf 1342097980676988962) (lf 9298023787849274884120) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1630403) (lf 1144031961552699464) (lf 1630403) (lf 1630403)) (node (lf 2007251) (lf 11408850976) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 837761898996252712) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 1144000075715379228) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571270) (lf 1112511166368432188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 999920074561929252) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618172539877081226) (lf 1035935128759353396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023591) (lf 8486367057400671240232) (lf 2023591) (lf 2023591)) (node (lf 139652943790294) (lf 7969660050658608447502) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 129754989592636) (lf 3195149) (lf 3195149))) (node (node (lf 29140078370853) (lf 1144031962425442390) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187741) (lf 9150611976940543574062) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712016103) (lf 103364025614356) (lf 16712016103) (lf 16712016103)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 1143997877564981272) (lf 13355901063) (lf 13355901063)) (node (lf 3288703019) (lf 9298275989428408090648) (lf 3288703019) (lf 3288703019)) (node (lf 57729259986953) (lf 1144030862041153620) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389566565) (lf 103362683437088) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 1116999921246863400) (lf 2080579607) (lf 2080579607)) (node (lf 12953460905) (lf 6420223629252828135454) (lf 12953460905) (lf 12953460905)) (node (lf 53332287332425) (lf 16577839214) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664527069) (lf 1062952877561446442) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120958896808090) (lf 1116994971498381370) (lf 120958896808090) (lf 120958896808090)) (node (lf 12416622745) (lf 8486529186987256873000) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 7969759129850410778638) (lf 15504007331) (lf 15504007331)) (node (lf 3424537) (lf 1933532) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113757855906) (lf 1144039662764933220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139100905971869) (lf 1144013269855109172) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846250155) (lf 1071938083765469204) (lf 16846250155) (lf 16846250155)) (lf 3162463))) (node (node (node (lf 1400971) (lf 963877533110681628) (lf 1400971) (lf 1400971)) (node (lf 1062952877763674276) (lf 8486258964412544385052) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14698569875) (lf 1071955126732570632) (lf 14698569875) (lf 14698569875)) (node (lf 9298276040562678857908) (lf 122060555403296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 48929945329673) (lf 1035935128222482476) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025198314593337364) (lf 864777994706092062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136354006220952) (lf 5682263782215928414216) (lf 136354006220952) (lf 136354006220952)) (node (lf 140204578824383) (lf 129753781633066) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122608365592719) (lf 1116999922857476160) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001394393259) (lf 7084387488397454164012) (lf 138001394393259) (lf 138001394393259)) (node (lf 1099008066820260004) (lf 9530507278) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457321) (lf 8560289158177139441734) (lf 3457321) (lf 3457321))) (node (node (lf 15503515783) (lf 702645109585575960) (lf 15503515783) (lf 15503515783)) (node (lf 4228243487) (lf 9298276008120105762874) (lf 4228243487) (lf 4228243487)) (node (lf 16040943847) (lf 8191147086930162090010) (lf 16040943847) (lf 16040943847)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 7084261376612771282968) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114341567) (lf 1035933474257174592) (lf 17114341567) (lf 17114341567)) (node (lf 17114718383) (lf 8560136011600552755226) (lf 17114718383) (lf 17114718383))) (node (node (lf 148437156880390) (lf 1035913685531148316) (lf 148437156880390) (lf 148437156880390)) (node (lf 61026184060967) (lf 7084324429206577840156) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308436063486623764) (lf 891811142040076302) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2040055) (lf 129757271015456) (lf 2040055) (lf 2040055))) (node (node (lf 84628054252200188107210760) (lf 1144008872681259052) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 1144001175227007006) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853147) (lf 84671522357256) (lf 14832853147) (lf 14832853147)) (node (lf 1148553160883421374) (lf 118759067680816) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999903581552427150) (lf 116557561364552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9224227824150620029098) (lf 1144008871808401452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214755541699262988326) (lf 8781695092272004923406) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309867) (lf 8781650096957661364312) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 9150395792063801491480) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241712) (lf 1135012667535917120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 958563) (lf 1044919784536080410) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 1026907585788018718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 864776896805077020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 846775147645337642) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 990895283120865316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1270031589472165906) (lf 1135014320159031342) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1564857) (lf 9297942731852075089960) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 118756383326216) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 129754184286256) (lf 3416479) (lf 3416479))) (node (node (lf 10625756967207516209176) (lf 1035944471856726100) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977629) (lf 8412580084404233699374) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731273498665) (lf 1044916484389994516) (lf 57731273498665) (lf 57731273498665)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 83572212432920) (lf 4764803079) (lf 4764803079)) (node (lf 129204361732267) (lf 1035911484024619032) (lf 129204361732267) (lf 129204361732267)) (node (lf 1468220762355195910) (lf 1117018059967332424) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2056419) (lf 129753780928544) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235077) (lf 107213658587176) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702697) (lf 1035913683048071196) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 1802419) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 1062971568856743972) (lf 16846119099) (lf 16846119099))) (node (node (lf 4093878299) (lf 1144013270727770164) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 92365419773992) (lf 3825639465) (lf 3825639465)) (node (lf 53332690018337) (lf 9529720846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 15839313990) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552483) (lf 136352529055840) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399599773) (lf 7896044232040197341236) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835899561) (lf 122055723565076) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 9740061028098481635332) (lf 783712106397941788) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094042157) (lf 6862900449926877265948) (lf 4094042157) (lf 4094042157)) (node (lf 1794243) (lf 1144040757645852768) (lf 1794243) (lf 1794243)) (node (lf 7852433461) (lf 15570108448) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 783720902490964012) (lf 10268893319) (lf 10268893319)) (node (lf 483379) (lf 9371720695450234617886) (lf 483379) (lf 483379)) (node (lf 66526963769417) (lf 135804182593624) (lf 66526963769417) (lf 66526963769417)) (node (lf 1139548161054703804) (lf 122057199960106) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 52229017165851) (lf 105562444988480) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416524441) (lf 9298194933431208296488) (lf 12416524441) (lf 12416524441)) (node (lf 130307766132963) (lf 8191147080333092323342) (lf 130307766132963) (lf 130307766132963)) (node (lf 3277083) (lf 130856782774366) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 1144040758518464614) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 9150449853951027707962) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104127639781) (lf 120956614082586) (lf 139104127639781) (lf 139104127639781)) (lf 3440993)))) (node (node (node (node (lf 1161947396767268868) (lf 3408249) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 57728186064937) (lf 756688305114120216) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819226783) (lf 954868680561950784) (lf 12819226783) (lf 12819226783)) (node (lf 16040960233) (lf 14765211674) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938911367) (lf 1134992877333479452) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 9297933718055750565916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 738671710735466516) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 127551939608608) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 864786795295408174) (lf 101715094446217) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 9298275992726942973982) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569883) (lf 990882087102087176) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841345) (lf 15839133744) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 53328528793629) (lf 125353654517832) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548349) (lf 1144008871808598060) (lf 1548349) (lf 1548349)) (node (lf 128108608413863) (lf 84672327663636) (lf 128108608413863) (lf 128108608413863)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3309953) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 837753100017549336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228420168508112928) (lf 9298194946625347829824) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1007699) (lf 846766893925957664) (lf 1007699) (lf 1007699))) (node (node (lf 46732801155093) (lf 1144001176099864606) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 9298023790048298139676) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110882003) (lf 129754385956906) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056315) (lf 14765293604) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 864790093830291508) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 7896044225443127574568) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 15838806024) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 14765490236) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1144030862913814612) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311901) (lf 1116988373153153070) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500738633) (lf 990882087907393556) (lf 66527500738633) (lf 66527500738633)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 107212585041944) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 954846690329395224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126458200121538) (lf 1135043453861691464) (lf 126458200121538) (lf 126458200121538)) (node (lf 1859763) (lf 999895880608120864) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 92368305651752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 8486529180390187106332) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106603545) (lf 14899142750) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227619388) (lf 7969786166841337839658) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 4093878293) (lf 954865384912748602) (lf 4093878293) (lf 4093878293)) (node (lf 4362543129) (lf 1134999473396187176) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450662432) (lf 6272631653468280750094) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293455) (lf 122060286967896) (lf 3293455) (lf 3293455))) (node (node (lf 95119098552453) (lf 139651063988320) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557138589) (lf 9297996781644673400884) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906726115) (lf 9933160468) (lf 15906726115) (lf 15906726115)) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 837755301926486044) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 9371657643955939688476) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925259) (lf 9150621013826612281444) (lf 1925259) (lf 1925259)) (node (lf 16712114357) (lf 999907975236206624) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 864785695783780396) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 783713203023888414) (lf 1532083) (lf 1532083)) (node (lf 136903762043093) (lf 135805659873390) (lf 136903762043093) (lf 136903762043093)) (node (lf 1139544861982818492) (lf 11409555498) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 52228882915343) (lf 105562445185088) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064422427) (lf 9372080988917983051816) (lf 33539064422427) (lf 33539064422427)) (node (lf 130307766132901) (lf 108861181181966) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 15570305128) (lf 3277089) (lf 3277089))) (node (node (lf 11342766243) (lf 1144050654123114616) (lf 11342766243) (lf 11342766243)) (node (lf 4362592315) (lf 963872581281824826) (lf 4362592315) (lf 4362592315)) (node (lf 139104127590573) (lf 1062939682347974682) (lf 139104127590573) (lf 139104127590573)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 6641611576436974796824) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 16040927409) (lf 130852219371546) (lf 16040927409) (lf 16040927409))) (node (node (lf 1450127) (lf 783713205909569566) (lf 1450127) (lf 1450127)) (node (lf 131404458746027) (lf 6862999529118679597084) (lf 131404458746027) (lf 131404458746027)) (node (lf 134704738771093) (lf 1044916485397217300) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950943288) (lf 990885387516067876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828746454143238280) (lf 963865987097739310) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857884217955877012) (lf 8486276985408123666472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733455517) (lf 93467615510536) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889590881) (lf 8560181059691454447664) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 35736342732825) (lf 136348770959432) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 6862999539014284247086) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266394310) (lf 8781343814799604269076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873))) (node (node (node (lf 172037) (lf 756688309610414104) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9297996766251510611992) (lf 1400875) (lf 1400875)) (node (lf 106115624304816) (lf 1144030862041055304) (lf 106115624304816) (lf 106115624304816)) (node (lf 2023669) (lf 1044925280483049504) (lf 2023669) (lf 2023669))) (node (node (lf 86321931657363) (lf 878297596123529256) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381430828) (lf 1035913683047874588) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311441649815) (lf 16577331248) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114833147) (lf 130852890460196) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043492070650799079562) (lf 98965375418420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 864783492264230952) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 1044956068956667912) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227913) (lf 130854501072956) (lf 3227913) (lf 3227913))) (node (node (lf 15235113123) (lf 1117010364661170262) (lf 15235113123) (lf 15235113123)) (node (lf 68723570745373) (lf 1135002771931267118) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257893) (lf 7969759133148945661972) (lf 15638257893) (lf 15638257893)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 1116999920173121560) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 1116976278525444120) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 9150548947436481200212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121131109) (lf 120958896013344) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957683957892) (lf 1035920282600914984) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 9298275991627431346204) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 1933491) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067180253) (lf 103365502009386) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730837) (lf 1026922978950807610) (lf 121508719730837) (lf 121508719730837)) (node (lf 8120639513) (lf 1116985074618466344) (lf 8120639513) (lf 8120639513)) (node (lf 15772459235) (lf 8781388847497343172622) (lf 15772459235) (lf 15772459235)) (node (lf 3277077) (lf 14496563288) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 1135032459752079460) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472861) (lf 1144013269854912564) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846282987) (lf 999920073488187412) (lf 16846282987) (lf 16846282987)) (lf 3473751))) (node (node (node (lf 756688309476966532) (lf 107212853280796) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 846773498580123812) (lf 756690504137375772) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 12013600776) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 999917870841004064) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143619768329) (lf 94567328907308) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538930286613) (lf 8486340030305348829214) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354006221012) (lf 78074452492296) (lf 136354006221012) (lf 136354006221012)) (node (lf 115457138711704186634616894) (lf 120957688610858) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076303) (lf 1035933476740448320) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 6862999537914772619308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074085041039229092) (lf 127552879132686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375401) (lf 8191327255104513048646) (lf 3375401) (lf 3375401))) (node (node (lf 15503515811) (lf 5829873772398985314328) (lf 15503515811) (lf 15503515811)) (node (lf 4228341807) (lf 1116994970223116346) (lf 4228341807) (lf 4228341807)) (node (lf 201219084509286) (lf 96767358402586) (lf 201219084509286) (lf 201219084509286)) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 8412499007516312977432) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567457) (lf 9298122889031309770816) (lf 70922862567457) (lf 70922862567457)) (node (lf 1941681) (lf 999920073890840602) (lf 1941681) (lf 1941681))) (node (node (lf 1812111379) (lf 86870747316254) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 8486340029205837201436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 2023456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641238745) (lf 990888686051000356) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878684850667656) (lf 1035923581135798318) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 319511) (lf 7084333443002902364200) (lf 319511) (lf 319511)) (node (lf 121510666338460) (lf 990888684171952136) (lf 121510666338460) (lf 121510666338460)) (node (lf 14167680482238152835136) (lf 999920075367235632) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 10625612834976808796184) (lf 139647305891912) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064438813) (lf 8486340039101441851438) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870067985174806694) (lf 9932374036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 837753102903230488) (lf 11074183301) (lf 11074183301)) (node (lf 1342104577880981547) (lf 9371810764144247308312) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1728707) (lf 136347495694408) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 972870983906312224) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657349) (lf 878304193193394216) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702701) (lf 954848889352650780) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 13289021510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114816747) (lf 1044956070835716132) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286173) (lf 1116991672963498036) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 9150449844055423057960) (lf 2023575) (lf 2023575)) (node (lf 122610177982622) (lf 6493947546356924235790) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244301) (lf 118760544075846) (lf 3244301) (lf 3244301))) (node (node (lf 55528357437477) (lf 125353654517856) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472891) (lf 9150620984139798331438) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638257833) (lf 990895282047123476) (lf 15638257833) (lf 15638257833)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 711654512359882780) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 9372062965723380514840) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745161) (lf 9372081013107238862932) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389566549) (lf 13288128544) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 1134999474403246120) (lf 5838675991) (lf 5838675991)) (node (lf 1450153) (lf 6862945487022662680606) (lf 1450153) (lf 1450153)) (node (lf 66526963769429) (lf 1466496) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664527037) (lf 846770197024440362) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 1116999922454822970) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16711622837) (lf 9150611973642008690728) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 8560054940210190172174) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473689) (lf 15973711982) (lf 3473689) (lf 3473689))) (node (node (lf 8412490009117514285188) (lf 1117019160754192486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905906333) (lf 9298276004821570879540) (lf 139100905906333) (lf 139100905906333)) (node (lf 9224444023324234498218) (lf 765696601867157530) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3211615))) (node (node (node (lf 368669) (lf 85771235885084) (lf 368669) (lf 368669)) (node (lf 1062952877965025444) (lf 9150341751067296202780) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8043744303020015894674) (lf 806234502782550030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 127558113624096) (lf 991351) (lf 991351))) (node (node (lf 48930482233353) (lf 1116987274916986924) (lf 48930482233353) (lf 48930482233353)) (node (lf 93091568007182266614972436) (lf 864777996316704798) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136354006204568) (lf 81372987424776) (lf 136354006204568) (lf 136354006204568)) (node (lf 140203773386943) (lf 103365904662576) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 855771350710796430) (lf 1135012668542779456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001394393243) (lf 9297996777246626889772) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008067021611172) (lf 990910674807488526) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3506473) (lf 999920078051590232) (lf 3506473) (lf 3506473))) (node (node (lf 8486285992611741450374) (lf 7822122132363240767512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341871) (lf 9372062984415078187066) (lf 8523341871) (lf 8523341871)) (node (lf 17114718443) (lf 792718205402873882) (lf 17114718443) (lf 17114718443)) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 711652308840333336) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819325103) (lf 1116998268757803072) (lf 12819325103) (lf 12819325103)) (node (lf 131407411994799) (lf 846761400931418138) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 148437157003279) (lf 1035935127148740636) (lf 148437157003279) (lf 148437157003279)) (node (lf 61027123601455) (lf 7822194192156302082076) (lf 61027123601455) (lf 61027123601455)) (node (lf 12544308436063486623764) (lf 1044933529370951694) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089207) (lf 1071978764487606304) (lf 2089207) (lf 2089207))) (node (node (lf 84628054252200188107194376) (lf 1144021519279570988) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702859460773) (lf 1116979577060327454) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070931) (lf 8559982879317617229832) (lf 14967070931) (lf 14967070931)) (node (lf 9408965512754617893054) (lf 14765391920) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 117657073008712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 963864884700430380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608643239) (lf 129751902584846) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326251) (lf 129756868640856) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 837753098406936600) (lf 128104984289417) (lf 128104984289417)) (node (lf 96718788228421268288241696) (lf 1144019866924875840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 958547) (lf 129752707891226) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 1035914785042776094) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8412580074508629049372) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 12013879338) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521802424) (lf 1062952877158793252) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1270046982769180699) (lf 1144009972192886830) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515687) (lf 9371729708147047514152) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 14765064200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3449251) (lf 1071953476928258096) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 1117009265149542484) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 95663954657326) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500755017) (lf 1071938082556870676) (lf 66527500755017) (lf 66527500755017)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 954846693215076376) (lf 1543626759) (lf 1543626759)) (node (lf 129205167038635) (lf 1116976278525247512) (lf 129205167038635) (lf 129205167038635)) (node (lf 1468229558448218118) (lf 1144039658134208584) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2056403) (lf 93467078639648) (lf 2056403) (lf 2056403))) (node (node (lf 117110136316053) (lf 954855489308098600) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 1116978477548699676) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348821) (lf 2023644) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372081034554964132026) (lf 129753378979876) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830101) (lf 864793392365174842) (lf 2214830101) (lf 2214830101)) (node (lf 3825639449) (lf 1026913080728682536) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329633) (lf 972855590743441422) (lf 70925010329633) (lf 70925010329633)) (node (lf 3211535) (lf 130855172161606) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063587) (lf 138547794247776) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021037) (lf 837768493180338228) (lf 139100906021037) (lf 139100906021037)) (node (lf 16712016041) (lf 127553281785876) (lf 16712016041) (lf 16712016041)) (lf 3490121))) (node (node (node (lf 9740205143286557491204) (lf 878297595318222876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094009381) (lf 7084261378811794538524) (lf 4094009381) (lf 4094009381)) (node (lf 1925315) (lf 1135043453861691488) (lf 1925315) (lf 1925315)) (node (lf 16980582645) (lf 1933344) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 878297596391964716) (lf 14429659287) (lf 14429659287)) (node (lf 417827) (lf 6641611579735509680158) (lf 417827) (lf 417827)) (node (lf 53332287234073) (lf 135805257089128) (lf 53332287234073) (lf 53332287234073)) (node (lf 1139548161054572732) (lf 127554758180906) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18144022421519) (lf 107215269199936) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622825) (lf 9371981909726180720680) (lf 16711622825) (lf 16711622825)) (node (lf 128108474425509) (lf 792711608333107214) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359007) (lf 14899216478) (lf 3359007) (lf 3359007))) (node (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 9298010295745849426076) (lf 9298023806540972556346) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980484325) (lf 1044919782924877850) (lf 16980484325) (lf 16980484325)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 9150341748868272947224) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114325167) (lf 8486457142587358347328) (lf 17114325167) (lf 17114325167)) (node (lf 1958125) (lf 122056126218266) (lf 1958125) (lf 1958125))) (node (node (lf 783713206178758790) (lf 1144000076588236828) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 9371720694350722990108) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 792714906264010772) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122649) (lf 6494019616045590200356) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 119307280490633) (lf 878307492130979886) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002857885867424759972) (lf 9372062969021915398174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 8560027915313891016712) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808609) (lf 130853695766576) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 35736342749209) (lf 125357412614216) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 9298276000423524368428) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407143526599) (lf 7969687075554907602964) (lf 131407143526599) (lf 131407143526599)) (lf 3211569))) (node (node (node (lf 73733) (lf 702645114081869848) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 8412553050711841521688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 869299194305118384) (lf 9298276011418640646208) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1007667) (lf 11006148640) (lf 1007667) (lf 1007667))) (node (node (lf 46732801187861) (lf 774711504212951080) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 9371810766343270563868) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 1071955129014272042) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523849851) (lf 122056797306916) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073885339) (lf 878307492533633076) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466535) (lf 837761896110571560) (lf 1466535) (lf 1466535)) (node (lf 1576312652513853470) (lf 130851011411976) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3383707) (lf 122058407919676) (lf 3383707) (lf 3383707))) (node (node (lf 15235063971) (lf 117657073090646) (lf 15235063971) (lf 15235063971)) (node (lf 33538661785629) (lf 1144009971320029230) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500738601) (lf 8560027921910960783380) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 1026904287253135384) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810634) (lf 9150539907251877609496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 117661100425350) (lf 1144050653250650184) (lf 117661100425350) (lf 117661100425350)) (node (lf 9224480056518695862450) (lf 1044931877552914464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822122132367603810436) (lf 107213658783784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686313) (lf 9150611967044938924060) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348809) (lf 15570722920) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711438235534573628) (lf 990888686453653546) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 103914386186389) (lf 963872584167505978) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120705081) (lf 1144006672785145896) (lf 8120705081) (lf 8120705081)) (node (lf 1859683) (lf 6493992582353198022670) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 127557845188696) (lf 3326223) (lf 3326223))) (node (node (lf 125905692598437) (lf 1035953271707844708) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472885) (lf 864790090944610356) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 8560181044298291658772) (lf 16846266603) (lf 16846266603)) (lf 3539285))) (node (node (node (lf 10268778629) (lf 878304192388087836) (lf 10268778629) (lf 10268778629)) (node (lf 130304812884139) (lf 6346436651858344083484) (lf 130304812884139) (lf 130304812884139)) (node (lf 128657491771530) (lf 9372081023002843512934) (lf 128657491771530) (lf 128657491771530)) (node (lf 16980549861) (lf 1044943972181000224) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 878307491996762156) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 8412499010814847860766) (lf 1466531) (lf 1466531)) (node (lf 119311441764505) (lf 130853897240686) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 7969885246033140170794) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 107215269396544) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576050203) (lf 783720897994670124) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705812644005) (lf 118756785979406) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293473) (lf 15973843054) (lf 3293473) (lf 3293473))) (node (node (lf 11745435815) (lf 1144050657881211000) (lf 11745435815) (lf 11745435815)) (node (lf 4362592303) (lf 8486466146488078221370) (lf 4362592303) (lf 4362592303)) (node (lf 1135037413930598572) (lf 7969759136447480545306) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 6862972505321892069400) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356260913) (lf 963875879816708160) (lf 35738356260913) (lf 35738356260913)) (node (lf 1958065) (lf 10335813658) (lf 1958065) (lf 1958065))) (node (node (lf 1450121) (lf 810734803673841694) (lf 1450121) (lf 1450121)) (node (lf 131403384971407) (lf 810733701276532764) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 98416625713178) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950812216) (lf 8781415881189735350308) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972861642219094152) (lf 95666840535086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516153) (lf 9150359772062875484200) (lf 516153) (lf 516153)) (node (lf 139103053766813) (lf 7305676339897124077576) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889590849) (lf 990910677089189936) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53328528777241) (lf 136352529055816) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 7084360467899201519662) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 738671705165398036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 303109) (lf 774702708119928856) (lf 303109) (lf 303109)) (node (lf 32438747504683) (lf 864774696171208728) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115624272048) (lf 117654187327560) (lf 106115624272048) (lf 106115624272048)) (node (lf 2056437) (lf 129753378226208) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 810740301231980584) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381430824) (lf 1116978477548503068) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976631495) (lf 1044933531652653104) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599019) (lf 11006902308) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618172539944263818) (lf 1026919680415924276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023615) (lf 864783493874843688) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 8560289124092278980616) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260681) (lf 12617515068) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 1117010368419266646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187765) (lf 1144009971320225838) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835916005) (lf 765693309103718420) (lf 136904835916005) (lf 136904835916005)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 1134990678310223896) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 1134990677303361560) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 1117009263874277460) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121131093) (lf 999902477677985824) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957885309060) (lf 1035935127954047016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450157) (lf 9372062967922403770396) (lf 1450157) (lf 1450157)) (node (lf 48934106505241) (lf 1933431) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067180221) (lf 7969840210036866383914) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103364630364308) (lf 1035930178205564986) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953526453) (lf 1134999473396383784) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 738668412804562958) (lf 15369789603) (lf 15369789603)) (node (lf 3375385) (lf 14899970142) (lf 3375385) (lf 3375385))) (node (node (lf 125906229436549) (lf 1135032463510175844) (lf 125906229436549) (lf 125906229436549)) (node (lf 103915996946589) (lf 1116991671688233012) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040943787) (lf 1044956069761974292) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 1171595) (lf 954848892238331932) (lf 1171595) (lf 1171595)) (node (lf 1062946280693907620) (lf 756690505747988508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 16577003528) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 1071975465952673824) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619751945) (lf 1026915282369413164) (lf 18143619751945) (lf 18143619751945)) (node (lf 93089501971846011145191444) (lf 9150422816960100646942) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311374647448) (lf 7305550239107557474312) (lf 119311374647448) (lf 119311374647448)) (node (lf 115457101795695841518534718) (lf 8560289142783976652842) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592731) (lf 1035935129564659776) (lf 122608365592731) (lf 122608365592731)) (node (lf 105016045559979) (lf 7084360466799689891884) (lf 105016045559979) (lf 105016045559979)) (node (lf 1062977070778040484) (lf 15838855182) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408169) (lf 8781623065464292442182) (lf 3408169) (lf 3408169))) (node (node (lf 11745419399) (lf 6862891440528599253016) (lf 11745419399) (lf 11745419399)) (node (lf 4228341791) (lf 1135009369001033786) (lf 4228341791) (lf 4228341791)) (node (lf 201218077802542) (lf 7969786158045244817434) (lf 201218077802542) (lf 201218077802542)) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 9150368770466037219352) (lf 128104984289445) (lf 128104984289445)) (node (lf 70922862534689) (lf 9371909865326282195008) (lf 70922862534689) (lf 70922862534689)) (node (lf 1908913) (lf 1044956070164627482) (lf 1908913) (lf 1908913))) (node (node (lf 10403094675) (lf 954849991749959710) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 9150422815860589019164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098997070630109332) (lf 130853897093152) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641107641) (lf 1062946280088928292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878684850651272) (lf 1116988374428614702) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 974871) (lf 783718700582027304) (lf 974871) (lf 974871)) (node (lf 138553297944732) (lf 8781442887394336833544) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 1044956071641022512) (lf 3219847) (lf 3219847))) (node (node (lf 10625756950164884652056) (lf 139651063988296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 9150422825756193669166) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 972858889278324756) (lf 1908841) (lf 1908841)) (lf 3506485))) (node (node (node (lf 90169886703749) (lf 878304192119652376) (lf 90169886703749) (lf 90169886703749)) (node (lf 1342104577746755618) (lf 954846689523990552) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1859779) (lf 138546787385416) (lf 1859779) (lf 1859779)) (node (lf 2056439) (lf 120957687906336) (lf 2056439) (lf 2056439))) (node (node (lf 99516339658901) (lf 864783496760524840) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 963856088607408156) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 16577511494) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114816731) (lf 129757137371172) (lf 17114816731) (lf 17114816731))) (node (node (lf 18143888236565) (lf 1116999922052169780) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361316282518) (lf 9298023796645367906344) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139652943790238) (lf 84671925010446) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260685) (lf 14765572166) (lf 3260685) (lf 3260685))) (node (node (lf 55528894308389) (lf 126453166162016) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 9298276001523035996206) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835915945) (lf 108861583835156) (lf 136904835915945) (lf 136904835915945)) (lf 3211591))) (node (node (node (lf 1122313) (lf 756690508633669660) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 9372080980121890029592) (lf 4094009387) (lf 4094009387)) (node (lf 1477229061188665352) (lf 1117010363385905238) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 8389566517) (lf 14496235552) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 1135014319756378152) (lf 5838725143) (lf 5838725143)) (node (lf 1581233) (lf 756691603649003550) (lf 1581233) (lf 1581233)) (node (lf 53332287332377) (lf 2023552) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664395965) (lf 108863060230186) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120958896808084) (lf 1135009370007896122) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953526441) (lf 9298185926231953539112) (lf 12953526441) (lf 12953526441)) (node (lf 1603345245998456930) (lf 1062942980077600782) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3490073) (lf 1802368) (lf 3490073) (lf 3490073))) (node (node (lf 8412526037914533249156) (lf 1117019164512288870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084401006900703232156) (lf 9372062981116543303732) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906726117) (lf 846761396367786010) (lf 15906726117) (lf 15906726117)) (lf 3277151))) (node (node (node (lf 147337511141380) (lf 107212853477404) (lf 147337511141380) (lf 147337511141380)) (node (lf 1433647) (lf 9371702679952213475356) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 806237801317482510) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 15839494176) (lf 1040503) (lf 1040503))) (node (node (lf 84628054144109948558278664) (lf 1116999921515298860) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916265447589) (lf 9150449838557864919070) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 990873291008933896) (lf 14967087323) (lf 14967087323)) (node (lf 1148555360443678942) (lf 7969840213335401267248) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 999886538786652302) (lf 1135014321366990912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911211163) (lf 864785692898099244) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 8191327224318187470862) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 1044956074325377112) (lf 3522857) (lf 3522857))) (node (node (lf 1384489) (lf 702645111196188696) (lf 1384489) (lf 1384489)) (node (lf 12953575611) (lf 954868679756546112) (lf 12953575611) (lf 12953575611)) (node (lf 16040943791) (lf 103364428267546) (lf 16040943791) (lf 16040943791)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p27593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad4191832506820da41ae87030e020e2c41a88b70a4a181430088bb03360b8c45988d507da1a040f584ab119613b429c88c7112202b406d810106423eec3ab44ab8d02131406e83210f4e1cac3eb84ab0886230a7dfc8cd0d0a01ec03c8023003213141b186a50c6e18f432886690cce19ac33688d111ba231c45b870b05c6238420287030e020e2c29286050c0222ec46a81fd0d621a042a8833f01b212cc46584711f7e3e9a80ec75b10221eda80dc6670d49406620286b5202f3404381501586a2085c082875d8ef620143ae47f99f1a1cb43fc5013935e26fc22189889a0311ac03c8077004a008c00c80110a7a293c0be4cfb8cee0c4a678c07900ee33c4680816d19f540460548da8a01f13c429e500b82fa14f2768c1fd067d3a860a08da08157187c0554e978e561d7a688c0751a21355629c81869a9f270c23589791fca1c643438d4e9a9325e4153868b13863f9438c871313d21ad433786ff1a9214e42118193115134460318d109a9f27a435a86ff0e02104429e4d4d85da1a1c360864e9a930e3403d807920021b9435a896305ae0e444824d1f865a193a68bcd17037a06ec49b4d1791ee06fc4744d1392e206f44764cf785d60c3a189c2eb062533ce03d80771a9238fc1458e808157402c03b80ab0efb017c04c46a180ee0262231c07b004600440ef81dd07b209e21b8c84b10ae1c6442040ab8c2618642cf807b0046004468b83710d42170434e8d4d04f209dc0dc81df07960f641eb83050156084e45f88dd0e322332055c46b003200442628d4f03ce02ac03a84f10a3e33cc15682130efa1cac3e3846313321c644c44cf380323fa44b2897512d6110c79f40ab80323fa467b8cf3055a25944ba844312d613b427880aa99e701ec03b8cf31a260a2c68f40ab88d614840558969055a3472055cd1d055a21c442080ab19f9353e48689230e32245a6a6c01100323fa401181dd1a9a2444459891d123623940de8d1100ea13c448a84431d513536008802303ba353c45783e504c635326a7c011004607742358d4f055a0aa447688f71a9a06fc47482eb061e0f3c18983cd0a3e3e946934d4d80f601dc6aa8d4d05123a5a6aac281050635526a7c0110046077403d807707ca23dc768900f1a9e0a2c750500f87ca06fc47482eb062634647d2c01900221186087807487cb01ec1f243719a2e18642cf807b11b227744ca85c9123e079c23088fd05520dc41f2ce9f04ba3b421b8c8d9123e23f415481e700f601e401180110372076410982eb0eea1cbc3c487ab06e20f9411b895b070640047d183ff13d227b4386897887cb01ec768437191fa247c182837111120f6c1e083cd13d2256c4bc86b11f510dc61c682eb11fa247c09e837113d20f944bc83b712b63e461fa8db1846e346e358837385ca0dca1f2c9e900f210541f7870d07ca27b43608fa486e30e3448f807b079e0f0c4bc8f9112b60b9411b8371028636c2230c07b098a09e413b838d0372075449e82e3068a08543bb877d0e4a1cac3cc87c705f20bdc230865f0cca110c4f489a7136a0f7427788890152214a68bc6190b7616d448f8d1b1a2e270a68dc9d111b2008c00881dd11fa06f41548e9e9a2f01ec011801104f209dc0ef83cb07b225e438c89e899ef01ec03b8cf71a2e0a0468d500b8c26402a806c1bd0421402e03d807705960a7a3e8c8290fa10a8635a8700853f0a7c19982a0a0131744803c07b035a093208dc36501ce046a802c1ab03f91d563ff8754893f11cc24f50038a0a04d2186c2eb06191bb637686370dd1400617686bb07113ffe34580e708e612f27f1c6850cd23f8a7fec2ed07053fde3428ff68dd719c43754ffb87de10ac1908a4d9f761eca2bbc685149910e634481f50ab6165a08fc5770c7215f208bc11f0652045a21ac439064a10d27fccb41166e1c3c59e4ff786ce19ac3544ff58cea15ca7f9c36504613fc6258844e9fdf0ccc2184fed8d0612aa7f5c3630d553fa621d84509fcf1a141b386aa9fcb27b44e1871312f12fa61f783f507fa2fa2251c68b0bfa11bc23b85330d7e12f419a87028937126c31d84a2846707cc2cd422d845a0c9c1194fe386ce1aa2527c0e301c214f4235802c8997132c5278a53098e29527f0c3690d5529361b486a88997292c52884cb1499292e26884dd14953f7e2d385b311a93f760fc85530b2d3f6e33486a29fb3230c2d4899091f323e42d488ae9faf1cec40d878e9f8f116c7e3478390321e0238fc71f0f0608ea7eac1630f0b012c04147238e461e127e9c5070c9d3f4640d87829f9f010c0424fcd80963f2e14480849f5b3eb43c14fc98a1611ba7e3c04500d13f16141823a9f87199c3534fc186c210da7dfc6330fa6208440347bd90321ef27dec3210f2e3eee41487a29f731e0440c87389f6f012c0424fb58e723ece40c87449f6320643b04faf8ec63eb640d87469f570c6418d84268fcf1fa43f34fa987da0b9411b839106e53e9e23884a8817b02d405e802c9f4b1a1c205838b0e0208d42f8828c9f47102c36083869f430d9407384ef097e046c02984509f3f0fc40c9842a9f3b0d8408e4f9b83f216727ccc1f30b2d3e5e25d84c301ce13f27cac34305c607041d182f89f27039c25e4c618d021a0c6304f9187da0fbc5cf4f8f86860e3c2124f8d8aa2160a7c5c1c5039a00b2349c67d0d25) (q (ReplayFast.packedGroup 6 0x232e3428669122a0c9c35247f98d0a19b41ae86a4830f008c179801101561a140c386a50cd2077c33586670ca218f431b8213068a0b8c18d868300f601e4465891d11aa26ac4d1870b037e26b4202838b0e0225342f886010736269417c81e90b4a1fe43d048d58156084c18d8685030e1a9433486670cd6008c179801103be2474465846b0a3618dc252802111aa275438589d9080a1c0c68080d3109e31cc68b893385aa10da46ac46b0a36129434281bf11b223544cc870b133a101480b48d5837e0bcc010801101a631cc46a84050e023af42d288518c022142465c8cb123b26f40df88d91311232e465871913aa06fc4cc88d98b623ac2424c8490201232e235851b12e206fc75648bb81ba11c433280ad02061d6439287cb090921262be8758908b0c9c19287010c8a165a0c3c36906c60c9c192832305e60c6c34184a50d0a084c05580250046006400884c500ea113c42280dd1092018c44b818712ea24540ef88cb12e1061e0318019004a113c1948327064a11ac03c8077117614ec0c388d9122a26fc38989e4922b154c2cc48d985e6008c00881df11b216c44ec87131379236603c807719f2341c69b8d0f02da06fc45248cb837e325245dc327064a0c8c1a282e300f601e444f89bf03361c6408289e10eae1ad4397838b0e021e8c4ab860507da24740f38320913f18042cd48978b56110c6994849868a0b8c03d807912ca262438c8713033626644ce86b507161c044a586010c0a0fb41c78991122207a41568321149a108a422c4a500320094227807b00f221041b8884b108a1c4c42d86b507161c0441e86010c0a214441c85ab08860ab478a8ef1046e0b5c41b475b8f6a15f6410879889571b04381431f8e5e1e8c190431b81561a143ad86a509560c7418d835d06d20d8c1a08325042600640088075063e13b4499896b109226bc4c388cb0e321c4c0cd8063071e26e44dd86b50e021814300891513660ab42d58423042e1edc4088778863f1a14352835d06d2008400880d3063e24d44d0884b0afa262218fc6850d4a0da427b835d06c60ca4192807900ee261418f892d10761c4c06d89451aaa225a18fc01100421a14352835d06d2034c1b1831f12d221044b2857d815a22ea18fc01100421a14352835d06d2034c18f831d06360ca4192807900ee1c4c46c80db0afa227c6aa89ac91b31c4c1b48341064a0c8c342807b00f22364422885b0b561ad41c587010e0620f42f88605095a14e441c864f10660e3c156854f0326108c2c187b3114f20a43f8457d81b602b42be88bb133915f635a87010e0614e444e857d0c02229a4c2c0210022034c235807900ee0dc428d80db108e26140568c8d12fa22ac38981870a7227c2646c719191e25924c2c9ab0e3225a2423c9410e3224b23adc213015611ac00c80110cd2199c335866d0eb624cc49b84f100ea24c428d883b00c616c469a475b804619b4008866903be19ac3338213015611ac01080190eb613c403a851b01a6323442389a3130a06fc0318c958b62343a646cc8d037e213c4c680ad191f018c67f4c8d98e6213c42285b11d7931ce0568dac929f018c4cc48d590b61c2c42b48c38046006438087030c0a18042598ed08eb7008c33680110cd2077c33586670c6e1a1410980ab08d626c44dc81bf135e146c38c870b12d626ec75e84050b4a1c0430089b289571a1410984c5064a0d041b18369118612ac276898712d6212446589af00c60fb41c787190e26066c4dc89bb020a1ad43ad87010e4e18143db88d5122912ae10988c306d20d8c1a0832506461a1403d8079098a12ac4238969130a268403187190e26066c4d589ad020a1ad43ad838b0e021c9c4a686050f6e0fb41c7891311ab0ab421148c386ba0da41b18341064a0c8c342807b00f2131441d892d126224d403187190e26066c4a08945020a1ad43ab838b0e021cbc49486050c021e8c17283ed121224e40f385ed8d020c82255c02100220d741b480d3042602ac011801909561a0446c80ad192a01d46398209041e323464782d703b112ae0558213118617b446c80ad004200441ae836901a61a7c1b18023003201d4255896500c6340c2d889710aa6231e2bc85730bd20762255c01100320da403a80ab0426230c2f688d9015a1994010835d01a60d041948327064a1a1403c8077004a131425586450b32165c7f88187118e180446a48c79312231c45148d58e321c4c4a786bb13e112ae192832300f601e41c580ab042617b446c80ad0cca0d041938077098a23544a789510956079c48b86030549253e17187130336258c080838f0ebe0bec395879e91ab0c9434288d491b30da41b183250d0a2104428884b06e21c4c42d86b511ab180438048cb864a0c8c03d8079129e0e2c36086bb13761c344dc48c780c633c2461c02100220d741b480d3003217b442880ad00ea264445dc06319f917b6010801106ba0da40698363064a0c8c03d807903d217b425588bb107a0dc435d838a917702b41b48325064601ec03c8019002201d42be898912961c4c1c586c1133917b61b483630032004442080ad00ea25942bec0630b56340a255c66505c60da434f836306820fb41c783210f461cbc3cb82fb05f202b40dc81bb037e20dc42783710bda15f2109c0ab00f601e426288d90d0a23347df88bf04261c4c33388e10d4a) (ReplayFast.packedGroup 6 0x1c9c41186d086df270c429893d08d601e401180210022269c069851b015a055c1ea83dd12f223f40ec819b0376365a055ca4d193211ac03c836f0156055c498c4930a3502ae526836f030e0c6c49e89e9042602ac2358023002224c447e81d90376270c28d870b0e32124427789ed12f2265420289dd1a0238d42a38ec2926332641e8818712620dbe1098187063624f45268c99068a0b8c03c80770a32270c4d3866506de0e341ea83c907ba25e47f2895b11fa0fb40dd82af05f21e6439287b50846064c45480e3136b10440be436f830e0c6c49e807b00f240044ad836f071e0e5c4bc88fd11ab0b5421a436f830e01e403d900112b63264109831b127a29340ab810f014e14644d38665068a0b8c0558077098a0bec3cc879f0e4a1cac3da87cd090a11c44da899518e619bc46a8ed91c0a02641b7861d0c2e0b7c6a44c99949a0c6c64c8ca98042004424980d49933061c444807900ee32644e18197031a066442988a912f2038c0c1c40302f905fe0bf8335030532660c38889193236724eec5ab0b6227744e888c78aa6231a64cc079192b050c6f04a4d830e01e4526815911121e964a681470f49293664a8187063624f410980ab00f2008c0088495132a3e946548a4d02b6030464c83dd10a6198c47e81d900c627440dd88d51a1d29361098187063632544ca8ca9127a02ac235807b00f201dc01280210032004444480cd09de04244e189b5089e29346788cf30a7627b4800817f0a4e256c4548399031a395a526c4ef136a25e46a78fe50c0a180435a891f13ba0ab45264cf3936a270c49e846b00f201dc011801107a623f40ec81bb19e214ec4f6817f0a4e22a40c68e3299e31a1c80c4ca9927a008400889e90cbe326406684ef0222270c385871913da25e434384050866340421b870305aa1b041f34c99814e0d14171807900ee13140ad80c1071a214c17d80630f321c943ac810301b2037406d89b5115205f442384031fc932560c3831b127a269c3328213068a0b8c055807900420044262899518e632644f48c950b5627743448553118e18dc31e8ca902b2056c05380d302220e3417d879f0e561f3467889c30e161c644f68979080a230a678c9b5197711c42434ca9934e24f4010801111120354057894c918f008c00888c6992b004449e89a70cca0b8c03c8021192a029c06a815b071a0bec3cf872b0f9a13142444c998156084c0c3831b132a323c6394c9580f2056444480af1d42364a647c66f0bce15cc646c6450dc531ce49e8023002227440ef88d9837e2362526c671132a1b8c22185ab0c223c52423c411108d26ce16b8276935b19cc37349878e5a1ee218dc187063626524a6c0791d4236423d2c0791b42050c6f2431b830e0c6c10980ab08d61e94429835b130e3e944e1894b111214744a685b113a219dc46a89e90e321c2c4bc89ed13570b7c4ccc405086d261e0c380ab04260c6c3d2885300ee261c05f8099111226444cc49a59c3e050473e499993860b7c165861712f2247c0cc8cf2932311ac28e498786b60044175846b0046252c44489870ce60c4c18883d903ba235428e894c930f2224235898580f214844abce0d0286370a4a6c0791bae050c70f494b88d601e40ac815707b6146a498c979123b27a448ac719138523562d589dd0bce225e2a985728f4b03cc27e45ed87fe0e0a18dc67905d6061c10984c513860c6c4da868b09de11cc4ca885300c617b44bc8fe50e32066c4f486b50c9e1e942078411123e22a40f382ad01b640542d585b113ba154c4e847a580c61a2c42387011152180430280db13ba247c0f485ab055a40522f6c213030e0c6c4da84ef10a60d444ca80630d16270c17580ab098a0d5c22a89e90e1627b420288c30d82256c42388a901b6064408287570e5e1e8c2f687050c0218144ee891f0d021e922f6c6c112b6211c45483f705ca191434584b109661be42ca833f13ba07942f6484780f201dc0778d5488ab0d5c33c82eb00460044423431b830e270c175846b00f601e4252831b066e18fc343838b0a7627b47f2895b0e16149c4f48ca919320f3c1b68cba8637061c4e1867905d6084c055802300220c6c1ab845513da1c2c4f48847879e0c3c18884930dda179c2f581dc88ab1a0c03d8077080a115442980dd112e1c04360895b0f4a247c164829e8f4b0b941a8835703ce0fd419087a50e4a1eb44238432912f214c20289c308d601ec302891f112e0f3c1e583cd076e23f4444851f12b608dc0cb8e3e912f0d5c16f8430908f0fd41c683cf079627a46d888fc88ab10141ab84a50cf20bac03d80250032031c6808311132a113c38283cb076e180430288fd12b6277448f8237088616ac778431b894a270c33c82eb00f6009400c89791fca353c38c86010c0a27a44ee8455123e1ad418d884710a6031c188899507b20f0c22185ab11fa256c11b8ef0908f129407984fa86371294235807900ee0c941948914830f084c055802500320044342831b094a061c3fc884709e619ac2278931107601d4352893500c60c9c1b18897125a24e4389859b0c022512423c0ab0ff2061c18d84a50d0a084c235807900ee24d446a86690d4a0c941948363125a211c38989450d6a2456805870291ab129446a47d58faa1fde40287f691ab1fe449b868508d613dc49883690b621a94333851b1eb1))) (q (q (ReplayFast.packedGroup 6 0x108c4f0c9810e36272a211c0ab051a0dbc0c384c50d6a153c466884b12da108c2cf85af191e26f2211c2af06a619f449c89350ce61b9c371838d07860f6c2f3895110fa26f41f681950caa108c34c89dd8f6e2536408880e92730e8c4d3454f81560dbc35a825500f601e4262871b117e153c4968909134e0e341cb9001128d2426343859f0b5216bc4ba8971116f18042a9859706661c022a7c3530d6a1a1c33e846b098a0bac33986e30bce344c4b885af0caa1a6440687250fda15842a785510c9e25d430087010dfe1e2e20884ad0a790a360c380ab098a0a3442d88b70e2a242442d88351246101434389dd06a6362c1c689410f160b8c32c81bb134e223417c85a907761e5c4f0895f0e5e180411b83f50f561c043568372916f02ac14689dd098a362c1c68939128222dc4d3493990b624261ab89aa916f16cc4c4488581ba036c4d788471145216e42889cb0e12271a428c7150e1e27c241ac07b00ee0b2469b47f585be10da3c5c13d13ba362c1c682550046008400881d9019a25041f3878b10a20ffc34386c10e010a3626280ab030e362c1c682550046008400883d5079e0ef40ec80cd106a1e2c34384050d6a0a34380886d10a224a23c5c011004203343c487f50e1e212c3c589348feb216c4a2878b815206ec6d6478990fa1c3c447428d802200840668687080a1ad4380828d134e21442d4860111090a362f883530cfa18043028939121216a40f482a9046e0fd414687890f161cbc393880b0fea1a64312858290a306ec4d385a91b5a02a44284835802200840c38d8b07aa0f3c066883510be22dc054894c873b09540118011111e27c41ce86ed0bce07744ec81bd1d49252e33786e6830f02ac346846b004200440c3851d0a3613e44a5815501a619cc6808cff1b170b7c21a4cff84aa008c0088d491b161c6c45f884113021ad442386e51136179c0c881dd1a2633fa6c5cd4904aa008c00888cd109625b44e586b5108e1b9445185e7031e07744de81bd19fd3406235851b0ce6362c6a4827b11ea34044e54d8b886a0d5c2198405149a0b4c47a4a4d8e1e0b54482494b8156061c235851b0a3a01e44a5877902ad09ee03d802300221c6c18d88ed0ce619bc36d81df04f51de61ea83dd0ef1252e055868d030e13e4235851b0a3a01e4011801104aa055c4a5838d07aa1b840ec8d49149a1c6c4968969117e21044c081bb015a211c6cb8d898322226a526c255004600440ec84c51499355674b8814862b0bac18a4d4f872e269a0c3c0ab098a122c2498491030d3526387871112d9293652688cc9a6f181414f45ed80f601e417685ec9a6701e46d481431bd1343e10b86990ef620144094d0380f618544824cf385d60d5c188431b9a1e0c6a30ac5eb04f1084e2f481de830f11ac03d8079030e055c28f9001042618546798d0f086a34cc69b8d0305aa218a69bc2d5106d34ce16a88e899e701e40ab8935109621f44a880a9073233cc0a08d8a8c2b01e403d900102ae01dc1758311064a0ca41ab817d1a1e212c43e895112da228c0ca83930c29343e387871b130223b4680c6b50bd61b92109c07900f611ac0ab851f200201dc011801104aa084c175831506220774192832906ae05f4680870f0e36260435a8d078bce1b92680c079109621f44a8896d11460ea40ca86158246377a109c25500f201ec23581570a3e4004011801103b2084c4668935109621f40dd83af2021084e12a80230022076403c807b2002055c387871b0c2a084c680892d108221c4681c197015233ca109c6b50daa25141d782129a0310d430e86e4875f0ebc1cb886c99ff01ec716825f1c5533e634384050e0133ce03c8d89028a366a30ac07902ae20d442f88b7032e0ebc0548d9a830f01ec0118011030e146436c86e10c2a20d4466885f0e36065c45f83cf07a622dc45781d90152365c12e8d988c2b185441d8cf3126a212c47a887d01520f4c4b681951b3933ce1a9870f0e3632641e98863106e23a40cb80a91b3932661c6807900ee24b44768981108221c41718659078e02a40cb894705f636243cc81230e4a226c3ac841102fa0364080483b879e0f643bcc8ed0e3623d230ac353071a11b4012802304aa20ec17583cf07863264425895112da21f4388819507da0abc4e584230d0e1edc32787270ef233cc18983e5064a1c043008615023e1572679c353004600440dc81dd0aa626fc2d481e904213266175825500f2008c008870f0e362604420894710e21a1c0cb864f19320c4c0ee85670aa625d42d48da50286379a64cc68700f601e403b832506521c040be860511362434639c123046e377241dc255071a008c00881d9149a1c6c109892d077a20ea526c935134e167c2d7811f137920ee03d870f042620ec4948869128a065c34384050e02181448482371c89084e0dd89a70b3e16bc08f8881109e065c0548d96830f0e34235851f06de0f4410989dd079a061a4eec8cd0e2a23720c3c941030e269a4a0c9350e2a25024d3c3530cfa0b8c32c81bb132b1a6417c88c78afa20321b7c31b138e1c5c4b6431b8e2a1c6c4be421391ea1c5448041878b3e16a42d781870e2a26f446389be830f275446389e0815701e41098187063624f41718345149a326405589c306de124c28c815713d20e3432f871912f20f441dd88fd12b606ec35882f90f36) (ReplayFast.packedGroup 6 0xe7437386a1892613f2312c95b128e1c6c4a841878206061c1d7c68506ce199c1d7418780f201ec80081030046004418786b505c2061c16282d10c4a078439287290e36254449a89bd11ea1a8448b47298022008c0f0807b128e24b4486897111da08dc0e083971d211c96008802303c201ec4ad893d123e25e44e888fd0d4308dc1c781c11d2118963378d068c2b01ec30a431b88d600840088624830f040c18782e1030e11ac01080110636189628e80d50f4a115643e88710e36222218dc1870d4201e4010801102ae043c069430f82060c3c13dc9411fc9061e03c81870a32056a0c3c67100f201ec8008103004600440c3831b0d6a1b9c3728ca908aa256c49e88890732179c2f589d104f623f222ac68708a90c6e081831b1fca153e342845586ce0eba18dc10306be0c6c34283af8b8e1a9218dc35f08d601e44e1895b127a22244f6839905b610c420188a90a7e14ac0918e02830f19c40818187061f0b6c21a42e186be101416c8430830f250435a86e71952061c15fc9350e3624b20c3c9410d6a1b9403c807b2002008c00882bf12a221f44b6838f0bce17ac0f089bd030e23d215fc07900f6400401180110e360c6c4388255075e179c4b8827b83c2061e0e08d32820701ec03c84c5015619f4081885b057e1c6c1708187128222fc35a8353061e40044a3839d125a196434c880d0e4a1e6413d887108aa0e6433889a7063509ee32c871b00f201ec800894705ca22fc1a9815702b6029c13d81bb05f911564b4892d08d6008400888710a3a03541cc80af1b790e7623582eb0ce60d6c18886e7017e031c28e430f90b602ac0c389410d6a1a1c15f871b117e0b84081846b004a008c00c8011061e24b4175867306b60f6c41d83d910e2153c28e848b092613bc327831312d6113c4b281dd0ace154c4ba84431b9e051c737430f871a0d4c33e807b098a0b8c32c89a70d3223b440685eb0e4a1e6417c81b91365061e17080ab057e1c3c42d86c9020611ac03d8079098a0c3c4708187120211541e780bf200210d428e8963073a29320c3c70f11c2061c4a2838d07a62412170c0ab057e1c6c387885b0206167c170830f11c216a42d789e513b2154c33785e70ae50c3e1b08405061e0f54219430f86c211ac3438cf1080a1ad427788470e0210dc3d0851d0c221b8a0c3c07b00f240040c342e1928222fc35a8908830f1c3c03d802300220d8421a8433080a1004470894512c629344938187072e06ec11b81d91d210afe42d80ab0046004426288cd057e0b84394859f0b5216bc4df89bd0aa619bc2f3857503b20f4c0c342e18156040c42d88cd057e18941b0846b004600441758673120211541e780bf086a0c3c28e82e111f20772394c8cd126a1ca42f6818712a2353c47a4729871a0f4c4d388f48c4b0d842628405086626241c683d3079e16cc47a89a712690afe05588cd06a6216c081867d00f613144a0896d0d0e1ad447488b7057e189434c88130e521dec10881b90fe224d449c88f50bd626ca3f8c1b908d60bac339835b13c20c3c05f80c7107614740de86e30bce26f2312c3530cfa189432886550cae19644de89a1126a179c27782eb06b6031c4f086e30372122c108864f0eea154c39789bf20261fc42c242bf855a0abc48b82bf11e922de343859f0b5216bc4df88b713792786339831291d301ec03b81e503d2079c4df88e9122d25066a489e085c3095452682e090b7040c055836f1282216a461c87d0e2a22323d0c68708d618dc31e8703118614f2374c40b0dd11cb639687a093730b8c17d49ab8d0e1ad437f494f80ee0b7c04c47cb90421f2a4a0c361135524164d3890492030bac1e783570ce60c4247cc5e70dd923ce414880a91d3180420782a4910b0d4c33e8d0e90a320143bd42bf80f601dc15f8d36906f01ec03b82c7106b10dc193829a8dd301ec03c82ed0d820e2a211c07501310a361ab8430830f01ec16a827900f6008c00882d50bd2077c13a4103815601ec0118011030e0a3408188cd109623d41a982e1110a108c1b78405106a0b5448b81e70dd209e413a84310bd20d5c0ef46e9938e194c1b7867d071a0f2c1e883b9128221f44a882e301520fd47de82fa884723d4170884b119a008c01080110d6a17ac37486e310761de4337893510fa03340ef89bd015206fc6d642e190b6272c1708d4882070a340c380ab0e2a1c3c211883702062934428890507a6340a41bc8dd115e0b861e985eb0dd9040e211840501561c5414681870cfa01ec03c84c506a620dc4808857106a248c0f388e9129e0b8408187570e5e1e8c19083f512be0bb41dc8382820701e40828103032e029c0ac888c85c301ec03c82e105c60b944a0895f07960e0a474c0dd01b626e442388aa906f108c20286870d6a1c04146818701561a3401180210022180447984f90ce2115437386e30ef20f4c2f3860d019a218c41b88f903b223a468b80a91b5d23ce21184050d0e1ad43808601051a061c0558847191e23cc338860f0dc5323e202868705d60d5c46148f380f2008c010801101a6323c376815d0bd6179c30688f310c623e40ec88e91a2e02bc6d74c8f80f21de41de83d311e6218c475889311d202bc0918d90884702ac38d870f051a061c0108011098a0dbc47688bf130217ac1a986b50dd20f7441d80cd19310a36055828d1a92)) (q (ReplayFast.packedGroup 6 0x209a484c07900ee24246fd81631ac9242603c807702ca05ac69e48b7882a0dbc03b89c71386026438686850cd6272c08586a706d222da482c36f12f1237634283670d4922de00880190cd61a9c1b38074912305b4092488d866a10da41bc917046e23d2417c27b0d4e1a942e38102902310d41e883bb1126226411b8895080220da3f5c403086e0ca40be47c1800604923dcc40d05360ce40be47a58f8220243a4454d8106001c092410b8dde01ec03b87a50206042c6b38ed30f721534793828b0bf220043f0874d010d1ee603c87a50206042c6fe80771ace058c408454d8f4a040c085860f1e49042e3d28103098a01e4008801900ee15343dc82ad013201d4466810b032626d444847b9901e01e4008801900ee026403a89170216064c4da88948a9b203c41786e90f5e22dc48588b305ca0e54358834b084e1ecc3dc88290f761eac3f58375101e01e403b888d11ba22540bf85250a9923760b6854d8a9a245a446c0771a9520be46e82ad124520463d281031ca1203e03d80771a6d1e96343846b00f200440108077101e171c1b387f90d4a19ac408809900e6146c27b80d3108e1e940ac8857105d20464468e6a8f3720443cd488d901e171c34383670d4a19ac3fc846b00f2004401080770a36026403980d30f4a0564446871910f9238605689b8901f203c4f4891511c123ae41487aa91c3225c03b807b061e247c45bc07b00ee352c72382811ca1225e03b809900e6270c0cd8852901f01dc03d830f082a1ba4262809900e60dbc27d8847101e215c4258869832620ca42bc18f0336228a424c9c70336215a407c7af00f601dc6a58e471ca2203c1408922901f0d3c33e807b0ca61a5c40788110f6e109c1c68395074e0eac49488eb039609d23d7c3ed07de242a3c5c07b00f20f0c80047278f360dcc39387ae8ef71a1c2de860104651de60f98598857f100415f475f8ce21282397c33502291ca66ce81411b1918960a08d948c1b231c4dc43df8d0a0d9c80d431b815221244dc42bf83de0b0414d41cf8d0a171435241878d0a406a0b7c1870206008c008860d02de0d7c16d83d3079e073c15f8620839f061c0b783cf07a6040c16d835f0c1a008c00881cf057f179c0f0877b0455073e081816f05b618340c383cf07a60d7c2368023002210dc1998405080208ac30581e10cde225a0b7c75f0c1a040c1d7818708da01ec03b80250046006413d86870d6a0c3c374862502de0c941968333066a10443c58869057e1bf43bc83df063617ac16882770ce21b8c11881cf1fd21ca42ae872e8ef30afc08181870ebe01dc03d83af04f60c3c374862502de10443c5833507ba241215fc4c50206061c3af860d00ee01ec1d7827b061e1ba4312816f066610443c5886905ca0e3445b83df0ef20afc2f382dd0c4122de2f582d10c4121a6343846b0c02227c4d584b10a791e2e1ed883b0f1601ec03c886912da243444d8237031a048c6ee486980f601e438d88a3122e062c639416f91c2008c012846b08da040c0c3860d075e09ec35a86870e02180438188690a7a12b445b84b30a4a1ba4312875f1a9201ec03b84c5120a09542f583dd04ee0c6c0e784ef0132017c484871b137a212c45189bf031e16840b7490980220084066896d125a0d2464c48b78d6a1a1c1758673116e193c2f3855c920b040c1d7827b0c021ba431282e50d6a1d7c0c3838d098a0f7c3bc82bf0cde179c371851902aa13f447cc36500e60452470c2dd020522de35a868705d619cc327855d03a6047a15fc8b70e3625c449682bf12e922de49a89bd137e0afe32c81c10b420afa434c103075e09ec03c8077108e21a23c5c87d0e3621c23afc103075e01e403b875f04f61ba4312878b1152211c208886982fa1fc607184fa8f17040c1d789c30ebe25e40c9807700f609ec187891f0d6a1a1c306818708da01e401280230f1623f42f583d907ba0b4413b8621063622240e786010ce2048c2ae86e3192e1e86245864e8f1701ec155823705ba38e23b3c66f0bce1b8a3afc103075e061c1af82db077a0f4c1ea895b11fa222439589ed138611ac03d84370806100429f88a9123e14ac0c682371c811cae16d835f1331183608183af030e0084008860d0ce21b7c33984fd0e560f5406a87670f4a1d7a3b3c2db06ca2662395c61302060ebc306867104f618d427e83650ce6061c36f86370b8601e401180110e020ccc18d83dd02b2078408782dd04510afe15f87258cfa0d244ca460d804a11b401181030b8616f42ae83af0c1a0cac1af872504f5183608183af0c1a0cdc343827b05b610da306c1030b860ebc0c3802300221834395827b05b60f4c1ea81e10ebe1d9c3c4c2290ef70ccc21b476787aa0b6c2e18011004a00642de8fe908da008c2ae83af08d6008421b832d066a100c29f872f0e521e9424680d48e5311ac394475f8f122222397c64f09861b6427d84f5021e1282395c02508da008c08185c30b7a1574392c6130e4905be1fb867d06aa036c08287570ebe1cbc3958767102a05bc34c81230cb221a2392c6b50e021c9468f460d804a11b401181030b8616f42ae83af030e11ac17583cf07b609ec35a864f0e4a1834371872989161472392c6b508d626ac3c58700861f103c30281ef0549061e0818187061e0e762e387f8861f040c0c382eb06b219cc188830f0d6a) (ReplayFast.packedGroup 6 0x3e6a2cec6890b39165634485949367198c7ca49a78d123e622cbc6890b2d166e344859a88a710ec229444f8876113a2aec43f0ab906de17781b6916f1a2c7c944bb8d1612ea261c68b098512f634584bc89831a2c260484780f622da321c643108d26862778ffe932b09b480445c58b8a3f8a3ffc67d18c11f7e3ff87de92f3140c4bc4989807606b401648018fc220024c0c6f10bf1013e0278051067d212e03d884a92d7011442041e3808a25aa0edc1e3002a076a4bec171067d25e6280864e8f530c843dd87a88ec7206c3b148b78bb222da4bace5502823802399c7330e77206c39d496d887a11ba4b5c0fd08b2019a403c02f100d25a61768fa292cb13fc28e488580f622124b1c6bf0e05251e7eb82b8928b2da45ab870f16d925067eb82b4927b0a4c19f438785da10241c34939829605146f2493585da0e1a25fc68b097d233632788cd087e11ba3b0c761016620643a84807841e3f1a319c8070c6524a604f80d4924f00740ee48c3852e175c46149238a8a03f40cf491d803e11ba404c53b0d1603bc25f475390121d4a3f2c94d0fc924262ac85550b91241621f85d908dd23ce0ce876110321da2474c4ff0a3d1dc63d88770919b17542e9864e9187094c00e808e917700a423748b7836a094a455c6bb0709226e21f864e9133175c23748978a8a03f40d24893835a0762447c361085d0c0e18180d28e871ec43a1476d8ffe1db23c0c78110321e32442c5d704a600ac237486989fe14fa42dc2970bae401a42bc079013e400a425c5d704a5212634586870a75211e197864d0b2d210601780688ecb1ffc3b2483b835a09f241bc2f105de00b23cac7e10f2920ce2e8846e905307a47c6482786ca0472408c4690a791ee62fe846e8f5f03ac25e44ab8d0e102c25547038d0e1c0a3d5c2eb017e0d6c18847a380f201ec1c1c2ed07051e66041874580ce1d1440c873086df24141b7891c870710241c14183830622523bdc0690e6b202439a46ab918622221b8c6850d55085e0558e488307224c11b88988157060c055807900ee085c0bf890911463c440b785470a923c6217dc46b0a7e21a429d421780ee0264235801100321fac3bd853e830702ac10b879905f60dc442d818286e3085c055841506e211ac49488ab10d2249c29d479986e201ec03b829f1246085c04c80ab0022006417d888f03061dee4cc836106be01d210bc37100f201dc0bf821685f70dc449c89c681570dc405582fb12fa271c4f887131e211a3e479882685f702ac17d89151e2209ec0b784518d0a3f0a20fc07900f601dc3dc42fb9e2202ac235853f1212228c44d87131159085e48488aa81570dc40128011003201dc78880ab10ae211c04c844f00ea1dec4a2821710920ebc44b871b109626bc80988411e25085e00c8025089e25b44b5896512ea15242218f1281573c443778371042e1524055897d102205bc494889a81573c442a4854700f201dc0c98199083a1c6c04c807301563c6478b8eff125a0bec08c8155136a217217dc369122a22a210bcf11101e1ba43438371004a006403b89c712da254448b816f0d6a1ebc20f841d05ca0264039805f119a2624474882f138619f42d982170eea20a43d187ab06420364347888505f613542708119135e268419183250ce211cc32782a1097e163c228468f8c4619643478fa9126a20ec77f42fb814e16cc10b877710421e6444282fb09c224d406389a0905f0da47e143718d920dc4417883312da20dc3438f1102161c5c4e18fe10c323c3241bc82f106625b44e5870d1e2120ce4198370905f0dc4417883386c224f2417c3711e221c6438588110a921b24235889b120a24248078928902301e403b80e30fd605f4208898086e320cc4178811108e215c20283711e2210dc38a854906c624a44544833905e20444238857080a1ba4011801100f6212c4a888a3031221f421a8835086e0f441e6835f03b223d441b8935119a06ec7474811902220cc45b87eb12d922de03d8077105e2044208807902fa0ce414d88330dd225444d7884b06e21b241ca8195069a026443e805f10823b3477f883707ae3c4449a88b711762682420c4d7131120ce408883310821c6478848418fd62102419c811105e0dc4364819b1066249c44789398a923c42447c07b00ee223a493c9150d0e3c443f589050c261aaa419c07b00ee104403c817d06720a6c48a8999121920461b8846b00f614f442b8909114620cc450819709a621744088ecc905f24e4417488f9d9a358c1458f1a90d301e403b840301de05f2417c37108d601e403b885702fe245429d80ef0d16009400c8f1104f620bc355863b097e16ec22843718d9211ac03c8011004201dc4a0885702fe24541b8853b0d163c44417827b0cd619b428d80d3124e056443e870b111d215e434896d10ae212a434c94710d221024a3c19b1b110dc64a08011003201dc04c8075128a211c3648f1102160dc46c4896c928b13ec27b866b0a9d216e4cc8f1106be216a0c1c46b00f201dc29f81830a752506008801900ee026403a835f127b266449c41838966060a49cc46b1e221fac29f890911461c2c456492d804a008c008801901ce293a494c07900ee358c0b18df6906b01ec03b84011069249e03c81411bf10dd6172812306e9245603c807706520c940be47eb80f201dc3f5490b9052)))) (q (q (ReplayFast.packedGroup 6 0x294478082671d3d294613282631d4d20ae3f6882a948f135c5288a53148613445234a5389b2134c61e4a5189ae30dc52084e91871135e26b8c5f14a213945294c5f89d6139c62f44d7899e135426b8a5498af0ab40f38ffa98ab19647c74c5380b63fa2448c03d019920166d28faf1121132e265880518a6134c2668c5698a7315426f8c5e900b138c40284d918a540ee0278074a0733d1478688071a5940de27e84bca06b058429e503380b23fc244cc07b11313c561448f14a06307dc151840d205f103c29f502d86fe0e04380502b8d760e1a814c6f10a611d0e3a18802888b012c22250278ba20942180c6f11595043608683010199409609c9023804e0942810c09f203f0de409c501b83d2169410a501983b207742e087f88fa31c1437f83250c6e1a9a3acc6030eaf07e42cb44a981ba0d1c08087570eb21f442be84a90c4e26e280bc50b026d1ae623984ef097d1ade35b86b908dd40561b484f102391bce045818487fb0ff43795013801e00740f05011850608f2807c0530b11402e32c8698a0131abc37948e18cba0d341d388e0a007103c30282a09fff19cc35d893520020c94203899519ed3fae1f884269fcb1ee43804c4587b61eaa621c4dd0d2d2d260568100870f04ac1c34b4798862d2c5a485a1168d310e62285af0b52310a622cc490b4a31127f1c4ff08dd3f8635d82509fbf204429d84110e013f76428879c9e333c642fa4fdb88121eea7ecc4ff0a79019e0188066992f325c3984fc98566021c7e1cfb30f193efe00d80749f77142c0c24fb98bae37727d6c48d0c9d39be737846e9f3319dc7cc4d678bae359a7d3c6bb1269293622c8a4c9f47154c3274fa18a12176c2374f9b8f52205a7ccc1d519ed3b6607e8ed89f2f14bc252844e9f2b0a240434f9380a63c9a7c7c3490d29323e0b1804b013a323a7c6c51f0a3a19c435b864e9e4f10ec7f84f25813a0c0a78dc6c108161c0278cc40902713c5e022803108b6241467f80669e2b058c04385f71e2720043a64ef19c02021a76cc0431c3d3b4e07980749da319bc2ba4ec386b60c4275ec0270136077c17980b09d4b01cc0ef4ea1891e3662748c1ad04da077249ec28f12793a3e0bc817b067d39f60a8809f027129360f18045094e2932737c1390d860e1272bc4ff0a35394613f819d02c2023a723c1c900593906192818086070594092411182220c0a4bec05500ae0cfa0b9c17312f938e623884a9090a1f2c3e94e3588161b041c24c8f991e0492719c01d03bd38b60888109067d38ae017873303c527b614589ed1f5a021a70fc16b0a8a380e6f4819f1c031db43a54461807211826fec05d067d37ee0b18082816702740594de982d6020a6f2c09f1bbf00e4249810f019d11f6256847c9bbb01e47e44dd7836a1572033c0f700cd373e126825103de101c1514db1850202126d7c7550e7d36b62f385c89b5319b41ae86a69b4b05b40434d9b838e00b26ccc5cf0b9a193a6cbc0cd019e19e467b4d95813a050c4484d9383b207742b8831093db09740d489ec9b2325e432785cf08dd36262d68a7c9acf0a5c12940d7804e0772068c0d7002603426b2c5030a0a24d26a7c5710ad2353a2f2c5e508dd1436286864e92db1b6c36a897912da193a6a7c9790a3e147436a87a09a93050c6394d1f806e06a403f8fb91f8933c61408d1f0e8e1cec7e88cf100fd34f61ac8679062134de7da807e8e0f102c36087069a67154c2cb4d1f85023eda689c28b1f9d343e23984bc9a0f06b41284d03880e24d2680c6710dcd33fe3de873099e3001411d4ca98d8a0e1a64cc33f01db03a4076802c992f3ecc0414c8f8eca1d2c0414c73813a0492630c6750941293e0d4823a949b1cc43de844494973a5c08249f180863f2a4f6c28b047526263d687b4920b160422347c390021f0a2fac09f026911262fa84490dde12942a048c38086020a455c059011d000600080849077175c425883b049d227e0b68891000e020a2c4c5891fd1211603d805308762622419c4731f4120b63458f968e4b1964392482980f6230a410c07b1065207e340882890371a1c44f48198d0e2112402c4e914951fee7ef8fd88b0b1a042c245838d02160a254c68309511bd63418fa68d2f19f434b469b8cfa1a6a34ac67d0d291a6633e86988cff19fc37a46f78cfe1bda379c67f0de50bde17182f685f30b8c17c42fd85c60bf23f4c3ed1f1d1eee17688aa8f6301ec482477f8f761dfa3c3c7b10f0d1d3e3d8874e8ee7206c3b947d78fd21f5a3e6c7e90f991f1e3f487c68fdf20143f74633904218ca3f6c821103d1f8641087ec8f5b20843d647db8fc220b23d3c8190ff51c8640c87da86431e9c190400d8e420032465c07900ee05fa417c685105d1de634487788f5f11e43d742a18d0e0a820e7c367039d16de2db88ca93d301e480149e58d0a3f824f0c6851fb5271e3428fea937f1a247ee42338d1208ca09bc079026d04ce03c8132827301e409c413b80f204ea128c07b04a1092e03d824a889b10ec226408f80ee023a37fc6870dfd0e2e176838a87130bb41c447078d0e1c1a380c6870e010e161768384849f01ec127425380f6094a126c07b049904d603c813488fb10f423e46a98d0a1aa2352c6850d491a8e34286a28e0b1a1c38240a585e20292353c6850d4d0c4617583108b331a242cc49b58d12) (q (ReplayFast.packedGroup 6 0x13fc29f8fa10e0104a61358f5b00be1dac3b78763100217e40944483826a3ba41358f5b00be06743b587630961111e0b0808b033a092c3b5836b06f21d8c0938e1287cf023402d8f0d1d6608fc124c4211ccd086e135893d0492092c126821b200a11a42da81db07820f0c28f40f5833a03dc07a80fd00c637243d48f5109261f3c2418bfe8447023402d8f0d19aa336409a8ee9047e3acc135822304930cfc49e8377049508fe1028263057104d6046805b1e1a096c7f8409b829e4082046cf5b047e1e347d9878f1fa21cec02d8f0d118635dc046807d20ee04f403b802f19aa33642828e67094a051c7998dc9013e0c1401e813901aa0dac1bc837d092e123c774864f202210fc7b785d308dd0236124813500b63c343c7873b0f1a3ecc11f88c31aee1d8c017805f19aa336403f825504ca096c7998ee9035a04a42ed85d908ce11a4742808d1c260de409c81710496028c49e864f05fe1b7c1f3408d835a01dc6a48127024a37241b5809b007a092c046802c849304d402d8f0d0f1e1cec3c68fb3047e230c6bb8763005e017c2238f33049201fc12a825b1dd212c609485d909623a160aa81531b92352470944b188d2092466a8cd90a3a3e34535848b08e63dc47a88fd91d09092609e8e67028e05042588dc8826b016c786878f0e761e347d9823f118635dc0b08ff3049204d42829076826b04f403b846f005204d483b424980fa016c786802f0f1e1cec0b084471e661e347d9823f118635dc3c887351fa2017c23482491dd241e4808823d1ede09fc309808f1ed2016481c5079827a05841b58123026e384a124c469027a05840d6826b20f2092409b9076a0f3092c1bc90779cce05047094ff380b63c34017878f0e7605842238f330f1a3ecc11f88c31aee1e4439a87a70ec6017c66a8cd900fe095412d8ee9035a216c7b781290bf2023c125800f00b2015402b837720720cfc7b4822385fe088c0ec45f988d2058413f82490bf21bbc29f8f6320ee054c7f9507782c204dc7f9ce1302ca399a094c1ad00b6401c8278251051e384c1b58129013602746e4830502aa00f406681d903c2170c7f9444784ca111c03f48c3805e010c4f88fcf118636c47b7827f02c23ba42eb900704aa09ac03f84471e6508fe3c7873b00b63c340178eb304c601fc7ad8e67027a3f4439d802f094a051c0a08f331b92384c04f850502720dac1bc8ee9035208fa83ac9f1051241c67e182b2a0df119c3055033887640ca821c41507d13fc602d8f0d05720ad410782831ed2184c7b74fc7867208a2639c13f18e5344e1ad830c8e3f06a4159871f0f1d1e1e0d4825d0bee1e1c11d4841a0de021240cc04b120912c642b8e12888f04f40a2814d1c26372442b8f5a812b119c01640698de23d8a02dc6171ede025c696861f1ed2016c7a2845b0b02111c3e2874f008a02547338d771e2e230c6f481631a2637240b08f631c263ba404f850b1f8e04ea02dc2cb05ae0b7c04b8d2d0c2e3dbc7b8861f1ed20b7404a8e671aee010c02d88191ec612c47a8845d0d2201a2258d06d08763dbc7b484b11fe21134007805d0b2e15642a9824d03ba3ba4759828b04122c7a40cc16b0de221046f4406980b6010c8368f6f1ed201a41048eb320ea2e9c61e8c41051641c477484ab0495016e21d8f7119aa33642a485471ea23d6c7b184b11fe213fc226904300ba016c29e841110320cfa83acf710de23d8c8388c3d20e71c4c603507188761fe480c81db001e3fc44f04927801e249a837c74d100217e2836c01d08723fa2835c54702d61bc458549358b2a166c32288470f620ccc2858934a0d317dc3c3c7871005419e0298fe8a0cb058c093502d9bd2151c378816b10831d2c3ef853080d33dbc017806902c6384c0b088410e623ecc6f48d131ec63ba42858fc70276009c1254fc78a1640b429f4cff808a116c7e38cff12093bc60b18ef10341418e01c825504c609947598f33035a0894830c30503b1417e13590068b1301642c4505d843206ac0ec505b84e6174482750598ae215a4327505786920bf282ac2e507ee1ea2829c1e90b0b15442c2458f80b2163c7f4505186f2093a45dc0790a1e0df445d503584da341a183c1dd03b606bc183864e894b052c03f44458f7a3ecc02584450106129481a504f835a0de4128504d88d217842904447808a111a825c4210a920692824c6bd1fc92d260d6824a937f16d44df46278c9618e4250448989fe2082241c4890c4e120a37ac34716910c6606f86f4820f197424440ff820e0c6407f504788e613b425e504586921a5a6fec05b1bf9304660884e109b6308a608cc0d09ca3042821c4ff0a7520b641684f4a08306b40f04e858a92150c742503f88063e3a81ecfdd05f93fee21d846e9f5f01642274f8f86c210ca780c0e7097d22ee45d81389c67003c7194245848a11ba397c3610e5e10ca64bc16d11852e0e0aa80d096fb0ccc3fa4b7b9fd212fa5bcc0c5017200b25bbc4c5097a132a034c043192e01a25bacb7517062de41c78b7c96eb2dd45bd839b16ed2dd61ca83a716e93a9e2948e3894a7031c529474588b23d0a072c0e501c200b214ac0430e8a0212148c291052a0cfa6d2cd771ec6384c44fcfb11f66227a62fcda5100a1d1c001873b00fd1d9601a8764987303ac01647659a92050c3b2873f00fd294e33c831294a3) (ReplayFast.packedGroup 6 0x23f44e1891f10a6256c0cd82371c791dce03d88ed0c3a12c23a8c07b0e3623d448b8951072208dc76b46ef9b52362c1e683cf0d551b7e2248da905ae1b7c1b783d905211b7e008801900ee108a2fcc679093d174e1ac867703a60c4a258c4b104b6097c77f44b19d9a099476b43818cda0e02241c403086511261698447879610d21c3c35d06210e061ae86a8854b0d743368cf6852301ec0e582d104e9070e33c80c919e5068e1db85ec830701e470540b1816202fc06380790306264470c4183830602c405f80c7132239ca0c1c18301c602c405f80c706b601e403b817d023a103420189910282219443881c3034635f20e1c07b012e01cc76682ad10bd068e14080970155060e0c180b1017e031c235851d1ce611ac28e8077038635f20c1c0b1017e031c23580790a3a386209ac4071ff902c609a835b01e60bcc08c8117066a0ce407181a3012e060c03d8077053602c20c1c07b00ee38f40e18d5a816301dc0c18d3b1ac600d404e814304b602c46d7807e8307070c6cf8e4b0286060a0e1c14102c621720d1c07900f601dc6a08d8f1bde378c0a380971bee0a6c0c1c28110c904d61ad807900f601dc0d183c107ae060c6a08def0232045c6f183350672038c4968e1b02d604d20d1c07902ad060e1ad807b00ee060c08c833506720a6c30b82a483070f5c1e0835b05e604f4079807b00ee0464071892d0346060c6da8ef31ab600d404e889f0ea202c20d1c1a31a8e05946bf41a382da058c73a41358306025c14d409b84b633c2046c5270a562282041c43b087a3c02000c08d1a5a00040498d7680b70ad47eb807e8003016c78680831dd20a047338f710842096c11182b502c2058c0b5878f0f1a384c7b1873b1f66142c000813d028e17d46e44001800201fa041c08100b63c347338f710842020c7b1816b0a8e026c7098141034236943b4409b8106399c7b18f710a8e04d40d181350106399c7b1816b1ee2151c02d8f0d08420de40e18223010e098c3a58eb30eda413c0d08469028e026c6e441c384fe0a2412785d71edd068e02d8f0d1cce3dc42108f33086a09945bf41358106399c7b1816b1ee2151c02d8f0d08420954111827f05123dbc09a8f33086a20ec0a58381154a0e1c57e41358c263da412a805b1e1a399c7b8842106f209ac4258eb3004e069c00a8037040e0ae43c787930e761dcc3b6807f0386068c09e814705e603cc0668dc88107016c7868e671ee2108422384491c26020c7b786210512021c11187470ec60234696805b1e1a418c6a48dc881071124709805b1e1a399c7b88421011a34b466a8cd90bae0504041825504c609947598f33035a04d4803829104fe181477885491eb63d4427f84b30a75020e2248e13088e399c0a084831e8a012c04187470e761d8c3e0807e8907399c2248e130282111c02d8f0d1ee210840468d2d0876014c7c98899089e3d4427f85350a922b8c5358afd07a2056a224c44700b63c347338f7108420234696850b0892175c7dc843b003e005c0158f450096020c3a6874b0f2a1db424182b5057209fc0ff888500ea0de40798f3302960672241c25504ca09441bc8f3288930234696850b088e020402d8f0d1cce3dc42108f6f0c420a24111808704aa098c13290630e963acc7998dc90eda00ec11281ad06f2051c125819d20623b4a223c4471e8a012c73381631c26142c0b084830a7e18142244483888e3d140258e6702c6384c285816100b63c347b884210a7e14f422486130bae3ee444286011ed200ac1bc824d11aa25dc4b789670b4e15240c8897b1ea213c442144498dde016c7868f6f05122102223ce6702c6384c285816100f6020402d8f0d1ee210840468d2d08763e4c7a88549088e3ee47b782891f4214fc67c8ba2888f014c7f4850b0c0640bc15b43e7892613da15bc1f905450a1e7e6804b0f4a2412142c74f0fc509260f9822a847f0f4421a4223810e3f0c15a421b8ec6419209ac03b05fe08840ec40f583523f12074c505203d0236046805b1e1a03a47b4820f01ea3ccc13282b90832399a07ac05b1e1a03d4774821b026903d602d8f0d011a03d4759821b047d03d607a827f00b603a40d6826b049a175c31040f580b63c340748f69041e0234159825504c6096c7598ee901ea35dc42d8620843709247b841298dbe193a07ac08100b61df2074c05b0efa3dc43098f6f1eb6023402d8f0d005e335466c807707ce399c21081351dd206b4074800f003e010402c805500ae02247a282231e6610d413284a502960ae43a087390e7a1cfc0ff88010f7a1cd43b681e31ea203d409481a50a8e3d8c27f8fd91f4211243d884ad0afe193c34e856f0b9104a60318191180503d657d8063033903a602d8f0d1ee2399c21086131ede3d6c046802f19ae334c0748f33086a0994252814b056a0ae439f827f050e0a14105876d011e058407a40e99ee20f9c02d8f0d1cce108409a8ee9035a01dc7ad8cd519b209ac223812901160934233802d01d2088c193821a8253111c02d8f0d1ee2399c21081351dd20f9c13581ad0c263dbc7ad808d011e09fc14782b7056a088c0ff807d03b20c146e480f7090604a40d285470a923d8c7a884b31fb1111e02d8f0d1ee2399c21081351dd20f9c13581ad00ee184c7b78f5b002e00f46e480f7028e111c0478293090604a40d285471ec6))) (q (q (ReplayFast.packedGroup 6 0x182423742bf8d621b32148c66313710a3649c897484eb14a418c41a38cf2031c76141438caa16bc09ac3530d29042e1d881c105f1008e0d1802302de2754085814313b1042e0d180230206042c1af8405086e068c011810305b2042e37481350346008c0b789d5020625c438b89d102160e7416883e0826b068c011816f13aa040c236807b00ee04d44aa827513b20a344b8871713a20c3c085839d12360b442f787ce851b09d44ec81a300460b8408142758346008c0b789d502871c2c4de4135834605bc4ea86e90bda27643868970804711ac03c807705220b0c78882cf071a008c48d82811a860db44aa86e90f46276445289bd0a7e14ac6c1402380f6050c47b82c3059e0e3413a8023002201dc09a895505ba25c415f8401051a077a16ec38d072a18544ea42cf80f201dc16782dd1a8605046a542dd859e0b0c78882910502246c41a841f12e222940c58e6a859f0b3c1618f110522050c47b888107ae0f7411f893713aa25c432f82dd0502118c48d42dd80ee35ea167c2c31e220a4403c80771ad6381c140891b1cb6058c22a42cb81ba0402161c14305ae23da148c07b1dd909ee358872705f1050e23680790046004403d8255028637cc13d8e9903c20b0c78882651dba3bec18282910bdd0b0e12a8011004601ec0a1827b1d320b740ee427b80f6050c12a846d04ce3b7477d85ef0dc23bd20a1c25503461314236807900f6050c2f7825b1e22186c13d891b046e25543c590010d760e2c49b838d077a0c941f58971030e0d0c4e884250cb21b7a13dc25b05963c420a1c25500f2008c008825d1d8e07840ee8e2704b6097c7888f3b060a37640a1888105860f0448d823712a9068e0d1827b05ba2342148c3db1b6e050c440427b84f60b3c1488d16859f0b3c13d8011004607fc0ee81a300f601dc7638e991aae184476482cb0516246a167c2cf13a2068c16f877312e10b3e6d4893703460a9c13d88f705ba0b7c16588d112e2246c1a58d1707460fbc0f382cf13aa197c17c879d0afa21443da8211084a167c30b8870859f09ec0d182cf1b520b744688d17004600440f08019105e213c688898c859f11b42f7861b0f05068e13d846d034617bc16789d10cce186435142cf937a09ec47b802300220a440f082cf07ca11b40d185ef0e361c3c4b889d9080a183c15043e59e22098c75c4291937a36a44e8829101610b3e4de829189ca26320d1c27b0046004403b81a303c2077447e809883470b3c4e8829112e209ec47b807900f629441f281a306ae0f3c1e6895513aa22043f58835086e229448d8405024608dc4ec87091be50f96148897104f623dc3f587c10fc62292167c29112e209ec47b8217106a246c15482ce852309ec47b802300220a444e88da903c20f9415782cf91422342148c77304f623dc00c807b00ee3c447c382af0556234448d81ef053e263414d860309aa138427583351fd226c44d186b9109d09ee03d82d7052211244b8827b13a20d3c16789d50e2e1b2c13c827716fe25541f686ef0f6e270a377c2d700f601dc148844912e209ec4e882cf13aa1c5c78886cb04f209dc5bf895507da1bbc48d829f0372194c1a7879b129a221434a89370c06072c3fd46ef83720d3c15688d1039624b437789368d970b5c13d89d1089225c416789d50e2e3c44329834f052201ec231891b07de0ab4468898d101e276437489550d621b2c411894d0c3226f43de8696901f194c35786cb103a242c80482831dd9118e03d8077053e203c2f889d907e61abc804882b0d950b3e16b807b059e17ac13b42cf8bd60b3a22ac41f11490b3e16b844912e209ec4e8846303960b3c148834f037224dc442857d0f6a11544aa83ed125a109c3b9c71b1379118e03d85eb08c609da13dcda905ae008c008807b1142077c13b861913ca09ea224c2d70046004403d84490ee627444218363138e1a9c335883b04ea171c0ef483b88d6004401083d1110203544c24773889224dc14888d507a60ee41e889d512aa1ac444089d50cb20d242358079137a147c38a8e210d9a050c3b9882285230e3414888d512e10a461c682d7107624dc6d4829113a22ffc468483b871e20ea5ffc07b071a09e42f589d5072a1c5c4aa8f11026a0ab448d4b7f8dd2276422a89d500f609e413b838d07720efc0dc8971126e0fcc1a1865f05f215f43da89c3925a109a3f1c07900ee1f8c6f681631aa51f8e03c807b00ee09746af81631be11f0647b807b0f821f8a47ec35901620894039898d109e13ac47e89d0925b0b5c011801100ee02644de81990336220442783d71d4923f633686a891eb079c10848c38cbe26e2450c5c71fcd221632c82f890e31c3438b89d913a21a8c1b88637064a1c02429c67319ed210e1b1845090770e9c4aa845513a91f8e011801103c238da3e7c93700f623dc11b83971db51f0612e8e448f7b139426d89d11fee268a3d4c4e90f27196482247838cce1a8a3b9c79b137104d603c807b02691d6e20787048ea31c3433fc6af0cfd0f9603d83e504ee23da377c65905f21d6c21346df93ba4112167c023002201ec0f081df059e09e222ac07900f60f1c800423d8f0608f21b7c69703071b343f6880c816302c40c181411cbd09ee008801900ee0b5c21140b19eaa02c436f86ef1b5201ec1b7827b0ce61e2c80186b508aa0f6c37287730ea2) (ReplayFast.packedGroup 6 0x3acc3a349bf8c0626fa768c5e71da1341e1358d068f8720643e18e4aa043181480fc40f0e0119be3378c8d0af5405614f840704a136c620688d09abf1c243878c249ab70b041af8d5a810b41c404242c5858a357a158c281056236c236fc5450dbd4046249851d8a0a054428e46078c0e07e4766452f8a1e14ba2bac419044515562aa8574a01726c480b50098a1601e47fd494188422502802c66b0d5140060ba853e9fff13fc37081550a3d3fde017807e9fe717043524ff183ea00b2679c71719e53f9e0c78fea9fc30be47ee82149fb70d1c05682fc9fb316ec35183710c720c9c2cb49e18b822782319c6810aa218ca7e2cfc504ca098c7514fc59dfa099c74d4fc3807a0c140f04fbb8b9a15721b9c6b306e53e860a2826500fd248e0b2892281d711e407580a49f0f19ac35345cb8ba2172c7754f3b80b23fa248ec077123a023a655ccb704b632aa792c5cb1fc5378e2e88de29dff3f1414187818f020aca675c2ef05da359a656c2ef05da32b44258cea995f096c6564c7f995e0a0c1448c7e85633f0c1584caf99160a046574efb84de3bce17782ed204d27e620c88ee92ab0cbc19682ef05da092c12885d7054506264aa819103122a924aaca39031a27e2178c32d06620bb417881331f762552778c1530a0a255276ec06b00593b6e23188aa8ad715ac6c84ed9829605046ff4ed78ed2067a297c09f06fa14ba769c0ef09793b362ac85969d9305047064ec782ea023a20fc4ad1fbd028e051847c808b011420f453182ca14c43044cff82ca1d92033c4a50e66019a019c03319fd3ae604f852e99ff082467f4eb38ec631ca752cd991be53a663ef8726949f41a45274e8589a239d273ec6470dc9396e07384c09c9716042fb47dd8c9612f2298c7630fba14c26cbc0e31b2d33b66758ced067d377e0aa8dde9c8f33ec1f046d98dc236da094c6d9025139160df87249c7b18e42ee4e39891e02840674e3780a61182713c04300cd38867dd81389c37014c2274e1986720c9c08c4e0780a601d446e84fc9c073f8449b461780f2027c4e881510a0a185a6fbc1b104a5185e30b87a29be71b842f74df182da40a24c6c6e1131937be15280d28beb053c2fa40e982a603a26f6c7a313a23f6c2904de581ba38e26bfc2eb1afd378e17682ef04a51e6632386e28aef010c3cc456f8cd613cc2bb413b927204ea2b3c56f0ace193a6ecc51b0f4312443d04dd7828205940d04db78a0a054c28f4891860a2242290c1510a41129e2a284a69347142c4d14db582aa148a6d7c37913a1044601e81109b4b083c67f417382e622aa0d7c43f035e00b26d0c297011d367e0fc859a9b1f141409d4d8382820c0a5c1c10f17051a8608786a09aff0d5c19f4d7d9c6a14fa6b5c4950616034a6b1c1ad04a5357e0f7822a9ab710042184d578d0a13ea6a9c68509f123ce0b288f30c11352e23984be9a871014382448d891a350a5c1c49317053526256864e9a8f208c3274d43814211f26a0d0550fb134ee0d7855c9a3f0db4093481f850608f23fbc7f7102518ce31987f3103d345e34386891a230a5c2eb860a9a070cd419c829c99f3192c2b94cf3874e0c3a678c32705390f5e17582ef03bd0c360e5835907ae0c3266cc58114a5335e17582ef0c7a19342b981de99a70ccc0c0424186d60902297c14f0271129e253852e9953038c19f4c57835a09ac3dd4c4582aa147242dc26b10b5310e0778d0e847b096411e492d84d624b25c1c30517052ffe14c88aa834310842a381a08a431414290476181ee182409f809d0ec114be0b2852e847b10641b682b5047a1e32448c09f029e22425bfc505026d2416285890494a70a0c2fb4a5188420ae24ecc5f70f4e1e324eac14b034127462828e7c938710740d0483780ee013401d8836937b075c72340d78026035a4d8c15f120a056a4d1c175011e006c09d44538d121a2c02c8452931b41342f749859caa05346d0497589da11cc24c49718d12114a4aac2f105da04e24a6c1ad126d24e6287850c926f0944681824c909f213c2f747c18ba21f02496c03d060a410248dc4690bdd0bfe17f81da920b027c09d48fd8cee33da47bc6370c8a15e2468c68b01de0cfa463c3e102560fa2452c0e30231226e18281da86970d2c62b488584b6347a419c68b10650c3e1a4830e8217196c08544a5805e12923a2c45d0e89043601c810c9103195c62146f3881a1bca392c2e30e49089613682248ee709bc3b94275898e09d23a8c03b20b90fce1f9875090e3169482948578cb2415a427c3c31ffd20ee1a4900a906b039c80a447d8a0e11f240fc5a5103d20be0bd840f011d070e1e681c29057174481a48238bb2375a40ec35b14a5203e3398c448d73039c35c47af8d161eba0e7c669039d1fee2828ffa8fd705446f247e388020a8a3e7c6e10f151f061bc902302651ef603d8fa08b73154c2dc89a68f7700f483047a382a2215a3c5c50502a614823b9c5d106ee093a393c545094e14ba112c03b044a06b4377c56d03b91b7e07c819e8d9702dc0164617881239ba30ac46f0c2310f444d4609827e3c92059c13f016517b633586a289df17441264463826232a222ac1471db1112623984ba883f116c48243e584c601fa1e3c16b1c050c661e38243080e1eea187c885118e315216ec09f02650b46259853c859f039c27781188587)) (q (ReplayFast.packedGroup 6 0x2361ad8d8b01060c14046806d03ae0724039867707960f341e782c900d604d40d58137137a217c432886305be0aa410b4137887a147c2504135876e0c1433b83cd08ea02943fa809188062dfc250408d86b6362c0418305023211b4036867707960f341db83cf05d60b240358b4909ea1a2c09a8403080a024404680eb012b11e480b81370a1e3e8c76b408d83ae072433b82eb01190246291886d10ca218c35582371de902364de809503562b32041c06d0cee020c2bc8d8b076e01b41ad82c9079a33ec08780b70186207403986410c9610fc2a985570f9602442aa840500d6362c1e683cf0a4611b4016887705f63b5c0468ab28aab0bac6bf804f03f914362ef855481070d6c164806d0cee362c041855705be10dc199887481070d6c0368cfb016e030c08782df086e100c4cc850d0a820bec0418edc8a1b0d6c6c583b7079a01b467d80b701860f3c1e5846d103a043c164824b05be10dc19b87cb080626642da85230cee2b4c03581ab012a1b1c7f4852f1566396c2864ad3903a0bac43b806b035602540168acd8d8e184210ec333043a10da534c773108e15ea43acc210ee615ea3e5c63105b90b2620082c9086d18c620187f48a5f14bc131825b1d2914be74e825d1d9d14362928ae108fb1014381446d80da19dc7ed40d78d7e3f4a036c06d01ae3d6a183cdc3028e398216dc813101a1fbc3e585630c6212020d7c1af036207dc12542198e2a1c2c5c841b79d7214bc28641af8362094404ac46d012906ae235846500590246201817d012210da09ac097086d01b66c583cd079e0d6c29180c7022a362c1e683cf0a4620741e5803b00da08640d5406d9b160f341e78523103a00ec06383cb06b60b3c08c848b09e604d423584650a0a140c052806d124e0c1c0d7844f0d122d6c2e48cd0826b362c1e683cf0a3d01b601d806d1b35035e6c583cb079a0f3c48d851f026a0d6c6c583cf076e0f341e5887512363ae409c8137080635fc31a831305b6035a09ace1d1b160f3c1e5887515a60bac1ad891b08fa38140358073079e0f2c16f8a81159a2a1c1e683b7071a0d6c3078619012610dc2f787f908021dcc2e68ecd14f2419c0db8135059e29a47908ef71b02026c7bd413594f20d6c21b84011dce3c7c12d81349c3b362c1e783cb10ea11f430c87f9134a01cc70e41b7860a06dc3654e058806234429d81808d2720ac14e447d8c32388443a8d8b06b6045418282df04520f3c1e583b712363ae4063898d061202dc08e8ad3079a0bac7028337080617bc6cc847d1a1a3e244d2869314ed38163fc8e049c4321d46c5835b022a0c1416f8229079e0f2c2cf87f90b3e387630785ef1d9a2d1a702c35b022a031c08e8d7f1b131a2c27a487585be21d2567cec91cc121d61998874959b11b42f74ab39cf6050470e4a8788ce17ba540c91b0a7d0b6e16d887586b610da1bac3f706e91f963f2854a90e721cc43a802c94c316a42d78acc8d2729fc2958a6086e701cc08e4135951a2a1c5478a8315022a2c537865d0e120dcc40581348cff2a345478a8b0cfe1a3c3494a7d8e2a1c2c56b4a7594ea29f253ccab314f216c46c44a79959e16cc53c4b5b8b3e16645a34ab396b62aca127c24f1ac609f26f3c4dd0e2a3e0a43bc88910ee02c256cc70f15b121f65638ac90e122b2a43bc87709ba21f26c7c5050a3531b60a581451bc106ae0d581dc956b2ad4702814b1bcd2ad60a281411cb129d653a85a70b6629ea53aca750b522ad2569c687080a35fa55bcac102f929f655b8a7d0b562b4a5b1c15f1b1e055a5aec70916b12d6e53a85af156d2d1e5a38b5b0b4616c42d68b6296b72d6c2d385ab16b92d6e5ad85b318d92b06710813294d329a45608abf0a5a2b2a560c52b0a522b02534ca6b14d2149c5364ed79fd2130a47ec9bd11f91b2e06186ca931307c480643fd86ca23e40398fc686e71acc475890b06e60a0c1fe473187de2622222c4450e61227e0b1889f1dad40e67d887690dbd40d60b58f948d9f072c36742cb89b20b2a806c1ed005926261558fa9131210927fac39901520a427f3c6bd0dfd26360aa898c9efb0c143a84db183de0a8a69ac5d1049d347636289369a1b347474e8fe71a19347668e8f1f040a34d268ec20704123472679c28b0f8530862ab81b698332f641c78c24981f15242a38f7c9787308460784c71831112e3d7802d089603c42604b8983ea156c0db46d5837e3ac230ac6d50bc21b6c30a4a4d805e29325c3c6bd20412b960b586de95c7124472b40b381f202ca4e5c5d112990a6614c808e937714f42a08509204126be33a84a10c963fd2456c5af037e33ca369c1e705524032367c35910a510b60f78db088531b3c31186d2862f10b418b8428873f0ec41cf8bc2811b02344e589af0a5a228a046c08d137614a44564ae195c22e1c571852d17192b865c48ae10a4e2b925c4c5290a562e22818c39107560e8c5e64ff3840a3f9e1078eb09b7b051c6de4d5f8e22357a1a6c34d1fcd35ae01e8d6a8ff701e43fd476180621d823e0c26f0f8103d612b80f49fb70d8c7f94f19813e3c621fcc6651fb50dce1fc837292eb19ac4ba46f381c61bca737c0791cdd0c1e1eb83069d7b004c75e4f8d88d23e32817c6bd08dd0a1e22b8286a05305dc1bf89048ad715942b5502788423cda811c36b1055380e0d68e029d67) (ReplayFast.packedGroup 6 0xdbc57c8bcd01b60c6e32c831a8c931ab434688d507a60f441dc838d05be101456683b315c2060c54a8aa113ee29cc32c871509d2036c2d48f110d2a0c3c40a82051495060e3248a0b144228d42d486590e2a060c34a464981b619245e6836f8e2a0dba570c6bd0d7e23541dc895308dd0ece1d98adc8c9313a4054864915c21c542d48b32962f07a40f58a70962b11bc21d8029002e12fc066813709f9232646f88cf1bce2322589c5c90c412bce3008ffb0b392b8641d8d5502010ece5788af715e629945018af90b520ecc3064ad781be28aa306c65909d202a4306883a95a73e6c41d4acd86ae0f2c2184ab389fa13dc34e8d48919b123c24b88cc955f0a041448eea951b1a2c6ab4a8b83de158a544c2731d492a0e094851e94df051c64a471f84c60a0438f4a698d161a24226456b84de1744410856b1be5298e131869893bb31a46358717184d26f619483250309255605789b88ad71404235856a925b21d41398a8690ef09cc7e148758dae1b74308486d83620a3c27748638a8e37c242fc5351da516f62de89a6909f02fc689484b8806061241bc1e7055a0842101c67d04060c7c3d9880b0856083c34d42038402080c21589dd0d351fce0a885050f463c640c2422983de08a23e5c3d108650fa61f48e668bb7176c1bd8d068d57028401e8155060a123c06a43e984aa1aac77985d100f60fa413282631c5e20ac2b885691ca632741bd861108de25e473047898a0e11ba366c37705451aae12d8e3a87d3099412d82550d5638fc12a826304b609943558e3104aa099412d86ab1caa1744803892d1056416c4ab81590d9a076c1f483bd20060ebc73587818f022aac557870f15491e063c08ad70e262b1a3c0c7110e362b2a1f4c3e906be0b22366c25504ca096c3558e5520b620ac2e8884e8d5738ec2e88df31ca51a6610790748cff01742c98fe88cc71e0407a40e581ca0462326c2e307e23ef42aa464989d202a40808d550f250dbe1aa84e90ca60dba316c18b1fd516d61b186a48ae710144b14565881a32622b1c40d1951155632f83a705f114c6335836909e61a9a276c66b09da1a9a242c6230c5a12121fec36507fa01cc47c81b906720c3c2cf8230870f19b41c3438382560e0a0e2c3fd11f207140e680e48a1f19b41ae831289d71954275869881e303c461c43cd817e0f343368ec2859b0b3411f447584860e2a236c4df01b6064437a43f78cc606fc81e821487af0f247d341f183e23e2a17dc65d13721e7c39687cd104a121431686cc819f033c069830502b50bbe378853081231864758408d811a09540008ef30c320bbc0488cab01190bbe046825505de3bcc17d825b194d0bee0488cb285df024465c859f0122023412a832f06460bbc1768263194632bc4aa825105f6119c41b823085f7193431e82eb0ae6076a046c08d0123187466a408d811a192431e832f065a0c8c0488cb319aa186438086a505f633bc674809318f608c464f8437041e086217dccd50c32333c191832f19aa1864048809304620cb421b863d0d4a02343218cb305da0bac5a385e90bce3bcc1f08b75053a329414183d6843310847fc41af805e369209ac6f10a8e2c2a048c09119720244046832f065a0a8c31e83230c32378c32183f7196d0246197832d011a0a8c31e83230662086417d859f026a143c048846d19d9024604681af04320bec23a9067026a143c197832d054632f42cf863d064616045908b71040e02442f486a5177216bc5de40918b3e0244651450f865e0cb41518c7f05120a046f18cac826b086423a906705f606bc197832d011a0a8c642813518fe378c6444135811a322c2c08b2116e2081c63e81350bd2322223ac21905f6167c197832d011a0a8c31e832308ea143c644447584320bec2cf832f065a0234151863d06460cc423a820f00860214676850f9bc60fde35283f688eb086417d859f065e0cb404682a30c7a0c8c63d8c79051211b635283d68433023410c864285f7333c10cc61919a9085e07a87230e9a3f320d7c08d035e0c8c19782170462419c11581ff065a0a8c31e82ed043220ac46e82fb07ef32cc63f83d787ae0fdc5b78bad0bd216845d443f78b46169c5b985e917750f5e5d58b71177a17a42d68bb8843302340ff821706460cbc11881af20ce32e410c832f065a0c8c1988cec85f732dc6748c87014a338210bc08d065e0cb419183310c3233b430c8cb9011a06bc30c82171fd201040ff80851911085e0ff8619042e32ca11bc7090e162eca10ccc81014a32f210bcc89014a338a0d7c5bd0c8504d601d83d6818715443f987e10ac502de3da8316814b012c042c289010902564258276812300ec66b408d8c1e3352041c5a713a501b61fd80db063d01ae1ad8d8b079e0edc1e683cb00da19dc236806b011a3e7408a80c3018e02dc18282df1b1202443c484370806101416e84c5012a029408f859f0a5e2b3c0418a8904322a32052c5530aca14bc6868b15162629bc58b85a7134902562bd86190af1024633b83cb076e06bc6bf840114d102360358d8b079a0f3c1ad8523018e0452041ca8915162a345418a63151e194c1fb852b0cfd01ae04b806b06b602346c58083060a0464236806d0cee0f341db83cf05d610dc19b8403026a024429184f5012a255a048c4750122029209ac1d7039204cc0d5851f12ad))))) (q (q (q (ReplayFast.packedGroup 6 0x267c4ce82a707ea064c58283fd01c62d3c156830f03762ebc6238b85081a022c2f4817d04ee04b412243f59fd6109c58283eb07de0fb40718baf17d60e96095808b02f90e3e0e286590e360d3c27487a90336203440a88170afa3a5c4c382f913720c5c7f584271f5606e405482a7160a0fbc1f6810515762ebc5f5805f040a07c45a78b85045a26cc2e18c46838b1c6c1a7899f133a0e341d183a5074e0e3c5c28abb18a22fac18c86bb20562ebc58280c5101a205c2be89871f3e0a9c1568b4f0bd609f40dc8857014e071452483f9186a146437540c58f5222043c98a49186a131426880c10a3219c406243d78e32114462843d39102050c61a8c4703aa20721a4c3ab069231421d9c0a7019204042718c3487231aec5f5434987220ea45f58abb025610241eb431f87b21b3a0f8c3c503e10b7e7c88bea859f0a9c15482ad170a111c60540d981b2038c16f831e818b12742398c3a81730d244cf899d0f26220426284e909a230d45248c3b059e1ae434580e708e6031405c8dfd067e3fc45bd435387de1092187cbd5037e313c2d7835307660c3a1a9c8ad18a206fc2d78353071e0e8c5f58b8506322ebc41b877f102e050c1d9c71b18810e0e0f281e70ac62eba1b9c83717d60c645d7436f81c60dca1aac2d9169d0b7e1fd8b0483e3090c1c14183855223d209bc6691fb5041e26289c7148d03364be808e812b0d1c461406da05e3f92014c40505be10dc1af80291f8201b404a857308fa350c35e86050f72247400f80170845025616f84051f8210dc1af806d06c60ca401488d507a60f441dc8acd020e1afc81087010c1e03340078095011e0262066c2df080a2b3446a83d107a63f04014843706520d7c1b1806d020e14cc35f87010c02184c27d8a47204213fc1dc9017026e033403a41378132023c066c01b019a255c53a8f7e820f041c2339048820f14f4237801f087a005c58a80750c6e0264810891c80db00640088075129d00a646a83d10772101416f843706522454083806d156e212c01485370f7101b608386050c02101416f8437122a0d8c1af8341065201b47e088d507a60f441dc8acd026e1c0c29b853913461ffc0f88182859729bc39441f18c0a180417287b90a3e00a400b80cd12ae221c430887b1062219c43f8b1710d616a426980dd07ea2b4a0c1c40505be2b3446a83d11f8210dc1948107026e1c0c29c85370a4a24541b1838d0f7224fc42a888b138a26dc0548354812b005401d8094826f17f437c836e820f101416f8437122a0d8c1af83271f8223541e983d107722b346a18701020e149429b85390c6e191435e8029002e2bcc09c80cd0a3e04dc27c84cb030624fc42a888b13d626dc4d480a90cbe37920c1c38d1192060c2f4895710d6220c5308e4483071884589859f0af6255c0dc872510d501b60f8806d080a0b7c21b891506be0d047e088d507a60f441dc838d159a0b2c0c1436f91760602165c2df080a01b421b8915064e191435f86bd15e607c41af83411f8223541e883b9071a2b3408388bd12a6256441f892b06de21ba0c1c7030e0214dc29c8183107e1ee20c1c52505962a545e38bc509d2065c06e81828597180432c82cb076602a40cb89b9165e2fcc5f6857d0b521364406883a8597180416583b390de1ee2165c659015226e43cf8e9705962fb45968bef06df16a430641f1880a0b7c036843706c63f0446a83d107720e345668bcb14662a7c05481f10e06149429c8bf517e20d560cb84d3095107c646a840505be01b421b836307722574083c6bd0d7e101416f8437122a11ba036c8d507a60f441dc838d05be1014566806d020e0c6c5e5895d15ee2a7c5fd895b05c60d1c05488c30f2e07c48108701173e18045fc81eb8d0207aa18dc2df06c626620f8c6bf205d041e03682df080a3f0446a83b91466041c51886010b761c0431b85b4820f23541dc82df080a3f040368a3306c628b45668a2114060f444fb83d3146a289c18d838d03e21494294847d145618dc276854f1452041c505431b898a136c353866b145107c646a83b905be10147e08acd140601b451983d107a60d8c513838d0d0e07c42768ad7063507c651a89f7107a20fc510808d0a46034451480af1ba2375427b9017096603ac19f81071416171c4c481f100e208b2083c0af0cbe0d144aa879f0f9a041a18dc3630cd613b47ed854f145628bc505844310e21f547f6418386aa0c6c5e68bc70ca61c543f2869680db101416f8fc106de1c04300902111aa0f4c1e883b9071a2b3421b834106be160c33e806d16522bc454a8bcd172a2f245e380db0ca6079c1fd85a903061c543178f9b0d2901b633e82e307662a8454e8a65153629cc5488b170b521c54036880b18a90ece32c82e30cfa02a44dc879707662cc456e8b1b03d707ac03643b38cb202a44dc879705c619f41d98af5173a079c03643b38cb202a44dc879705c619f434683b303d216a4036860d1735160e30085f1144227dc51a8a171462282c0f385a9145a060c38a862b18aa1fdc2c1436f91aa0ee416f8405159a0dbc1a4835514410dbe35e86bf0d5a191446a83d307a20ee41c682df080a2b341b78437064e0d7c5798951030627dc54e8a65032219220c1c95f140628c40c6818292bf065c525495191aa0e341dc83d30d5a2b841b7c951107a0dbc4af4a4b89d2) (q (ReplayFast.packedGroup 6 0x39406e83290cda2f543358c350cce3144470879f0fce3a5c05b863b019630ec25e85251882137c38c854a81bb02546058a4901ba03960cd8c4081bb19ac61a80b71882137c1eb8e788197133406e86f4815b1c6462040958cda2f54524866b186a02b405b866718a20d8c4e380ff012a1e743f780e501962c14201893281972f5461a8a49015a02543cf8e97019503962cf8669188e19b45ea8651170a07042b08551017316ec62540b78cda2f543358c350cce314434f80b70172302c07280ff871a0e6c5f583ff086502e63368bd5016e29241a3866b186a02b4262866718a20e9c620871905f502de34e866d17aa19ac61a866718a213c46208c3b020a2c1413a87d9130e02e4605834307e20e9c05b8193084d02e63358c350cda2f540828b050cce314434e8c41098a13c461d8651018a3a9c0578abb04ea1f4c3d6857d0fae14a42a0868305c619a462380b9175e0fec07f810b06422e140f382cd169d03fe1a282f5169e3cbc16680fe820b1a7c3348c470cda2f543358c350cce314432881050236302c201903f086e0e34096834506a904b60858955170a1f2c55d411b8cd630d408280e30cce31443368bd50cd2311c1a183a70aaa0a440df80a711f22d3a082c4f1187611c426286510f3e1f3424040ff87760b7c5c240e5898a19b45ea8c510cba2924056834713721e7c39687cd104a121436840cb88da3102062c0db01be29242788c3a81731fe420083630b6a18e433480b9169e0b0421b40b9988e10045ea81ff037e02e475881db017f0aec21b40b98b4a1d6462540b786d2061c620871918a101861b2836e806318ec67c400d989e302c1a780b717aa02e44098851001a0d6c0188b8500c20e347cc8c47018a31441d6839515762fac05f87ab061a213c31b8b4f037216bc41b8baf080e090c1c240c586b60e347cc8c47069e203c18f885315762d3c0dc83930b5e0dca030c031170a02dc5ea800d06b6313c05c8c4100c20c7c1ec8b4f03463e644298c35188e06e432b84dd0b5e0b6a030c031170a313c05b8bd5017220343f68c0b18821c6c62886531e6e0efc0624031801a313c05b8bd50172205c4c3880d0fda302c620871b069e00c4030842918a1031615f8bea80c300c41ad82eb101e2aec0cc862d084e0c5c58283ef07da0abc5d78beb169e2a2c1e18c9a80630eac1d48c51101e2aea006cc4f016e2f5405c8817130e302c620871b069e03145a780cb001a2e1415783491f3e2c12006c0cb018a2d3c6208c0b1492066c62784e9016e2f5405c8817130e205474b881310a21c6c1a780ff082e0b3c5d7800d01b62c140188beb072a31442f580e480630c640f88c51075a2aea006cbaf04aa0d3c08281010062080c03082e705ca0ba40068beb0e46090c11c8cb081ff10ac78883ef057a2eba072c38d069e0a9c20b82cf175e0c645f582e504fa06e40ea8c470b5e0394101810481cb0c7406d8215160a017c0458098819703145a78c41181629240cd8c4f016e2f5405c8817130e1c6c1a78427062e0fb41578beb170a0efc79b40c59882302c524819b189e13a405b8bd50172205c4c388151d2e0bac38d834f133e26741ac80c50396071c0e88b850196109c1a683ef160a2ebc0f7842d0aca13ec67240cb869e0e341d583a90692314455d8b050ce6036c1d98310818b02dc5ea83591882302c524819b189e13a405c8817130e205474b871b069e03141c68cf70cf213f473c40c5884e0c5c7d583ef054e04145d7805f045102e66058c410e360d3c4cf899d110230d405c8a4909d2066c34b869b0ca619542cf8c51188e03145a785d306b2074c05380bb0196214c4c4838d045e08ac02f82a701fe407418b40c5869e1a5c32a8c470ca6314434d859f0c52188c33c82eb0cfa16a46258689137e154c5d78ed107de0ab41a581d5085603745c287b3187623ac2398fa90722193a05ccc0b069e310438d8881186a267c4ce835b103a068c06380b9169e050c1e98c47170a07240eb80c5098a0392062c143188e0e341a786970d36188c32985a918a2312c1e189bf17d61cc45d740b998160d3c38d8881186a031c2e98c470caa1a5c26284d1023630ea05bcc4f1816310438d834f025a02dc4408c34816f313c6208c0b0e3604b43c984d118761a2c262838f1492071432c834f08e6268405c80c5169e046c05380c113722aec2be8199016d046e039811a818b313c62a859f0cb20bcc1a7899f133a0c3c2d48c47189619d42a9808d137e193c5d7850906a61edc3cd82f90372143423740b9989e302c620838f14921c6c096879309a230ec0738c55038a19641a782450afa1cb43da88250172066455d80c1018a23e46288b4f057e3cdc1578beb078a2e12122c2a70b3e267c17c89b90372081c0538b4f06ca092441940b9854e302c1c78a49038a1c6c1a78feb084e2c141f583ef07da2ebc5f582ed011602e4193836505362d3c12182af170904b66278c0b18820e3c52481c50cb21c6c1a7880d102e15f44c382f91372029c0968abb033218b418b8427160a0fac1f783ed175e2fac07182a7133e23e404586f3169e05f40dd8b8504860a7c2ff8ddc825b205c4c38c4f071e29240e2871b069e04b41a98f9f084a1fa45d78b0507d62fac07183a4825b313c1a78659038a20342be89b9014e0be40dc8817130e0e3c52482f30e36) (ReplayFast.packedGroup 6 0x20c09681bb031a277c2d98992837704b4041859f020a06ec4ef89e30e2a27020ddc43f0876165421f843b0ef2180446d88df0e12238a096c59f087e10ec096818d8c1e1652096c59f0ff21a1404680830056005c49d812d0bd6179c1ef866710ea077447d88d70b6a06ec0e58976825b020c08289e3025a279c38589c0825b020c4f18467025a25dc09b80290bdd04b608287191381020e09681d10b3e063454383df0105070e6ad82e120dd06360c68273025a1874082860f038e070c20d843503a9074e233887504de17ba0c6c12d03a6020e0c68083131d06362d1818c83a718742cf81d1045a04b408283670456183c0e3821d03a610840eac9730b46259a0e9c43b1cba160473441d1825a07442d285ab131d074646985a31189072e1d18ea2825b17a4096859f0346179c08281cb11be236c38a88ce839716a42d5899683933c0c0dcc25b1dbd04b630781cf0bd202342bf861d08ce00ac21e843b025a071c0e481c304c6096c0dc825106f6072c82c8ea90b023ad20e5c43b197e160466d41c984ca071e21d8f0f0b023c0a096c12d11e1071621f843d038e25844bf83a30e22250c0e289f2838f10fc21e83b107561c2449789491306071633b8d4c838710ec79485811e6906e621d8edf0b023baa0d1c43f0056005c80c86690af106362d0899682873dac773828b1ae9046608c89e2825b23fc2d388fa8233277c38b89768217259c4cb871713350416082861d1ee104160828d311ee2046478886190c1e3db40d78f72820b10ec7a480970216119c0158143049a094413f836b012639ac6bd812d1f6e0de408287470436385a0a1c143025a39aa0a1cf11020a3bb4049818c825b032c788810b1e6e10d44fc410b8216041412a812d00fe00dc7b882731d6d04b60858143034635ec096843b1e923db439e87351e22201c0498d308347042c08281b90345060e3d28fd4820b337c7358cdd0282051c0c18f5f1c2e37343088105092e1e2a0dcc43b1e92042c04d8eed04de3dc20d1c12d1e21063604d8d7a830739ac233813d028222ec70b41438c323dc2096c2711ee1048e017829482371294399896a8217042c16b8f1082170a9c21a81191e6e095473584190296259c08d8d7b02161e3c3c6873b1f6601fc7ea87851ebe00d470b81610f463732085c96708760ae415a82891ee6184c7b685b10215046e735814b0832007c0498d31094a1d0439f87950eda0ae415a80631ca1046621d8f48821716ac2d9897312ee16dc4bd4109a0b20772082c43f087a337466f8128820324f406640ff86522232072c63b1cf903861bc826f2049037e38588408193146c064851e815f26140a580ae81bb14a42958c3a81b7142482c40d99e1e2abc6bc40cb9e6e099478840c58d22152461e40bf852e033205bc073104d02be6de89848153142c800409586c602a404a8baf080202fa04ac0a900c216d404a8a4906c602bc5a783511fb616ec16a8c47189610d421b823f07720f2c2018abb17d62f5458282e51fea07ac3cb40a980c2153c1b180b71b162e1403085b50b3e02545248b4f06a23f6c16485bb188e2ebc62581bd0da602a42a8877718a21f8432d85608173197c0dd80b905f102a61a883d5079e2aec5ea80a903760bdc05ccfdd030502de05b838d012a29241b184831882064458240b7871a02545248363017213144218c511882137c61a80c5170a0b4c217840307fe2fac05b839b03862f52062c3b1076a2f540e18aba81730e3404a8a4906c601842da8435090610cc2cf82a7160a100406d8baf01722f541c382a5014e06e410f8b4f06a2079c080875d042102e61b1838d08660ffc5f5839711aa2e1205bcbeb160a2aec1d08399024631445ea8de105ba240204acc41012a2f541e6806b1576038c0738b050a8230ec294818d016e13cc08489010a4639ea05bcc41012a2f541e68abb00d6038c582818d01ce30ec294854101c239d42638c351cf6031c4f48a6f1b45025605b80af169e0d1404a806106c61a9c2988433098a13c461a838d187619944dc879f0f9a32ea05bc0af169e0d140308c4106c6100420183ff175e2c145f581e70d4e14c427880c5186a30ec13a86831a8102be030854e812b14c40538061188230d40578abb012a210c1ea84f10b6a40fc7c7872f086a30ec582840107fe089c34180c504ea2ebc5f58b4f0fb2079c1a29054812b029c1b18c51012a0d145a782d9111a23e204ac095188e01847ed4095986a01842da80dd0b3e199405381bf016e017c04a81e9017102de3328363106a045461d80e318821cbc582838d04ea0be439687d8812b06fc7f0838d07620e6c5c28beb07fe0b4c44740618ca219b43348bd5188e0b8c05b809506d2018460580cb169e0d140df89e50b3e16ec625868103d20b245d780df014e046408b80d900be1dd480d40df837e0d1417182fd07ee1e5c02f80d90239032e05b88a080c3025405b8669188e19b45ea866718a20d0c1d380610522155405381bf169e032c08b4061816e02544f2806101bb171c5a740618f2e229c0308b05016e02544f2866718a219b45ea83430cd2311c31d81bf0b76312c340887103d211043268f0101be30ea065c0730129018605b809513ca167c3368bd506860da43348c470c7a1a1407188a5023a029c02f80cb00c22d3a065c38307ed025652480951816))) (q (q (ReplayFast.packedGroup 6 0xb7e280851a85b7142411542d984e6226a120c5090baa08aa0d3c1a70481038628280e082a717441378df281c3054c07042d78aba25e216ac5cd05350b161628f11083a3bf2169c6db15c50b3e29f88d10a750b360098fbe858b10648134017802e15aa161c0170bc901b600b806c81db005c07640f1802e03c2160c01713110afe00b86ca857b005c47e42bb802e112a152c0171e490a6e00b8d90852b005c1614291802e2de213bc017091109d600b889884e3005c7dc426b802e1ada134c0171fc5098600b8e6e84b3005c3de4249802e3772122c017104108e600b87b8845f005c251422b802e11ba05ec017017900b600b802c845300247e542279a3a094210fc6c50711087620d82b884371c545a642158506081412b866284271744129418b8cf20d6418941898312064c0c7818b13fd084610882131846133c60d421389ca135460b4211980e300c2688c008413005c30b4203937a365c0c241fb9bda1b8429041f1802e3c6c7dc84aa83d7005c78d8f25095507a600b81f503f600b20f3c01712c640bc38141e1802e01ec23787b110923e320ebc05103f9074e137826b04d23fcc0e98f2283ab14dc4b141d384d209ac7f9826f04123a7a0e8c07700f60a7a0e2c6530389072e2f98f6a838b0d3c34a868f07e5070e1e8815e83771a2c6a940ef897e03bc29f41a3853e101c41540b98a0202e20c6c4691fbd03862e880e0828710f43c440d78d0e035a09cc3ab073d04de27f8c448233101c23a410588ee217a06fc32716f902e6323841e812304fc47940838272255a015c345017100960b68de0803f39246fa813f1b71005e000860f0c32187400b8143020a020c7b5801f1aea0a2421d8f430096333c6688091086a21d449280df1231007e01281ff0876186421f8595003e00ac00b81fd028604140418f6b199e3344048861d011e10d407f840310ea063419f8ee706c60a0c49289210e2a246200bc0910c3a100400b829d064e10da00bc0910c3a005c0d18434802f0464048861d086a090c04880830c32050c01281ff002e0edc4498ff3012634aa08cc0910802020c30c8ccf19a21874082829f0546074443a81a303a60dec09b90210231068e233802b04de094208cc1190346273438489c883471c3c38a89f2823327ac4f7870b1389024630c8091034609cc08c802501063ac40dd892f037e17a44b941bb8232020c667809119a221d44bf81050ff2072a0d1c091023200940ff8083020a023430c8cd110ea2a1c4bf81a303950246048861d023223bc01281ff03763f1401580170ddd06ee08c80250286024447781ff01060414233802b002e3cc413082591d623b9c80c81dd04a225ec2f3836b0389024608c85eb12fe04140e580910c321fe2048c119125e00940ff802b002e084c08c8025010617a44b981bf0121050e30e81428233187408c81438106186478541198c3204140ea8143038604620a1c143020a020c20d8f31004a0abc15681d50ff2075c38c81bb06d224643528637204106ee01281ff0106005c00f8075131621340318d2a8287020c082841b1e62009415781d5028606ec3fc81d70e321c344e641d79206250c2f482730daa275a0eac0830c3a041430c8cd1199e3c2c43a841b1e61050e3888143120d06f63388498837727bc38689ea82871c5c38885eb13e504b620882a081b303640968aaf05163b2a096cd5905063582085c10b1dfa1084729410b8836107472440258c32020c30e8f0b199e334408281bd021621d42f585e71e62009420d88ee821706f40858a87025a073c0d1412d820a050c0ea88df12fe0d9c08cc9eb0e362722085c1bd02860d040968083020a17a40dd836706b20d9408c81d713d6275c4a188590cb215442af87e1101a13ac08541d7828606f40dd8367020a07560e181cb92f61c544b741c38e2e1c644e241bb820a23040dd88de837b050c082836306be236c0de88df0e12238c014814306be0d8c46d8105037a237c38488e306ae22e4041861d1e1600ac00b8a87116207641d88eb111ee3cc412b9021031a3b9a0dec5eb0bce00944584143825a020c30e8f0b199e3344082814310ea3cc420d85eb0bce009445888ef11f6070c6ad82e11ed6239c2f98906804b020c6678cd110ea3cc421f8467004a25b430e8f0b0056005c13082591d623b9c0f0882b0d7626b20c6c467005606320a1c1430c1e06f4041861d1e16333c668810508ce119421e8e650842072c21a843706660ffc11586c720b224b20e5c105130625fc385896e837b020c7b5861d1e1604140de8e650e561084487828305123b9c6ba8995012608b20e3c09b1dcd06f6810840f058a07bc360869283771c64467418d84de09320a1c12d010618747858105003e399421088c1086a10dc4cc82c908061dcc83788b5011e050a096c43f08761de409688df0b2a15fc082860103961c2c467412d8afe020c30e8f0b199e3344082887503aa3cc420d81c68107187421f843b0b3e020c096818d0bd6179c0de81bb0b5e16b44c98779118906f621f802b002e10ec4ef89d311fe16543bc860311b6077449081bd05523a6a0eac43f08761a242cc887503a30c9c7f741cb887e10ec4f3877911c5071e21f843b12ee1de446041bb8bce0234082843f0876273c34485950b32180443a83270666276c218871112e5063621d859f087e) (ReplayFast.packedGroup 6 0x78207ac0811e823d5c7578ccb1f9a00dc13187470e763f4403f80f502823b940f08e0e86ff01ec2e88ffa840700dc75641b7813e053c1bc82f1036e0cf419b8ac08307101c055849d0be21314040837f1a3232d478380390306109c30c8f0b06a2080a0c1c407093a0dfc2628d1900723c1c65a80ab0be2186478583f3030637d21f9ce9b011a02043d181e102c20fca05dc5d104da02ec0d68dcf0f760eb21bfc4071e19060e0c1820388ea3c0a0f0cdaf0f46274404f815106fe078410144a98c323992251c6191eb1127602f8499880e125e0408098880f025c20384738c3a34b2203c46d01fa101c145812308ba069e30f861d1ed103b607681a713a1101e203861d1dd1101e203861f08da03f430e8e131ed2058c22e8472880f101c28282450001101e30e8f5a857f3b8c15f8f56874b24e47fd4381828e323a15fc16b13d90af66f982fd131907662858d7d120902ee01e84c500f609b44158995035a0f0c20383a50ada0e041518c5703b20ce419381f7057e0af405080bb16ed12261328ff6890709b40ed43b78ba209b44158995035a373c20383b6875b01ec2e8825904ae120a09dd05b02750b1e16383ac890b051468f448384da272a009c0210025120603b8079004911f67ac82871e7d042603d81ad0ba209dc4ca826d05b6050c66383a5021111ee13586e288f326ac37f86bf0a3510c62188e6087630a247ac8ead040e0a1c1318f3f05660ec4833415d84de05720f0c965091e078223ac0531c3610f48334473805e15da218c43108df1864733443188620264236c61d1ccd10c604b8e2f1cca3924144820707d206a47e48e3b1cce09dc12285050049060e0c1843088cf05ac81a8e010dbd111e2a2844688cb0ce42cb8c5287030e042e2889288a7141411544518512112e7e6843f9e26392a219ca6900a6419c70d85f1096e10cc21f80aa888f108434886f10e3910fe21d8289122e136c27384e5122620e42b7891e887b10e401682bb08f210ca21dc5f1015607441448910886713fc21c864304563b342ac8327066607cc7c6903b017a3862218c457103110be4b288e90ce2127c096c12d0a7910b6108800d0e260e5a215c07b04ee0aea096c12d0a7510a675481a91dbd0e9e1d38c56884f09fc4ca80d887830f041d281d8884b3b847828f2b047a382a211d06d0685107e4ca8e3a883b1e343d38a5281c33ca40708e0886431f1c19044179e8e012c6bc41a9840e06a21f7c17b052622aa1d9d05f0765030e061858484af142c11541a98352095c77f428187de0a241408ef881f7105c07e80fb1b4d105e6e980f71ced0c461398310882b246c28d424380f6090a1dbc3b71b25005e1378153002e21b4699405b8836016a208c82b132a09142038d6485f7054c12285db05f50ff679383fc880300f418b43fd893e113a1fdc671093d0fe619c8cd287ef18e464643858d860fda1a4c3850d860d221fbc6c5045504ee77d826f0ba20b9c1bc8251004e06c40da82a30fc60cdc192840d02761b7472385ee87eb142c80543f393da3b2a1f8c26504b63b521f7cd5d050636121f6c4730a350f661038fc887af416c796405b84ca00d40a6805a87a726541e6c1a3056d03ae227906d01d50d4622b87c286130c241a843c3874e3a421dfc1490dbd0eee2298cbe877331b472940ed8f46141403c803d02a23c6407640f189fa13ec23980f0876f0c9c15143b581ee02421d9c9691ac5091e4de88a4831720740c580748027009c0094243848e090c76d822a876315fc4ec43ad8592100467843ab9fce1bfc35f822a87531c1c3ad8d34874f26541d2c1a31b610d261a48ffd00f208aa1c9c7050dfe0c9431b86a482e7114c0b941e189fe07821c8c141113d0bb617683928027004c1c8421f88d2087a113c469044d071638881c4817f33ac05f402b876200aa0f5c6e903d50bae2b482ea8747124c6da41bb83762aca067c03d019d0e860468614873f367c49a40bf9a2e02fa00bcefb002d0e6e31d84be873318e432286e686f700341bd8397987a300c388800c872b18e435243938d8a11ec327439188f203c2157cc41187e1c2461e40f181e2130a064c51b019217e2155c391055e22bc15588b2855f0abc15688e4872323b445f82a912190e3e12d8eec804b00946b98e6302c6383a012c0251a8a059469f438996162c243848b0681b7141c06d42ff86be0bfa1c3c9450e161c545b543838ff223740ed437b8e1e41ca0b7c16f04d5087e10f86c5129903ae075802c846f2ed411b8bb686e725145ae8b5486df10440f3435590fa0d4e53e8ad915a90d4624a80d0869f27746af8c670e1a308a1a6c68b12e10d2e1a58c1917ed0d2e1a583a707362f8a1a5cbc7072a2f3a09cc34b16ea04e45e9839717cd0d2e20a903116e90d263628384868f2cdc5ab870d16b10c7e0b5814b063d0d163b587690ec63ecc2a6434380720c5a1a0c41913a9088e140816b04450bfe13982fe863f151c4e1402582d6009218ec16b1d321d2a10ecfd704390c6601a81471a6e37a218bc079013e00b2189c5071a8d0c3e1878f2d0fd637fa187c10f1706224456741e983d21672186c2cd01a50bf624b8ea085f7140482c42f5a0b20bce1398df285b7173c16d42eb8b9a34ea174c47709750b9e2e8826f20a10b9628282748533104414c40ed81da0612170c09f01a5)) (q (ReplayFast.packedGroup 6 0xefe78883bf1e1e3c0c025902d1e110efe0108f05015613fc1158849011a02e478683b785a63662091c43f1f6d019607b8043006a3f3c091874d0e92200439a80650b5617da0aec1631d6637ea097d06d06fe0edc277812f02b90ede83682130c410ec60db8f5c87231a641bec6191e610de60108f4a8613053424442b380423d4a0a7c265094900261078009000a3bfa004c283041e0acc77f879100121dea027c10f029e0c240274013821e00e424986a107ce1fe400980d286a3377c1a84203840601fa1b6c639092a06ea1a8c10f0072124c6f786a0826f124c09b4341888a389a0ebc58b03ad0c766ca81a11c2d0c5e0b581a085e300847a842e58042349206bc82301ad0b8e79f84591a4d0a7e1718632827f37e41b68ece817718ec3cc40218176008409f8e68850f01e4229413f8c1e04fa142cde11b3a00943b241c7838e0a1a09fce6700430204010806782a20002010c1b701763d7405d81b70002019c09f8021012e020413b8fff1c2a3c3c79a8eeb01b208f2010c3f3000202040a88067027e06dc01084c508d600e414281fba0da07ea142c0bb056e38547a38f650f0a0a1425340218002019c0db80bb056e02040bf861d1ee61524451822b0ba20a7c06c8aec8033006401082e510e504fe09f82ad800208260408150827f0004033813f02b2055c37081b7017602041048e57055a372c05d8e1507023d1a156c6191c36419c02983fd097218dc31c859706661c040be8868841306dc05d8dcb036e0004033813f02ae02ec15b808102fe04f426280f90412386c833809701ea0a7c15680d914010ab670c88b70c9618642cb413f898a06dc09f8317055904fe03381b7000202ec262808102fe0adc7ae86190c3a0bc43708783086a0b145338aff027e1a4455a42f1898a186429185ed068202ec18e846b1ee60bc41d58354868311a42f0851e863b02ec15b822b10ba0bc60a3862485cb21e426a888885bb06244fa82e514cd0aee008807483f7386c15d906682a3187404c4067836e02ec7ae800100ce054413b82dc82a3019c040815105e200043f9833d010f141403c824504560bf40fd4067817606dc043800100f20c7412b86d91a5e372c2e58f350086097c033845d0c323daa18ec0bb1eca34bc22a8dca810f06dc04382ad81763d72104c0bb010203e47b284171c3d021e156838d0a0a00040db8079017613141228209010e0c7430e8dcb017605247878eeb01363d1a18ec8490c320914115838d012e386c8338ecd0742178c21a833301920d2409c408781763d9405d80971b9605ac04083bf0ed23ecc06c808685bb1b6410442ad836e000405d86d91e6906de3078000821b2a9454982ad14ed013e04f814f021a0bc41bc81b705ba19040da8847081a013a18bc4ff085d04fe6ed813f1c510b96079819b03290ade0b1816b1c450ac64f285ed01a50a1e172820883c312ec72d8e38838f141477881c710920782120cadf15d60ab457d419594122bf40ca8a6a84531084158422392ca0fec474421789fe202443441c78a0a054404f87a313a209d478c8261030a0df419e81c683c301e412081c78a0a01e4466851c8177071c05d8081098a10c424c803b03c20fa414485f11cc2186473282871cba419c70d906d0afe10ac71d8a530ffa200c7e8874f045208ea0f0c0bb080e39220e3c0bb1ccd06964158995035a0f041db410980a6108a07ac26f0ba2419c30c843909de405415b404f809e0d0a05dc4070be2020400080f50512042405d80f90132069413b829f0c320784111800101ea042405d8147034a186413b8287038d078630c85f1080e020413b829f098a419c2198fd900de287c50c84e51435069604084c5080e000407a8289021202ec0a38467013200d430c8f61050e3d048338e1b0afe1ebc0d28ee504b6294c3a1807e834b02041bf88450a0a3abc012818384c60f6205dc10901ea020426280010176127420385f119fa060c6e28277053e36cc30c8dc7050e06a46df8dab007610ca0c1c0bb01ea000481a874d0fb618646e384471b99042607a8081000202ec24e84070be20c1c6938dc3198a03e42338f570c3211f41d89067007615fc0848f5f1dc610842a48a53034a1dc440140f581021314000849d080e17c468c8f0701ea3c2413b829f01b23b2c30c8f0b06a23c0c83384330afe00ec3c38e9a81eb020420380bb1b72051c07c8f07000217c42a2816b07222b9470f8df50ed2012c2828fb31e06021c1bf80d8817700040c18289080e17c404083f301ea02ec14f81e108fa085c11182871dce026c09e814b11d21b8479842239e8613147a484210a921a445d189c71765085e0c183f3042e0a1c7e6831d1ec1085e0c183f30002078423e80810be2101c07a80bb1dbe07247a08341044609cc18281550dc2410a0f0c5f1093200e40c183f320ce014c21e857f08720c5c78a8e0c81eb126401c818300020fcc1d8843d03c203d413b8429050e3ac410b8ee6885310a47a1443d893200e40c183f30512101c2f884c520ce014c70d8a69087a07442198481119622521f9c61900010d062a2816b206a1d2c3b687df06821c9c79441e18102060c0b590350e8e1d2c39d87df03c20fcc3938ea887e740d43a587df02d627b43938ede83c30fcc7568ca11d5207842538dea87e700dc131807f02821c9c7048f3f197a) (ReplayFast.packedGroup 6 0x3ad47b5816b012e3c3c13182070eca1c7c70a8eeb0ff617447b7400780ca008c0108097000e3d3c7a68eab1e0a05ac1448182800f00cc0008097009201940a3802320ce386c02980a7010212bc25a805d000e18e42ac85530b221fec012817f034e03ac038806f206e143c35285b5064a0b74151815702a6036456d8aef15ce23645754049800200cc1bc8f9300ca008c7568f5d057e020404b80f51e0e3cb47af828900b5008e01980230c32403c0244023836e008c024c0491edd008e0248021036e3d4c0198e1b014e01240db80650046039c07980970102419c1e689950c8641b401d8053069a3e4c08980730146165c1998185016215c42ef80791ee6040c075407980f20e92058c065028e00d405381dd04aa09cc03f8349058a1cf439f87530eda3af40ce81ab16c6098415b40a38c72154c0914023812e020483381b7079a265401d8053004201d42dc89a70c723d4c7c988dd014601e405588cb00460adc44a88a9113a16b414040a3a0ce014c01d8075134e156431c80eb0ff6189c7034049807600cc04b906700a6029c01080810be201940a38001079a265405180d90c3202c403a80490b72269c11081fb1e9e18e4354843b123e16b401140b1806617c405380010c3241b40328147014600ec8338e1b01ce02c400381130c72154c47c812383ba0c440ef40b18be200ec04b802101023d340fd824702d6069a051c09720ce18647c980810be20f3401d80530042028c80480eb016202ac144886502b2055c13982f30ea234ca051c5cd1d9a269c70c8074809300ec01980070c720174703404795be2d140c98b34800f00040408007012e0542003c033014601047f4859706661c142328081030a0c9c22784af0eae269c32180470092001c09d805d14d201940a38441086e048c0b581a720d63d7c788829b05121b6c4028d8f1c2d048e0108f61199a33247b38f09051210845d08ae9163a057422f40a38066119409d805d00ca110401080810246419c04b89a70eae165c0f28327066610dc0c280a31ec233346648f671e120a242108ba115d22c7422f816702bb05a410683208147057481683190146385c3e780ca8247048c694405d80ba04ee02f82ac825f1874000405d80660194053812f1c36113c226804100ba05742cb8ecd0c4e1fec682412f806629a40328147014e020425784b51342411c000861d011a02640299067025e04840b1817f034e062c2cb813b064e0ccc0ac843705b9062e05386390ab2154c2508ffb0a26246c12a8764825f00cc040861d0132419c053812f0372062c31c855909421fec707418b8102029c0198065028e187404c818b20ce014c0468a69134e1d5c2cb813b00ea0c9c199875f18c2004401d81e7086e3c7414481c903a207145cc8a1503362e5a0e8cbb1143a066c5d241c9943206445d341c591b22c8c5928b1d164e16b40e241b98102029c0198065028e187404c818b20ce014c0468a690372269c3ab8597027601d4193833318c200ec0c284371e3a0a241208ae715b62364577412f8066020430e809920ce014c0468a6900ca051c01a80a702d606e44d387570b2e01d419383330076061421b82dd027604bc297807f0e723ecc7ca8f068277124409d41b9a0ce014c04086390c8a15642a984a10dfe1fec0bf81a71ff603ac289851500e229e41aa8e24834f02ac0e882891129062e8338053011a29a433c84a11b321fec0bf813b0aa6069c0c5807505e634f20d3c679002200ec7fd83150a2a37cc1e582dc8277269c15d829a81c3151c17740659cce12a40108e5f08da125c0198e61012e3e4c03280a7010238bc7338e49084e0fa4735805b01c20a12032c065006604ec6848e691c76419c145825d0afe293a09dce6700ca00cc040861d1c9234247348e6b01ea0a2402d8e5280cb05340dc804388da3922019c03300860532019c043034e399409d8065008a116c3e2874f1f9e09fc67980330086399c20f8e2e83730fa434c41a78276017c040861f013104ee021813b1a1105360db8e688277019402181b7012e39a47338035014e39847248fcd07d21d1c39d807f05960534070c6d91ca5019672e804381c206dc02180650276025c697413b836e0e0470a83b10a0a012c0a380f702763d941e385471ee504ee0db834108b6187c7b5406581c2025c03240a39ebe40b47ab406580860e04025802100ca34946828c7718ea01e469381231a52095c05183b71a59028e24580a2824740b4698406580863c5c0d380e0808706dc0708f47012e348c0218edf051601947a2861b1e85010e79f81b71e8e010c7a282771e8240b47a440e181c23cfc0dc8123036e03840a380a7010207247838f5b1a4e3f3404d8ee30e8e04ec39d83091e5907260a38035014e02047838f5b1f9a026c22887471dc63d6439d822502763f1403f41b9836e03847ae412381c2383407083811e7d03860db83bf0782048c0dc8f45077e0f0409181b9028e00d47a090350e8e1cec3b1807f0c12099407081c88373051c01a83811f9a11443a3874b0e761d8c3b6807f04ca06e41be814701021b64012831d1c1d06e60258f63205a3dc2091c3bf07820a240a381b90136048c00082770c323b9a0dcc289028e00d4000827703723d244a0807e87833dcc1df8f47028e012c04d83c11eca0f6677582771edd0f0618b8e011bd1)))) (q (q (ReplayFast.packedGroup 6 0x96c00440038006320a0a8c003190105360018d3e8297000c6ac41458006354209fc0031a7104ee0018d68824f000c6bd4125800635e2091c00319e904860018d748227000c6c34103a072182207ac0031a8903be0018d7281db000c6b740b9800635b2058c0031aed029604980a38006358204fc0031ae1026e0018d27012635c202dc05b0455021623485cd0b9e17846ec40818172050a03ec7a105be1e8482c841480e719142ec893680a7014c249810f08c2381c31c89a680e3192c31c8569151101a63788547184d01962f5852280b70634020853a809f191c284804101de14ea020c5090d7a08aa01bc64b0bba050a016c63706d9002e0bb90290015008625987f105a1000e00080030411002e28585f503b1001e78d82528007025c0014005807601ec2e8802d0786265441585710ad2068c151833b05da08aa001c00b0042001400380031b7237141448dc91f2618646df844b1b8d000e000800b000a000c78480371c6e3c0c724846100a200840db86190b363c2c2c08041009e10d41628c0516762e042d885e91851013e7ff8f068083002c01b8fa5000a000c78482db091a32d40468461021e0b3412a804106a23c1a020d059124d000e005803708c20144020801d1f4a043c01081b70102000c2468a8d0002186416d808d00b60954131825b04ca0194751804f1da901963dd8e930ba20944366824c80b73f2c3a687950512021415a804b040e016c7178e6b20b20b64085405b88420b147ff8f5e809739942108f6c8007002c01b8461008200847e587470ec61cec0028e6300023d5c039804902c605040928f2f00063e8201bc00b0042001400080370fd6124c02486a103fe02041d78e571e120094797828904ca3f2201bc0011e0e07fc00580051eae3e4c01b8e611e7e3b8c7af804b04b608a201bc00b1f2600840db8081009e3ab479f826301490086010800b036e00140038f651e1e39a46e58f931e8e3d743f583d900923b6404d4021836e3dba005c03700423c14002802105e23d3472f800b0c323d3a005c021198633040038dc1051217c4040800b1d56013c7a58fff010e1092027c3a70759002e01081a91dc209dc7a5400580420014782800b000a008472f400b800a002c01bc1b70565002e00282f1206a1d1c7e887630e760a240b580050a4a001c0108081009e016c7558dc11e9600dc11d80ed0016360c70540378042001c00290350e8e1cec0b5804f00b63aac14485f10aea00da02dc007004227b40198141029637047958ee11e9636bc705404f8be20014003802104c6096c1328eab006f008404080711b8100ce01b83e4800b001402d8f0d000e39240b580651e0e05041a280491dfa0c7c7884005800a0fa4019814d1cce0a2473087eb009237841dc8c5e8067001c6ce40058a4a06dc0038081000a00cc12a826304b604846488c931b9236ac6d9803b034a353c1e14033806600140038dc3000a06dc0038dcb1b920a2402786d91b1a0b2c62f404f800e06dc6e5828902d615d46dd400582d606dc0028f6f009e3cd40a58f5d0fd638541a28dd71ee5013e0db80491eb900160b58289206a1d1c39d87631fa2013c4f6825b04760014005800100fe360c0a5830f1d460124756404fa06a1d1c39d81b70102000403480491dc6013c1d382631d59013e77183a7009e2b3c1014069a06a1d2c3b687470e760a2401c81b7010201a403e8ee31e5a01ec0a58c5f0406383404f802c80fb40d43a5876d05121fac76c8c5f062e385a034c07d062e032a02dc0071b7100ce02d80a3006601a40588e12814703d4019c03300d2016c003861d00cb37d46dc90111e0d00ce019805b00ca01a40818113014640444f887470e7600bc091807f04c6096c1328ead07ae3b8a091c03300b6019403481030226028c808807d0d32128a051c03300ca028c4f8874d10020a2400389811b9904860038dc28227001c6c68e0d009237fc13286990c323842081ce13016203d60038dc8816340447ad402d932a06b40d1802d03ee0a8a051c05b00d201cc0038dc480e7383c8088f5680d30194017803300d201cc79780a313e23ed47d040a380e601e60978f0880e704bc0348065005e325c3a3873b00e63ccc7d08f0c80e700cc02d806500d204bc64b87470ec61cec017816d0242001c03c80731f42028c6dd80b104aa0fc42e8882b1c06087c49840b1805e3e841c840a380ca325c3a3873b00d204bc0908fc51fee05041dc40739dfa05140398485024e0dac74d882b1d9501e6090802f1e5a05147d08073024e04fc8118e9c80d301a424b80070c3a3722034c07900b6048401985f10102124c0aa83a308f21b840bf8e6702c6050453680691ee101e603280331eae325c3a587df1cc2218c7af407384ce05147fb4065841234b202dc2e505e21864019805b0be200840408f4f00ca3aac30e8f050d32099412d80719e560e9c770406580423d3c531861d1e09016e00380211b8100ce01081b71ea606dc7ae8023036e00cc808802f1eca385464b87470e76016c79a8fa100bb3dbc30e8f0e80b70e8c3708f6e80931b841d14033800e372a011c1b71a5d001e0038023027634b2011c08102a2001e0db83f30092019401180330042001c7c9809700b63aac0a3802105e23c1413b88851dc1016e01980071f260aca003c0330092019401180071eca) (q (ReplayFast.packedGroup 6 0x29675889a51d16221472140a3825e3a0c7268da51d0d00ee01d80a314be1c6451e40a38e161c4c51d40a194b2069452a409f802205b204ccb6d16ca17cc59240398022231c01c40978006022c4dd4081869e020438a870f0e3630ca040c0810e261c646384081985e1c2c618407f825e340c033407b825e0fa47244077841e10640a78265128d01d65c88b930e2a2e32038c01104da059c208405b802213fc02d406f86523902033c00306520cd40b880cc80c329fc56881bf1531014e62780610d45002610782a70962002473b8f7702363ce2004c1af00123bba028c45b1e0500ee52c8a570e1a28e201cc1a107c100de7308003006e024c01c802505c500e60018093004603f42628117148615247af40378006024c262895702b2370c07c8037022e27ea01bc0030126370c07c815912ae131408b849b13fa136c4ff402d800602a4008850b04710096008800300b2142c763822b170e02a200cc01109fe212404040138006024c011401180ee000e058861901621874307809f000611040098121024a03b405181270b02115c0d781690d22008c6248003088200442cd4003800605dc0584003800600940924003813e02c405c861d0efa000c05885f10c3a167c00980230072006470d90670d1610e421580ed0be202942cf8643016200442cb80f5029a052c0a0881f110a04ec03881448033000c0e381088027027c00c80130c3a02c2009c025005a026400180390026014c833402d8006124c0338e570072043c35087f907be0c32012c60f01610066001809f0926023400c861900ce04dc72b8113021e05bc01686e4803303bc04f8003202200943098125000640440bf849308f204d407a400585ba06240ca819703322812001c09f01ea001409f80b1028e03bc30c8121000603b407c80b1036e187409280a3024e412c22387db0edd000e001815101de183c0928085024e0384143814c800b02c430780050c3202c2002c13f006a03d40a3812500ce048401b8f93012e02e4052803b00fe00643a08145100233640a580050c4100de0338097014a00dc01dc25b016209dc0a5403780ce025c052813f01ea03b407c8035028e01fc39f876d2096049a008c05103ea00441a1814d006e04842628327012e03d401d806f0b2602e41b8812708ae0312037c05103ea0d0c0a6806f07a602c2037c0a301b2052c11e813b1efa09cc058403b8282028c09081450372006610380330e821e545288126802300dc0f984c500a201bc0508011012e01d401d8121027e03d40a280a301f2081c50684e1141d004601b801900de048409f80110172115c51f80f901e9004626280370032004404f80a100de01ea050c32706e101ee70d833b0672028481b850100f6146a050ce5709fe01ee1d0800080df131470c4011802207cc2628e1906660c9c197833b2075006603784c500323862037c1f3064e131401b900506660cbc19d83392076025c0088039093601bc6a58a4680df131419983270672386c33f849f1a1e18dc3388679044609a400085e3086e1c04434817d0256231c09c813a803307cc028803703ea0ccc19c805f068600e40be80750ade0304148809b0032386c33f89a110d20a844744019898a352c00c80f50282053201bc0f500a2017c04b80370136131419c858d1a96161c0fa8333064e0cbc19d85bb086e084452382c51c320304148848f08d62a0a01bc4c503e6025c028858d0b0e07d40fc81d7065e0cec02f809b006e386403786190b76037c050807b08d602ac155899104f20f7428d40a1898a02f40f4896503c2148c050821102520b1201bc05f03ea07e40f981d7013613142c68333064e0cbc19d833920760b340088037098216ec265403786660cec19c8e5709fe0a8409683a10a7e085c01b817d01d203920b4c169138e17b40b587830fa23f645e181c90e321c4c63741c99786318c3868c64838b097c25241b98146098c0a24131881204c40c041ad8c6e38f20d5cc25180609ac23d81830ce230420d4c28304b6107415a41a780ee163c79d8faf0eb217ec4558535045506963848a5683470ca419a833900da0b3a0d0c385071506760ba80a91c6a0fd20c8c43502b62a92027c07704ae181c763403789fe016c027803703210206169808d09fe08ac04082d4832312fc10b83350e01039607283ec8307199c37141559686149c5a7415383061c643898b6c82473c747bc81af1f11040e0b28102813b01dc1d0851a8047008c04d8d2d013a345412285051a0a054c684409d88e634640ce812300ee31dc63a81551a421b8468481911a0a05044428d0b04e601c40b38cfd006a027403f87390e7a3ec43a983031a520b6c72b807d08fe02cc692415588e634641418d09032208f4682415388e634640ce81410be209dc69481650eca33f40a984111a1600cc39f876d034234c20a9c2770dc209bc0a983a302aa0ea469889e106a9067663b8c7504b6098c1328d2d1a2a342c17d8d20832311cc68c85050322096c69682451a29064669685051a1231dc63a8087048a33f468a8147006a01fc3a0879508e6346414182b5084234c20c5c01d124e359c13c4185946e300c0c88afa83072d043858b3e82ef18640904135826a049a0b6c67108f505ae25d84c10c760ca435441698f0617b472b416780e20af435585710535058e03b826882bb) (ReplayFast.packedGroup 6 0xcac30781c70c32004c091801f011a03644f2817b016e01c40068ff316862d2c0238b450a4e3a12029c60f01921864193859b06521304192832b038e004c091801f011a042402980d913ca05ec05b8087001a01bc0478241003a052c0a380811ecd014e307810901921864193859b065213040e38013024604140768093148e03f4346816d1cc61bc402940939e9e01740498eee81db183c00986190192048c0e3832909820c9c2cd8109020a0cac04680fb010e01bc047801b001e03b45238f52820b290c5248a19148229142f985271ece3a1c2a48f8481931864307906d02de3f6406485d104ee091400b817502321fec1138d8b0bd602047aa40c982d205bc30c860f011a04140b184ff03ba045c01285e30bc2181c76680c9022a053c19980df007104160b4816f0c3229a43078141029e0414621809c82831d5c0a887dc8233183c0b78fd902d2186483685d104ee09140a0801702ea1fec2818501044e1d5c6c58411023212f42f5863901020ca467b8f671e6e39ac2a2834a82eb183c0f5875b042505c67f9812e82471d140918f4e824f049c72e416d9d1a0174738416583de0312011c0570046404c4938359018905860718369020505760a58b010a4e2c0a0a5c52d01ba30da066c08d019a182c19985988293015c02a805f018a38cc182818a828f023436d85e10bce0b5c0bb41418ba213bc129826f039101460d88050825b0cf4195805f151904ae191832d0fe904a609f8182824f116472f41258e8a048e22d8f3c82230cac1b281111ad63eb2073c0e706d213c408140f381e606145038193148503ce07981850336063c58141218b7e07cc1b380c4823b28e40318b36822f13fc424816305fa027208ac16302ae088c0c6411386c2040a087c0bd07e9042619383250225017e02f81148207017c08e403f80be00fa06cc05f022d031602f80d8809b017c0624023809a008a052c0a5025503d614681908137048c04d404b8096007a076c7f90561005e344801681cb0e3c00f407f866201fa059c147034d024e0ae801e80f30fc400f40678662019a039c1b500e501760d7801e80a3015c0fe4045821237da021c20f003d00d63e0808b05cd007e0968043006a007c04980230c3203d4028804500f205c46c581990a8e300a022c03502ea049413b8019008603b4094801f01ca024c0118e2b038900d60928035008a01e400cc16d003101163078125006a1b6402481210c3203d408780930046007c072805d008a1efc3b18609008500d60218129024a1b8400f80e5020601e47ff8db71cae0484087847f006a02cc3aa873703c6004a081c01f01ca2934009401f824a049c0468059029601e400f80930046010c0968087021e05940a08103009204a42a289230ed21c847cb41038086049400f808d024e04b4043810f0282024c011814b00f205d4081812912461dac39d8ff7038a05fc20880ec820704b4021801f029601e409284930c1e05c423c81991b1601a402e401f8242049408180430126008c00f8175029214140a5807902c204a4096837f01da071439f876d0332225a0b0c12502060a1c093808d010a04b2081c01f0242052c03c810f0126010c01181990769007e092801f0dc204b200fc1251b6e04840cf814b00f2043c0b0812100b20494093808d0086007c1fc876502060954094812d1fd2186404285ef0c1e34ca0cfc14b00f201640928093029e008c0218db7021e1d840b2876508fe09547f4851b137e246c096414b80b2049427f819f029e21a40a581e9829a079e0208700833f079c049802302ce04a43b480bd021e058402180fd0282067c2a4817083cf04940f382770259079e05e810f02c23ec4021812518e60484076848502ea3ffc09641e583ca1c6438d8ad483cb2b2438b8ac68343057c0ad803d05c1054e0b58540825f054c1a34051825e0142008c01106dd013e00881a08007013c00141a7834e000a0d5c011035506460978190834700440d1418b825e062c00141e1825e093a0cec19d0005058e0b1800283bb004416d409d813a000a091c12f02450106008804083b3004423d41d7802207a20e8c3ef000507261218002802f005c00140eb802203aa0e3c011075503c600880f0837f0eec001417382e6000a0dccbff0005069614c8002833304bc162419790b6000a0cac01103cd042e097810a803f04bc00f40a98152000a080c101000502fe05f80028313368400140cb825e032a0bfc12f1f8903fe09780fe82fb0044161406d802201b2066c0cd000505ee0978fc0828700440a1417980220b020bbc011074105d60978efc82e304bc788416f9e76000a0b6c011054905ae747800282d33ebc0014167a066000a0a8c12f1a05053e4558002829b20bc001414b80220a520a3c58900050516097823e827f0044135413b9052000a09cc011047104de008822e826b04bc310408f811e000a02bc0570005015602a8002825b04bc786412b825e393a094c12f1e09049e0978cb4824b04bc7834121825e36e208dc0110455044e097829c821f04bc6fa4109851e000a07cc297000503d60978f0a81df04bc13e40ed825e3b2a074c293000503960978f0281b304bc11840938126000a026c04d00050316097822c817b05d400140b982f6000a058c1790005022604480028117022c001405980b2000a055cd110005))) (q (q (ReplayFast.packedGroup 6 0x5e1b18630800f00b40094005801a01240098017000a0584003802d825e00ec0318018800f02e40ea827500f10016024800d000e013c03c80170bae03e4016813b031202fc4b4801d06d209341e2800500b5013e024800d002e013a003c335064a03a40e883710d4e023c31d801d097e20442a08613000d005e07f8363063601dc31886a70a8207441cd400d80120124009808d002e059c00680df06c60c6c03b863105920ffc2a0808f108e04ec12c897501ce06ec043400d802e059c024808d0d0a003402885d701f2062402a80570c1e184c08d804f04e2206c37e83b30202047c34f80d680a3002400680170092004c0468259009e01e480f8f1b029a211c00e82530426063409a897501ce06ea027c013025e00640278540801b005c0b3804900260234342808b017202c4006825900f204bc00c806300760da4073833f00a206340d885bb073e074c126400d802e007c02485d70112004c3078613023600347f98537025d005e024807100fa005c022c04901f2175c03b8013025e006413a806300760da405f809501c604c4022407d80e201dc0098705025e007c102807d1fe6186404c84210125014604580e300a20cfa049c705012d01f603880770e0a004c097801900c600ec1b4807d0092024c34e866d090604d2049c01300e201dc097801900c600ec1b483f30d4901c6004804906660c940748093012a01c430c8f5a8133002473f409780123b0471880691d750246074808f082600741bb80ef049901c6009807102de007c02480e9026a02444ca8170812b0024049808d015609d430986a50c7618dc31c851102e61662049c017038d024602480e9064a0ccc3188087011d02160dc83630d0a184c2da8639019901260db8049010a0ccc16384050806053c04783f3010f004c00f85b50ff2166c3348e331fe602440438b5f16ca02645a685a31ed502465a98b5916a22d1458f85a30395021e00485b50cd21c2c04a8b67010e2d82042c04907e6004c038816f003e0c9403e87f9010a0e4c0a68e331fe602445a68b350e322d12048c00900962cec59c80878b463d62025c013003e10840258e5d00ba39a2042c013025e010c041407b80f6309a038c325066616ec1ca85968093012400f404f80c6039c01d4049802601dc03c812f00860124210846f0095012603b8079002604bc00c806300760da403e85310092039c10282010086013c60e8c2b0cc2020c2dd80711859020e0048f5880fb170433486a4809f002403c8077002604bc00c80630076039c0b4804f183e3d740048f3f1dc6110c0d4404f801201e403b8013025e0064031803b0a62012432e80e706d20234342870b0d5e305c264847100f614940548153012e013c07a833917462f8c1c6805f17d2029c24387c911d6242c68d82830ded01ee004807b0de23d7203dc0091ead006603d8c090032302a03dc07b187e1c4c628407b8e1a02b203cc1e7032901de1b187f480e70e1c1b940718886030a037c009037901960048c0f1cf6150c739405b80123982029c0090c6a18fc37140498092014c62d870d18b1014e389871918b9012660a8c130e163032023c009027a020a01fc059024216dc719403386560cdc3fa402f8e4a2f6a00cc70b1805003607c85d7032e00340474017802212ac09d400980120002006c11b08c60782004c0130012183c0df8cdb00ba186466840098032005c28b813d0012004c30c85050a02140c0468085001a00bc0198049033200fc00f8ff70e821cfc3ca876d0572010c7b68f611bae3842019c01f027a0034307808d02ae0bd47f9804704c600cc3a087390f2a3ec415c84211ece37343048e16808f36ac6f58eb51d5e038475b403f84aa05fc03c807300f900be30c80090026005c09e802f0032145c307800d038e14142808503011a02140ab807b1cd239ac7318e6505ea1bc4021804d16320f44097402f803e0024024807b1cd639947298ff70086087200bc60f001a071c0048017005e00fc03d8e691cd6367473186f109260194547403f805e006428282cb001201241dc402f80321414004802f1db20124165402f802e00240178dcd0092124c6c581990196148c2f58a84805f005c0048013003e003430c802f1b8a3d8402480771e5d00be00f8421002e183c00681c70012151c5528acb1b161bc437083a31b95005e009860f001a00640e386190a0a029c537802f002e3db40238f60802f004c307800d0032141430c81c7014e29bc01780f7007e011c7b98e1700ba024467f8f490332039400b816e807f183c004800d0032141430c8013038e029c537801f005e02340428f6500ba3d0402c80eb00ee00fc7978d4f05e5011e00f8421076a151c1808e14805f01ec7348e6b1cc6399402e86f1008639745478a7f00b201340e680ea8033002404680850235003600c80098c1e0234064800909fe016c0d188491a960272004c0c900121a2c22482e90139002630c800d06e2183c0e380130192007c091802f00e2022c0238a471e9e010c029804d018a26541fc86d90011014e0aa8b44808f038c081402f86e23d9c0238a47020603fc216400d8c1e071c00980c90c32048c01783290982014c2e8828700de00340388047020e03cc0518e6c808f011c7a7407182ba310406e8b04808f3e1402e8f74801b014c2e8828700de032419484c1064a) (ReplayFast.packedGroup 6 0x1bc02d801f08423e04004800503b219cc36480370a9206ac1ea836101a10096004801d064e00142ce81290b91006e09a8011800a179c00286dd0dae002c00b801500020c9c008835d06c61864351801f02ce166c01285eb00350096046808b02120c4c29f401b80123fcc00d8421163a2d0459c8b2b16762c442f981c11d81006e7348e5d00ba020a00cc0090a923d2a008c61900120044002800b002e0054000801900b21784012811b20da05a429a808f021209441de83c9159e1e0200cc0090016005c00a8001064e166c00f8ff3000a1b7436b808d0bc202a40a18b470c9e3ac44d288230212029410c83d5079e3dac53d80610be629c200ac009000a1a2431a86410d0a014c6d68579168e339a008c5eb00090006004808d002e002c0028001002219bc00c801b003a00542e48134802b005401381d7171207d40e8833e803b00241fb80048037002409480048023001400d80090002001436b86dd003a023400b800b0022366432786190492155c0da855b0366007c0b58ff3011e2d1c164821901490046008800480330024058800500320024002866f011a00240588055011e0ce40028153026a076425c85c90c7226d200cc1830a1214fa000c001000a178400c401b8c32061a00cc0050dba1b5c04681430c32193c0c3801900b2007c00d80218c620b24047401b800a061c00b800b00123fcc10c8e608033002400286d7002e002c00f8ff30ece15742cd80df00963fe200bc009000a26ac35a82a1029a0ccc02c801d002e18e437186190b36179c7dd4017800a0a844d58687065a1ad400086dd0c9e00462f081428017004c1f9804c800f00247fb813d159e3ab401a82151dc50016002800706be1fd400983f30019001e004800b000e3982005c013000a01640058081001e06940598194801f07a40e3400b824205ba003c00b0012004c00f800500021084003860f1eba1864026800d00f202040348367039e0e7404d81651502265401c400d86660c94062400b80260014000800704e6186402640078012002c0ad828d0216004c0028aa5155a1c5455581cf0242171c5538aa9000e168c041400b8012002c054810f03e20672005c00b000a004c0ca81c706660c9430980c480170014040868506ce153c45085c70c7619ac009812102ca0134062816f00ce015c0f684c3080223e427b400580260034002800b001e00445b4871b16ad004638b871916a9003e0028b3d167e1c5459b400b801a0014040800f0022071c03c840f017205340a7801b07e6002400f8335064a040c0218f4f1fe6291c01b8d4b0016033a008c0430102183c30981371e9e084400f84211d11003e004800d000a0234262804301021a1c00881670082007c1058205002e046c03681390042063419283eb0172053420584ad0036003c00c86510c72075c01484fd00be00ac2ef8677026a06b406a8567046a26c41c6802d084238ba016c02f0e4a00b45e7402f97a230bc13d8be4805b1c543928bd2805719ec2e4830b1fe500a633a86791c6617247f94019811a366432789090269005e0048005001a020400880412042007c28585370a66023c27d84f5001e007402a8057002e01e4192805f018e030400c8f1b07c60a3200cc005021a079455687151555005e004801f011a1a1c37e860f0c260cfc7168ff306b626bc0ef4011801206540e384ab00220cd419281a50df6183c30981390372006c007801d003e3fcc078814900be00c4288882d018204ca006c001003200340098d8b025600cc0ee860f0c32007c00b80050a7e01cc2838ff304e641645404019801a004c00281b71a86007c039804300321314014802b00c600b40178a5f0e2a2972017c70b0e1e296a016c013040a082c6c5838d01fe0d84035817b0592017c1ff80a7005e1c2c3878b0d177e2f745fd82a905ee1acc0168b8e805f004c1028d8b071a00bc5f0872518e100be00982050416362c1c6871517822f7c5fe8b0f0552197c17c86b100ea00b63cb814511d60dd41a94029802608141058d8b071a03fc1c482af00c602841b0806b02f60b241ff8237055200b4014802f18d100b6633872517b100a66c5838d0e121abc5eb8b8b17ea197c17c81450f2e2b1c4758374803303fc0898065055e018c0504017880a01e2006c0130c620d841ab8005001a010c00b80630052100c00c802b80561c2c38a8c4e805731343878c50805318c41ab83610086005c0318c3f0c620d5c1b08043002e018c61e863106ae0d84021801700c61c2462084030031005e045801714ae286c5118a5500561c24508802914b1005e201808b002e296c3878a5f0033075403640178e161c5450f8a5d144a00a40158a12801b0014039800d000a2d2c10d8b44801b100c318836101fe003405e8010801b00240c0853909ae13ec7a5400795722a8c38c8ab0800b00240098049001a36a40028065002e00b401d800701be03fc1b180770592044c1ff86a71f0e023c0a788470c761944334801b001e007425d859d01a6094c12581c308d2011c5498acb157e2b1453b8ac9152e2b0c55e86af08e217cc14f4007807601240068005002e00b40328013000e039c0b48019003e049c210807a807701240068005002e00b46d480130bae03e402281890156183c042803f012100b6255813b0fa1005e00680050026058400b8011000d)) (q (ReplayFast.packedGroup 4 0xe004813d051a02bc01e8928800300247ad80050bce001400183cf000209cc17f90130041000e30c80050bce002400082730c1e001c00286dd0706000c0ed82d907b60c1c3c04003800209cc3078007000a1b741c1800b06f6004c04686d7000608cc09182eb001a21dc013800f807a05e408880c4801b004c0468011025a24e2001c0090016000413980050dba0e0c011860f000e004c534906d02de05a443b89a703e611dc3138011018a416c03f800306ca40da005c0050bc2046a003c013011a001434389ab0542003c006892701b605f2000c1b70026007c00c8005002a002c00b80010036009400e842105721e3c39d800700123d7200ec009003a1bc474040258bd62c6200ec0091cf5006e1f480190016005c000801b04c6007401286f116b100960048eba803b00242a38eba803700241318ec08033005430c8ff3003d005609a80091cfe0024005801700020014337801f002a076433385c9013e007405d84210036167441680190672037c1cb81030239006e004800503b2199c02c80210432081475f40158012001433781d90cce172404f801d01760ca4193859d02d240dc1b0801f001239fc004800503b2199c10c82051d8210840348ec4802300240ac89570f0100060048005002202ec00d800b002a0004337802502ce) (ReplayFast.packedGroup 2 0x48f5f0012001400086ed0946000c0048001003e066420d8e54800700240028001027e1b9c333894b0026362c021800b0012000400286ed027e26b468080130b3e013400186e70cce362c04683990c1e17ac2de800702de1e041bd812502be068405a800e80172ce459e85ad1669))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27593 : (runProg 6 (evenMask 217) (s27593,get4 s27593 0) p27593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h72 h80 h98 h104 h120 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u34 := (R u38 (R u37 (R u6 Z1912 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z4923,Z995,Z995⟩,⟨(R u91 Z1584 91),(R Z5709 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u120 Z2837 120),(R Z7347 u46 46),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z300,Z4166,Z300,Z300⟩,⟨Z1151,Z5088,Z1151,Z1151⟩,⟨(R (R Z2138 u34 34) u46 46),(R (R Z6130 u34 34) u98 98),(R (R Z2138 u34 34) u46 46),(R (R Z2138 u34 34) u46 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7477 u46 46) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z588,Z4362,Z588,Z588⟩,⟨Z1345,(R Z5269 u100 100),Z1345,Z1345⟩,⟨(R u101 Z2307 101),Z6759,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3259 u128 128),(R Z7640 u54 54),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4550,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1493,Z5459,Z1493,Z1493⟩,⟨Z2600,Z7163,Z2600,Z2600⟩,⟨Z3517,(R (R Z7820 u46 46) u54 54),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z4979,Z1029,Z1029⟩,⟨Z1626,(R Z5733 u112 112),Z1626,Z1626⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7387 u46 46) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4222,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1198,Z5136,Z1198,Z1198⟩,⟨(R Z2168 u98 98),(R (R Z6362 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3098,Z7510,Z3098,Z3098⟩⟩,⟨⟨Z618,Z4412,Z618,Z618⟩,⟨(R u27 Z1377 27),Z5335,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),(R (R Z6829 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3325,Z7678,Z3325,Z3325⟩⟩,⟨⟨(R Z801 u8 8),(R Z4594 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1510,(R Z5532 u100 100),Z1510,Z1510⟩,⟨Z2649,(R (R Z7196 u46 46) u80 80),Z2649,Z2649⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z5013 u100 100),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1765,(R (R Z5773 u100 100) u112 112),Z1765,Z1765⟩,⟨(R u121 Z2936 121),(R Z7418 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z498,Z4272,Z498,Z498⟩,⟨Z1232,Z5171,Z1232,Z1232⟩,⟨Z2221,(R (R Z6542 u34 34) u98 98),Z2221,Z2221⟩,⟨(R u121 Z3144 121),(R Z7555 u46 46),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4462,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨(R (R Z2433 u103 103) u112 112),Z7061,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3378,(R (R Z7736 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z901,(R Z4656 u112 112),Z901,Z901⟩,⟨Z1532,Z5585,Z1532,Z1532⟩,⟨(R u120 Z2684 120),(R (R Z7250 u34 34) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3645⟩⟩,⟨⟨⟨Z149,Z4128,Z149,Z149⟩,⟨Z1106,Z5057,Z1106,Z1106⟩,⟨(R Z1843 u40 40),Z5829,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7447 u34 34) u46 46) u80 80) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4310,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1254,Z5214,Z1254,Z1254⟩,⟨Z2237,Z6586,Z2237,Z2237⟩,⟨Z3204,(R (R Z7590 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨(R u91 Z1426 91),Z5407,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2563 u54 54),(R (R Z7108 u34 34) u98 98),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3441,(R (R Z7759 u34 34) u98 98),Z3441,Z3441⟩⟩,⟨⟨Z934,Z4702,Z934,Z934⟩,⟨Z1548,Z5652,Z1548,Z1548⟩,⟨(R u120 Z2781 120),(R (R (R Z7297 u34 34) u80 80) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,(R Z4930 u112 112),Z1005,Z1005⟩,⟨(R u91 Z1591 91),(R Z5715 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2847,(R (R Z7353 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z331 72),Z4178,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1158,(R Z5095 u112 112),Z1158,Z1158⟩,⟨(R (R Z2143 u34 34) u46 46),(R Z6158 u54 54),(R (R Z2143 u34 34) u46 46),(R (R Z2143 u34 34) u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7483 u54 54) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z595,Z4370,Z595,Z595⟩,⟨Z1352,(R Z5296 u112 112),Z1352,Z1352⟩,⟨(R u101 Z2316 101),(R (R (R Z6783 u34 34) u80 80) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3265,(R (R Z7647 u34 34) u98 98),Z3265,Z3265⟩⟩,⟨⟨Z778,(R (R Z4562 u100 100) u112 112),Z778,Z778⟩,⟨Z1498,Z5487,Z1498,Z1498⟩,⟨Z2626,(R Z7173 u80 80),Z2626,Z2626⟩,⟨Z3536,(R Z7833 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,Z4993,Z1036,Z1036⟩,⟨Z1630,Z5738,Z1630,Z1630⟩,⟨(R u57 Z2918 57),(R Z7397 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z471,Z4242,Z471,Z471⟩,⟨Z1202,Z5143,Z1202,Z1202⟩,⟨Z2193,Z6432,Z2193,Z2193⟩,⟨Z3102,(R (R Z7522 u34 34) u98 98),Z3102,Z3102⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4422,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1381 91),Z5340,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,(R (R Z6843 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3335,(R (R Z7688 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z836 1),Z4612,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1514,(R Z5545 u100 100),Z1514,Z1514⟩,⟨Z2656,Z7204,Z2656,Z2656⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4090,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1083,(R Z5020 u100 100),Z1083,Z1083⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z5780 u100 100),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u121 Z2941 121),(R (R (R Z7424 u34 34) u80 80) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z504,Z4280,Z504,Z504⟩,⟨(R u120 Z1236 120),(R Z5176 u112 112),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2225,(R (R Z6549 u34 34) u98 98),Z2225,Z2225⟩,⟨Z3158,(R Z7566 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z683,Z4472,Z683,Z683⟩,⟨(R u27 Z1398 27),(R Z5377 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2454,(R (R Z7076 u46 46) u80 80),Z2454,Z2454⟩,⟨Z3385,(R (R (R Z7740 u34 34) u98 98) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z918,(R Z4668 u112 112),Z918,Z918⟩,⟨Z1536,Z5593,Z1536,Z1536⟩,⟨(R Z2697 u100 100),(R (R (R Z7254 u34 34) u54 54) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3707⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4138,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1123,Z5065,Z1123,Z1123⟩,⟨(R u101 Z1901 101),(R Z5851 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z7451 u34 34) u80 80) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4318,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5224,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨(R Z3208 u128 128),(R (R (R Z7594 u34 34) u54 54) u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z732,Z4518,Z732,Z732⟩,⟨(R u91 Z1430 91),Z5415,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2574,(R (R Z7118 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3469,(R (R (R Z7763 u34 34) u54 54) u98 98),Z3469,Z3469⟩⟩,⟨⟨(R u27 Z945 27),Z4722,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1552,Z5662,Z1552,Z1552⟩,⟨(R u120 Z2792 120),Z7309,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1011,(R Z4959 u112 112),Z1011,Z1011⟩,⟨(R u91 Z1598 91),Z5722,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2889 120),(R (R Z7358 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u72 Z385 72),Z4190,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1187,Z5103,Z1187,Z1187⟩,⟨Z2155,(R (R Z6194 u34 34) u98 98),Z2155,Z2155⟩,⟨Z3069,Z7490,Z3069,Z3069⟩⟩,⟨⟨Z607,(R Z4382 u100 100),Z607,Z607⟩,⟨Z1356,Z5316,Z1356,Z1356⟩,⟨Z2325,(R Z6803 u54 54),Z2325,Z2325⟩,⟨Z3271,(R (R (R Z7651 u34 34) u98 98) u128 128),Z3271,Z3271⟩⟩,⟨⟨Z784,(R Z4570 u100 100),Z784,Z784⟩,⟨Z1502,Z5507,Z1502,Z1502⟩,⟨Z2636,(R Z7182 u46 46),Z2636,Z2636⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1040,Z4997,Z1040,Z1040⟩,⟨(R Z1654 u128 128),Z5751,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2926 57),(R (R Z7405 u46 46) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z480,Z4256,Z480,Z480⟩,⟨(R Z1222 u8 8),(R (R Z5150 u100 100) u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2201,(R Z6445 u128 128),Z2201,Z2201⟩,⟨(R u57 Z3112 57),(R (R Z7527 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z660,(R Z4430 u100 100),Z660,Z660⟩,⟨(R u91 Z1385 91),Z5358,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R (R Z6847 u34 34) u98 98) u128 128),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3351,(R (R Z7693 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z868 65),Z4626,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1518,(R Z5566 u112 112),Z1518,Z1518⟩,⟨Z2663,Z7215,Z2663,Z2663⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1093,(R Z5029 u112 112),Z1093,Z1093⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5788 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2946,(R (R Z7433 u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z508,Z4290,Z508,Z508⟩,⟨(R u120 Z1240 120),Z5182,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2229,(R (R Z6556 u34 34) u98 98),Z2229,Z2229⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z7575 u54 54),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨Z704,(R Z4486 u112 112),Z704,Z704⟩,⟨(R u27 Z1402 27),(R Z5397 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),(R (R Z7085 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3412,(R (R (R Z7751 u34 34) u54 54) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z923,Z4682,Z923,Z923⟩,⟨Z1540,Z5605,Z1540,Z1540⟩,⟨(R u101 Z2736 101),(R Z7272 u46 46),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3716⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4146,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1136,Z5074,Z1136,Z1136⟩,⟨(R u57 Z2067 57),Z5872,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2978 121),(R (R Z7460 u80 80) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4332 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5235,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2259,Z6731,Z2259,Z2259⟩,⟨Z3219,Z7601,Z3219,Z3219⟩⟩,⟨⟨Z761,Z4530,Z761,Z761⟩,⟨Z1468,Z5426,Z1468,Z1468⟩,⟨Z2585,(R (R (R Z7131 u34 34) u46 46) u98 98),Z2585,Z2585⟩,⟨Z3475,(R (R (R (R Z7767 u34 34) u54 54) u98 98) u128 128),Z3475,Z3475⟩⟩,⟨⟨(R u91 Z970 91),Z4730,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1559 27),Z5684,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2806,(R Z7329 u54 54),Z2806,Z2806⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z4969 u100 100),Z1018,Z1018⟩,⟨Z1620,Z5727,Z1620,Z1620⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z7377 u46 46),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z4206,(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨Z1194,Z5126,Z1194,Z1194⟩,⟨(R Z2164 u98 98),Z6276,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z3076,(R Z7500 u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z614 u80 80),(R Z4396 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u27 Z1365 27),Z5326,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2374,(R (R Z6819 u34 34) u98 98),Z2374,Z2374⟩,⟨Z3280,Z7668,Z3280,Z3280⟩⟩,⟨⟨Z793,(R Z4582 u100 100),Z793,Z793⟩,⟨Z1506,(R Z5514 u112 112),Z1506,Z1506⟩,⟨Z2644,(R Z7189 u80 80),Z2644,Z2644⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1063 u5 5),(R Z5005 u112 112),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5765 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2932 121),(R Z7411 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z489,Z4264,Z489,Z489⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5155 u100 100),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2214,(R Z6482 u54 54),Z2214,Z2214⟩,⟨(R u121 Z3137 121),(R Z7551 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z669,Z4450,Z669,Z669⟩,⟨(R u91 Z1390 91),Z5367,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2427,(R (R Z7043 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3372,Z7716,Z3372,Z3372⟩⟩,⟨⟨Z883,Z4642,Z883,Z883⟩,⟨Z1528,Z5572,Z1528,Z1528⟩,⟨Z2677,(R (R Z7228 u34 34) u98 98),Z2677,Z2677⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1097,(R Z5041 u112 112),Z1097,Z1097⟩,⟨Z1827,(R Z5800 u112 112),Z1827,Z1827⟩,⟨(R u57 Z2950 57),(R Z7440 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z512,Z4302,Z512,Z512⟩,⟨(R u72 Z1244 72),Z5192,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2233,(R (R (R Z6560 u34 34) u54 54) u98 98),Z2233,Z2233⟩,⟨Z3194,Z7584,Z3194,Z3194⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4496,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u91 Z1422 91),(R Z5402 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),(R (R Z7097 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3433,(R (R (R Z7755 u34 34) u46 46) u98 98),Z3433,Z3433⟩⟩,⟨⟨Z930,Z4690,Z930,Z930⟩,⟨Z1544,(R Z5636 u112 112),Z1544,Z1544⟩,⟨(R u101 Z2745 101),(R (R Z7291 u54 54) u128 128),(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3724⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4158,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u70 70),Z5082,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u121 Z2106 121),(R Z6018 u54 54),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2982 121),(R (R Z7473 u80 80) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z578,Z4350,Z578,Z578⟩,⟨Z1329,Z5256,Z1329,Z1329⟩,⟨(R Z2272 u112 112),Z6744,(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3251,Z7628,Z3251,Z3251⟩⟩,⟨⟨Z768,Z4542,Z768,Z768⟩,⟨Z1481,Z5441,Z1481,Z1481⟩,⟨(R Z2591 u98 98),(R (R Z7135 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3510,(R Z7782 u46 46),Z3510,Z3510⟩⟩,⟨⟨(R u91 Z980 91),Z4910,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1566 27),Z5699,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7337 u46 46),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨(R u91 Z1585 91),(R (R Z5710 u100 100) u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u120 Z2839 120),Z7348,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4168,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1152,Z5090,Z1152,Z1152⟩,⟨(R (R Z2139 u34 34) u46 46),(R (R Z6132 u34 34) u98 98),(R (R Z2139 u34 34) u46 46),(R (R Z2139 u34 34) u46 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7479 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z589,Z4364,Z589,Z589⟩,⟨Z1347,(R (R Z5270 u100 100) u112 112),Z1347,Z1347⟩,⟨(R u101 Z2310 101),Z6760,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3260 u128 128),(R (R Z7643 u34 34) u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4552,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1494,Z5462,Z1494,Z1494⟩,⟨Z2616,(R Z7166 u128 128),Z2616,Z2616⟩,⟨Z3519,(R (R Z7822 u46 46) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R Z4984 u112 112),Z1030,Z1030⟩,⟨Z1627,(R Z5735 u112 112),Z1627,Z1627⟩,⟨(R u57 Z2915 57),Z7390,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4226 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1199,(R Z5138 u100 100),Z1199,Z1199⟩,⟨(R Z2169 u98 98),(R Z6390 u54 54),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R Z3099 u128 128),(R (R Z7512 u34 34) u98 98),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z621,Z4414,Z621,Z621⟩,⟨(R u91 Z1378 91),Z5337,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6839 u34 34) u98 98),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3326,(R Z7682 u54 54),Z3326,Z3326⟩⟩,⟨⟨(R Z802 u8 8),Z4598,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1511,(R Z5535 u112 112),Z1511,Z1511⟩,⟨Z2650,(R Z7197 u80 80),Z2650,Z2650⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1070,(R (R Z5014 u100 100) u112 112),Z1070,Z1070⟩,⟨Z1773,(R Z5774 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2938 121),(R Z7419 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z499,(R Z4274 u100 100),Z499,Z499⟩,⟨(R u72 Z1233 72),(R Z5172 u112 112),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2222,(R (R Z6544 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u121 Z3149 121),Z7557,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4464,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u27 Z1395 27),(R Z5374 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2441,(R Z7067 u128 128),Z2441,Z2441⟩,⟨Z3380,(R (R Z7737 u34 34) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z904,(R Z4662 u112 112),Z904,Z904⟩,⟨Z1533,Z5587,Z1533,Z1533⟩,⟨(R u120 Z2686 120),(R (R (R Z7251 u34 34) u46 46) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3649⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,⟨(R u6 Z1107 6),Z5058,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5845 u112 112),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u57 Z2955 57),(R (R (R Z7448 u34 34) u80 80) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4312,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5215 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2239,(R Z6590 u54 54),Z2239,Z2239⟩,⟨(R Z3205 u128 128),(R (R (R Z7591 u34 34) u46 46) u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z726,Z4510,Z726,Z726⟩,⟨(R u91 Z1427 91),Z5409,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2565 u34 34),Z7111,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3443,(R (R (R Z7760 u34 34) u54 54) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z935,Z4704,Z935,Z935⟩,⟨Z1549,(R Z5656 u112 112),Z1549,Z1549⟩,⟨(R u120 Z2783 120),(R Z7300 u80 80),(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z4940,Z1006,Z1006⟩,⟨(R u91 Z1592 91),(R Z5716 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2858 u103 103),(R (R Z7355 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u72 Z334 72),Z4180,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1164,Z5099,Z1164,Z1164⟩,⟨Z2144,Z6162,Z2144,Z2144⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7484 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z600,Z4374,Z600,Z600⟩,⟨Z1353,(R Z5297 u112 112),Z1353,Z1353⟩,⟨(R u101 Z2317 101),(R (R Z6796 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3267,(R (R Z7648 u34 34) u98 98),Z3267,Z3267⟩⟩,⟨⟨Z780,(R (R Z4564 u100 100) u112 112),Z780,Z780⟩,⟨Z1499,(R Z5491 u112 112),Z1499,Z1499⟩,⟨Z2627,Z7177,Z2627,Z2627⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z4994,Z1037,Z1037⟩,⟨Z1631,Z5741,Z1631,Z1631⟩,⟨(R u57 Z2923 57),(R Z7398 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z472,Z4246,Z472,Z472⟩,⟨Z1203,Z5145,Z1203,Z1203⟩,⟨Z2195,Z6434,Z2195,Z2195⟩,⟨(R Z3103 u128 128),(R (R Z7524 u34 34) u98 98),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z647,Z4424,Z647,Z647⟩,⟨(R u91 Z1382 91),Z5341,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,(R (R Z6844 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3337,(R (R Z7690 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z859 65),Z4614,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1515,(R Z5546 u100 100),Z1515,Z1515⟩,⟨Z2657,(R (R Z7205 u34 34) u98 98),Z2657,Z2657⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4094 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1089,Z5021,Z1089,Z1089⟩,⟨Z1811,(R Z5782 u100 100),Z1811,Z1811⟩,⟨(R u121 Z2942 121),(R Z7427 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z505,Z4282,Z505,Z505⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z5177 u112 112),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2226,(R (R Z6550 u34 34) u98 98),Z2226,Z2226⟩,⟨(R Z3180 u54 54),(R (R Z7568 u34 34) u98 98),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u6 Z685 6),(R Z4474 u100 100),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1399 27),(R Z5379 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2458 u46 46),(R (R Z7081 u80 80) u128 128),(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3386,(R (R (R Z7748 u34 34) u46 46) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z920,(R Z4670 u112 112),Z920,Z920⟩,⟨Z1537,Z5595,Z1537,Z1537⟩,⟨(R u101 Z2729 101),(R (R Z7255 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3708⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4140,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1126,(R Z5066 u112 112),Z1126,Z1126⟩,⟨(R u101 Z1902 101),(R Z5852 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7452 u34 34) u80 80) u98 98) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4322,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5225 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2243,(R Z6702 u54 54),Z2243,Z2243⟩,⟨Z3209,(R (R Z7595 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z733,Z4522,Z733,Z733⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨Z2578,(R Z7127 u128 128),Z2578,Z2578⟩,⟨Z3470,(R (R Z7764 u34 34) u98 98),Z3470,Z3470⟩⟩,⟨⟨(R u27 Z954 27),Z4724,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1553,(R Z5671 u100 100),Z1553,Z1553⟩,⟨(R u120 Z2794 120),(R (R Z7310 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1012,Z4963,Z1012,Z1012⟩,⟨Z1603,Z5723,Z1603,Z1603⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R (R Z7359 u34 34) u54 54) u98 98),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4194,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1188,(R Z5108 u112 112),Z1188,Z1188⟩,⟨Z2156,(R (R Z6196 u34 34) u98 98),Z2156,Z2156⟩,⟨Z3073,(R (R Z7491 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨Z611,Z4386,Z611,Z611⟩,⟨Z1357,(R Z5317 u100 100),Z1357,Z1357⟩,⟨Z2361,Z6806,Z2361,Z2361⟩,⟨Z3274,Z7653,Z3274,Z3274⟩⟩,⟨⟨Z787,(R Z4572 u100 100),Z787,Z787⟩,⟨Z1503,Z5508,Z1503,Z1503⟩,⟨Z2639,Z7184,Z2639,Z2639⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,Z4999,Z1041,Z1041⟩,⟨(R (R Z1655 u80 80) u128 128),Z5752,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2929 57),(R Z7406 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z481,Z4258,Z481,Z481⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5151 u100 100),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2203,(R (R Z6454 u34 34) u98 98),Z2203,Z2203⟩,⟨(R u57 Z3118 57),(R (R (R Z7528 u34 34) u54 54) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z665,Z4438,Z665,Z665⟩,⟨(R u91 Z1387 91),Z5361,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,Z6852,Z2420,Z2420⟩,⟨Z3352,(R (R (R Z7694 u34 34) u54 54) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z872 65),Z4630,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1519,(R Z5569 u112 112),Z1519,Z1519⟩,⟨Z2667,(R (R Z7217 u34 34) u98 98),Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1094,Z5033,Z1094,Z1094⟩,⟨(R Z1815 u100 100),(R Z5789 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2947 57),(R (R (R Z7434 u34 34) u80 80) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z509,Z4292,Z509,Z509⟩,⟨(R u72 Z1241 72),Z5184,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2230,(R (R (R Z6557 u34 34) u54 54) u98 98),Z2230,Z2230⟩,⟨(R (R Z3184 u46 46) u54 54),(R Z7577 u128 128),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z707,(R Z4488 u112 112),Z707,Z707⟩,⟨(R u27 Z1403 27),(R Z5398 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2516 121),(R Z7092 u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3415,(R (R Z7752 u34 34) u98 98),Z3415,Z3415⟩⟩,⟨⟨Z924,Z4684,Z924,Z924⟩,⟨Z1541,Z5606,Z1541,Z1541⟩,⟨(R u101 Z2738 101),Z7276,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3718⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4150 u100 100),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1139,Z5076,Z1139,Z1139⟩,⟨(R u121 Z2093 121),Z5963,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R (R Z7468 u46 46) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨Z1307,(R Z5251 u112 112),Z1307,Z1307⟩,⟨Z2265,Z6736,Z2265,Z2265⟩,⟨Z3233,Z7613,Z3233,Z3233⟩⟩,⟨⟨Z764,Z4532,Z764,Z764⟩,⟨Z1469,Z5428,Z1469,Z1469⟩,⟨(R Z2588 u98 98),(R (R Z7132 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3489,(R (R (R Z7768 u34 34) u98 98) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z971 91),Z4732,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1560 27),(R Z5688 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2824,(R Z7331 u128 128),Z2824,Z2824⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R Z4972 u112 112),Z1019,Z1019⟩,⟨Z1621,Z5729,Z1621,Z1621⟩,⟨(R u120 Z2898 120),Z7378,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨Z1195,(R Z5131 u112 112),Z1195,Z1195⟩,⟨(R Z2165 u98 98),(R Z6308 u80 80),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z3077,(R (R Z7502 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z615,Z4398,Z615,Z615⟩,⟨(R u27 Z1372 27),Z5328,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6820,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3283,Z7671,Z3283,Z3283⟩⟩,⟨⟨Z796,(R Z4584 u100 100),Z796,Z796⟩,⟨Z1507,(R Z5525 u112 112),Z1507,Z1507⟩,⟨Z2645,(R Z7191 u80 80),Z2645,Z2645⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5010,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5767 u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7413 u34 34) u80 80) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z495,Z4266,Z495,Z495⟩,⟨Z1229,(R Z5156 u100 100),Z1229,Z1229⟩,⟨Z2217,Z6516,Z2217,Z2217⟩,⟨(R u121 Z3138 121),(R Z7552 u46 46),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z670,Z4452,Z670,Z670⟩,⟨(R u91 Z1391 91),Z5368,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2429 u103 103) u112 112),Z7046,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3373,(R (R Z7731 u54 54) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z894,Z4646,Z894,Z894⟩,⟨Z1529,Z5574,Z1529,Z1529⟩,⟨(R u120 Z2678 120),(R (R Z7238 u34 34) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u6 Z1098 6),Z5054,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1828,(R Z5801 u112 112),Z1828,Z1828⟩,⟨(R u57 Z2951 57),(R (R Z7443 u80 80) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4304,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1245 120),Z5194,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2234,(R (R Z6564 u34 34) u98 98),Z2234,Z2234⟩,⟨Z3201,(R Z7585 u54 54),Z3201,Z3201⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4502,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1423 91),Z5403,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),Z7100,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3434,(R (R (R (R Z7756 u34 34) u46 46) u54 54) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z931,Z4692,Z931,Z931⟩,⟨Z1545,(R Z5637 u112 112),Z1545,Z1545⟩,⟨(R u101 Z2746 101),(R Z7292 u128 128),(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3750⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4160,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R Z1146 u70 70),Z5083,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u121 Z2109 121),Z6022,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2998,(R (R Z7474 u46 46) u80 80),Z2998,Z2998⟩⟩,⟨⟨Z580,Z4352,Z580,Z580⟩,⟨Z1330,(R Z5258 u100 100),Z1330,Z1330⟩,⟨(R (R Z2274 u100 100) u112 112),Z6748,(R (R Z2274 u100 100) u112 112),(R (R Z2274 u100 100) u112 112)⟩,⟨Z3252,(R (R Z7631 u54 54) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z770,Z4544,Z770,Z770⟩,⟨Z1482,Z5443,Z1482,Z1482⟩,⟨(R Z2592 u98 98),(R (R (R Z7136 u34 34) u98 98) u128 128),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3512,Z7787,Z3512,Z3512⟩⟩,⟨⟨(R u91 Z982 91),(R Z4911 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1570 27),Z5705,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u120 Z2833 120),Z7338,(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1001,Z4926,Z1001,Z1001⟩,⟨(R u91 Z1586 91),(R Z5712 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2841 120),Z7349,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4170,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1155,Z5091,Z1155,Z1155⟩,⟨(R Z2140 u46 46),Z6134,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7480 u54 54) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z590,Z4366,Z590,Z590⟩,⟨Z1350,(R Z5276 u100 100),Z1350,Z1350⟩,⟨(R u101 Z2311 101),(R (R Z6769 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3262 u128 128),(R (R Z7645 u34 34) u98 98),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4554 u100 100),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1495,(R Z5472 u100 100),Z1495,Z1495⟩,⟨Z2618,Z7168,Z2618,Z2618⟩,⟨Z3524,Z7825,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z4988,Z1031,Z1031⟩,⟨Z1628,(R Z5736 u112 112),Z1628,Z1628⟩,⟨(R u57 Z2916 57),(R Z7394 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z455,Z4230,Z455,Z455⟩,⟨Z1200,(R Z5141 u112 112),Z1200,Z1200⟩,⟨Z2170,Z6406,Z2170,Z2170⟩,⟨(R Z3100 u128 128),(R Z7516 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4416,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1379 91),Z5338,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R (R Z6841 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3331,(R (R Z7686 u54 54) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z803 u8 8),Z4602,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1512,Z5536,Z1512,Z1512⟩,⟨Z2651,(R Z7198 u80 80),Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4082 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R Z5016 u100 100),Z1072,Z1072⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5776 u100 100),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2939 121),(R (R Z7420 u54 54) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z500,(R Z4276 u100 100),Z500,Z500⟩,⟨(R u120 Z1234 120),(R Z5173 u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2223,(R (R (R Z6546 u34 34) u46 46) u98 98),Z2223,Z2223⟩,⟨(R u121 Z3150 121),(R Z7558 u54 54),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4466,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1396 27),(R (R Z5375 u100 100) u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2442,(R (R (R Z7072 u34 34) u80 80) u98 98),Z2442,Z2442⟩,⟨Z3382,(R (R (R Z7738 u34 34) u54 54) u98 98),Z3382,Z3382⟩⟩,⟨⟨Z910,(R Z4664 u112 112),Z910,Z910⟩,⟨Z1534,Z5590,Z1534,Z1534⟩,⟨Z2688,(R (R Z7252 u34 34) u98 98),Z2688,Z2688⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4134,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u6 Z1109 6),Z5061,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1898 101),(R Z5846 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z7449 u34 34) u80 80) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4314,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5221,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2240,(R Z6652 u128 128),Z2240,Z2240⟩,⟨(R Z3206 u128 128),(R (R Z7592 u34 34) u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z728,(R Z4514 u100 100),Z728,Z728⟩,⟨(R u91 Z1428 91),Z5410,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2568,Z7113,Z2568,Z2568⟩,⟨Z3446,(R (R Z7761 u34 34) u98 98),Z3446,Z3446⟩⟩,⟨⟨Z936,Z4706,Z936,Z936⟩,⟨Z1550,Z5660,Z1550,Z1550⟩,⟨Z2784,(R (R Z7301 u46 46) u80 80),Z2784,Z2784⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3859,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1007,(R Z4942 u100 100),Z1007,Z1007⟩,⟨(R u91 Z1596 91),(R Z5718 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2886 120),(R (R (R Z7356 u34 34) u46 46) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z343,Z4182,Z343,Z343⟩,⟨Z1170,Z5100,Z1170,Z1170⟩,⟨Z2147,Z6179,Z2147,Z2147⟩,⟨Z3052,(R (R Z7485 u80 80) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z605,Z4378,Z605,Z605⟩,⟨Z1354,Z5310,Z1354,Z1354⟩,⟨(R u101 Z2320 101),(R Z6800 u46 46),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3268,(R (R (R Z7649 u34 34) u54 54) u98 98),Z3268,Z3268⟩⟩,⟨⟨Z781,(R Z4566 u100 100),Z781,Z781⟩,⟨Z1500,(R Z5493 u112 112),Z1500,Z1500⟩,⟨Z2630,(R (R Z7178 u34 34) u98 98),Z2630,Z2630⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3891,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R Z4995 u112 112),Z1038,Z1038⟩,⟨Z1632,Z5745,Z1632,Z1632⟩,⟨(R u57 Z2924 57),(R Z7400 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z475,Z4250,Z475,Z475⟩,⟨Z1206,Z5146,Z1206,Z1206⟩,⟨Z2197,(R Z6438 u54 54),Z2197,Z2197⟩,⟨Z3105,(R (R (R Z7525 u34 34) u46 46) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z648,Z4426,Z648,Z648⟩,⟨(R u91 Z1383 91),Z5355,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,(R (R (R Z6845 u34 34) u54 54) u98 98),Z2401,Z2401⟩,⟨Z3339,(R (R (R Z7691 u34 34) u46 46) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z862 65),Z4618,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1516,(R Z5548 u100 100),Z1516,Z1516⟩,⟨Z2661,(R Z7209 u46 46),Z2661,Z2661⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4096 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R Z5022 u112 112),Z1091,Z1091⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5786 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u121 Z2943 121),(R Z7429 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z506,(R Z4286 u112 112),Z506,Z506⟩,⟨Z1238,Z5178,Z1238,Z1238⟩,⟨Z2227,(R (R Z6551 u34 34) u98 98),Z2227,Z2227⟩,⟨(R Z3181 u46 46),Z7571,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u6 Z688 6),Z4478,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u27 Z1400 27),(R Z5380 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2460 u40 40),Z7082,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3388,(R (R Z7749 u34 34) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z921,(R Z4672 u112 112),Z921,Z921⟩,⟨Z1538,Z5596,Z1538,Z1538⟩,⟨(R u101 Z2732 101),(R (R (R Z7256 u34 34) u98 98) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3713⟩⟩,⟨⟨⟨Z175,Z4142,Z175,Z175⟩,⟨Z1128,Z5072,Z1128,Z1128⟩,⟨(R u101 Z1903 101),Z5854,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2976 121),(R Z7456 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4326,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5228 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2252,(R Z6704 u54 54),Z2252,Z2252⟩,⟨(R Z3210 u128 128),(R (R (R Z7596 u34 34) u98 98) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z739,(R Z4526 u112 112),Z739,Z739⟩,⟨Z1455,Z5417,Z1455,Z1455⟩,⟨Z2580,(R (R Z7128 u34 34) u98 98),Z2580,Z2580⟩,⟨Z3472,(R (R (R Z7765 u34 34) u98 98) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u91 Z964 91),Z4726,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1554 27),(R Z5680 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2797,(R Z7317 u54 54),Z2797,Z2797⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1013,Z4966,Z1013,Z1013⟩,⟨Z1606,Z5724,Z1606,Z1606⟩,⟨(R u120 Z2892 120),(R (R Z7360 u34 34) u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4198,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1189,Z5115,Z1189,Z1189⟩,⟨Z2159,Z6219,Z2159,Z2159⟩,⟨Z3074,(R Z7495 u46 46),Z3074,Z3074⟩⟩,⟨⟨(R Z612 u80 80),Z4390,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨Z2362,(R (R Z6808 u34 34) u98 98),Z2362,Z2362⟩,⟨Z3276,Z7656,Z3276,Z3276⟩⟩,⟨⟨Z789,(R Z4578 u100 100),Z789,Z789⟩,⟨Z1504,Z5509,Z1504,Z1504⟩,⟨Z2641,Z7186,Z2641,Z2641⟩,Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4058,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1042,Z5000,Z1042,Z1042⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5760 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2930 121),(R Z7407 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z486,Z4260,Z486,Z486⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5152 u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2205,(R (R Z6456 u34 34) u98 98),Z2205,Z2205⟩,⟨(R u121 Z3132 121),(R (R Z7529 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z666,(R Z4442 u112 112),Z666,Z666⟩,⟨(R u91 Z1388 91),(R Z5363 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R Z6870 u46 46),Z2421,Z2421⟩,⟨Z3353,(R (R Z7695 u34 34) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z875 65),Z4638,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1520,(R Z5570 u112 112),Z1520,Z1520⟩,⟨(R u120 Z2674 120),Z7220,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R Z5039 u112 112),Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z5793,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z7438 u46 46) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z510,Z4294,Z510,Z510⟩,⟨(R u120 Z1242 120),Z5190,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2231,(R (R (R Z6558 u34 34) u54 54) u98 98),Z2231,Z2231⟩,⟨Z3192,(R (R Z7578 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z716,Z4490,Z716,Z716⟩,⟨(R u27 Z1404 27),(R Z5400 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2519 121),Z7093,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3417,(R (R (R Z7753 u34 34) u98 98) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨Z1542,(R Z5616 u100 100),Z1542,Z1542⟩,⟨(R u101 Z2740 101),(R Z7278 u46 46),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3721⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4152 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1142 u70 70),(R Z5078 u100 100),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u121 Z2100 121),(R (R Z5990 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2980 121),(R Z7469 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z570,(R Z4342 u112 112),Z570,Z570⟩,⟨Z1319,Z5253,Z1319,Z1319⟩,⟨(R (R Z2270 u100 100) u112 112),(R (R Z6738 u34 34) u98 98),(R (R Z2270 u100 100) u112 112),(R (R Z2270 u100 100) u112 112)⟩,⟨Z3234,(R (R Z7622 u46 46) u128 128),Z3234,Z3234⟩⟩,⟨⟨Z765,Z4534,Z765,Z765⟩,⟨Z1470,Z5431,Z1470,Z1470⟩,⟨Z2589,(R (R Z7133 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3508,Z7777,Z3508,Z3508⟩⟩,⟨⟨(R u91 Z977 91),Z4904,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1564 27),(R Z5690 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z7333 u34 34) u98 98),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z4973,Z1021,Z1021⟩,⟨Z1622,Z5730,Z1622,Z1622⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z7383 u46 46),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4214 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1196,Z5133,Z1196,Z1196⟩,⟨Z2166,(R (R (R Z6312 u34 34) u80 80) u98 98),Z2166,Z2166⟩,⟨Z3092,(R Z7506 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R Z616 u80 80),Z4402,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u27 Z1374 27),Z5329,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z6823 u46 46),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨(R Z3289 u56 56),(R Z7673 u46 46),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4586 u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1508,Z5527,Z1508,Z1508⟩,⟨Z2646,(R (R (R Z7192 u34 34) u80 80) u98 98),Z2646,Z2646⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5011,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5771 u100 100) u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2934 121),(R Z7416 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z496,Z4268,Z496,Z496⟩,⟨(R u72 Z1230 72),(R Z5158 u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2219,(R (R Z6534 u34 34) u98 98),Z2219,Z2219⟩,⟨(R u121 Z3142 121),(R Z7553 u46 46),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨(R u91 Z1392 91),Z5370,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2430 u103 103) u112 112),Z7056,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3375,(R (R Z7734 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z896,(R Z4650 u112 112),Z896,Z896⟩,⟨Z1530,Z5578,Z1530,Z1530⟩,⟨(R u120 Z2680 120),(R Z7242 u46 46),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u6 Z1101 6),Z5055,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1838,Z5816,Z1838,Z1838⟩,⟨(R u57 Z2952 57),(R (R (R Z7444 u34 34) u80 80) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4306,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5196,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2235,(R (R (R Z6566 u34 34) u98 98) u128 128),Z2235,Z2235⟩,⟨Z3202,(R Z7587 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z722 u70 70),Z4504,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1424 91),Z5405,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2537,Z7103,Z2537,Z2537⟩,⟨Z3436,(R (R (R Z7757 u34 34) u46 46) u98 98),Z3436,Z3436⟩⟩,⟨⟨Z932,Z4698,Z932,Z932⟩,⟨Z1546,Z5650,Z1546,Z1546⟩,⟨Z2748,(R Z7294 u80 80),Z2748,Z2748⟩,Z3752⟩⟩,⟨⟨⟨(R u38 (R u6 Z267 6) 38),(R Z4162 u112 112),(R u38 (R u6 Z267 6) 38),(R u38 (R u6 Z267 6) 38)⟩,⟨(R Z1147 u70 70),Z5085,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2112,Z6114,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7475 u46 46) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z583,Z4358,Z583,Z583⟩,⟨Z1331,(R Z5261 u112 112),Z1331,Z1331⟩,⟨(R (R Z2275 u100 100) u112 112),(R (R Z6754 u34 34) u98 98),(R (R Z2275 u100 100) u112 112),(R (R Z2275 u100 100) u112 112)⟩,⟨Z3257,(R (R Z7633 u34 34) u98 98),Z3257,Z3257⟩⟩,⟨⟨(R Z771 u80 80),Z4546,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1483,Z5452,Z1483,Z1483⟩,⟨(R Z2593 u98 98),(R Z7152 u46 46),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3514,(R Z7818 u46 46),Z3514,Z3514⟩⟩,⟨⟨Z985,Z4912,Z985,Z985⟩,⟨(R u27 Z1571 27),Z5706,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u120 Z2834 120),(R Z7342 u128 128),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,(R Z4927 u100 100),Z1002,Z1002⟩,⟨(R u91 Z1590 91),(R Z5714 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2845,(R Z7352 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4172,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1157,Z5093,Z1157,Z1157⟩,⟨(R Z2141 u34 34),Z6154,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7481 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z591,Z4368,Z591,Z591⟩,⟨Z1351,(R Z5295 u112 112),Z1351,Z1351⟩,⟨(R u101 Z2313 101),Z6775,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3263,(R (R (R Z7646 u34 34) u46 46) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z776,(R Z4558 u100 100),Z776,Z776⟩,⟨Z1496,(R Z5481 u112 112),Z1496,Z1496⟩,⟨Z2624,(R (R Z7171 u54 54) u128 128),Z2624,Z2624⟩,⟨Z3525,(R (R Z7831 u54 54) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,(R Z4992 u100 100),Z1034,Z1034⟩,⟨Z1629,(R Z5737 u112 112),Z1629,Z1629⟩,⟨(R u57 Z2917 57),(R (R Z7396 u54 54) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z459,Z4234,Z459,Z459⟩,⟨Z1201,Z5142,Z1201,Z1201⟩,⟨Z2175,(R (R Z6410 u34 34) u98 98),Z2175,Z2175⟩,⟨(R Z3101 u128 128),(R Z7519 u54 54),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4418,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1380 91),Z5339,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,(R (R (R Z6842 u34 34) u46 46) u98 98),Z2388,Z2388⟩,⟨Z3333,(R Z7687 u128 128),Z3333,Z3333⟩⟩,⟨⟨Z830,Z4610,Z830,Z830⟩,⟨Z1513,(R (R Z5544 u100 100) u112 112),Z1513,Z1513⟩,⟨Z2655,(R Z7200 u80 80),Z2655,Z2655⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4086,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1077,(R Z5018 u100 100),Z1077,Z1077⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5778 u100 100),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2940 121),(R (R Z7422 u80 80) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z501,Z4278,Z501,Z501⟩,⟨(R u72 Z1235 72),(R Z5175 u112 112),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2224,(R (R (R Z6548 u34 34) u46 46) u98 98),Z2224,Z2224⟩,⟨Z3155,(R (R Z7565 u54 54) u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u6 Z682 6),Z4470,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u27 Z1397 27),(R Z5376 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2445,(R Z7075 u80 80),Z2445,Z2445⟩,⟨Z3384,(R (R Z7739 u34 34) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z911,(R Z4666 u112 112),Z911,Z911⟩,⟨Z1535,(R Z5591 u112 112),Z1535,Z1535⟩,⟨(R u120 Z2691 120),(R (R Z7253 u34 34) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3658⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4136,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u6 Z1112 6),Z5062,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1899 101),(R Z5850 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7450 u34 34) u54 54) u80 80) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4316,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5222,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2241,(R Z6660 u46 46),Z2241,Z2241⟩,⟨(R Z3207 u128 128),(R (R Z7593 u34 34) u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z729,(R Z4516 u100 100),Z729,Z729⟩,⟨(R u91 Z1429 91),Z5411,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2571,(R Z7117 u128 128),Z2571,Z2571⟩,⟨Z3460,(R (R (R Z7762 u34 34) u98 98) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1551,Z5661,Z1551,Z1551⟩,⟨(R u120 Z2790 120),(R Z7303 u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z4949,Z1008,Z1008⟩,⟨(R u91 Z1597 91),Z5720,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z7357 u34 34) u98 98),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4186,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,Z5101,Z1186,Z1186⟩,⟨Z2150,Z6187,Z2150,Z2150⟩,⟨Z3064,Z7489,Z3064,Z3064⟩⟩,⟨⟨Z606,Z4380,Z606,Z606⟩,⟨Z1355,Z5311,Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z6802,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3270,(R (R Z7650 u34 34) u98 98),Z3270,Z3270⟩⟩,⟨⟨Z783,(R Z4568 u100 100),Z783,Z783⟩,⟨Z1501,Z5506,Z1501,Z1501⟩,⟨Z2632,Z7181,Z2632,Z2632⟩,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4050,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,Z4996,Z1039,Z1039⟩,⟨(R Z1653 u80 80),Z5750,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2925 57),(R (R (R Z7401 u34 34) u80 80) u98 98),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z478,Z4254,Z478,Z478⟩,⟨Z1212,Z5147,Z1212,Z1212⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨(R u57 Z3106 57),(R (R Z7526 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z654,Z4428,Z654,Z654⟩,⟨(R u91 Z1384 91),(R Z5356 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6846 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3341,(R (R Z7692 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z866 65),(R Z4622 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1517,(R Z5550 u100 100),Z1517,Z1517⟩,⟨Z2662,Z7211,Z2662,Z2662⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1092,Z5026,Z1092,Z1092⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5787 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2945 121),(R Z7430 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z507,(R Z4288 u112 112),Z507,Z507⟩,⟨(R u72 Z1239 72),Z5180,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2228,(R (R Z6554 u34 34) u98 98),Z2228,Z2228⟩,⟨(R (R Z3182 u46 46) u54 54),(R Z7572 u46 46),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨Z703,Z4482,Z703,Z703⟩,⟨(R u27 Z1401 27),(R Z5381 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2488,Z7083,Z2488,Z2488⟩,⟨Z3390,(R (R Z7750 u34 34) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨Z1539,(R Z5601 u112 112),Z1539,Z1539⟩,⟨(R u101 Z2734 101),Z7261,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3715⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4144,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1130,Z5073,Z1130,Z1130⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5868,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2977 121),(R Z7457 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4328,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5229,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2253,(R Z6710 u128 128),Z2253,Z2253⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨Z747,(R Z4528 u112 112),Z747,Z747⟩,⟨Z1461,(R Z5421 u100 100),Z1461,Z1461⟩,⟨Z2582,(R (R Z7130 u34 34) u98 98),Z2582,Z2582⟩,⟨Z3473,(R (R (R Z7766 u34 34) u54 54) u98 98),Z3473,Z3473⟩⟩,⟨⟨(R u91 Z967 91),Z4728,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1558 27),Z5682,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2804 u102 102),Z7325,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1014,Z4967,Z1014,Z1014⟩,⟨Z1608,(R Z5725 u112 112),Z1608,Z1608⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R (R Z7361 u34 34) u98 98) u128 128),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4202,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1190,(R Z5120 u112 112),Z1190,Z1190⟩,⟨Z2162,(R Z6234 u80 80),Z2162,Z2162⟩,⟨Z3075,Z7499,Z3075,Z3075⟩⟩,⟨⟨(R Z613 u80 80),(R Z4394 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u27 Z1363 27),Z5324,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2365,Z6809,Z2365,Z2365⟩,⟨Z3277,(R Z7667 u46 46),Z3277,Z3277⟩⟩,⟨⟨Z790,(R Z4580 u100 100),Z790,Z790⟩,⟨Z1505,Z5510,Z1505,Z1505⟩,⟨Z2642,(R Z7188 u80 80),Z2642,Z2642⟩,Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4062,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1044,(R Z5002 u100 100),Z1044,Z1044⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5761 u100 100) u112 112),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2931 121),(R (R Z7408 u54 54) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,Z4262,Z488,Z488⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5154 u100 100),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2207,Z6478,Z2207,Z2207⟩,⟨(R u121 Z3136 121),(R (R (R Z7530 u34 34) u98 98) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z668,Z4446,Z668,Z668⟩,⟨(R u91 Z1389 91),(R Z5366 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,Z6874,Z2424,Z2424⟩,⟨Z3355,(R (R (R Z7696 u34 34) u98 98) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z878,Z4640,Z878,Z878⟩,⟨Z1527,(R Z5571 u112 112),Z1527,Z1527⟩,⟨Z2675,(R Z7226 u128 128),Z2675,Z2675⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z5040 u112 112),Z1096,Z1096⟩,⟨Z1826,(R Z5799 u112 112),Z1826,Z1826⟩,⟨(R u57 Z2949 57),(R Z7439 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z511,Z4296,Z511,Z511⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5191,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2232,(R (R (R Z6559 u34 34) u54 54) u98 98),Z2232,Z2232⟩,⟨Z3193,Z7581,Z3193,Z3193⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4494,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u91 Z1421 91),(R Z5401 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),(R Z7094 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3432,(R (R (R Z7754 u34 34) u46 46) u98 98),Z3432,Z3432⟩⟩,⟨⟨Z929,Z4688,Z929,Z929⟩,⟨Z1543,(R Z5635 u112 112),Z1543,Z1543⟩,⟨(R u101 Z2742 101),(R Z7279 u46 46),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3722⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4154,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u70 70),(R Z5081 u112 112),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u121 Z2102 121),(R (R Z5992 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2981 121),(R Z7472 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z576,Z4346,Z576,Z576⟩,⟨Z1328,Z5255,Z1328,Z1328⟩,⟨(R (R Z2271 u100 100) u112 112),Z6739,(R (R Z2271 u100 100) u112 112),(R (R Z2271 u100 100) u112 112)⟩,⟨Z3237,Z7623,Z3237,Z3237⟩⟩,⟨⟨Z766,Z4536,Z766,Z766⟩,⟨Z1475,Z5432,Z1475,Z1475⟩,⟨(R Z2590 u98 98),(R (R (R Z7134 u34 34) u54 54) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3509,Z7780,Z3509,Z3509⟩⟩,⟨⟨(R u91 Z979 91),Z4909,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1565 27),(R Z5691 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7336,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,Z4976,Z1028,Z1028⟩,⟨Z1625,Z5731,Z1625,Z1625⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z7384 u46 46),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4218,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1197,Z5135,Z1197,Z1197⟩,⟨(R Z2167 u98 98),(R Z6342 u80 80),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3094,(R Z7509 u54 54),Z3094,Z3094⟩⟩,⟨⟨(R Z617 u80 80),Z4410,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u27 Z1376 27),(R Z5333 u112 112),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6827,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3320,(R Z7674 u46 46),Z3320,Z3320⟩⟩,⟨⟨(R Z799 u8 8),(R Z4588 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1509,Z5529,Z1509,Z1509⟩,⟨Z2647,(R Z7195 u80 80),Z2647,Z2647⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4076,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z5012 u100 100),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5772 u100 100) u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2935 121),(R (R Z7417 u46 46) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z497,Z4270,Z497,Z497⟩,⟨(R u120 Z1231 120),(R Z5165 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2220,(R (R Z6536 u34 34) u98 98),Z2220,Z2220⟩,⟨(R u121 Z3143 121),(R (R Z7554 u46 46) u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z672,Z4460,Z672,Z672⟩,⟨(R u91 Z1393 91),Z5371,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7058 u34 34) u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3376,(R (R (R Z7735 u34 34) u46 46) u98 98),Z3376,Z3376⟩⟩,⟨⟨Z898,(R Z4654 u112 112),Z898,Z898⟩,⟨Z1531,Z5584,Z1531,Z1531⟩,⟨Z2682,(R (R Z7248 u34 34) u98 98),Z2682,Z2682⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,⟨(R u6 Z1103 6),Z5056,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R (R Z1840 u34 34) u40 40),(R Z5820 u112 112),(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨(R u57 Z2953 57),(R (R (R Z7446 u34 34) u80 80) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4308,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5198 u100 100),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2236,(R (R (R Z6568 u34 34) u98 98) u128 128),Z2236,Z2236⟩,⟨Z3203,(R (R Z7588 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4506,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u91 Z1425 91),Z5406,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2562 u34 34) u54 54),(R Z7104 u54 54),(R (R Z2562 u34 34) u54 54),(R (R Z2562 u34 34) u54 54)⟩,⟨Z3437,(R (R (R (R Z7758 u34 34) u46 46) u98 98) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z933,Z4700,Z933,Z933⟩,⟨Z1547,Z5651,Z1547,Z1547⟩,⟨(R u120 Z2780 120),(R Z7296 u80 80),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3754⟩⟩,⟨⟨⟨(R (R u6 (R Z268 u5 5) 6) u8 8),(R Z4164 u112 112),(R (R u6 (R Z268 u5 5) 6) u8 8),(R (R u6 (R Z268 u5 5) 6) u8 8)⟩,⟨Z1148,Z5087,Z1148,Z1148⟩,⟨Z2117,Z6118,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7476 u46 46) u54 54) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z587,Z4360,Z587,Z587⟩,⟨Z1344,Z5265,Z1344,Z1344⟩,⟨(R u101 Z2304 101),(R Z6758 u46 46),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3258 u128 128),Z7636,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4548,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1487,(R Z5457 u112 112),Z1487,Z1487⟩,⟨Z2594,Z7153,Z2594,Z2594⟩,⟨Z3515,(R Z7819 u46 46),Z3515,Z3515⟩⟩,⟨⟨Z989,(R Z4914 u112 112),Z989,Z989⟩,⟨(R u91 Z1580 91),(R Z5708 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 Z2836 120),(R (R Z7343 u34 34) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27593 ok27593)
