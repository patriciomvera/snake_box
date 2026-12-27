import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s39296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 8707601871202370748430) (lf 57349)) (node (lf 88255274414894044227608580) (lf 1026904287253135384) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 6198817663272125448220) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 9298239993616737894484) (lf 1810593) (lf 1810593))) (node (node (lf 1171471) (lf 17249018049) (lf 1153009474127347744) (lf 1171471)) (node (lf 25841409253391) (lf 1135014319085289502) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416069) (lf 9150620974244193681436) (lf 5436416069) (lf 5436416069)) (node (lf 7583899689) (lf 17181335680) (lf 7583899689) (lf 7583899689))) (node (node (lf 1261038683667218452) (lf 3522869) (lf 1071965570347876420) (lf 1261038683667218452)) (node (lf 93091568025198314593337380) (lf 878307492533633076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965263) (lf 8855464068462118993960) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762365821102) (lf 120955809267726) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 34636831121423) (lf 3277151) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001394393243) (lf 1144024269602144328) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 8855274920576303972398) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 17180917802) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1138823) (lf 70927023726687) (lf 8781641049076476379150) (lf 1138823)) (node (lf 6912598055) (lf 783712106397941788) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421873) (lf 9371702679952213475356) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 9298276032309361573990) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 3260687) (lf 8117504229121800667168) (lf 1812111379)) (node (lf 1071953480082833550) (lf 1116999921246863400) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679555) (lf 1144001175226777630) (lf 1679555) (lf 1679555)) (node (lf 16846266603) (lf 135800692228132) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416458905) (lf 3350935) (lf 8707863116264642429008) (lf 12416458905)) (node (lf 466967) (lf 878307492936286266) (lf 466967) (lf 466967)) (node (lf 14430134419) (lf 1116988373152940076) (lf 14430134419) (lf 14430134419)) (node (lf 7584194609) (lf 129752305074196) (lf 7584194609) (lf 7584194609))) (node (node (lf 122608365609119) (lf 3211631) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860061) (lf 1080981567642140758) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846119067) (lf 9298276001523035996206) (lf 16846119067) (lf 16846119067)) (node (lf 2023543) (lf 130854501072956) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1351813) (lf 2105473) (lf 8117360107336654782484) (lf 1351813)) (node (lf 97318121824421) (lf 1035935127148740636) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595480224) (lf 9297942725255005323292) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008066820260004) (lf 12013797408) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 46732801187861) (lf 3244315) (lf 96761587040298) (lf 46732801187861)) (node (lf 3288703017) (lf 126456924258348) (lf 3288703017) (lf 3288703017)) (node (lf 6241787981) (lf 783718697226567720) (lf 6241787981) (lf 6241787981)) (node (lf 139104396091627) (lf 999897535378866224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1286173) (lf 3293511) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 900827140743299136) (lf 2023575) (lf 2023575)) (node (lf 134705007206549) (lf 1035933474257109036) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057660081) (lf 90170691190816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214846489) (lf 3449251) (lf 2214846489) (lf 2214846489)) (node (lf 139101174472891) (lf 1144039659006836836) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353229) (lf 9298239979323086733370) (lf 16980353229) (lf 16980353229)) (node (lf 8523849851) (lf 122059750096976) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13490266247) (lf 141304359002353) (lf 846761396367867930) (lf 13490266247)) (node (lf 90068884532267569981440010) (lf 864777999202385950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115943859833552900) (lf 8486403079600620503068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6913040457) (lf 13959299123) (lf 6913040457) (lf 6913040457))) (node (node (lf 5838675991) (lf 3195179) (lf 1071953475719954480) (lf 5838675991)) (node (lf 131954281685166) (lf 954870335063883822) (lf 131954281685166) (lf 131954281685166)) (node (lf 5302181903) (lf 9297996775047603634216) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 1062963873282097232) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506840682651) (lf 3490133) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 1144019866924638272) (lf 12953526441) (lf 12953526441)) (node (lf 1761481) (lf 1144030862041055276) (lf 1761481) (lf 1761481)) (node (lf 2056439) (lf 108862657576996) (lf 2056439) (lf 2056439))) (node (node (lf 864779649745649816) (lf 3178881) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 1135043454868357240) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 8486529204579442917448) (lf 17114587295) (lf 17114587295)) (node (lf 70926889607277) (lf 666610812995141646) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 155655) (lf 141304224653501) (lf 792711604306575374) (lf 155655)) (node (lf 125906229469349) (lf 1080947482781679640) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567481) (lf 8855148809891132719132) (lf 70922862567481) (lf 70922862567481)) (node (lf 2105553) (lf 9372081013107238862932) (lf 2105553) (lf 2105553))) (node (node (lf 783713206178758790) (lf 3195139) (lf 8707655924293503942688) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 107213658357800) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712329) (lf 9372026939125384740892) (lf 1712329) (lf 1712329)) (node (lf 13282196226605658472488) (lf 1071955127135223822) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 10268893333) (lf 3506487) (lf 1153042459476590660) (lf 10268893333)) (node (lf 103916265447573) (lf 1026919680415924276) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948557) (lf 9298194933431208296488) (lf 16174948557) (lf 16174948557)) (node (lf 7584211053) (lf 140747018862606) (lf 7584211053) (lf 7584211053))) (node (node (lf 52231030431759) (lf 3514795) (lf 52231030431759) (lf 52231030431759)) (node (lf 1126003273486450842) (lf 1035944475614822484) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8255168603) (lf 8486403089496225153070) (lf 8255168603) (lf 8255168603)) (node (lf 7852433461) (lf 114361021104176) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 6936669407425293664276) (lf 1204363)) (node (lf 15503532199) (lf 837755301926486044) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 900805692213264412) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 9372081028500401651824) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3490065) (lf 9445669802431304302624) (lf 10403094675)) (node (lf 1450033) (lf 107214061027372) (lf 1450033) (lf 1450033)) (node (lf 1695939) (lf 9150539910550412492830) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 936847139790258212) (lf 1941613) (lf 1941613))) (node (node (lf 85231410240267290920763402) (lf 3506497) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 1026922978950807610) (lf 1564857) (lf 1564857)) (node (lf 46734814781461) (lf 1026919677798285356) (lf 46734814781461) (lf 46734814781461)) (node (lf 8657969233) (lf 90170288537626) (lf 8657969233) (lf 8657969233))) (node (node (lf 122606218043535) (lf 3309935) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221912093) (lf 1135024763170685014) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718556749) (lf 9297996781644673400884) (lf 68725718556749) (lf 68725718556749)) (node (lf 974935) (lf 14764703812) (lf 974935) (lf 974935)))) (node (node (node (lf 4764917767) (lf 70927023808625) (lf 990873288056537108) (lf 4764917767)) (node (lf 11879653541) (lf 1116999920441557020) (lf 11879653541) (lf 11879653541)) (node (lf 565315) (lf 9150395794262824747036) (lf 565315) (lf 565315)) (node (lf 6913024039) (lf 16577232932) (lf 6913024039) (lf 6913024039))) (node (node (lf 117110136283283) (lf 3391773) (lf 1071953475719790634) (lf 117110136283283)) (node (lf 7583703085) (lf 136352529055788) (lf 7583703085) (lf 7583703085)) (node (lf 7315628109) (lf 963862685005742120) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091597) (lf 1112519962461585468) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 33537051025429) (lf 3260747) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825639465) (lf 963877535526600768) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 1144019866924613676) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 10737975328) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4362346525) (lf 3187075) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472885) (lf 1117019164512288870) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298154428528259072156) (lf 8486529200181396406336) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833403) (lf 122060555403356) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13490266265) (lf 141304358969537) (lf 8191147086930162090010) (lf 13490266265)) (node (lf 33538124898341) (lf 954849991749959710) (lf 33538124898341) (lf 33538124898341)) (node (lf 98530627489893313900199942) (lf 9371846795140289593372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584145449) (lf 14765416540) (lf 7584145449) (lf 7584145449))) (node (node (lf 10268893331) (lf 3326251) (lf 8117504237917893689392) (lf 10268893331)) (node (lf 483379) (lf 1035935128356700206) (lf 483379) (lf 483379)) (node (lf 14027448519) (lf 8412616109902717845544) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 1071986465699643500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 103914654638229) (lf 3424599) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622825) (lf 1026930675532202056) (lf 16711622825) (lf 16711622825)) (node (lf 16711868569) (lf 1117018059967332396) (lf 16711868569) (lf 16711868569)) (node (lf 2056419) (lf 129753378816036) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 711652313336627224) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 1144050657881211000) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 8855473093253559795784) (lf 1827037) (lf 1827037)) (node (lf 70926889492573) (lf 6936669404126758780942) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 548883) (lf 139104127525053) (lf 8781442890692871716878) (lf 548883)) (node (lf 1026919682362613922) (lf 1134990678310223896) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 70922862534689) (lf 6862945485923151052828) (lf 70922862534689) (lf 70922862534689)) (node (lf 1153043565163184288) (lf 8855473108646722584676) (lf 1153043565163184288) (lf 1153043565163184288))) (node (node (lf 7600842271574514024582) (lf 3326211) (lf 8707709967489032486944) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 878307491728326696) (lf 131403519221927) (lf 131403519221927)) (node (lf 745551) (lf 756691601769955358) (lf 745551) (lf 745551)) (node (lf 7315742763) (lf 98416223354900) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805780629) (lf 3440955) (lf 8707800060372300988486) (lf 10805780629)) (node (lf 134702859460757) (lf 1080971125033140276) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107603027) (lf 9298275998224501112872) (lf 6107603027) (lf 6107603027)) (node (lf 8657969263) (lf 9932455956) (lf 8657969263) (lf 8657969263))) (node (node (lf 88521357615255) (lf 3309929) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026797) (lf 1117009268907638868) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967087323) (lf 9150539919346505515054) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 130853695766576) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597587) (lf 141304358756543) (lf 6051252713483388846100) (lf 1597587)) (node (lf 15503581351) (lf 900805696709787676) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 1080949679992438812) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930162274341) (lf 16577052686) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14161240211) (lf 3227927) (lf 846766894463025188) (lf 14161240211)) (node (lf 62125695688749) (lf 107214866432044) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794243) (lf 9298185920734395400222) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 130853897093162) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 102815008792731) (lf 3195205) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 1080971125435793466) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509879316) (lf 900822184887795756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363565) (lf 10335322138) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 1035953267949748324) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492372788973043740) (lf 9298023806540972556346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 17180917828) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1368199) (lf 70926889590849) (lf 8191291198819703324692) (lf 1368199)) (node (lf 32438747504683) (lf 86870747086878) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630403) (lf 8486340029205837201436) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 16577331248) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6641530511650192507012) (lf 3178789) (lf 936857579513495594) (lf 6641530511650192507012)) (node (lf 7583834161) (lf 139651063988268) (lf 7583834161) (lf 7583834161)) (node (lf 129757137731789) (lf 1134999473395957800) (lf 129757137731789) (lf 129757137731789)) (node (lf 1080994218402152652) (lf 135804584968260) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 51129505521685) (lf 3211601) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543129) (lf 1035935129564659776) (lf 4362543129) (lf 4362543129)) (node (lf 14967038163) (lf 1080973869248479276) (lf 14967038163) (lf 14967038163)) (node (lf 1007733) (lf 122056528871456) (lf 1007733) (lf 1007733))) (node (node (lf 10805829789) (lf 3416479) (lf 10805829789) (lf 10805829789)) (node (lf 1135012671898730676) (lf 1117024662070427760) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 69825364418591) (lf 9372026958916594040896) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 129757271130206) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 900812294652477572) (lf 141304224751857) (lf 8117504225823265783834) (lf 900812294652477572)) (node (lf 59926672416805) (lf 1026927928028200990) (lf 59926672416805) (lf 59926672416805)) (node (lf 7896134315035445444742) (lf 9298113862040845713436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098341) (lf 15838576691) (lf 8121098341) (lf 8121098341))) (node (node (lf 14429642899) (lf 3408175) (lf 8781713125362212110384) (lf 14429642899)) (node (lf 1532083) (lf 1116999921649516590) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 9298059825442386935848) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 87970459942926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 846764701413228692) (lf 3195229) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638710399019) (lf 1080973871060746312) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711852233) (lf 1117019159478976556) (lf 16711852233) (lf 16711852233)) (node (lf 1859763) (lf 12616957994) (lf 1859763) (lf 1859763))) (node (node (lf 29140078370853) (lf 810731505138958360) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 9150287705672744402968) (lf 12953575611) (lf 12953575611)) (node (lf 1827025) (lf 9298239987019668127816) (lf 1827025) (lf 1827025)) (node (lf 114852675792889672658419772) (lf 720654010268516366) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138821) (lf 9445872513899808129212) (lf 936826793187901454) (lf 1138821)) (node (lf 1026919682362613892) (lf 711654512359882780) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 96718788228421268288241696) (lf 8486258964412544385052) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106993846205060452603936802) (lf 9372026978707803340900) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5436219425) (lf 3547567) (lf 1071944679626932256) (lf 5436219425)) (node (lf 131403384938639) (lf 1026927928699289640) (lf 131403384938639) (lf 131403384938639)) (node (lf 876611) (lf 900806791724892190) (lf 876611) (lf 876611)) (node (lf 7181459499) (lf 1112479278249050138) (lf 7181459499) (lf 7181459499))) (node (node (lf 1253525) (lf 3178813) (lf 8781650087062056714310) (lf 1253525)) (node (lf 9002857885867424759956) (lf 1144013270727770164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 900815587817930796) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 108861583835156) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88521357582479) (lf 3260781) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 1144030866671910996) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070931) (lf 8855473078959908634670) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 114361826410556) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 9445881521099734106302) (lf 738671707312914452) (lf 2483200005)) (node (lf 2751782949) (lf 963856091493089308) (lf 2751782949) (lf 2751782949)) (node (lf 141300197630113) (lf 7379481341585722294300) (lf 141300197630113) (lf 141300197630113)) (node (lf 134156258156770) (lf 16577101844) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 46732801122323) (lf 3490073) (lf 8117459195324550135844) (lf 46732801122323)) (node (lf 4362477615) (lf 116561319460908) (lf 4362477615) (lf 4362477615)) (node (lf 1925259) (lf 9150666011339979096094) (lf 1925259) (lf 1925259)) (node (lf 110016824881924623630434348) (lf 891811144321777712) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 8043492070650799079562) (lf 3342661) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 1135014320964337722) (lf 1564823) (lf 1564823)) (node (lf 121510330785941) (lf 1135009369000722476) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363505) (lf 122056126218266) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 1117018061242564708) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16980353243) (lf 9298113878533520130106) (lf 16980353243) (lf 16980353243)) (node (lf 17249018101) (lf 129755660517446) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13355835527) (lf 14167680482238421401664) (lf 720660607338283034) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 810734803673841694) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943860034904130) (lf 8855301932278463594524) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1108016365720617126) (lf 2023492) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7822230220957683957892) (lf 3326245) (lf 8707709976285125509168) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 864786795295408174) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449747535) (lf 7379535391378320605224) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 140749501890628) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736280084) (lf 3342673) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526453) (lf 1116999922857476160) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 963886874261880876) (lf 14967038103) (lf 14967038103)) (node (lf 2056437) (lf 11006197796) (lf 2056437) (lf 2056437))) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (node (lf 1135012671898681500) (lf 1144046255204073483) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 12913288357382309134366) (lf 8855392028460266979400) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 16846250171) (lf 140753327095916) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 221195) (lf 141304224686273) (lf 936836688792338464) (lf 221195)) (node (lf 1433647) (lf 1080971123556745246) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9150611967044938924060) (lf 1646665) (lf 1646665)) (node (lf 8120999977) (lf 15972810803) (lf 8120999977) (lf 8120999977))) (node (node (lf 1253401) (lf 3375413) (lf 1153024867290349628) (lf 1253401)) (node (lf 33538930286629) (lf 1144009971319988270) (lf 33538930286629) (lf 33538930286629)) (node (lf 14966972559) (lf 9150539916047970631720) (lf 14966972559) (lf 14966972559)) (node (lf 140203773255855) (lf 103363622961166) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 990895282853224596) (lf 3342685) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 67623924883483) (lf 1135017070347386952) (lf 67623924883483) (lf 67623924883483)) (node (lf 1646745) (lf 1144046255204073516) (lf 1646745) (lf 1646745)) (node (lf 8389599349) (lf 14764703786) (lf 8389599349) (lf 8389599349))) (node (node (lf 88253503491431971867082756) (lf 878307490654584856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 8855473066865280729112) (lf 12819325103) (lf 12819325103)) (node (lf 14966988961) (lf 8855464092651374805076) (lf 14966988961) (lf 14966988961)) (node (lf 114852675792886373586534460) (lf 9445453619753585475598) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))))) (node (node (node (node (node (lf 90117) (lf 139105067049149) (lf 792711602964348942) (lf 90117)) (node (lf 99517145063587) (lf 1026927927625547800) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 711654505984540700) (lf 17114325151) (lf 17114325151)) (node (lf 17248788689) (lf 9372026969911710318676) (lf 17248788689) (lf 17248788689))) (node (node (lf 3154370575) (lf 17248952513) (lf 792721499911225376) (lf 3154370575)) (node (lf 34637770743823) (lf 1144001176099864606) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027399367) (lf 9298194926834138529820) (lf 14027399367) (lf 14027399367)) (node (lf 8120770601) (lf 17181892736) (lf 8120770601) (lf 8120770601))) (node (node (lf 1261038684137005078) (lf 3359031) (lf 1062963868517138500) (lf 1261038684137005078)) (node (lf 93091568025198314593337364) (lf 900827139937992756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 9150611973642008690728) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762097385646) (lf 122055320911886) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52229017165839) (lf 3293535) (lf 52229017165839) (lf 52229017165839)) (node (lf 855787295844221082) (lf 963886881576763476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376104027) (lf 9150422825756193669166) (lf 6376104027) (lf 6376104027)) (node (lf 8389566517) (lf 103365904662576) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204359) (lf 115457138711704186634747998) (lf 5903651739295679725588) (lf 1204359)) (node (lf 11342766243) (lf 878297595318222876) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421857) (lf 810733698323677212) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 9372081023002843512934) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5570256915) (lf 3293455) (lf 8191291205416773091360) (lf 5570256915)) (node (lf 1071961176731410574) (lf 1135014319756378152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794253) (lf 9297942726354516951070) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 806241101328810020) (lf 16040943843) (lf 16040943843))) (node (node (lf 1515673) (lf 3375425) (lf 8781650092559614853200) (lf 1515673)) (node (lf 516119) (lf 900827140340645946) (lf 516119) (lf 516119)) (node (lf 14698569875) (lf 1144009971319816236) (lf 14698569875) (lf 14698569875)) (node (lf 70926084186193) (lf 130851816718356) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87421577519247) (lf 3244399) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 1080981571400237142) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029675162) (lf 9372080992216517935150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 140750105870396) (lf 991351) (lf 991351)))) (node (node (node (lf 11074183301) (lf 70927023841401) (lf 846758098370002964) (lf 11074183301)) (node (lf 11342766245) (lf 1080949681804935196) (lf 11342766245) (lf 11342766245)) (node (lf 9445602264933327044768) (lf 6862999529118679597084) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134156258156708) (lf 10738393120) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 83418980840616371454885892) (lf 3277083) (lf 936845484885409834) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 131950724382764) (lf 62125695672361) (lf 62125695672361)) (node (lf 7315529805) (lf 837761893560320040) (lf 7315529805) (lf 7315529805)) (node (lf 139104127639781) (lf 1071955129416925232) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143888236565) (lf 3162443) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361316282518) (lf 954868683447631936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1098999269653364884) (lf 1080969471201902636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419117745) (lf 10737762336) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 35736342749209) (lf 3473785) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 1144039662764933220) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832738461) (lf 9298276008120105762874) (lf 14832738461) (lf 14832738461)) (node (lf 8389615723) (lf 129756331606096) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11342651525) (lf 17249067261) (lf 1071941381091835930) (lf 11342651525)) (node (lf 26941055131685) (lf 878307491057238046) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 8855337961075482624028) (lf 1630279) (lf 1630279)) (node (lf 6913040425) (lf 13960110160) (lf 6913040425) (lf 6913040425))) (node (node (lf 5838659603) (lf 3244331) (lf 7674737344151785357360) (lf 5838659603)) (node (lf 1080969475564880040) (lf 1026916381881040942) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7449862223) (lf 9150449844055423057960) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567834702) (lf 1112518864292118608) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 103914386186389) (lf 3539285) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526425) (lf 1144021520621748288) (lf 12953526425) (lf 12953526425)) (node (lf 2040023) (lf 1117010363385823276) (lf 2040023) (lf 2040023)) (node (lf 2023651) (lf 114360215797796) (lf 2023651) (lf 2023651))) (node (node (lf 1335331) (lf 3309953) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 1135043458626453624) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 8855464086054305038408) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889607261) (lf 6936642382528994508814) (lf 70926889607261) (lf 70926889607261))))) (node (node (node (node (lf 286727) (lf 139104664527069) (lf 7305703364793423233038) (lf 286727)) (node (lf 125905424130181) (lf 1080971123154092056) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 9150296715071022415900) (lf 35738221944865) (lf 35738221944865)) (node (lf 1712289) (lf 8855464093750886432854) (lf 1712289) (lf 1712289))) (node (node (lf 927828394254614662) (lf 3227907) (lf 8781442900588476366880) (lf 927828394254614662)) (node (lf 91277957943850287122169894) (lf 783718703467708456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 647245) (lf 9298275991627431346204) (lf 647245) (lf 647245)) (node (lf 13282196226605524254760) (lf 806234503185203220) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10805780631) (lf 3522871) (lf 1071986461069115460) (lf 10805780631)) (node (lf 101716973625493) (lf 1026927929504596020) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 9150666016837537234984) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202605) (lf 84672327663636) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 86440483642843358226989070) (lf 3309923) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1126004372998078618) (lf 1080980468130512980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087579) (lf 9298059828740921819182) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 120958090969136) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335435) (lf 141304358985967) (lf 7674539170375017906196) (lf 1335435)) (node (lf 11745419427) (lf 878304192388087836) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 954848888547016732) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693605) (lf 9372081032898448162936) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3391763) (lf 792723697592254500) (lf 14161191059)) (node (lf 26941189365801) (lf 98965375057964) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794255) (lf 9298113863140357341214) (lf 1794255) (lf 1794255)) (node (lf 68727060930661) (lf 98418102239274) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85232590831888008332066826) (lf 3522881) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 1026927929907249210) (lf 1515687) (lf 1515687)) (node (lf 64327672045637) (lf 1116991671687872556) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657969201) (lf 10335109146) (lf 8657969201) (lf 8657969201))) (node (node (lf 122608365592719) (lf 3342703) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311917) (lf 1135024766928781398) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 9298023803242437673012) (lf 68725718556701) (lf 68725718556701)) (node (lf 2040055) (lf 14898937924) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4765048839) (lf 70927023808577) (lf 7674737328758622568468) (lf 4765048839)) (node (lf 12416524453) (lf 1135014318951071772) (lf 12416524453) (lf 12416524453)) (node (lf 581699) (lf 9297969746852769595420) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1466410) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339658901) (lf 3490077) (lf 891816085010481194) (lf 99516339658901)) (node (lf 4362477609) (lf 138547794247724) (lf 4362477609) (lf 4362477609)) (node (lf 14832771277) (lf 1026913080728453160) (lf 14832771277) (lf 14832771277)) (node (lf 139104127590605) (lf 108863664209988) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 51129237069845) (lf 3293515) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639449) (lf 1026926277485690944) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248672278) (lf 963880277192015916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445818464107209818288) (lf 108862389141536) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 4362346521) (lf 3219847) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472861) (lf 1135033563021803622) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 8855464081656258527296) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 129757136912476) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 92369178378372) (lf 17249067249) (lf 846761396904886298) (lf 92369178378372)) (node (lf 59926403964965) (lf 954870333990141982) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 8412670146501176623132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016393) (lf 16577691740) (lf 8121016393) (lf 8121016393))) (node (node (lf 10671562903) (lf 3391789) (lf 8191291214212866113584) (lf 10671562903)) (node (lf 417827) (lf 1080959577409585198) (lf 417827) (lf 417827)) (node (lf 14966989007) (lf 8486403086197690269736) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 1112519965682810988) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121506840682645) (lf 3490135) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 1026930679290298440) (lf 16711622809) (lf 16711622809)) (node (lf 1745097) (lf 1135032458745249836) (lf 1745097) (lf 1745097)) (node (lf 2056403) (lf 130852890460196) (lf 2056403) (lf 2056403))) (node (node (lf 15235063971) (lf 878288798956634136) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 1144052853146370172) (lf 4228243487) (lf 4228243487)) (node (lf 14967087313) (lf 9150620998433449492552) (lf 14967087313) (lf 14967087313)) (node (lf 70926889492541) (lf 7674539167076483022862) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 548899) (lf 9445872513900345131228) (lf 846754799835119630) (lf 548899)) (node (lf 1026913085091496068) (lf 1135014318682636312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 70922862469153) (lf 7379454319987958022172) (lf 70922862469153) (lf 70922862469153)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683))) (node (node (lf 3288604687) (lf 3416479) (lf 891800691847757856) (lf 3288604687)) (node (lf 105015240155279) (lf 900827139132686376) (lf 105015240155279) (lf 105015240155279)) (node (lf 876623) (lf 7379454321087469649950) (lf 876623) (lf 876623)) (node (lf 7449960547) (lf 135799618699284) (lf 7449960547) (lf 7449960547))) (node (node (lf 101715631349909) (lf 3473723) (lf 8781587036667273412678) (lf 101715631349909)) (node (lf 134702322458773) (lf 1116991672963498036) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107619411) (lf 9372062974519473537064) (lf 6107619411) (lf 6107619411)) (node (lf 7584211025) (lf 96766955749396) (lf 7584211025) (lf 7584211025))) (node (node (lf 88521357615247) (lf 3178861) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026781) (lf 1135023663659057236) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853203) (lf 9298113871936450363438) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 140749300564016) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597603) (lf 140204578824415) (lf 720657307058569236) (lf 1597603)) (node (lf 15503515783) (lf 900827138327379996) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 1116978477548273692) (lf 141300197728417) (lf 141300197728417)) (node (lf 64328208785445) (lf 9932529684) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7748434236364146507923) (lf 3375385) (lf 891802890871013412) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 105562444922924) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925315) (lf 9371972897029367824414) (lf 1925315) (lf 1925315)) (node (lf 110016824881924623630630988) (lf 140749501890602) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466535) (lf 1116994971498381370) (lf 1466535) (lf 1466535)) (node (lf 12544308434414017740820) (lf 954865381221548076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107217) (lf 108861986488346) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140627843104910) (lf 3424627) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 1035953271707844708) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492372788972978204) (lf 8412616119798322495546) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2039929) (lf 114362497499206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 70926889525313) (lf 9445669795834234535956) (lf 1630343)) (node (lf 58827026571307) (lf 107212987269150) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728707) (lf 8855274910680699322396) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846534) (lf 12617932860) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7822122132367603810436) (lf 3195173) (lf 1062958370958917674) (lf 7822122132367603810436)) (node (lf 91882494649641645491191848) (lf 878300895061114926) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1695823) (lf 1144006672784916520) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 129754385449028) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 51131384602653) (lf 3244369) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120705081) (lf 1080969473014235200) (lf 8120705081) (lf 8120705081)) (node (lf 14430134471) (lf 1117002666804314156) (lf 14430134471) (lf 14430134471)) (node (lf 958515) (lf 129753110380576) (lf 958515) (lf 958515))) (node (node (lf 106113677910169) (lf 3441021) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 1135039056821846128) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12913288357382577635406) (lf 9298276011418640646208) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 17114816747) (lf 130856782774366) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 109962438312070) (lf 17249050873) (lf 8191291202118238208026) (lf 109962438312070)) (node (lf 59927477755949) (lf 1035914785042776094) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486430125394151096454) (lf 9371900838335818137628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584129097) (lf 15839158380) (lf 7584129097) (lf 7584129097))) (node (node (lf 10671546503) (lf 3440943) (lf 891816085010546748) (lf 10671546503)) (node (lf 1466531) (lf 1135002772938129454) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 9371846801737359360040) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 90169483231246) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990879889489084564) (lf 3244381) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064422427) (lf 1080973874818842696) (lf 33539064422427) (lf 33539064422427)) (node (lf 14295834777) (lf 1135033558256893996) (lf 14295834777) (lf 14295834777)) (node (lf 1728691) (lf 557098) (lf 1728691) (lf 1728691))) (node (node (lf 55528357437477) (lf 878300893584719896) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 1116976278525018136) (lf 12953575599) (lf 12953575599)) (node (lf 2105567) (lf 9372026963314640552008) (lf 2105567) (lf 2105567)) (node (lf 114852675792889672658288700) (lf 7674566188674247294990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 1062927584633323534) (lf 1204357)) (node (lf 1368103) (lf 878288799225069596) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288176160) (lf 8855193845887406506012) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15504023779) (lf 9150666050922397696102) (lf 15504023779) (lf 15504023779))) (node (node (lf 149536802865166) (lf 3383707) (lf 7674737335355692335136) (lf 149536802865166)) (node (lf 131404458745999) (lf 1035935127954047016) (lf 131404458745999) (lf 131404458745999)) (node (lf 876635) (lf 954849988058644510) (lf 876635) (lf 876635)) (node (lf 8255266859) (lf 98416626008090) (lf 8255266859) (lf 8255266859))) (node (node (lf 12416393365) (lf 3244349) (lf 9445795924111591833670) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 1144013269854871604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 1026916379263352876) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 114359142055956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122606352326807) (lf 3309933) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860085) (lf 1026938372113596502) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846151899) (lf 9298194936729743179822) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 120958896275516) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 9445881521099733975230) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 3288670245) (lf 963877533110681628) (lf 3288670245) (lf 3288670245)) (node (lf 7121298999747529801888) (lf 8412499009715336232988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099008066820260004) (lf 12013748250) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 29139004497941) (lf 3522841) (lf 8117504231320823922724) (lf 29139004497941)) (node (lf 62126769446959) (lf 117660831105068) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058124478226382986) (lf 9298239963929923944478) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110016824868412175078228012) (lf 936847140595564592) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8043618172539944263818) (lf 3162439) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023615) (lf 1144016569262653498) (lf 2023615) (lf 2023615)) (node (lf 16443482325) (lf 1144016568389681196) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 129752707727386) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18144022470681) (lf 3375481) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899516968988) (lf 1117018065000661092) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053766813) (lf 8855473085556978401338) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114361) (lf 130855172161606) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 13355901063) (lf 14167680482238152966208) (lf 7305631313796454940698) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 878300893987373086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926090784102505085681668) (lf 7822320292945868685340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 13288128563) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957885309060) (lf 3408169) (lf 891809487940780080) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 878307492130979886) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465167) (lf 7822257249148155150376) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 936857586157355078) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10478164998020239958042) (lf 3277139) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622761) (lf 1135012668542779456) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 1080980466318344236) (lf 14430036119) (lf 14430036119)) (node (lf 2007267) (lf 96768029491236) (lf 2007267) (lf 2007267))) (node (node (lf 10805813401) (lf 3383707) (lf 10805813401) (lf 10805813401)) (node (lf 1564735) (lf 1144046256076603504) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 9298113886230101524552) (lf 17114587355) (lf 17114587355)) (node (lf 16846119099) (lf 140753461313646) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 352267) (lf 17249050817) (lf 999887084515049504) (lf 352267)) (node (lf 26941189349391) (lf 1116979578335592478) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453701) (lf 9298185919634883772444) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778593321) (lf 15973376110) (lf 6778593321) (lf 6778593321))) (node (node (lf 18143619768341) (lf 3391797) (lf 8707755018878469062716) (lf 18143619768341)) (node (lf 33538661720085) (lf 1144021519413788718) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714383) (lf 9298113868637915480104) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 9530015758) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302559) (lf 3162463) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 1144024264971190283) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2039961) (lf 1135043453861691436) (lf 2039961) (lf 2039961)) (node (lf 8121131093) (lf 14898937898) (lf 8121131093) (lf 8121131093))) (node (node (lf 88255274378863047984037892) (lf 900827138058944536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 9371981900930087698456) (lf 12819325087) (lf 12819325087)) (node (lf 17248805025) (lf 8855473099850629562452) (lf 17248805025) (lf 17248805025)) (node (lf 141304224768237) (lf 738668408778031118) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 78069889318926) (lf 155653)) (node (lf 125905424130211) (lf 1035911486507892760) (lf 125905424130211) (lf 125905424130211)) (node (lf 9371810785588751483038) (lf 7379409283991684235292) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832771233) (lf 9298276022413756923988) (lf 14832771233) (lf 14832771233))) (node (node (lf 81605370723245044522893318) (lf 9482770506747171700928) (lf 7305703374689027883040) (lf 81605370723245044522893318)) (node (lf 61027123585067) (lf 1144021518340046878) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027399367) (lf 9150666010240467468316) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605658701864) (lf 98415820488718) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 1261038684137005076) (lf 3408183) (lf 1071971067906097220) (lf 1261038684137005076)) (node (lf 93091568007182266614972436) (lf 954862086377865268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583965257) (lf 8855473075661373751336) (lf 7583965257) (lf 7583965257)) (node (lf 9372022478413690945710) (lf 129751902421006) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52228882915351) (lf 3318163) (lf 52228882915351) (lf 52228882915351)) (node (lf 1126004373065261234) (lf 1026937272601968724) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869851) (lf 8855301942174068244526) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 11811717168) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335431) (lf 115457138711704186634747966) (lf 693635709294297108) (lf 1335431)) (node (lf 11745435815) (lf 810733704162213916) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744829) (lf 837755296490553372) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 9298276037806919712880) (lf 1876069) (lf 1876069))) (node (node (lf 82814444134824463330082835) (lf 3326223) (lf 8707800039481580060704) (lf 82814444134824463330082835)) (node (lf 8781505959783715618958) (lf 1144021519011135528) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925325) (lf 8412580075608140677150) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 98417297096740) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 3408193) (lf 9445804936808404729936) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 954865384912748602) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8043744303020015894674) (lf 837768490630152236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186161) (lf 140747421515796) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 105014032031887) (lf 3260783) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 1117010364661170262) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 7084387492795500675124) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 13288128580) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1105927) (lf 70927023841393) (lf 7305757411287486660628) (lf 1105927)) (node (lf 11879653543) (lf 1080971123422527516) (lf 11879653543) (lf 11879653543)) (node (lf 9445602263833815416992) (lf 7084360458003596869660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 16577200160) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3293467) (lf 990888681219162154) (lf 99516071190675)) (node (lf 4362477613) (lf 131954482479148) (lf 4362477613) (lf 4362477613)) (node (lf 6241755205) (lf 864783491727196200) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091621) (lf 1112519961656279088) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 33537319477275) (lf 3195211) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 954870336271843392) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1116998268757737516) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 96767761055776) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 4362346527) (lf 3506553) (lf 4362346527) (lf 4362346527)) (node (lf 139100906021021) (lf 1080990367493259366) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353181) (lf 8855337980866691924032) (lf 16980353181) (lf 16980353181)) (node (lf 8389615707) (lf 130855843250256) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13490135173) (lf 141304359002305) (lf 7674638252865355120666) (lf 13490135173)) (node (lf 33538393350187) (lf 900806796221415454) (lf 33538393350187) (lf 33538393350187)) (node (lf 56630687899719) (lf 9150485866255372320796) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098343) (lf 13959618640) (lf 8121098343) (lf 8121098343))) (node (node (lf 5838725143) (lf 3260715) (lf 8117459201921619902512) (lf 5838725143)) (node (lf 131954281685160) (lf 1026927929101942830) (lf 131954281685160) (lf 131954281685160)) (node (lf 6375989263) (lf 9298023796645367906344) (lf 6375989263) (lf 6375989263)) (node (lf 110620845065368920025317422) (lf 1071971072536854608) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 121506572230805) (lf 3359063) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711688377) (lf 954873085252239432) (lf 16711688377) (lf 16711688377)) (node (lf 1761433) (lf 1035953265466703916) (lf 1761433) (lf 1761433)) (node (lf 2023635) (lf 120957285662756) (lf 2023635) (lf 2023635))) (node (node (lf 2885984291) (lf 702645114081869848) (lf 2885984291) (lf 2885984291)) (node (lf 4228341807) (lf 1144050654123114616) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 9150611991234194735176) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889558125) (lf 8117234003248553295886) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 548871) (lf 139104664527037) (lf 7674638246268285353998) (lf 548871)) (node (lf 125906229436549) (lf 1116976279800709144) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 756690502258327580) (lf 70922862567473) (lf 70922862567473)) (node (lf 2105505) (lf 8855473100950141190230) (lf 2105505) (lf 2105505))) (node (node (lf 927837190347636870) (lf 3293443) (lf 9445525687243228184608) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 878300894658461736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 745549) (lf 9372062967922403770396) (lf 745549) (lf 745549)) (node (lf 1925227) (lf 1112479277846396948) (lf 1925227) (lf 1925227))) (node (node (lf 10805780631) (lf 3359035) (lf 8117504250012521594950) (lf 10805780631)) (node (lf 103915996881045) (lf 1035935128759353396) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360118984) (lf 9298239969427482083368) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946257) (lf 87970862596116) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572614550798358) (lf 3211625) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 1080980471888609364) (lf 1548349) (lf 1548349)) (node (lf 6107586587) (lf 9371846805035894243374) (lf 6107586587) (lf 6107586587)) (node (lf 16712114405) (lf 122057602613296) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597579) (lf 141304358887647) (lf 8117261028144852451348) (lf 1597579)) (node (lf 15503515811) (lf 864776899690758172) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 1026906483658686492) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 2023475) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403111059) (lf 3227925) (lf 90164517224484) (lf 10403111059)) (node (lf 35737416622125) (lf 107214463729708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925327) (lf 8855464062964560855070) (lf 1925327) (lf 1925327)) (node (lf 62129722662957) (lf 114361222430762) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85232590957989897477251082) (lf 3547567) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 1035935129162006586) (lf 1515671) (lf 1515671)) (node (lf 51132995510293) (lf 1135006070465789996) (lf 51132995510293) (lf 51132995510293)) (node (lf 7583965233) (lf 96767358402586) (lf 7583965233) (lf 7583965233))) (node (node (lf 7010483411371519295630) (lf 3482023) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311901) (lf 1144031962425442390) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788973043788) (lf 9371846808334429126708) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2089207) (lf 15838576708) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1171591) (lf 70927023743041) (lf 8781541973183208931348) (lf 1171591)) (node (lf 12416589993) (lf 1144000076588236828) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 7084387479601361141788) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 2023466) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190661) (lf 3440927) (lf 108856349327402) (lf 99516071190661)) (node (lf 62126769446953) (lf 138551552344108) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906513101) (lf 1080956277062205480) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 135802974158916) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51131384569883) (lf 3342667) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 1026927930309902400) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 1026930672914726956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153054011731607728) (lf 114359947362336) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 88521357631641) (lf 3375485) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 1144040762276560998) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364451415) (lf 9150666030031676768320) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599019) (lf 130856648556636) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 109961364422788) (lf 141304358904001) (lf 990876586591420442) (lf 109961364422788)) (node (lf 59927477723179) (lf 963857191004717086) (lf 59927477723179) (lf 59927477723179)) (node (lf 127008023044231) (lf 8855392004271011168284) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121016361) (lf 14899634270) (lf 8121016361) (lf 8121016361))) (node (node (lf 10268893319) (lf 3457325) (lf 8781587024572645507120) (lf 10268893319)) (node (lf 417811) (lf 1080971124630487086) (lf 417811) (lf 417811)) (node (lf 16040730831) (lf 8855337967672552390696) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 81373390077966) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121508719763613) (lf 3539287) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405299277976) (lf 1035937874786959432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 2040021) (lf 1144039658134208556) (lf 2040021) (lf 2040021)) (node (lf 2056371) (lf 140748495257636) (lf 2056371) (lf 2056371))) (node (node (lf 1017911383462019235) (lf 107212584615960) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341871) (lf 1144052856904466556) (lf 8523341871) (lf 8523341871)) (node (lf 17248805085) (lf 9371981927318366765128) (lf 17248805085) (lf 17248805085)) (node (lf 70926889361469) (lf 8117261024846317568014) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131196) (lf 8117414147233648443406) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1143997877564981272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96716463925156082222497824) (lf 7822176177757792567324) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913040483) (lf 9150666049822886068324) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436088335) (lf 3449251) (lf 936836688792551456) (lf 5436088335)) (node (lf 131404458762415) (lf 954870334661230632) (lf 131404458762415) (lf 131404458762415)) (node (lf 647179) (lf 8855193846986918133790) (lf 647179) (lf 647179)) (node (lf 8255299691) (lf 1062947928283119636) (lf 8255299691) (lf 8255299691))) (node (node (lf 10805780629) (lf 3506491) (lf 9445669823322025230406) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 1116999922052169780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 9372080988917983051816) (lf 5839151123) (lf 5839151123)) (node (lf 7584210993) (lf 103364025614356) (lf 7584210993) (lf 7584210993))) (node (node (lf 105014166282395) (lf 3195245) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 1135023667417153620) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846135515) (lf 8855464071760653877294) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 12617023548) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 7158066364012550996100) (lf 140203773386943) (lf 720657308803399700) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 954848892238331932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 1134992876326191132) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 12013699092) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1220629) (lf 3408153) (lf 990882084149559332) (lf 1220629)) (node (lf 3288719401) (lf 107215269134380) (lf 3288719401) (lf 3288719401)) (node (lf 1925339) (lf 8855473070163815612446) (lf 1925339) (lf 1925339)) (node (lf 110016824881924623630630956) (lf 98418102403120) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 102815008776339) (lf 3260741) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466519) (lf 1116999922454822970) (lf 1466519) (lf 1466519)) (node (lf 14832804051) (lf 1080966172666970156) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 114359544709146) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140627843072142) (lf 3506547) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570745373) (lf 1080989264223535204) (lf 68723570745373) (lf 68723570745373)) (node (lf 105181121517887267174711324) (lf 8855392020763685584954) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658034745) (lf 120959567364166) (lf 8658034745) (lf 8658034745)))) (node (node (node (lf 10134610055) (lf 70926621089857) (lf 8781650059574266019860) (lf 10134610055)) (node (lf 58827831877675) (lf 783713205909569566) (lf 58827831877675) (lf 58827831877675)) (node (lf 1859779) (lf 9150422815860589019164) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846502) (lf 16577429564) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7822230220957885309074) (lf 3227941) (lf 1062963868517138474) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 837765197531136046) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 7822203205952626606120) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413930598604) (lf 135805524607044) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 51131384569877) (lf 3260753) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639529) (lf 1080971125838446656) (lf 8120639529) (lf 8120639529)) (node (lf 14430134423) (lf 1135017065582231596) (lf 14430134423) (lf 14430134423)) (node (lf 111830139851395718072385586) (lf 130852622024736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829785) (lf 3473789) (lf 10805829785) (lf 10805829785)) (node (lf 1135012671898730652) (lf 1135039055815114819) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 12913148743045081579550) (lf 9372062987713613070400) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 17114816731) (lf 140752387571806) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 109962438312068) (lf 141304224751809) (lf 792721498568998944) (lf 109962438312068)) (node (lf 59927477723173) (lf 1035935127282958366) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466154191170060422) (lf 8486529180390187106332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584129065) (lf 15838666860) (lf 7584129065) (lf 7584129065))) (node (node (lf 14429708439) (lf 3457327) (lf 990895278289092668) (lf 14429708439)) (node (lf 1466515) (lf 1135014320159031342) (lf 1466515) (lf 1466515)) (node (lf 13893165199) (lf 8486457129393218813992) (lf 13893165199) (lf 13893165199)) (node (lf 140203773485231) (lf 9529802766) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282853224602) (lf 3277149) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 67624059232299) (lf 1117002668079775816) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711852185) (lf 1117024657037197356) (lf 16711852185) (lf 16711852185)) (node (lf 9224480056518695862450) (lf 13288128554) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894308389) (lf 878304192119652376) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 9371846792941266337816) (lf 12953575583) (lf 12953575583)) (node (lf 1826977) (lf 9298276015816687157320) (lf 1826977) (lf 1826977)) (node (lf 114852675792889672121417788) (lf 8117288046444081840142) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1335429) (lf 9445872510601273245884) (lf 1071934784022282254) (lf 1335429)) (node (lf 3154452519) (lf 85771235459100) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 9150341751067296202780) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15369789603) (lf 9298240003512342544486) (lf 15369789603) (lf 15369789603))) (node (node (lf 1204243) (lf 3162383) (lf 8191246169420499304480) (lf 1204243)) (node (lf 855780697969049742) (lf 1080956278874701864) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 99740291233317385855844362) (lf 1026907583170314270) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16040960235) (lf 98417028448288) (lf 16040960235) (lf 16040960235))) (node (node (lf 12416458905) (lf 3277117) (lf 8781641085360360095824) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 1144021519816441908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1035923578652311596) (lf 14295916691) (lf 14295916691)) (node (lf 8657969261) (lf 120956211920916) (lf 8657969261) (lf 8657969261))) (node (node (lf 105014166282383) (lf 3342701) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 1026938375871692886) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967070875) (lf 9298239972726016966702) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 122058407919676) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 9445881518900173848766) (lf 8191093040436098662420) (lf 4630814725)) (node (lf 3825541157) (lf 1026906486276390940) (lf 3825541157) (lf 3825541157)) (node (lf 9445602264933595545776) (lf 8855220867485170778140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 129757741858980) (lf 16577151002) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 46731190542357) (lf 3162395) (lf 8191291207615796346916) (lf 46731190542357)) (node (lf 7583703087) (lf 125353654517804) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 9372026940224896368670) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 1112503468981616688) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 8043618171440365453450) (lf 3211591) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 1144021520219095098) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 900825483422728236) (lf 14832803989) (lf 14832803989)) (node (lf 141303419347153) (lf 130852219371546) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214846493) (lf 3408249) (lf 2214846493) (lf 2214846493)) (node (lf 106115557187765) (lf 1135032459752079460) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980353237) (lf 9150620990736868098106) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284664) (lf 140750776959046) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 13356032135) (lf 14167680481138641338432) (lf 7674566195271317061658) (lf 13356032135)) (node (lf 90068884532267570048622602) (lf 837756401438113822) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 97926681079912863791333380) (lf 7896107269240841109532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584145509) (lf 13289021510) (lf 7584145509) (lf 7584145509))) (node (node (lf 1237015) (lf 3457321) (lf 936845484885573680) (lf 1237015)) (node (lf 105564995961000) (lf 900815592314437678) (lf 105564995961000) (lf 105564995961000)) (node (lf 6375989319) (lf 8855274917277769089064) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 1112503470458011718) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88521223397525) (lf 3375445) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622745) (lf 1135014321366990912) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1117009263874179116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 103365099356196) (lf 2007251) (lf 2007251))) (node (node (lf 12953329821) (lf 3408255) (lf 12953329821) (lf 12953329821)) (node (lf 4362592315) (lf 1144046255204073539) (lf 4362592315) (lf 4362592315)) (node (lf 14967070879) (lf 9371900862525073948744) (lf 14967070879) (lf 14967070879)) (node (lf 9372081034554964132026) (lf 5682263785514463297550) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1171595) (lf 17249018097) (lf 1062937480237760544) (lf 1171595)) (node (lf 61026184060971) (lf 1116999920575774750) (lf 61026184060971) (lf 61026184060971)) (node (lf 4899528773) (lf 9371972895929856196636) (lf 4899528773) (lf 4899528773)) (node (lf 8121098313) (lf 15972884590) (lf 8121098313) (lf 8121098313))) (node (node (lf 1261025489527685140) (lf 3424565) (lf 8707800054874742849596) (lf 1261025489527685140)) (node (lf 64325524299813) (lf 878304193998700596) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092566125265038) (lf 9371900844932887904296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 108861181181966) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18144022454287) (lf 3211615) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665754) (lf 1144024265844047944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711753881) (lf 1144050653250650156) (lf 16711753881) (lf 16711753881)) (node (lf 8121131061) (lf 15838576682) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274414891845003001860) (lf 954870333587488792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 9298239960631389061144) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 9150621005030519259220) (lf 1810641) (lf 1810641)) (node (lf 141304224768189) (lf 7674584203072756809742) (lf 141304224768189) (lf 141304224768189)))))) (node (node (node (node (node (lf 286725) (lf 141304224653533) (lf 936826793187688462) (lf 286725)) (node (lf 125906229436579) (lf 1035935126880305176) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 8412426952121298173980) (lf 1581121) (lf 1581121)) (node (lf 17248788641) (lf 9372062998708729348180) (lf 17248788641) (lf 17248788641))) (node (node (lf 113811198828687) (lf 3162371) (lf 7674638256163890004000) (lf 113811198828687)) (node (lf 61026049810447) (lf 92368305225768) (lf 61026049810447) (lf 61026049810447)) (node (lf 1646791) (lf 9298239962830412316700) (lf 1646791) (lf 1646791)) (node (lf 13282160192310947151912) (lf 806241099852414990) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 10268893333) (lf 3424567) (lf 1062970465587003460) (lf 10268893333)) (node (lf 103916265447589) (lf 954870335466537012) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226540220488) (lf 9150620980841263448104) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 130851414065166) (lf 1974385) (lf 1974385))) (node (node (lf 52228882915343) (lf 3342687) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 1026937276360065108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087635) (lf 8412616113201252728878) (lf 6376087635) (lf 6376087635)) (node (lf 7852564533) (lf 108863462883376) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597575) (lf 115457138711704186634616894) (lf 6493947549655459119124) (lf 1597575)) (node (lf 11342766215) (lf 878300893853155356) (lf 11342766215) (lf 11342766215)) (node (lf 106115691323553) (lf 864776894657429532) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806341) (lf 9372063014101892137072) (lf 6778806341) (lf 6778806341))) (node (node (lf 10134659219) (lf 3440913) (lf 8781587015776552484896) (lf 10134659219)) (node (lf 1071961176664227982) (lf 95666840125484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679499) (lf 8855392005370522796062) (lf 1679499) (lf 1679499)) (node (lf 1126030764565946594) (lf 1112497970618089508) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 32437673631771) (lf 3440961) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 954870335869190202) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 864790088797028396) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 87971265249306) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122606218076303) (lf 3285391) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 1117010368419266646) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605909) (lf 8412553066105004310580) (lf 68725718605909) (lf 68725718605909)) (node (lf 974951) (lf 13959299140) (lf 974951) (lf 974951)))) (node (node (node (lf 4764852231) (lf 70927023841345) (lf 7674692292762348781588) (lf 4764852231)) (node (lf 101716705222821) (lf 1116978478823964700) (lf 101716705222821) (lf 101716705222821)) (node (lf 1597507) (lf 8855247889082935050268) (lf 1597507) (lf 1597507)) (node (lf 6913024071) (lf 12013830180) (lf 6913024071) (lf 6913024071))) (node (node (lf 99516339626131) (lf 3326235) (lf 999895880608120874) (lf 99516339626131)) (node (lf 62126769446957) (lf 136348770959404) (lf 62126769446957) (lf 62126769446957)) (node (lf 7315497029) (lf 954855485616783400) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823949) (lf 103366106054716) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 51129505521691) (lf 3244363) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 963875882702389312) (lf 4362543157) (lf 4362543157)) (node (lf 52232641470535) (lf 1135012667535654956) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837104) (lf 103364830920736) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 35736342732825) (lf 3539321) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 1117019160754192486) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053652125) (lf 9371846814931498893376) (lf 139103053652125) (lf 139103053652125)) (node (lf 8389615675) (lf 140751448047696) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13490266245) (lf 17249067257) (lf 8117360110635189665818) (lf 13490266245)) (node (lf 59926672416811) (lf 900827138461597726) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217821735768226848834) (lf 9298059818845317169180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584145481) (lf 16577593424) (lf 7584145481) (lf 7584145481))) (node (node (lf 84023517438318590189256710) (lf 3309867) (lf 9445624775231123537968) (lf 84023517438318590189256710)) (node (lf 434227) (lf 1035923581135798318) (lf 434227) (lf 434227)) (node (lf 7449731087) (lf 9371810772940340330536) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567638062) (lf 1112519963803762768) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 121508719730843) (lf 3408215) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 963880284506996808) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 1080989262411497516) (lf 16711868617) (lf 16711868617)) (node (lf 2023603) (lf 122056797306916) (lf 2023603) (lf 2023603))) (node (node (lf 6644129827) (lf 878287699444989976) (lf 6644129827) (lf 6644129827)) (node (lf 4228341791) (lf 1144050653250650179) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 9371972920119112007752) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889558109) (lf 6493947546356924235790) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 286739) (lf 139104664395965) (lf 8191147080333092323342) (lf 286739)) (node (lf 810740302977712260) (lf 1116999920173121560) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 70922862567457) (lf 6420223628153316507676) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248690337) (lf 9150621006130030886998) (lf 17248690337) (lf 17248690337))) (node (node (lf 927837191354310794) (lf 3318163) (lf 7305757417884556427296) (lf 927837191354310794)) (node (lf 97318524477583) (lf 864783496760524840) (lf 97318524477583) (lf 97318524477583)) (node (lf 876621) (lf 9372080982320913285148) (lf 876621) (lf 876621)) (node (lf 7449976939) (lf 806241100255068180) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253527) (lf 3391803) (lf 8191291226307494019142) (lf 1253527)) (node (lf 134702859460773) (lf 1080962875944468532) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 9372026945722454507560) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 90169885884436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86441664369572614550765582) (lf 3228009) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 1117009265149542484) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255135771) (lf 8855392014166615818286) (lf 8255135771) (lf 8255135771)) (node (lf 16712114389) (lf 129754184122416) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 8781343814799604269076) (lf 1335443)) (node (lf 11745419399) (lf 878307490923020316) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 1035913683047645212) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 12013649934) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3277077) (lf 792723698934480932) (lf 14161207443)) (node (lf 3288719405) (lf 102263909990444) (lf 3288719405) (lf 3288719405)) (node (lf 1695883) (lf 9150611968144450551838) (lf 1695883) (lf 1695883)) (node (lf 68727060930605) (lf 135803645329450) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85232590957988797898440714) (lf 3178821) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 1080966174479351866) (lf 2023609) (lf 2023609)) (node (lf 12544308438262509879364) (lf 864793387331960876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926083956785) (lf 103364428267546) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 8191075032088930599054) (lf 3359091) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 1144031966183538774) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839352759550854397980) (lf 9372026952319524274228) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2023655) (lf 15972810820) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1237127) (lf 70926889590897) (lf 8117504222524730900500) (lf 1237127)) (node (lf 828759099802173604) (lf 1144021518205829148) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 811075) (lf 7379535384781250838556) (lf 811075) (lf 811075)) (node (lf 131407143526599) (lf 12013928496) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136316053) (lf 3490079) (lf 130849266237482) (lf 117110136316053)) (node (lf 7583703081) (lf 139647305891884) (lf 7583703081) (lf 7583703081)) (node (lf 15906611405) (lf 1116985074618040360) (lf 15906611405) (lf 15906611405)) (node (lf 1135039063399416036) (lf 114361222430788) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 33537319477269) (lf 3178833) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543145) (lf 1035933476740448320) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248573974) (lf 1035937872303685676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153054011597390000) (lf 120957017227296) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 106113677910173) (lf 3391869) (lf 106113677910173) (lf 106113677910173)) (node (lf 864795044787683484) (lf 1117024658312331376) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 52232909938719) (lf 9298239982621621616704) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599003) (lf 140752253354076) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 109962438164612) (lf 17249067201) (lf 7674737332057157451802) (lf 109962438164612)) (node (lf 33538393350181) (lf 1026907585788018718) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489772093634) (lf 9150539909450900865052) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912811049) (lf 16577708126) (lf 6912811049) (lf 6912811049))) (node (node (lf 10671546515) (lf 3506477) (lf 8781641067768174051376) (lf 10671546515)) (node (lf 1482931) (lf 1116988374428614702) (lf 1482931) (lf 1482931)) (node (lf 14027448463) (lf 9150485872852442087464) (lf 14027448463) (lf 14027448463)) (node (lf 132507192058063) (lf 84671925010446) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 121508719730837) (lf 3178845) (lf 121508719730837) (lf 121508719730837)) (node (lf 1531963) (lf 1035937878545055816) (lf 1531963) (lf 1531963)) (node (lf 1745049) (lf 1080990361923141676) (lf 1745049) (lf 1745049)) (node (lf 1859795) (lf 11811553322) (lf 1859795) (lf 1859795))) (node (node (lf 1351717) (lf 878297595049787416) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 8855139800492854706200) (lf 8523341855) (lf 8523341855)) (node (lf 14967087265) (lf 9150666034429723279432) (lf 14967087265) (lf 14967087265)) (node (lf 68726792364093) (lf 6493974567954688507918) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 891790796243107854) (lf 1106053)) (node (lf 1026919682161262724) (lf 1144021517937393688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96718788228421268288241712) (lf 8412471988117571960860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181475939) (lf 9298240002412830916708) (lf 7181475939) (lf 7181475939))) (node (node (lf 5436219407) (lf 3514795) (lf 1062937480237973536) (lf 5436219407)) (node (lf 131403519221903) (lf 1026913083346157608) (lf 131403519221903) (lf 131403519221903)) (node (lf 745539) (lf 9150341752166807830558) (lf 745539) (lf 745539)) (node (lf 7449960491) (lf 1112518860265586708) (lf 7449960491) (lf 7449960491))) (node (node (lf 12416393365) (lf 3522875) (lf 8707863110767084290118) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 1135014320561684532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102157552558725185994768402) (lf 864786790262095916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084202577) (lf 9932668948) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122606352326811) (lf 3244397) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504365) (lf 1144030862913814612) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853147) (lf 9298185929530488422446) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 108864268189756) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 8191075026037589147668) (lf 1089541)) (node (lf 1384489) (lf 954870333855924252) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 1144000075715149852) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079461) (lf 9933086740) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 29139004465171) (lf 3424537) (lf 1062939679261229092) (lf 29139004465171)) (node (lf 62125695688745) (lf 109964249595948) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794187) (lf 9298194927933650157598) (lf 1794187) (lf 1794187)) (node (lf 110016382146554406048989228) (lf 135801497747504) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6862900449933387776138) (lf 3293509) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 1135009370007896122) (lf 1564839) (lf 1564839)) (node (lf 14295916693) (lf 1116994970222805036) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363537) (lf 120956614574106) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191210140077751713934) (lf 3539315) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95507501207548606221221916) (lf 1080989267981631588) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839492372788570325020) (lf 9150539925943575281722) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 13872528070710259515448) (lf 122059079008326) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11208351879) (lf 14167680482238421467248) (lf 720660605593452570) (lf 11208351879)) (node (lf 58827831861283) (lf 878297595452440606) (lf 58827831861283) (lf 58827831861283)) (node (lf 55531042054213) (lf 8412580074508629049372) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 1466436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7822230218758660702340) (lf 3309861) (lf 1071986461069115434) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 878304193596047406) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376005711) (lf 9297942731852075089960) (lf 6376005711) (lf 6376005711)) (node (lf 1135039063399366860) (lf 135805658841156) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10478020867438799962132) (lf 3293521) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120639513) (lf 1116998270033264704) (lf 8120639513) (lf 8120639513)) (node (lf 14967038151) (lf 1144024264971190316) (lf 14967038151) (lf 14967038151)) (node (lf 2023669) (lf 140748226822176) (lf 2023669) (lf 2023669))) (node (node (lf 12953329823) (lf 3539325) (lf 12953329823) (lf 12953329823)) (node (lf 1135011022429913244) (lf 1135039060579942512) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 12913288357382577569822) (lf 9372081002112122585152) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 17114816699) (lf 130857722298476) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 122891) (lf 17249050865) (lf 891800691847544864) (lf 122891)) (node (lf 11068532865974057410596) (lf 1080950781316562974) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8486466157489704943750) (lf 8855464061865049227292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121000009) (lf 16577822828) (lf 8121000009) (lf 8121000009))) (node (node (lf 7895918115861830975622) (lf 3211569) (lf 1071960072789721148) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1144009972192886830) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 8855392010868080934952) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 96766553096206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990895282651873428) (lf 3293533) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 34638576050203) (lf 1117002671837872200) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040009) (lf 1135039055815114796) (lf 2040009) (lf 2040009)) (node (lf 2007157) (lf 13959299114) (lf 2007157) (lf 2007157))) (node (node (lf 55528894341157) (lf 864774700667502616) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 8486529178191163850776) (lf 17114341567) (lf 17114341567)) (node (lf 17248805073) (lf 9372081006510169096264) (lf 17248805073) (lf 17248805073)) (node (lf 114852565098911132447113276) (lf 8707583856803861233678) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 8117504219226196017166) (lf 1597573)) (node (lf 6912548903) (lf 107212853051420) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228420168508112928) (lf 9297915703657241051164) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15772475619) (lf 9372026979807314968678) (lf 15772475619) (lf 15772475619))) (node (node (lf 1543675923) (lf 3211535) (lf 8707755003485306273824) (lf 1543675923)) (node (lf 1071961176731410598) (lf 1080971124227833896) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695949) (lf 1116979577059901470) (lf 1695949) (lf 1695949)) (node (lf 15906726115) (lf 806241101060374560) (lf 15906726115) (lf 15906726115))) (node (node (lf 1319065) (lf 3326269) (lf 9445723872015111913552) (lf 1319065)) (node (lf 516153) (lf 864793392365174842) (lf 516153) (lf 516153)) (node (lf 14698602707) (lf 1080959575597105196) (lf 14698602707) (lf 14698602707)) (node (lf 7584194641) (lf 122055723565076) (lf 7584194641) (lf 7584194641))) (node (node (lf 122606352326799) (lf 3162479) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860077) (lf 1035945575126450262) (lf 68723570860077) (lf 68723570860077)) (node (lf 14698569883) (lf 9372026949020989390894) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 129754989428796) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1220741) (lf 9408965512754617893054) (lf 7674638249566820237332) (lf 1220741)) (node (lf 10920724719606218145828) (lf 1026927927893983260) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595545760) (lf 9150368772665060474908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134155788370084) (lf 10737836064) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 46732801155093) (lf 3195163) (lf 8781641061171104284708) (lf 46732801155093)) (node (lf 35737416605737) (lf 125357412614188) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448837) (lf 9372080983420424912926) (lf 5436448837) (lf 5436448837)) (node (lf 132507057873125) (lf 990890336124108848) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 8043618172539877081226) (lf 3227975) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023591) (lf 900825487919087680) (lf 2023591) (lf 2023591)) (node (lf 16443416725) (lf 1026926274868150316) (lf 16443416725) (lf 16443416725)) (node (lf 141303419347121) (lf 140747824168986) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 35736342749213) (lf 3424633) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 1135032463510175844) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832803997) (lf 9150666026733141884986) (lf 14832803997) (lf 14832803997)) (node (lf 2056315) (lf 120960238452816) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11342651527) (lf 141304359002361) (lf 7674584209669826576410) (lf 11342651527)) (node (lf 90068884532266470469812234) (lf 878304192522305566) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 8412616103305648078876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016421) (lf 16577511494) (lf 8121016421) (lf 8121016421))) (node (node (lf 2080579607) (lf 3162411) (lf 1062946276330995760) (lf 2080579607)) (node (lf 131953275027624) (lf 900827139535339566) (lf 131953275027624) (lf 131953275027624)) (node (lf 7449731143) (lf 9150422822457658785832) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 1153030368271532102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 103914654638235) (lf 3391829) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 1144019867797536832) (lf 16711622837) (lf 16711622837)) (node (lf 1761493) (lf 1135023662652096556) (lf 1761493) (lf 1761493)) (node (lf 2007219) (lf 11006410788) (lf 2007219) (lf 2007219))) (node (node (lf 12953329817) (lf 3539327) (lf 12953329817) (lf 12953329817)) (node (lf 4362592303) (lf 1144046259834699888) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 9371909869724328706120) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 5903624714399380570126) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1269899) (lf 141303956250817) (lf 1071944679626719264) (lf 1269899)) (node (lf 61026184060943) (lf 1134993976845107230) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 8855473069064303984668) (lf 5436416071) (lf 5436416071)) (node (lf 8121098281) (lf 16577839214) (lf 8121098281) (lf 8121098281))) (node (node (lf 10330428900450345598996) (lf 3506485) (lf 936857579513495620) (lf 10330428900450345598996)) (node (lf 64324987297813) (lf 864790093830291508) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 8486529186987256873000) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 114358739402766) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 52229017165851) (lf 3244383) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 1144024264971190339) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117010369560772760) (lf 1144052852273938476) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389566565) (lf 15972810794) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414894044026257412) (lf 963877532842246168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9372026936926361485336) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 9150666041026793046100) (lf 2105565) (lf 2105565)) (node (lf 139105067180253) (lf 8117306060842591354894) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p39296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49968948ac6a4c747744b25261909a21548e2924717c9497e11282d50539471e3d591c6940b281432f8a00a4bb2704466525b8eea1b14311525984420ba43d18aff15b227dc530834d01060f9406f828ca4af2d2c32f8b4ea4ab14d43ba52538f261b14409507b84a241ea928c2250539493e0108019249b047c036524b88021bcc11282a6a4931dac40b52478f5649161b491c6a48720ec4ae924188021bfa91fc36107ee0b6c21e523d887a0cdc12747bd8f560da43de523b8f561ef2919c7351025408e8118212a42b1e5c18d5201963203045cb51eb8292055479b5059a40247aa7f8c3fd24290c0e173807f11f6257c1818531071a16940ba4901823205ca44cc89912012596173830292bb1eb43e58836913703943d1807f00fa1dec287853112ba226c4b2854d1fe248cc82c847b20b948e65cb884b168548de4e8895ea38b47148ce523580fe01f40d780eb0bc206b452683f5109628b2919c0e5030e152a7f8cff308f63fc2914cf4b1e9211ec7a6520180fe480403f9228a46301fc0ee83c702e148be4e28100a45b0304915c1bd1fbd47062e281dd238148a60a181511e6d296605d8a58a44f0bbc1e483590f2e0c628e0c07f238140de03f80bd206e05dc5165037817a02fc81b52258f5e475a911c07f0052006406980d7079a05d2582c07f02e6212c50a8a4d038e2c12910c0290032034c03f807d035e28b45a189f714c2487e0dd80bd1fbd486603f8173145a06ec582d20123d528965829219144940de51683cd15fd408e3628818964b28a405e8b249fbf01fc03e8fdf206e061c811521d86721f2c3d684af004220d437686110a161ccc23988130eba1e542ae857e97a72f4c428884f16a52f4e5e9885516b5486e221832b0539486605e91eaa42f01fc03e85e1035d485603f921385e21f5c1c552119e863de40a38f2a91b723ec44988db047d46b607080df14d92ea607080df175246b453f520f924e48364e089be8def1bdc153520b8f26205a904c103138b22e44e2431d85de0c728f2c6f30541270e03f82f123c9237646e89ad1385481e1778359063148168e989bca06307c481841b381d60fd40d641af835e0ce40d95203a0b211f482d52019e9e47fe0a58f26a3d701fc8f551fd8f261b1431c8769102546b620191aca35f291c589807f23fa0ecc1cc91aea3fb291c58980290032283406880bb1e2947ee3cb8816a3f325b420a91f7913224aa8fac11901a547ce78d91f19e1a025477651ef80fe3c2a8f6c11f00d547ae8d88f0aa3d311e403751c9882a472408151e7938222da8f2c3f1070546b603f807d01ea46b2481c3251206226c8f1c8b3020547863d5878d23ae0cac3de51df8f561e441af87bca3bb476407f51db93a222d24d7c89b135e1d528ecd1d31169475e30d86568c870c943218414a3ab24948e9c9d111f54746196832900fe01f40d685f5036d473e3eb883aa39b226c4818324a39703fc20a91c9916e270449351c78f161ef28e2c0210032470e2bc806ea0c301fc5268a8315ee2b3c8308b3aa3830f2c0ba5061824e0e741289060a37f1db41a151bd8f961dd28ddc79b063546e608f8070a36f15ec8dac57700e146ce07b8342a3633c340a38f1ca09b119482648b9912e22e28d7cbe107122cca8d6c5e5036d440617887ad0fae1dd280bc07d169e2d2c5a38b4308ca115c8809017050e4332555caab03e607c45844aab957a07d455551ab85de0c5a18dc2ef063546a608c8070a34f3d6c8d2cf6f234709ac7c751a187ca09448cfc7c706f70ba41bd519d80420064035519b93b62592151c7cb10710a861508337054522be4d388aea333165c09c481d85e20e143b08342862b0bbc18a4819903a1d6440c438985e21f441c4519785e20e0a8a8c3df083a0c94321d151124518f63d7822d0c421952222c63d0eb6190a220c445065211026e6cdcd1c4a211c7135195815204e28c9c7990c71464643783f71075463e21b84290685155e2ab8470932324dc343888f911e26428c6c997126726e4499518b866e10f22a7c7a90a9d0a3614688f3864a23cc4e0890688e7114423948f5935a23d28c4c2290cb1461e03e808ca30b01f4045808d00de01b407a83ff06ce44e28c1c72122f9460603d825aa2ff272446f517d898e18a435b517b86b210fa8bcc9a712e945de224863108b945d622484c70c6200f422e48e7911e239a8b9c4cd006600ac27691718d3a12ea8b7c11101a145b601e844908ba07fc8b5c93711af261446b51698b321dd28b3c7330d3a1b42470c9cb11c1450e8a188e0a2cb13bc28651638b3a12ea8b0c69704fa096a8afc03d047618bc0fd515d86c6110a8adc9d1136124ee4e4893aa2b3009400e806ea2af1c3c35b51558d221ada8a9c32511f245464ed8902a29f0924037514d899a1ccc8a5c4ed0a1944f620187cb227922764e4889ca293042c1a15147939222f28a2c8bf2287272c44f48d5937223528a0c4ef011944fe1ee82e904a20e441bd454b8a1e152a89ec7ad0bc2218c41d513b89ee1c0a89cc7af04520d0a89bc3fd0fae0e1a89ac4fb0121171e1e285c702f1082e102820b006944ce3d686f7226308c432d512fa25e386c33a8d06a25f19743318d0aa25b19743308deea25708a432a5129868e0b9c0fb83a30601383e3d387a91c1d360e1ee83df1b05449e1a3838f082d) (ReplayFast.packedGroup 6 0x2f1c5304bdba38a27c4156924708f215fc1b384b7095e00a400c8bdb05b6077c221844107ee0fd41f983f10792179c06c90591472293450c8a21145228742e8907a97b711e42578021005a11c48e282ad17b6290c817c7af0452475c33b8b4a97b711e42578021005a11c48e282ad178f212c5cb4ba188f212bc010802d08e22e825cbcb9717432dc4521d1fd14852e5e8fe867717812e2e927905896e31eb43769188948719ac33b8bb094131f2c919895c93e315ac2b788fb80420064036489b87fe494244bcab310962b1a18bc2290cad0aee36288130e9e1d143b087cb05ae2e5c38242ada38a12e4253807f057627c45a982ad0ada1e542b785bd0ad6157c5e78a0917420d5c42580e117b61f2c89e8817102629dc1c681c3062e0f3458786d10efa225c2fa8173016a498a44bc7cb0f5a20ec9218331066e49b218bc56f141227c45a9913d14ee070c7f88b2f0f2a16f43e588130f5a15ac5b884b9094e290c093831720b217d441d91ef065202ec58788fb24290c5e3ca85bd0f96204c3d6855f095e0084016856b08e215bc25c84a700fe00a400c853701a20bbc3ba86d10c36480c2fa9242855b0aec8e289f116a601fc03e802900322e2c15685a50c0217f42f485c5035e290c53b81bf062e02d4069857b0af215945e78b7111362e8218bc07f00fa06bc53b8b8b095e00b4010922b017a28242bc856508e248a45b842ad85762e2c8e289f116a601fc156831702e605dc0dc81d103b60e341e68a7714122c3c1a880df0f1202fc9314317855a0aec8e289f116a612e425380290032225c0ed816901ae2064177835b0f2e0c5c47dc2090da1225e05a8b8b00fe05d4911838d079a15ec2bc8565161e2f3c5b88ba1068e1e244b287a31096143c18188ff17b6224c44b913d12ce258453b91f908fa14ca156c2bb238a27c45a984af00fe00b401480210032290c156905901a615ec2bc8565179e11c45b8884b17b63fc489e8b2f14ee049c0df9202855b0aec5218b8b238a27c45a9807f03722f1c814902f165e0bc41c487d107860e34561838b161e0f6c1fc83470f12259457588fb055a224c81fc925082940be15d8b8b178e47144f88b5323de049c53b91d1227a2f6c42591c7179d40a60148019022a034a5e3c0bd023e28224f8c07f005200648e08a4313e22e2c5e38389165e40fc81781df03ae28240698a77017a489c0938b0f073240a2817c8190972129c014801920b240bc06c503f86c201fc03e86010bd210fc0d783f314ee2bac561812704a206f482b4bc797164704521807f00fa00a400c83c107922cbc06c8b0f01822f1c82c85e9035e48ac53b4bc780fe075c53b81271e1527c68e08a43005200642b785bd0ad640fc2b58b710abe12bc010802d08e215bc50485bd2382290c25c84a700fe00a400c838910322cbc81780d1161e416405d83990c16411423f90468577471425c84af094e01f401680290042006415d91c113e215b43ca856f0b7a15ac2af8471178e414440b88190ed640bc0689060a35f0fcc92f502fa05e1b42830c5bd20ab1e542a15051a38241440148019207f0f2492780d120b12f1e3d687cb07ee204c92f82a30da21bfc5cbc22923ad27c68e282bb06c2470403e8029003227c43d687cb07ee3fc489e919124be17a42fa843f0792036482c8a211452287450c808304a23bd24f8d1c505760d848e084b9095e129c03f802d0052008400c924713e20bbc3cb83c9244e40bc1c4831701a615e42b281df0da211c4220843f102a0b54120833b07ea1da432b906110922f1a4f8d1c120a201fc03e8029003203644f886010bd206bc5cb8849240248ac5414b9780fe01f40d78b8f162648b453d49f1805200648e080d920a212e4257807d20b217d40ef81d7172e2e3c8d78a7b084627c492f8700972f075c0ef860b0bea00a400c91c101b212e42578849172e480454187290e5627c481f82d50e0141465238849149940be3c9836105de0f2410483169fbf0e2459d49f180fe27c4915860b20a23f7c8158717205d3f7e0c38fdea0a3415438b905093e302f406089f09fbf01f477642bb857647149238b5710922d7c7ef87930ce22d2a8fcc0e50a1e15327efd13d14c2491c5ab8fdf0cfa2cfa7efc56b0af227dc7ef85e90bea488c90c4fdf8ad600b401484b70ac214942bc87cb0f5a12e4253883b24860cc43ba861b24d618042e292208577471425b802d0052215493087ad0f963fc49228b3307ba3f7c2b585790ac22e3c5068ba50a4a0d4407087a90a1e499c41d9243066e100c2008a7b15de070c90f82bb0eb61e5c32b8b1308c60e3c8fc854ca4cf01fc2f485f52446499a90fc7ad248a28345c787cb0972129c01480191076490c19887750c3649ac30085c5148e034c90f526b8f961b444094fdf8f5a49143e584b9094e2f1c1148fdf0c0217d441d833124d6204c368926d895e00b4010861b23ae1dd42a98470a4d72dd43c9926a9fbf2f1c5ba87cb0f5a12bc01680290042006490b8a7b24da155c238883b12ba157c2b285530662193c5c78a0d0eea070c3cb8b1301ae02fc7ef526da3ae49ae3398bb8978f2dd43338bc6a4cf416493352438f961eb425c84af248549a63d685df10760ce42ae5265868e2e3c03f8ba50a1e499447d88ff1126225c4928961082a14bc29981b902a202d4933c173148d)) (q (ReplayFast.packedGroup 6 0x225447d430390a20c0a44acff100fa15e42bd924f242e225444b885115e6279453f489780fa2bbc4f28a7a912b225444b8aee92d301f4925802d004212bc0dc921712d215e42b2857b08e22dc40e28a7f14da29545328a7314f60ae4232885121cd25a60e281cb13d1249608c806c91fb270447e490d872a224a475c0bf12c922de4ed890c912f01f47fc908104f6423244ac2ad00fa3fe4840908d060609ec579489387222b2a181c3530f461de43db89bf1382249c20c839507562aba156c3dd07be2b52140c2bb249e471415689f105760c0c2fa86010372491c25b807d005a00a42bc85610a4a224c15482d7124a225c44a81d1205222dc5ab89f7168e2d0c5af8ad9206e1e8c1ab80e107da03fc7768e331e2222cc14091cc916f28541a888eb171e291c5d288b715dd23ae1a892391096293457b8bad116f02f41d483df01c2472a44ac1b903c225a450a91ad116e212c4758894916f01f453d8ba515de2f9404185d11e0522561a8807f2472212c50280ff116e22544938415071a0e447ef4a0580fe02d405f8177079a2c624b4cb5713ee29845a38b4316be2b643d191ad07de17444b4492585ae0aa492387ad0f963fc489e895d0dda282441d86d90e6a40bc3c983db10320e34502892516ae2b6458f9259169d28165028a0c924b0d448d691c8912727c40168029096e158429282ad238a0aec30585f50c0200ac00c874d0e9e1b1444987ad0f961bb441d902f06520cdc480c217049d224e15d889303a20ab48e2860b0e9e1b143a685610af227c418186010372491c0148019112e121c49280d702d21e5c5e388170ec21da418b8a1d142a0d4448083911666212c59d4a1da4ae2d5a492c897097212bc03f807d005600640bb838d079a0f1410b889b0e0a08a4127834512022d5c4fb8a6116862d7c3bd903707de2bfa480ca15058a46b408188b7112a249c20a83e311d70f84541489b844a0a74194824e91270ab48e2857913e20aec181860b0c0206e403e902903c2474489e84871136491c3a788970d8a1aa43a684b9095e00ac00c87050f5e08a418b824f0eb61da40f78217102e2f1c1c68901142a0d441628f13164a0f7420a8925112623ac13b4897912e2b3a50aca0d10962852480c9f716862acc56c9037055e3c4a181c60b0bea12e4257802b003247041b082db2052489c3a6874f0d8a085c1278337067e0894114843d0e0a20048c842bb857627c415691c5120217f42f8850b143a2cfc8e082db060628c250ec07f00fa06bc532924716ea212c0e28b7d2496257456e873b13cb020c15c8fee92030aec4f891c5055a491c4f28901145a28745148579038a2cfa516c07f00fa06bc30885c5148528a603f85e9143a488c0bd81731485279625b84af23820d8416d844314520fdc1fa86110606179c2b08a309203471415682bb13e2491c257802d004224042f48a1d13ca2cfc5ba855723fa212c5b48b7d16e2197c5b649e582f617a42e584b7095e01fc03e85790ac2488c93385e702e641643d1924b146a28b44f28a3914420f8406f89698106152c0c7925d12d128762f4807f14d215e49118173143929a659f8b7514ca212c89e8b7c943b17a4911926720b228b450c913d1609240603e82bb13e201fc0d786110b8a24045328579005200640698a1914d227a405e8f0c85770ab48e2807f00fa0aec30085fd0bd217140d78a2914863d2415d85c500fe180403e85e9035e471415685fd1452290c4f88a1c94872f6c51681c5143128a616d844110221d3a50ec07f00fa06bc4808a6908ae29bc362844504921d3a480c07f00fa3d4479381871de10aee4f88479238a0ab492391fd05762e3c5dc845712022d5c50e8a29148e07247a44a29971e1e1403f817502e60e341e683c524462c4c5638b330aca0f741629264943b006423c8021143a28960ed806c943b2e3c52390291e2e047c05e8a0c9203491c8e082db148e493c181c0290032110482c83c901b10aee3da847913e20ab48e2802900320aec2b28303120247041b082db01a6493c913807f00fa110c82c8a2507ea0fcc1f88a35017e28645108a29143a0944819902502fa3f82480c2bb0aca1ec44f891c5055a491c03f8901244641640b98a2d160a1f2c2ef883b243a2572480c479249d0c0e15d856513e211e4156830313ee212c50a85df12ba1bb45214303805200648e080d31716279215dc47913e247141569247096e12bc01480190afe0d9c48081b906060aec5d085e7202e0b6c221844107e60fc41e480d920b228e45268a19144228a450e85d104a20abc863502f897200b401582ef0f2e496c409501797b628b44258a4c97b706f40e48a60978f01fc5cbc3c307110aee8e282ad13e2491c23c857f037212bc010802d08e2006425c807f00fa00a489e80eb035e06b491a85f107ea0ffc82c80d903921e5c56c902f05761c1480b4303a38a0ab44f8924708f215fc48081b9095e0084016847100fe01f48e0817502e60e341e683c5016a04241818bc7227a06b491c83db07fe1dec5cb8aff9096225c57f8b1f15b225943e4825111fa0dec44a8910860706e423c84af004200b42388bdb038a039403f8173016a05d41e687a316862bfc3bd850f0606224c4b3854b0ba22e5a5edc1c5168d240623c89f1238a491c2bf807f17b6076c4804bc788f212bc010802d08e2) (q (ReplayFast.packedGroup 6 0x183e307814d02aa3f72307cfe502923fb2249c2f1226d12464ba89a712690e1624a85f90921023e248849504b6137c26e84d314e617e43078fd3011e3f4403e8a4d04e6064c13c849309163f547bd8f390fd62472047c14100fa023c045829b00461814565813702720bc42d08384919f233c09c4acb9f92053479c4a73892a124412d8acb14e62cda599c7d5107529ce13984dd09be3f4c30284d314a229cc40c8fd50fd6074461a4a7389a601f4026808d14a2064c39b8a7295df1fbc35c4acb9596124246fcaef11bd124659d8b3304b613742488f5102a63f22248c25b09ba2ccc59d8fd104e612447e44b47809a2d0e01f806a967f20bc14d8700967717f424a4b3789ba3f42539cf3905363dec1b98a72966717c424a4a7794ee05140a98f3694ef3d3c0a68f268923124c248848b0fde29da1c3c2f1070d2c961788384963f17ac24ac25b09c2135477f849504b6137426a8a5d033e3f0245ec27311792c661b1806a9627092c08b806a94ef29dc35c449584b6135424a8f98936326c43aa4b0581d60ffc0d64aff804a084a52ac025041d233e011808a892b096c26e84d51f82096c26a8fc304b6135424a8f4d04e6102c15485f3088220646a387eb0fde447a2e1c989119d125612d84e109aa3bfc26a8fc309aa137c57f85ed160a102c2c882a909a6124c2458273092a170a3a5c1451e69170e03e844115aa170c0a08145029e3cd452a8f1a8b8701f43a58d43156a309c37585c309751d2e892874b0fd631642e28dce917b099486a449582f6069c7e387eb0d72264c4e488bd09292c161548441214a42a4139840d0e9e350a57fc4dd09aa3f0224ac49509223cd40a2812d15ef0dcc7bb4acf8b5e2abe4b88950932b26544e5895084b73e5c12d8acf1f722abc12d87eb0c063ef2456c9b911592bce45e8aef939224ba56ec04d230d2b6635286a30ee92b5603e808e959f3ee43f78fb4955f2abc5678fb309b62b2c77e4acf9f66135c7db4acb89a62b1e0cf8a50955f3ecc04c8f4a94ff0854185834294cb28d488984e3221d28d626c84d72231257e8ed895e84b728d4532825b1f663bf427285f91f6d29ee01884ba94e7465c69a4a6d8fa20e12534c4550ee9299612d8f4b01263bf248ec91d05a61ae212dcf9700fa28d4249848b14ca096c52e81931f663ee479986b91326272446f8a7b149b01348a0491d892a124c53648f78616035a169d17f1325096e532807d09a629a44c989951392272c46f88f7009a022c8c3827907fe096c5268fb709c6247479981a31e96102c0a782d31cba397c7dd8f19046e0a6401f8a7f00d524760a28a7284b7134c026918704f229945348999134e24744ca89cb11ee264c4e488df092a124c7a5840b07760b4c7ba82f7046e096c0f181e51ec22a0e020820e94ff045c1a14a698926122c35c8fb894c304440364a4d80fa29340d38a7f1e9529360a08f4b14fe053c2ce91951e3128d626d8efd14c2135c51a819f1f6d28d603e8a6114d2135c2698099149a42748478a35132601344e4808d11be29ca53fc1451e6525c64e5897094f71254249827914da3dd253bc99922f216ca539c495092609e483b8a6d86e60972534ca6521f6099c8654a6584e609948694a6189b63bf452ec4d314a1296603f8a5581524662528c07d009a022a526c4930916427c84782730d71290e3d887ad0bcd28e619987710ca926464c8845c946b067c0d3905a9187269c4614a2d82d2034a514c99b12ed288617a82f3006928760cc819d0685266e4c2899a94331eb41fe91ce90771eb441d4a158f821e9442286df1049282617780cb06ba0c621c1c2f1070527a65e98b5717c2214c5e749e58c5e45b24a6c94d0939276e44b895087070fec1c1493187ee10f2156c2ad0032008403e81df00d63bdc4b481d703ba01fc4f289c31e5a24c44ed8f6e93cb07740eb893103be3dbc03f801900523cb44f280d11e26052c7c585ef1f1a061c52c89e893cb0ef44edc9db0106049c56a49db942a29524b4c07d235d24c650c80831441225614e82310df50aee2bd806c855b3d144f282bb055a06e44ed893114fe25a42fb889493b7279415d81b910f622542208a090782295450a8f6e92630ab40dc807f00fa06bc49849d99396265215dc96903720aec03f89da85770ab40dc89d91f26287415d8b5a943b3e4c15681c503720aec53f4a11a3aa2592498c93114fd28160f890aa93e30fdc4368442855b0ab44f2c9f112610ab64f281b9140a0ab45308a0914aa3dbc508844307e2285652e825114a1284600c802106c628361b0806a941301f41f9921a940b279415687df0972129c4b485f7126229844418a7714a21b4c3578f8e86fb0ba4093837c93ef0ba41be49f18be225a244ac07f00fa2252156c2ad13cb25a403f81b913b701f42f881ae855b27640e287df055927663048968937f276c4ec496980fa3bdc04a8f88926301fc03e893120d205f4807493180fe01f40bf81831fcd0ab67c98853108e29dc1568a829257162c0c3812a921b0ce422148fb83ba110244bc9cb126122561fa8443065a06b2156c2ad2389224e4bd89c9129d0c0e495892d13ad0ab64b48ff100fa492c1568895112e15dc2b0830316662bbc5068ba5121a0ae41a880e123910c0e7f882ad06a60c0c59b8af314222ea444982b92391225e03e924b12d2) (ReplayFast.packedGroup 6 0x11728c8c90712f9462626f9112a30b154c2924b4f805e084a06dcb4f0631035606d801b01a9458e2cf87748bef202c3ff88bd0bee1dd28b0c19320b944b6262912ca2b713d48c3514988fa44c27f7c4df1fdd450637289a11346238449f898f226f002c23541cd809a07340ce8199226b26cc03551318c5e1172896c52d08b544ae1fe87d7107d44a630d8654a24f127c25686d0a24b022c02a8342a2471a7439a86d0a243230c24e511b8082013412491ec939f010439a824905be2cec1728291222e273a88cc5830b5d445e08e9148a22b11e492651138c5e11f422e864b125e24ec23550cba19643f283bc03b20ed443e4488938a1fb02840a5812aa1f70d0c87cc0ef01e600d287ac0a10255439e0429143230143563cc8542a1a713243f487250d79432e5799032a18f034c855c02300d942a60f29180a14324bc2c288b0a13f13dc8b1509d91c201dc348827b120e004c8c0508f823e01ca846c58320d341a48c0508192de16ba83dcb1f00d541de35b918d206541a6474894ca0bb0574536505b850e460282cc9a90c961b9282bc583129941460f48034a08f16140965045922e277a81bc15d136940ce2968460a05f042c4d941138086044a814c9a90dc940968a385850256004445850178b0a3fe6050812e9fdf192c2354b5788d61b944a0c9a912812cfe0208b3e968709241724b3f849201aa536c0a9027128d62138b5693c704445a149d1852e461a4e7cb5700d5272e2798470939313ec52849c1852e26e627d8ad4936f13d402c8090936b02a406949b3848a09341a149b189ea01640454991889226424d6c04d2309269e27d8b3e933f1ea48fc492b80f224aa2abc263234513c6278855684b301ec12c425f80f6097a22dc44908b5098603d826084bb01ec12e498f80f6458222fc44908bd1186224846088b3112422c445d889211722a5c7a90a951ede3d187b68a9b1ea42a648278f4a209a411c7a5104520a63d28828904b1e94412412980f204a2097c079025d04b603c812c88cf112c233446b889611aa4c5c65f225904ae03c812a86030b9c180430585ce0c12042c077010911a6225846893130f74893494385e229b2280c501125b135451a4917925a245a45dc92d117524864e089429157270445548919242224248fc921123d23a649088e891b3248446c48c79242231a452c9211149241e4e58906802b272c00a48d39396234a4b5c98912d525864c489609197262446548a9931222a2476c9ad11d926164e889b0814b2744052497b93a2273a487c9d1121d23264e888c88c33261430c495b930a278a28bc9a70a2d039e4dc80e6911726e4445494b9372263a49fc9b9127d22c64e488b0910f272444349499392267a4a3c9c912f51d564db8754928b26d43aa494393661d5230cc98b0c31145e4ad8516893b252424e4909928e1272483c945093924164a5849c9163250c24e432592120c92455c90706492226482832481cf22c407340a59156029200ac889002922464488014911b223400a488b91160052443c88700293fb603f807d035d096e263825a942b0fb450a43178f5e0c5a151c7ad05453f96436923e9fc31eb48c84fdf80fe46627eec7af231104ee03f813a826f01fc09b413d80fe04f209fc07f027d11de228847688df1144237408980fa0222707c07d2269024603e8090906f1eb441b438b85e20e2a41fc7ad107d20e63d68838827301fc09c452588a6149241ec7ad107902ce17a80b286330bbc18c46578f5e195a5f2c7af2261196e3d7865a8ca71ebc3294be18f0e44a25edc7af225519563d786548cb31ebc32c447588a211d2238c45108e1188e22a862283db0bcc0f6408b80fa022a51cc07d228115763d8855c811b13ec04647678ece28e25e9c4ef14a121c64389246850321041404bcf8f46383a5d6c6e71753175c5d2c9a51303269c4c04ba180a6044401f8b8f890e01b2089c34302260c2c0684b8b89e612ea45ec59511792df6126824516eb06540c8834296b704445a3824d048a28745ad81e096e30a3c1a149a9930a26a25b6c8210dcd2d7e14b86fe96b7287403e842705aa0d0c02a8088958f04445634b57886a2c7a5a7c04304252c7e0278b1e9677109c14a82e2963f01441a14ac7949a034a532c68f0dcd2936011806a84b7117403ad18d0d6d01ce039801700e908663f785b2811f096c10c808f0e4243f224ac3250eaa456c4824219811e135439390fa8423086400e8210811b01f402b82990119096e047825b092a293426e8721224129761ac836301a1293624a87212221233e0d18342917b164c3ba450194ca137426f9122892b135426b8727222d096e2698ac7011e140412d84d50929140626985ed0a0222f40a088cf163d22f60478501117a17b41548a5d0356069c0ba82d1059e2934613474b8e963d3259bc8e71189242e192892d12151406280808e917f272c45f4b1f963e05340a9905c963f42840a2907094e700bc06b4a4d981a0d8421d44959f861c947e3425b84b64444397911a84b71c943939114811f096c270808f092a3be2467c07d0b3a069c46749759e8e3cbc0a38f9a892b023c12d849509ba3e722fbc453097512562698ac7163e023c24a82a91e8e3e6c7cf83850bee110440c8fa308261fa46a3491da1ea1fa487c438584ce3dc2047c25b011e0e1426e84e11e05)))) (q (q (ReplayFast.packedGroup 6 0x5bc06a53878ef61eda9c2c5bd0f2a204a80dc5e12003100c41e4ffba0363fec3149000a03718bc315901aa6b308a40374d278f460d5c06f88aa875f0ea41d7839d1b4934966928cef18460e3c6134cef9a4a0e4c1cc8d2699d74d64677866519d54e0e26384bf1f8534966128d25074a34ba69ccf5d03ca3dc2696d3831a8e34b41c78d38a7074e0c697839b1a4d4e0e1ca83a71a494a8e03d92a2a70303ac0db536b819e4daa35ec221051903a607680e900691ad635a848f0d794dfe71880971ccd4df69b98e4ea6f700ec9bb537991862552100c23b05f608029bbc4c70c52120422e53758e624bba4e2c9c502054dce73180971c5d4dc67d380971df54dbe46a88c0a6db45ac100536b8f3a0c6a9b4ceed012e3c6a9b3cf8f1e0a025c7e1536581de00d24bdc7c1260e1fcc4bd89dca6c722643aa5351808e13840424ce9a6a233a29b0cc31185a1aac61a535f84e209cc7ae535d8cda31fa6ddc66d1b754d6e45b89cca6b319fc3348deaa6af199c33e86811a0d4d563d787ad0df54d4e02180d09d4b18a43158ea4a573010c06a80d305de4ae29a8d35126a61a043398d02a6a74d44685867b1c294d4633e86830cee3402674cce926a2378c33c8deea6a319d433f8de499d333b4677867119d14d3e00d801701ed4d3634784d911614d2e0bd85450bb14d260d38bd2a68f16142d9534580a611c29a1c58309ae241a94ac07b25294d06023846a81e703cc075806ca67f01b4037822524cd4cf641085d6a67710bc1705339808e11a299bc4e30d2e2db299ad01701860e6c2da50fd8b0a43f2999c489229925e624885b4923f247c4bc5331918e25e2997c48900e54cb622d84910b5d4cae088803f084e10bc21a91cb163e029c89a532989de064c045532783262f4a992c69104bd4c8e27d9186a64313ec56e531f809a274236bd1df041d1b3e36784a50dad4c7637882310ca94c6e112824ea633167409d5317806a288411583428f9b1f343e784ba87db0fb44125315802e009410b53138536067456a531184fa0972987c7cb10c6204a986c7c913ed0e1e1f88386a6171e042d587f2a61307741e3843ea2b701648ad53078f822092982c78106a20e9c475530380a611c42b2806ca603218420086f3054527164e287b6a5ff211c1f18418a5fb1bb441e52fb87c2106297cc3cd14114b763bd884b25ba1eda97bc0df25eb02fc07f52f3a5e633bc675865f19d14bce97986790cda3782979cdeb0cc63792449c4d70a0e224c2e952f190a20d4c3db920f08314bbe34e86d2a5db1f2c41d52eb8b0616ca974c59109ee12ea94bc44b252d44ee416913aa5cf1a3436952e58e2e141a971c52523a149d693a8a6ca5c30fec4a152df896a1b4296ed20f082d4b6e29a92d98a76474296bc09d01ad4b568bc85aca5a705740cb8a6ca39f1b5c36887cd239d4b4627c819f011500560f28014a59f10e41724959914a25624cec8b1129d236646c899ca52f3fbc3479296814b029444452cd83ca07ea965c507127e254a964c585120d27060cf89c0a58f254c2835177807a237c8bb52c5807a18bc8af916b08b9096e22486290e42096a961c02300e14b061ad8072a57f16740da5177898e45da91fd23f09754af634e8700a577268437252b9814e0d0a95bd02912094ad68c885d4a5671f441c352a184e24a82958c1e525014abe08c8b46a50300f494052a18d1e4a848ab528b80f21a444a688c711d24a2a956d16b03f54aae01a80c7042d49861339260a347137c8d152a996e24a9e0d4808aa54b008c06b528ba51604aa951c69104ce1adc950c99b12094a7e27c808aa53b00f43188460a5371a444585299a50e00149325297927e242294ac691120d4a4e34e8731105a1bea948c69104ce4602947c69123014a3624389aca50f1314943845a935b13d402989ac89e3014c228848709e14a2e0079180a5131314296912d250f124488c52858fd216da941c33d053d4a068a4916b22bd49fe314825aa4fb175493dc94712dd49e605088f6a4ef1f5c1fe8838a4eb0fec09e512d807644b2939c97b0fe149c614390e6914726a445151578c62455a935c04d16e226cc935526fa28e23da936c34324d7045c5a351578d1e455a933c123021e0d0a932c58511ee451c84052618d22460a92fc4e3116126b623889ad08e52dc60458b71230d497614c829b0685496e29c91d0a4b3048c18c5257809a2cfa928c1a903560d0a5b8c3ff16e14916020804d229d490e0b280a9027948fe09e87d9164948e61038034a46b0ca40d848f782fe162c095411b823623da919c6972301251627d808a919f015402b83428b1f0694467458d8b1a163c2988961128948b61fe87d7164948ae0128214a4472b6484f4b8b88a22e2a8d4c03f235126d60b289b4a44301741a1521f815247d601f853d23e915462a88524a43b1a3c36e86b68a83133c40585410b91486e34e909f80fe427a90cc225053d0de61fc82a486ef0ddc1bc849497171a745c548ad915a230290bc361049d480e01291c8a403080c01a51f9833e13e452851ef89f6023450e8a50a3b7192c6b749d189f627428ebc4df0c96119a8eac6c505c9474635091cf8d3e1dd28e5c0d101a61e748d551c9841e084c31b8318a3831cfc40386d2a0b71a5c0f2905aa35b22f43ba86a10975468e34b8906a33319dc60e51958c4a) (q (ReplayFast.packedGroup 6 0x4fcc41285cb0db225a45718a0114de0ffc9fa81b6940306cc5de8019024e05fc51e860d27e248c24b4c7c910462d2c1f18895124622dc584837a8833208c5a580190c1a01fc0d98bbd07122ca400c85ff0831208e0d98bbd10f600620d9c1b30032208c4378b4a904f0384081482383663fc45948395003221044338823112a2ee4493877907df48343db41b383662d2c1f78ae3104e0e341ca93e2904f0fbc5718bc103662d2c1f187c10032210403e860d0be6208c7f68a6f112a248c4df8825104e1b642e882a117360aa42af8563170a4b745dc4895803217cc3068fed14de208c42081c525f50fbe5e081b3169600641f7860d0be63fb45378823112a071497f4895803221044938923241a26fc50a8bb510fa2ee43bc87b690470d4c1a88bb90af628021f7c3ab157906ce0d98b0515c506ce5e087c10fbe0064420807f00fa25a41f98a97036621fc16c8bb905420a743bc83550db20cf43db89bb137e209441183ef0b964fe20d9c3f312d2006425c84a70d9a225421c81b2912b12e4257807d112a0a82582cbc10fbe12e425384af04f22c145da87010d9a1b7c5b493fd05592da600c8431157a270c3578b2904a2435a584c25115792c1644180198972006401084af005201f490791c505022ef45828bc1108e210c5a58bb9235e0d848ef857b0aee15b42b18ae3161248ec5008b69170a035c5cd84710eb602fc18b8bb10e0a1b848264b05960a467415693ff1579467603e920f238a2c148d78ae31fe22ca41408bbd0972129c16d8abd0daa2ed435782511ef92c167f88b05241e0a045de8b4b10a22ee48ef83d0960b483c1408bbd238a01f4a0d8b29249e2f048ce8b4b10a621445da8bb92496477c5828ae2a33b493c5e0920f05022ef48e28fe5176a213ca06919ca49f483c1408bbd238a21144238843176a2d2c5dc82db088215dc927541b85022ef47f889c31782211c5a553e3a7c62ca2a0cc60b1f8d483e9078abca82f15d406854158aee1432a06d1df1771502645b88f8a41f3e0425c84a700fe502436a940d282a505c571825116522f1c1c487d107162c241c683c106520f6c5a591c7068e2ee420b877d8efa483aa0bd409094e12e4368940d282a3e4c3a082d70032008403e8f091f8e02548f68f56a82b098c7b6540d8972129ca0486d50da200ac00c821704262f1c594825115c625a416b8b4b058a3e4aa04d40d1eda3f6413394091f2550361358fd8a4632af4a069230a8271e0c4b2441980fe05d451e839312e90c0e1a98779072a1f1c20c83030fe150463be8300a81f0d64a05c797235548c60158019042e3d028cec07d235e2b8c4e18b29160b2c2455e8251072e3dc2555c0cb02e106ce54b807f0056006403e8213233a2c1455581b314dd2aae03f807d15563d04779817d1e512aae55e8aab281a06f451e80cb24612c1655e93ff003200ac10991a7233a2d2c16e940b160a29bc0e2940d9e8609ac7a94b0580fe01f4582540b957a4ffc00c802b0426469c172802100fa3d0477980952816142c03750d98efa4362a05cf631eee09ac7e1540980560064a03c24904254f8e03f93e2a80b3e047ec826b1ed9500e3e389f6a803100441e4827908e1f0441353fd857a0b4416793fca7ff0abc16282c127fb2b8c5a58969152d483e90790d8a7f7248c4df8824a7f306dc537425da2fe451c12e82590936003c09752f18ef24bc29fbc40125d94fd619e82a6a7e71f2441353f180fe0f342e28174a7df1cd497753ed86b61e6c104831aa7d70fd421f53e986be0c629f3c35f0f2246aa9f2c73f10121b4a9f1c3f9232d4f8640886d2a7bf07948b6490992662422498c36510d224c299fc3ff267d249601f8924a28b061c495914526a14ec62c2837327622cdc98853dd86ce0d0a9edc40d0fda21629ecc041060e092c10753d783ca263a9eac80f0ee94f4e02c8034a7a312cc38253cf834a02a491f43b9881a0ee2988c69726214f3627a8059136211c40bd85450ba90c561ae8314a12f026484b53a580b2255c9d289a909361b8a9a1c4c126854f2e0238feea7932abc2d953c7896600d24cec99d0a0d4f1608c807287530ea420a4aff802e2bfa9e1c0250c7a11ca9e0c6e5135723a44d553bf89d212149dec05308e54eee30d8652a773013451c53b7809a09341228a1d01110ee63f683b8893315ac0394497892e004424c93b106e64ed646293b391ce097a9d8c373029a04ba9d7c35b06294eb6186820ea757090c0f4820ea753029c08380d6a72b1a5c9ca53a78c6e18d43ba4bad8116461c0bd827917594e9627a8957129e26a44a385d70ba605ec2a2809108ee09e432286e8a74707444d852df89464b7a9d0c4d9097e44b44ed92e4a73f0ba41f3890a94f701fc2d0838114f54e76109821103d60c3c3ba449d80f21a441368373093a241446188e7025e003c992539b8b0a051c095421982a6160c2648218a733265435b5397899e12d436085c8a5eb116c24885aca4432024367432186964bd2082c0e50a9503f6082832101f943661a687b680b7016c9105091a1b242429cac8210dc529ce0218a73042d436620790d8a727143c29850d9881a4222848d0910826436230ac61509294e4602c84f508e14e3e1b1843e94f729ec09e522b802e48aa952c03f254a01aa99cc4e126714e36277808aa71720444078638a713) (ReplayFast.packedGroup 6 0x4a42a65d4c909e23e32a64c4d70a0d531e1fc829e962701040268b130b1d529634b94a4931f099c4c79260a96f010412594b6a98b3dec7bf8f2b0b164c229c4c30d2711530e228949b00824a32a45c4f529153b7623e8edca98309c44cd869129824552a2bc4f9034e515c09f515584ce455287ac14321e9530647388d7259a0adc85454bf9ea602647c75183a306398c72794bd81323902707c29b0356383aa2dc4f9009a516a950c449254152ee9518f76843325bc10c508195c6160c0a8852d210152e62cb85c8a96f0c2c10754b584ca05141b99311166e51a22eac17f0b161752a59c0792243162c8908b08a96327dca57c90f111152ae0a894aaa95b02a40b19352a95714b488c52b58b064ad2a38c07928e1511e2ce9446a95326c45e3915a931f0b4c4c754a781323d02a52c27d0dc9528e27a94a0a307460ca50c48108fa3eca8c1d4a10902457e7bb8fc31f1209ac0f28691230623648af54a188f21204a4fc9ad293b01047b153cf8b2e4f3a921c5972485526e03e804d00822882a4cc4ab093e15ac2e4549785262b54a4ac3f505c148e61069238969f006c5a7549385de0bcc10b549182f2511c0ba52a780aa4a9aa47c42f07b1523625184b50da5522e3d787b100b211daa44c19302754e5e26786cf272e1b52a43c487023e520aa42c293033a0222a41c06700e552068968af321f92d1e0888b46a8ff0b5c9db547d90221b3a084c0a7021203daa3dc62f28f30794537547780ce456c149828f136213d4228804d00fa00fc9ca8b471442045c935943726cb1ebc23b4067a2b60a4c4d884f5263e0134126936500ce11cc238876701ea44e29b2c24d22b60a4c14789b109ea114498f804d00fa28844d6943708ee1ebc31e9364a467079491951ad899e46b2a0fc49f283d51d626c87130a0d51ce26b94718b1622c292fc5830d2e497aa37d25702464aa2a36c5850b0641caa35c119168e0934954c4f9009a4aa2a34c58b02fe04b2a33c2ef05e20f5aa32c2f505e204f2a31c4d91e45518607780eb26a5517e04581a316e1517627c945b834e022aa2cc16103263f7ca2bc02301155156125806aa8a702a40b18043061a03628b1c5a122c551460268a60a89f128c25a86d4a79f01f452c8165279d513600f8033041d512e27c8090a8930c1c1085447815204faa22c49f095a1b52a21c79b235551061ec943f87a2057c1c5543d8eb21da431f543b80b226c4a1b8476a24b287489254398a6a1722a1bc7b101ea0d0aa1ac3d102620f62a19c35927d550c64a4894e96db138c5b6542fa2961172a16c64b28571c44a14c8211c3d4d96026807d1366019c9b254278f2618faa12c48914ed508e21582e4a763046492b5395820e2d1a9abc30d042129be01e8a6e840300e41005113807a444a865c03b21954276133909ca0ef132483b502580f2409237cc95d0df14d3613293b0860721441814cef89c64e521d7c3af19dd4c26261934ca5ef0d2c97b52e5890e4c0a8d1c07b2345499626c92e4a31300f48c45157828e499224bc013092d33ae9ab8ceaa2930d649844619807a452228bc4c722ad113e2278618889b113428b5033807640ca9d4c03f275150461a69410a75701049d5534189c24d029f9c3e927e54a76263929ca61b0fa4986531389f64c4a2a8c5990aa1405e0a5901680eb131c03a845ca81f0f24a07536b86ba4daa97cc79725f150863c687bca83f12b4369541d93421b9aa0dc69704bd4f8626793e0a81b10bc17240db81b60842a03c47d1fdd4ffe02984851fe14ff64ed845ca43f059490f53f981d606d29fac4e9090a14329f8c3f305494f8e408919ca75b1c3c37252ff8322078297dc9930d754b762d386b2a5a7160c2ea52ad89d249fe2428a76a4f31b7c2eb524f8f3618e281bc03f022240da920d2410df549360209406a49724bc22e51a9890e46a2918c043275929660b28a58a2af09c48ab520f899e20448ce91c58bd206c28cec59702ce17228a7c4bf09b21c4c8a4914b93b6141a89fc1512511435e0af837f032a04da817d0d700da40bc03750d780a2013c88b89b300e541460cb859d02be04e253bc4cd14ed298601f8a60a09b044459f4ff18082453a7f6cbd327722f1e1ff829e978301349264bbd912e26825dcc64b13212ed601f8ac6976304445a3824b23dd2e6e2748470970b11ec8ba4b698956022a5a5d15f11c723544714b2989c64ada4d7c0c5006916e62dc84ba8fe726bc4e687f294d3114c5344b09828649e2582c73b22952b8e225858309ba22c255ec5e110752a5e2ce92d294ef1d042864a6fa55a117251ec58324bd2806224927e92eb11fc7f74969809a2f4c99f93b88e070fa43e4837b208a209237ec703095a1bf244ac0a9026d2186228805d20a11be641e8a1907ee0f5237ac6f50df212ea411c7c70fe51ff63c38964883329dc4ba41b38f3a033c92c401980fe06cc5de8019071a0e245948abd0722106237bc357270d10664118b4a803306cc5de8019108201f44118b4b08322f047f8885f10c22ca45dc8bb5112a0d4c4938923241a22dc3db87510cfe199454b8bb104522af489f8ae308021bda20cc01903662ef420c88090ffa208c5a5807f12d22ca45e383c5071628f41fd8a6f037e1834918496990462d2c1f1801903662ef420c8809108201fc03e88950f92248c45b89bf261a))) (q (ReplayFast.packedGroup 6 0x1c84a5f8fc50d1e53dca728f62a8b34adc99890fca8ab1a3c3724a2994521ad29bdc70d29d124263478908a6bf44b424892b78b0a14b40a585aea5370c2c06a50ef84f245da4cac9950a0d4396872864b21dd4696a38892e84e709cc3f786b49d5f09f434b81e520d1386613e8697256d382e317826328f1023e240808e9b97241c4d04bf980f64a6a047c08f1f1e06a45fc8f8b0e3e47e47c6858309ae12fc22494c912a24a547b74d958c961a1a5fcc08f035247e47c684d71f1e12fc6ca8f910e1a06a425f808f1f1e47e47c684d71b2a3e44347811f009a06e4040809b114e479c6e58f5b00822fe42438bc09b973e3c01e863123492fe67c38f911f1e01043a486290c962fe26cad1f91f1a01347278e51089213ec8f794590ee63dbc7968f5b00f61a442c58909921245d2151c86505452ec68a5912c8ee7010408e9454811f540c39381a92a0a023c3b984450c522ec49af8d670c1a1d3a5d8c04d035229845a3811f2a06206c12782250112023431484450e4e1d240eb8bb0903705a41848eae8ee7023c40d950326be1c9c0d484450c52359c3b987489037023ca818727035247e422286290ee61d24a768de310362ec42198423107a38642b081d71c1617446564bb19b963654165931b1a01206e0d4842d06520caca81808f0c52111439381a90ee61d2414f8d948ee7013427d8a51230e05ec0c9827905a63c447bc94811e55023e0d4811f2a061c9c25f80411782121c3b9808f10364dec5d88e6b1caa09cc3f786290a0e53164ca86b497630134020806b0496090c39391f9097e2ec450e8a51011212ac13c91610a0e25444a7889708920b4c9bb800329894dee0d4811f103601045e0848726f6542240dc75f0eda1dc4a4d8e53103639a2a84c04d008201ac1258237097e47bc283895112ae225c447862926ee1a1c01d8f190c963c8aa7ac3f308791dce0d4811f00822f043b98169061a3abe2b580d48ee701340d4811f008201ac1258bc1090e540c39394f509ae4dec75787730ebe1dc4a4d8e351cd2150c31c86290a5a2e1a9bdc7570ec61d947358e390c72150c29686290c1a1d3c6fc4eaf809a0104035824b04861c9c25f8449143a47bc044850712a2253c44b950902be4dec7575509aa120782757cf1d1e163abc791550988460a7aa7ad1f91f6e1354a7a54ed9ece53b47e954f5a3f239bc78f8fb71cda00ec8f794f51fa5540e0d495031ed254148fc8fd109ae12fca848f2117423ee4a85c6190e5a452aa84d1f91fa23f2c26b84bf225a24cc4a985070e5e541e3068fd8aa0b18040d45503835247e47e884d71ce639dc02684bf00821cb408f8bc100d6121c121824b1f7228748f7850701123f5c7ee874912ae253c13c864b135224ec65a86e90ba2119a8c6c3f3053d1aee263845d231a1aeaa80c0a7006953fe0179352a9fb220c220518387ee20f229bc53723054e2629e9388a9f709e437e54f182fe162c2eb5321828a0dcca34530986e605247fc525f815206c28c1c0ab0aa13b9e1b882588c4707ac3114ee38d22099c35c4ebd80f6497a1bac25923020dd434c89849d5f01e498448598826208442c498f8c4a11620d4d1830352263c77193211dce3af4a788eaea6433af4771932104f20b4c757498f8352391404c8e50835306a44c78f88a9f3499c03554f38b161272a78c27d05a55306a608936a2ef45dca6942d38e420b4aa4fc0790b1646442ea498f8352263c7b194f1230645d449b84c70c6200f4a608f76931f06a44c7848703de398ca4f498fa9e206a48c18fb3131e3f0426e94f31f8a53dc08c8f1b007653d2a79c04d297f13eca799186931f06a47d980411cc653c4026918309f24a9c8c3808b07fe039ca5f8299131e3f12a7ac64b29e953de26e8041098e192ca7a8001000600ec94b8f1b0b06162c7df8f350a7a26d24c7c4df0c9653d4003898f1eed53d6314870f0d1e131c22e8075132224dc1559028a9e71c8413c82d31eed53c60d48fc2a613161498454efa2964dda5fcc06b046e3f744c88bf9007603f2a76c68f29c94a0e19c9282a9d724dc4cd86b49b2b365415c8dcaa9d318c4a6754e7815a00d2a72c03d0c6209c403a54e385de0bcc10a481b8c72206c31487ef177d538632594a4a9bf00f489854bf80d6499c17782f30ebe1dc431c8214835306a4a5f54dd807e041c05380d2a9b70cdc0d840fb8a4e05042d740e78496090c1a1409f813e012407d854901cd46968d28074a9b313e47c654d582c604f2a65c0eb06854c8e5848f7a835312fc026918329aa1c7c0d48f5b22ea24dc49988e712a653247c684f9230e09e4a698f6e8353535438f94cb1f0e13548c1932304f206a47c8868f0c961b944d089a3112e24fca6c41a980821c7c72784bf009a112427d829905363dbc03d86910116499c035824b0686163c0d48f2d1f1a5324a39894ea6470134a6d93231f21536e38f84bf230e13e47c694c912a2253c44b893b29b34ddc0009406a9af24ec7f754d58e4e460c04c94d504f20b4c7a154d5809a460c7a1872705a609f49918f54a9a71a4413590a8a9a3452c22c42d38c521a4413382d3000e01d2a65d4bf2986460ca688f5b22ea24cc4a984bf0e3e532aa68d18329860264a6850d9a40a4362a68c4bf1e8245d401e8631126e53047a154cf8d1e01d2a66c585029a1272169d26105a6) (q (ReplayFast.packedGroup 6 0x448601e91211e32453c791512189a6002c890959d8e0e5666283949992a2225ca6f5121895a4f8459b89e59f420bec4f24b378c5e00f4a8c845c813f453c7a54087810e0a4c7ef959702ce250c592943d2889002e00581e51efe46247ba404b88924c7c025809f1e823ca47b58f0f1ec63d6426c8697097e52cc2f48f66813f0134045817b15ba09e404f848d091e12fc79a8f4d1e363ddc87a8b372151027e56e804d011617a401e817b052609e498f81b101d644849b68501013e3dfc7bb941ba29e3dd29b6c48729054c8e26c84d71fa5027e0f28449013e537c49b892f11ce451c8549233093643d4791526d8a0e1ca47ed5121ab32502a04fc0791eaa49b47a8404b88924c7c26984f900963d047948f6b1e1e3d8c7b38f5900f21a5c25f9120809713e427a8449263e00f4ab680792646123c25f8e611e9a3c6c7bb8fc51cca3ecc7e0862f01420794325817f1612231446088d711ce079c499809f11164b340ff941b08be012c11e82ff0a520dda991d323263e13d401e84d329be18bc49b88d726da08dc53792cd00163dfc8898f74a6db0134149808907ea0b72991d31f09ea13e4ab6803d095a134ca4c8279264620449f095670e0e0b64312943d08ba0e2c49983d112a60bdc283916d03ca3dda991d4df0c5e24bc9b691471e864c8c7885499a63e13d427c956d007a12b4269804d011206c419680eb29324f84ab387070c4a11744978933228e254c2838f4d1e362c247e05499807a05c4a4c823722be434469c81e505f63c42a4cc0732932201c9f582dcaadb00f47998f3d229e3cd2a9fc31500e54db601e845d11be4db2a05cf2b24663cf29b6c1e5246645b479182fb1f41497e36986cf0d3e18fa868d4df0c5e4db2775c48929593ba692f81b102ea0cb407591ca9d4f13bca124bbd977a2db2750c04d290a495c0209551222d3a667748eeb06851e868af800b03ca444c868458d8f421124a3a8951112e117422d94df0c4e18b47508e991d4e16348d153958e52141a924c75d249116ee2dd86d4a4db1a5ca9f51f582de47d28e2d39524d929661268119007e013403e84cf0a7a55b452c94f7281654049d491c50115566e40884cf0ad6467241fc809244250f441f8577110955b60b7956caa0312a4893941f0f2618fc3b1861d2a020d0aa05d44328161b3aaccc8df29bd565e2558087027d552639f9548ab2b03ac0d855938dc617348eb5591809a02240e982dcab1f04fc09c815f16494f563d793d4ab1b1cfcaaa5541aa82537a9eac76724cd200e40193d4ab1704fc09c83bf05c946fe3b091beab1356248cb8d248d4f1d6c3535589984604f46138943074e30d2ac3c169061a0f3a631cc6318c2199463255858a7202ac0694ced99d637bc6f4866d19d904a6094812d001e126c12f55838106411a8d4c05323514afe95f813c848f14d42924241848e09041a14b9b80a612145cd5581a4ce01caabfd17f215155f698b822f068555ee1958329054d55e6054815d027955de097800f04bd55d619f82a6aae71fb49754feb82fe3faaa9ac4b50b914cae088953526550b8e1f882e2aae309e4854556f8fda16daab0d3552ac155b6408947d27c2523434f85410c7d55ae054956982ba0342563c17d27351266088803f09322b1a083c10720f5559e40884cf0da95596273858b030e4cf29cbc811272d558e12493c4a05340a449b54fb8c8a53eaab0c34329720b8caafc3f70e015576147829324cd52e614894b8a9ef0bd4a7b555b8af601caaacc16314d9555e2108b1eaaab10c4172555387160f42aa8c2ef05e6083aaa7d26729054f1624493c4aa9b12247f854b9852a0d0a970c23705c92eb64108bac94ff010ca71802500aa29fa52cca5924864b84a5c54bf85de52faaa5c3711111552621882e0aa8f18c4a6988e32599551602091ecaa871a3c314870900e9550646f9232a8ab192ca2a411382ba044aa9fc58b20d154f6458896f25d554ee21782dc947b28f4497503fa3a640faa9cc4e5116154de23c908e88eb014c23a50a1a14244b2a9aca35167d54ce347870b0d6554c634787090d6554be2c185acaa5b142c3a25529861a54a2a93c03f2a4d54ae25584a30a19044e0548112aa5353fc918552782d62b1aa75c63129d645d2a92c7230a0d533e38594ceaa47092484755218d2245f2a8fc68f0e1a1ada92ac53b24a9547602c8470aa371fa42d954ad807e25a2227c30d2959079e0f3844ea9730594a5c551993b651d2a8bc36f248554561b9825caa2701343b991eeaa231a3c384917c8b1b16142c6525f814e497aa87c3f10782250aa86c17b011152260b085972911046e021811aaa131374a38550583ca4b12a81c45503d600d2a7bc2ef01ad162634a8589116153b61188658a9d315649a7545589b251529c4c119271153960919436a97f0d641a154a9846e457e3178a6e94031c7c50050cb8b0a432a594c0790b162ca25e0c05909ea11cc8ad823129510c2618480d4835311e40cfc0411781023e047819f08f206a45e0804122be3d8aa4ec4e328e151e61b99310a5430134044419f811e06a49c18fc31f1251e40cf8fc50d1e1c3ca72949c833f067c00b8944833f067c0c98fc11e6a01e42c594bf1f8a138c950949ca97f005ca5f5479811e3e247e1947903510c4e29f831301ad51e602691f9023e2f047e084871f66) (ReplayFast.packedGroup 6 0xb948469121231e03ac03984890f433ddc1348f98813f07bc0438add0526012c026931f0f42093416a82d7090249b404f8e7f1cf64b9ca4ad45f28e1027e98f87a100ce120493694df125e17fc04f5471a44220249f6943d2aa51e8698f87a1090249b69919471293249b2a38c7132b311e860438add051e0134045804b263e1cfcac682e5211a44848c780eb00e64b9c23c87a0a5cf3dfc1348fa08f43012c39f82e5086e021cac6908d009a4484a2f87a109fe2b74149828f263e499c9b6956d26461124a6f892f013e51c4267880725cd50ae45f897d0bad448672582691ca5423672682691ca91e867bd82691f39021e026931f09a613d427784f9010e5504957908d04923dac7b18f670f4212fc38994c90e7e0b5c4ab894f011226a44a3817b23b5423604384ef255e08dc026954109f213d4269931f03de1e84383873f05ae02240bd95a117f700f4acc8fc51f662ee63178bb88f434abc122824d009a01f4254803f1442540414994950111021e27784f529422fec124908d010e1e847b1508d89ea4c7c5fd8fdd09f213bc269804d097e27947e28fb30c964234383873f05ae5434ad0508d9f823f14a0f88071f8e2574a154087807a2fec11b84ef09ea528427c931f010e3f147d992790c5e192c4c887070e22507c4038fc6810f00f427784f5294213e4269931f211a449ca0f80870c4a448422e88071266254c936508d89de13d4a5084d32b39027e224809e97f713bc5fd908d097e569a846cbfb29520a4c14784ef211a399c7318f63241f499c92b508d97f613bc27a94a103f61e863d08f5897f74c7c27a94a9051e196414984ef09f212b4269804b211a12fc4f28f4d1f8a399c7318fb31f823ddc32582691f3256349f09267107a3f1c38388212b4207045fd508da9520a4c14784ef09ea528427c84d30096112498f908d1f8a399c7318fc124f23ddc93394df04d21a5c039892f1f3251c4acd956ca11b13bc27a94a109a6012c98f80871f763dfc30c826912663e844a9958d24d9027e846920f013e3af4788408789de13d4a508713010d52a627784f509f2134c026931f01120b7c0bd87070e7e5684a5495a52b46569e0fd8f62ab4b4c7c0fd8f6aab4713bc27a94a109a613e498f804d011205ec16f87070e7e5684283894f128e255c4d494a903f6476e7b08f671eda192c41091daab43123424784bf1f8a3ecc7e08fc70c96567e4108ba90dc552a6a5084d3010e3f147d98fc11f8e537c3258821126e24bc4d4894723b71b8c24d85d6810f134cacc404b9d4e012ca3b931f010e2b74147829327624abc32c82d714b22794a548f631ec23dac38991daa9534abcaa09477263e002ca54526b95ba0a4c98f8e7f1cf649aaac9cadd0526399c731926a936b2b741498e4d1c9649aa043c04b009a01f49578245010e0a4ca314087a63e012ca3b803f2a824ec408c92af046e0134044808713ca091412684f90952502c4da959f1ed5502e03e8a210152163c01a876303d926d64f29592810f05ec27c84d30a7a26d4a059593091a12fc7b18fc11eee18bc01e81e5010d564e224959f1ec63d647b08f671e521c4c34b95092b25567e005915eab27253ca645541a8ee5282a31c03f09522884124824d05ae5402a05cf6b1f8a3dfc25f947a8097012c23c940b09de29daa05c04b08f2013498f940b15ba0a3c14994a126da4f54239540ba946012a51ecfc508f63eea46fcf6308f63d82025cea703f6012c4f2804d11be3c3c7b2849509f24d7c04581a71e51237e025804d263e28f456e808b04f205ec46f81a728c63c8ca058fcca8c72794224954128163c44785807b03ca1a5c2c2906928c63c6aa05d12d290224dc473940aaa8355047bc48df93ca1124890927909b2237a846c03d2b25027e01e920f227e027a51ec04b09f249e498f912109a627942248a3d04f2237e84688df2a82444a93ccf4d1e363f0489f8fbe947b0134044817b263e012c27c912109ea134c4f28449147a3c4478c8f1d1e3e01ec0f2869715c6160c9a1894f20d225f493c94c8947b4c7c02584f9224213d401e89e5147a564e8a78fb6947b1124889807b0d2e28f4907c03d229e3ed251eca3d225944867aa8f231f9a44fc7e9508d9e223c7478f807b03ca1a5c84648df9ef63f2434b90a911be44b2889cf43227e3de24f2c4bf098a3efa24acf411e1e3d9489f8f668097012c0fdd245034b15e492b408793ca07ea025c04d00961254245848d097e3c6c7bb8f6303ca021c04581a71f8218bc0d24087892a12fc7b18f7703ca398c7338f1b091a122c025804d09f23f0431781a501120a3c149808724ce006c0569134834b00ec7318e67263e3f140bd81a5034626cc8898f9905f627940ff5113a41e566c2b7807293cb23444a385d7104217fc7e344958096013498f84951ed63d8c7ac86970f422b740458279034e3d9c389947512ae26a45b685ff1ed91e8698f8f6b09b21a5c22484f509f23d847b387130c9651d44a88957129e468c4d4893b2b251256025931f092a2b7413c828f05261e847bf8b371eed1e860f294a92a8239fc73d926700e63c8cacd89e4892b4c7c26984f509f20a1427a931f22410a1600584491cc23c6c7bb8fc51cca3ecc7e0807b0d2e444ca6f862f0f42192c11c8049126e24bc8b6823d03ce239c2c488b105fe48cc2c382850929))))) (q (q (q (ReplayFast.packedGroup 6 0x79e01e800b03ce08dc03394a10b0e3f0c7d986310b1b192c384899083cf079c23c80730246043c02685871cce398ca518b708b0f12040f3c00b03ce13e42788add04f2161c7e191771eed161e26c85870e1a1a3c8ba9177126e41647ba4587807a453c7dc41e780162cdc7308f4d1cca3f0478d8fc3227e3ddc8ba893711ce266c497868f0c62138c01e844900f607948bb826b0b1222c4992921d22da533c35d85870736079c17f87f284ab00f49bd41a5807a1c34318868f22ea01d4499826b12a653247bd412f9fa245dc7bd404b9e7645dc795400b809a01f40259485001606948268b471c92391c1268245025d0696025800b0b1a069412a84bf0c09163698f8f6b1cfe1632302cf631cce163692b82491d420a3cac84255834a002c025804d290e047ca5092571e1e39247238f611ec600ec32587130b1a01ac12a801b03262eb4045458d809a012ca428237049a0914a3f8991224a189489342558016012c8fc81a5023e495c7b38f290b163d8ca438f6129424c7c28084490c1a3db49ca8f59234625420d2c00b00962f4c2778a7702f618140ea847924ae3c3c7b29481264e3ca2005cea703de0134025948523f24c7c03e800b28ee2d1c2808237049a0914594860113ca18340d28e7f1cf604be9db94632249002e0f7804d009652148fc8449263e296411b824d048a019ca508b290b1a3c8c7e28e7f1cf63f4c79e80a1097e4edc88b8a1d29be01e42c582d5125e002c7bf81e1228e51cc8af814104aa04ba2c6c04b17f6012c0f78a591652019c98f91f90a0208dc30681a58b1a528401e81a50f423edc317927896530914126804d290a064c045808905ae2eb4893941f05ea02b43c983430ec618fa52cc04b23f24c7c5948a5102f6064ca4385012942183452c8fdb1f8a1ca425f959894b3140452c4b2980964c7c26984f529422ca47e284bf29be24cc4a993951c5b18347ed4a5997f6528452c858c9653012c0f7804d23da006c5d68b2917f718044f24bad89560134a428193027e563ca1e87d128892ca627a804b2942134c8fc858d165209e438981a50f423dec7db86970c9640a4a6f458da94211247bb8fb31f823cd434b95090b192ca602591f9009a02240bd8a59834a1e8478f94810c023f223d0c079007a11242c5858d11621a5ca0d458d925e537a0d2c03d229e3cca04fce3d1c760d0a043ce4d1c960d0a025c087284a06940259477010e2b7413c8449009a4c7c04f8249049a3dac7248e471eb23d847b1945f25521a5c32584bf0e263ca45948f66834b021ca12803d03de012c01f9477016a021c56e8293051e0134045931f00fa550404f8237049a0b5416b81a514b2279441f940b14421e849548e2d1cce163473f483f88aa128425986d3284e1b423d0c50113ca07bc774883f24da2fec8908fc4834b550401e81ef007e51dc56e828f009a022c22480f3136a564c935807b0d2e12fc26c862f29be1c4c4c8892f16e6192c458940b1e662eb42c58fb6813f4abc025c08715ba0a4c147804b013e11e49228a7711be3924723954e813f021ca12804b013e0694124824d1c92391c95441a5809606940fd8e48834b021c02587a1009a022c04f81a702f651bc7878f29290217a47b2409f8096021c56e8293009a022c0d28249049a3d8c7248e4728be12fc04f41a58096021c56e8293051e1e8484681a5097e476a846c04b010e2b74149828f263e3dac73f920e834b0134043808b15ba0a4c025809f03461e840bd828f04f2069484691db9ec6399c907508da63e4c8c389850712ae253c4d48947211a499c92b936d23b542367268e6f266e3a0a0d2c7a115ba0a3c39f82e5231e1ebc3d581a519d91e86723848b808255420d2c1a51c91027e224931f036203ac92b8f0f1ed63d8c7a08f671eb23ca499186972965012e026808701162b74149828f00964c7c01e809f254e069c245908d0f4209340338bad0c5e49fca12823724f212fc7338e63136549fe73f8e7b136549e632589910e2644863888fc6a11b11e453b8bbd89e252823d0c087284a1e8404f85e913c91e8604394250f412eb672f8e5d25511e8602680870116027c0d3817b0f423c6c79a9481177a3efa3d0c04d010e022c04f81a702f64c7c3d08f231e7a52045de8fcc8f432eb438387a0977b17a404f4bad810e027c953804b009a4c7c1728b371cfe39ec973842b16e11e8626c9598891707bc39f848b05aa51c484691211365122e39f958d05ca4234890918e813f021c98f804d013e122c246848f097e2eb40438bbd013e12fc3d04bbd813e12fc247848d09160134043931f177a2eb6a128fc51f823f1c3888bac977b12fca54409f810e2ef4033809f08f229dca50409f977a019c04f808715ba0a4c1478279263e49fc41e950d24f149fe0438bbd013e1e86a12808715ba0b5c16a824d03de0a4c025804d1cce398ca4a87a0977b027c0438add05260a3c5de847914ee01cc7338e6324cd2ef604f8087263e2ef493cd4251f892ef60438add05264c7ca80883d013e0a3c13c8bbd05ca543493f808715ba0a4c147804b263e398c93c87a128fa10ac894943aaa1b2ef432c950c977b1c1c3a08f771f823f1ca6f869717795436a12950ca33b2044a3e919d0f32497aaa9c71116d954367e08fb3285a3f1aa80c09f29530134043808b15ba0a3c025873f2b1a) (ReplayFast.packedGroup 6 0x4744ab340098012002c72c41cd84d61a44315871f2732141a004d31f00163ebc0058e57001102260c9808b095604fa004c009039a51dc00580891f49073601f804d290a29845a38b5b136607342b0810881130024775800b1e92002402680891e622494a3584791f560a3c34b8f72851f162c7d3817f0e26192c26f959f1f620a3c26085ff1f510a3e225828f28e902260048089255d0a3ea84894e81130914126803f009a01f4054858f28be022425484ab2b2e0a4c01a8a6d03da058c3b48b248013013400494850d764ee41478bd3033226cc30146bb8012002ca438fa50012002c35d8fa7098225a63008fa88d77192c225800b0012013498f91f9290e14047d38f731f561c4c23f86970d7609e404481931e6254244a785068d7747e40058fab0d761fce3068fb08d77208428394310dd10a162618fa6809712244b440098016012c00484ef284a3eb2004c00b1ebe002c004828522b63e92142c00b00120a3c149926726da3e92004c04b08c6137c52c864b0012002c7d6804d011205ec8c384f90e26002c5d4848d091e13047d487f31f62567c7d5400980960a1452c847f0e26192c26f844b08c6002c0268279051e0a4c9338f731e2e3d247d6807b0d2e09a43728f951342268c4d488bf127e255c7f780090d763eac27c945d01163cc40bd939b0bd23ea235dc8bf0d764d0c58484bd1f523cc4acd919d05ae01ca484c8c7130d0a160058f5f0016013452c84d9121213d48ad8713050a19144da490994b21364005804d1f4a1c4c3258285230e022427c817b1f562ea424684c11f523dcc2ff89091f612ea6005804d230e13e47d58fa50c9611fc225871309b21aec4a88957129e26a449d91d71ee61a5c8d185cd0dc50a1613c82851ee6238434b92ba95bb1a5c9e0923294b3002c7d349b5890e11ca4a5c67503f124264108ba919dd1fce256849f23811a1e23f8d948097002c02580678b1a3d7a025c00b0d521114025824d00ce4aa43f98fa727720b5c7af8709092b18ac6b3404b80161a1c7d3804b1ebe130c347862b2a3e264c8bf84948097002c3438fa70e1a130c3f984f915ba09e47af862b2a3e264c8bf894928aa012a3f9c4c30fe6547c46fc62b1ebd1fce38684c31336255c7d586bba99211fc7d24687a7720a3c1498603891256022d3caad03ea2afa2c6c26b1ee50a1613c8284892b002c8ad95711ee50a169198f7284ab0bec0ff404ba16648cc866400b80964ec400541a584d64b32097c5a708b1002e025931f034a39fc73d800b08f252b4aa0400ba63e06940268f6b00163f5c097918709f23f4c51c8fc522ea24cc4a984c70fe50696025804d034a0a1423c8924834b06945e9804b007e002c7398e7704aa07345ad4285809651dc98f81a527720a3c32c800b088a0a4c13c82851c92391c7b091c50c9618a438482d71c210a16347917522ee24dc7ba89a909be192c38486e484ab012ca3b931f009a00fc0d293b9051e1964005844505262f4c7b48e731cee3d4c7dc91c5267e192c31782d500d20a145fb41a580164e0c025954128ee4abc11b81a51ec63f0c3148fb3007a16320d2c04b255e093411b800b27065504a3b84950e1a06947248e471ec24aa432586291ece1a1ca64894b12a50696025954104aa09ac0d284f9254e26d20d2c04b2a82002c9c181a4892b012c00593832a822cdc7b4404b8d760134aa6804b0c06125498f8fc50096180c24a931f1e4600ec0058fd726ee24cc4a9871f098e39ec73f86bb299251bc7e946bb8096180c24a931f1ed5180e23c92451c92391c30193b9051e0a4c23e86bb1ec1180e23c92451c8e392446f915b2aba520a24ac495223612548fc804b001611247b48f0f1ece131c347803b0c063d8c9938f29293a18a49254603a3f23d9c271803b00163da4263870d29dd1256484804d2a9a24249dc829304f213bc025800b1ed239247238f0f098e1a3c01d86290e12117449b89a9092a4a9c95489b302464cba24acf67092a2db43018f6c9213012cad3804b121207ec787490980164e0c52c890896e301bc594c57900d5296601d951926ed2426005804b03f63da23f9c71f29911e862408edc8b0f120423e9110850b072c6e441e789f24a9a025d31f009639ec73f800b1fae079c9dc8279051e0a4c7bf917724ce29620f3d31f009639ec7e281e708f228f427a89b122b65474a41828f052653920f3d31f0096002c7eb84c722ea24cc4a9871f29923f4c27c8add025f43bc7bf404b8016012c26384c50c0a4e0a025c04d03ce5214025812f277209e414787a0825f012c0f394872941012e0f391f90016112414293b9264e09e4097804b09c601e42c5890909c611247be94df0d2e4692142c1e723f24c7c2c394870a0206947bb826b0509161e0058b371f85079e0f393b904f20a3c14985870f431e843f98a5988f2520c039823714b211f47ba4a59807a09acaa347f3a7720a4c147931f0fe64f549df47f397a603ac9dc828f05261e8434786310bfa048c043847d0e1209ac78c90771f691e860058e731cee11f47dc86bba4ce4db22c3c1e717a605ec9dc82790016161c097934900961aec8bb8f11290217f47bc46bb97a605ec79094810c0b17f47e545878b0e1a3c8ba9177126e3c4488989a90e12180c5b68f808b0f3c847a98f7d227e1a5ca6f8fcb126e180c4d495531fb1)) (q (ReplayFast.packedGroup 6 0x4dc47c249af89923ea240ec1e91039089e06689ae8447089c11148f18f8e0fa4983870313ba099c939428b87ca0abc128828b06f6243c47849098a8a24225c7c053023e2e3a942c4c925094f4e23e913ea79b1bcc14f53cb8d4a12ea948c7e925d5349637d924125d9004e470929504fa004c948491b89f60134046806d00de446c07693dc80073e547cc871f12363e5c22584d51a4a000c9bb93c18986452a001cf990986000c01d803d1e2a3d7412484991ee205ac0ae86911f363cbc2c2899c9a4b3e643548f471d623492877cf471a4b025477c491b88fe12048794223844600d230ec61d00690ede0f283731a4a0edc15a90ef12354ede3e98836a76311242628ebc91e723cc144517180fa13ec8b853ad9432100c0d781b5166603bc09e53a58b8a0f2c40c5143a6a2450c12c52718d2e49c29cec28725514e6e30e81eca7331d643b48640997f32ec65186df197d49b66ce8083197548fe3348d029a0348fc9368d010cbe3412936c6790cda384291fc67f0cca19c467f42e3a32e0fe41714621845a18840f65155a32e2c9405485a1247d23660d288d922a936960c98a50921343f448492d295d701cc037805124cd1fe628e851b02790a6614c858e8feb1f1c3f8935b13ed107e3fa87510ff1106e1fa81d703690c7e20f831f08352a9e1d8839f1b492a2e64f8d7d0ba2358a15bc2b7154e2a2c1588a9c954f0b0c1558aea856f2b0c54382b7154d36a61c883ab074636a26e6cdcf1b9a49b46e8537b9f3e3d741358f70a51b1314a2c4dcf903e373a89bd137251907ee26481fa800311f4000431380860c4a9b6c4c526bd4d6626094c886070f7418151a38896468a4d6d1371359432e26290caa4eb098c9eb487f86ca21fa76ec0a924e90c163c483048b3f0fa476e42478b3e091a9a4c73f244104260278108a06713148194ee181123b8299bc23326b148fe03f923e86ef0ba41bb506980f641a2993c4e327494c96a71939ca52f137c94b52ab80864aaa98fc7d309754c6e2b285e696d301340c98b6922c14a2e2438924a13b09ec2728187213a4a2c44f800d01094ba634784e327594b9e0f28886a57708ec2628e0aa56f104c7d1518f80a2013c8c7412f8c521a3c263844913b2225c483812f2a6142ae00d90aaa42b48541ea52af822205a40f052a9a7962504953c7090c961a3c26f86e4a51f1bcc2008838a4ff006c011806ea4f349b46e68dd3a4da49e26e7cdd31b9a49b46e74dd3909221344228dd2a4f3214c715526d90aa212c9364dcf9092210c6e7526d90a238a2935c2d506c253d2932c849109a351292bcfa5008e3bea925c2711ebd491691988df1f5948ce314862f1ed1487616b931aa41f1314a554ba58bb22e943714ea18b423a828edd49126313baea2e81a71dd6015ca638ad4a34b20249ba4eaf809a512a692c37304ba24641db4c4d845a188432b4c4584c63aba43fc87f24750c161a580bf0609310ea0f8700875f34941d78c4d18860e446224c4d87460e5c626519d80860c3410b40ed81d603b4045516f9f363c540a58f2ea237461c1ff808a9dbb1f241bd4e898082084c1ad80e7163e539a290c4cf100e4dd2078c52101e202ca729c8c711d255da71dd1111d9d369e02683330662526c14f84a9230d065e02c84f508e502260cb8e2f222201340448e35022200fc530856b29ed02260448e690c024442044ce57007644440cb8e2f23f239b48ce84d7009a022471d84bf029614b495b932d12de11e423d8947279a39720cbce731cae12fc88884ff01024df47448e69032e394c8d2921d02be38d4240935f1c75065e8888e571ce613fc040937d1d1239a482c8e47007a0cc419383350666021c25f8da706e6027c0cb8e6d0b063b7471a852d02aa12049964edd807e483a6d3c331064e0cd41998e7309fe02049be808720b2391c13491111cae3a2473484bf1b4e00fc8b7920f028238ec5d094a129be476c4974e8986620c9c19a8333010e416417782f51dba3a2471d8e5306e6369c088803f2235369e7238e3505f6391c3b8875f05e20bbc31f862f1b4d48760b491a4a41f0bbc17a81112ad1476e8a3958304b945be17782f522dd470601f916ea34b0bc4177842f079d065e2ce82f105ea065a8cec33306620c9c19a82f10b06162c7349489013d465649d9340a2ef08ec705515b85e60bbc0218214a29f0a1c755513780fa0bcc17a845127a53b760b08edca2431a7426792e8a23705ac0684eb18012023a0cbc197027d3a2617882ef102205b41eb408985e20bd40444e859d1209f413f8e849d133a2413d8eb0a22352f488851138c72085a888d1111c5e025472051118012393a877c8d503f142ce0f2825580720952846c26b1c8d41360b7904ca0b30924245504d9022519a5c5c4cf171540a614b84fb0d3a1cd437f4eeb8b3a515a774c1671dbb165ca324ea7899e473c40586ce9d4302a41c094d49c93187c32a4dc98abe17226cac1511f510a162638284848f154c1234001aa86544400094d713252fde7ee93bb0c7a084a5e9c4ab0b912eb63f685b2975324bc8ca4b5b89824d0c4a894c8848f02c41234a59834e02424dac4bf2a3244b24d1c2691e85261e26092648d7705fc584858b2855180e2ce81a702710a4e0d3944683f71fa4a99400983f60022147c68f09be1b944d089a311c224fc89b928e8017) (q (ReplayFast.packedGroup 6 0x2c7c4d9847119fe386c6a692451b0e36cea50858d9ebe16347d64d879b0e36cc833c25128554106221874f066e093c6744deb80c60f241e3856f1a160ef41ae82ef208237ac08c831aa09f129c8274deb8ed211543b78041264a37ac346904f896e1722820c8bd28493926121916e9bd71284253868d8082017c90041ed861a07b4113401d85de0d7403183c9078e00746f481df289e511436788830ade4e5c346806507ea499c08c8579062a1d5c16d8de59a060c6a346c06307921b3c3a0835d00c60f24367831507ea51141f98ad5078e0ef4a27813b0af600740ef8733099a142c36a868d0d3e39249df8de5061a17f42f88deb1e263e347c58f451f0a3cb40bf928c9bd737ac77780931e4d37ae03c904106fa024c77d8eed1dfa37ac78150419de23d3c7a88f0d1e923fa60c3928c9bd713148404de586ba093c6834d038082291e57f806e870b391472880991ccd019698d8610803b291c6f2835d00c60f24a228a470d9e0b6439a83851a06005c00e80cd046a0c6c032875b230a194a681c385066e0cfc1ae82ef163e470a680cf4f1f7e02547804c759f9e052c7924a4780c60cdc1ae83c9062a1b3a51fcf4902a23c5a1f7c4a109661b521c2c06307921b3c16d833706ba0c521bec0931e010c560ef88830885018e1ae831500c60cdc08f843a83b30f9c1be41b387de274a09ac3a11045018e1ae8d01070a04d468181d9062a06cc00cc35d049e018c02f80690412080c51880190cee29245238034803328fc00c8034946328c4519803483670c547f481b2982f305c8aa8c78982f31d460b865f183131d6336867918e92b6625493d0836704d40ec8d03070a37ac19d944b03660d74979879b288637a41778209284e489430d8ad90ca940ae36f83eca04f077c6f0c87b088134063c893dc95571dec3c08c8a83b307645554c7386aa4e1a634cc7318d2115c63e4c5f9a02317a609cc1326f5302e6058083187d3406680867b2331340663c8683182d04d66f583f5062a04d46f084b51a0204ea80ac3171315378618a8de11a03076422085ff1a01341e32b8cfe98bf341c62f4de19bc20c547f4c1df29f93786a2581351bd60fd409d84ab026e008c1ae889506321e6c3c8875b1bd21c042bc85651bc10e166f583f5289637a418a813506ba05040ef8441110622041c28895026e04ec18c8565004612ac25a875b0f3615e43808de188e2196c4c5c98b1bc10e1618a81df088221ec441944b1bd206cc0a084191a162f4c3808385099e1b4a5e9c49f17a50e168f583851fd23cac0a28f429fd309b480a8f3d1fd23cb280ac26d028a3d147f48f54870b3e0c1c28f711f423fa6387827d1a3d3f8e9ea8fbe8c1f3f8c7f490150c1e409c04b904ea02b405404b8f98a04f183c0a4809720e13fa67c190410292419a7f1d02b1fc6025c7c18155029a409a7f1c60f1fc6052c7f4502b9f3205540a6902aa8ab3e0c0a68f2c95972b2c7ce4deb86ba0c546f5544b862a0d741f98deb887637aca5f4945853a251414f41d383a60fd40d8544787e608bca5f4d0386ba03146814c6183a63182676cced109e210c644543b80123182a18cf07012a3d528b7c1e904253846708916ea857384c7bb4d0b894a54d21cec39d076a0e8469a439d9aee0e746e0474b8e963e62082c5d102093196634884318c930ee6038083187518f623a847109e618f2682cd05123a3e7a682c7ed0fd6441a676cc87191621246474ceb9a1633b4675866b0d063412a13d42726ba30643328c1aa6bb19fc9ae5427983a32143348c80a5c71b4ca4692e298c30fd48974c13982619ac3418c189827304c3368c60862b0c543cd835d27b93146627866b18a15096292940b8fba1dd28d5c6c50c7146162b284709bd31eb41fb94be91bb09448c24315862a37a48d5423f86aa08fc46e87b69c370fcc3d78231297d342e6768ceb1c3619bc685512fa25e06b29eec11906314dee6328c1d0cde3202979c57919d146ae57f85791fe146161ce8f709bd71d5c08a83189bd3092418a4ad989e61c0425a918515b1262e4c591ab1bd619c46f44d01819605e2504c6251a02282295fc0951df548fe04a8f04a3d73e7c79d81451ea538567d68f9504da3dca709cf43012a3bd2708d1eb1e16053478e4de583d24932683cc130cf2319267fccff25e5340e18c875d016533fe67f86610cf619dc6834cff99fe19ac3378d0299ff33fc3418e129bc337846f28e110cfa384a6f2c66b0cce38526f0cde51bc219946f151ab8ce619dc70d431582320c526a6d2451ad2332c3418d4ca2ab32043318c1ca25f4afc09b4861845a21821cfc39f26f5340633c8671153d28265508bd10cea2eea09ac35d07e204d49ee91aa938734048978e15247e384a430c233044d04d61f8835d05de2c943b08b1f026920763f78002826b50944e1835d07e22c948df940b087628248aa9197026a1d6418c80cd10c20bbc3b082410fb21da4916938f103a089c11a84a9284e1c0432954278e724eec06d542586ba0fc459291bf0eb20c64177940b08761d8412087d90ed2250c40e89c3045e0b6406d82270942506e369863894134f74504515586ba0fc459291970eb2455418c540b822a502a8aaca6d095612c42519154a71b015c9c643878fa20e1aa05c35d07e20c649eec75916494f5e9b48f12a7ab3e2c04b8f00a4e7) (ReplayFast.packedGroup 6 0x15bc2b98063078e0f241c68681155631bc0d98c708d0319fc6408c8b202a323220fcc6900c610c4420838d18ee107c3408781195e1f1c41189d3139a275490688b7137e23b40ec8cb705861abc658830d192d32de4378883108215cc031838d196e32e464a8e26996f2104654437b84a20f941bd4cb384a2167a658cc6900c600741c6835d237607bc13b4caf98ee31a44418063086215cc1de8caf1c3617fc7c582c305563602657ccaf1b7a19a46df4caf8cfe36ea340cc771106018c2b983bd07921a046e0867f1b851a0663b886f1106210434088b7137e32ac2b98063079221bc71588830cfe38a2655c06307920e341f487c903b24c349f98825024a172c0e98cbf1976386c36d8cb68d03107c63b888300c621042b983c9137631cc71285790d0237d2654c3550f6d107e63b888300c615bc2b983c9083e380433f8e0499271f2445b89bf03b24c349f98c931955107e63b88830ade15cc03183bd083e36dc33f8db4883f31dc634886f110621042b7857300c60e343e381b31bfe381c357841f139a22dc4df81d9261a4fcc6498ca88367018c420838d06aa1de40d9882298ef328c4378883108215bc2b98063077a0f241c68c7719f233f467b8cdb19f60fa43bc897b0db61b7c67a8e1b19a9328e6348063086200741048c978bfe317a63bc0630ae60ef41e4838d18ed325698693f3192704942e581d298ef21bc44188410af217cc6518c77024a049c0e98c95192e19f46494ca399b2337c33e8cdc98ef31dc6898cf30cfa343a63bd30d0f92245c4eb930b1a2233c433e8d0c98d321bc44180631082077c2b78573003a0f1c1de83c9071a04649f685790bfe31a43fc812518ee331c6688cc31946334a63bcc771aba19fc6ad4c778ff2049463b8d351aee35e4651cc7926b64c3263bc7f9024a328c63c8c770cfe34da651cd7b193b1a0c6aa4c798f0234ea63bc9cd116e19fc9868d7c98d330cc618867f1819317e7b28f8b04c63de22b9c1190ae5316e1fb883a98870fcca239316986b115425092e30c8115ce00e857d00c60d742b991ba985b0fdc434844298571a746214a479e92365478b47f9a2aa3cdc78e81431e9d15ce10693ed0f560bbc575842523bd033e7988fa902963c5a00ec01d0aea00749b580cf008209242b98a468d1b4b4415040cf823e018c00e936b147e30ac1e380cf0f3a1a341de85731a06150c06787f90a3a455400c4c2b80c600749b5868d1f1639ac51f94bf084647ac1be8f4e947f010472443119f96099c7bc401d82321a3462d8a3f1f5218a400e8c2b00c60f1c1ae811f0d1a28fc78e8fa91e9e15e48278c5b077a0f2418881bd18f231ec3578c7711063f3c4218c691bd227c41228c5e862332bc6038cb102861abc79b8cad02764c6444185a11fc23f3c4218cb2803b30ac3468a3f1cd615e400e82ef07ea362c7c59041062130ae03183c70d1a15e462d811f06ba28fc6158c2d1e9e413c17781bd193a0fd46c58d92985718a47d44a3f8af20d7408f904f00c60f1c62d83c905de328c61587e9186a35546af8d6b08ae28fa615cdf908623d5c7d88c2b1e4937e66c9842523d6365e7c98f5701263c226c9c3152309328e1ae8c5b0af2018c1e38ca307ea362c6c986b10d5e37e26c9c57906ba047c6518d8b07ea413c03183c718b60f2470b91fe9b17018c1e383bd06ba4664004801b18c1328e2bc835d023e413c03183c718b60f248d382a925e6385c1f982af1b2e0abc6c98d8b1882328c22b81bd1e91385e15483151c2e1ab46f886771c49385e1648e16a5e71ac435787e925e637e618a8df90b5631da979c3f3084a47ac7ab8f091e4a054461d51a786ba018c2bc8c5b023e413c8d386b10d5e1fa4979842508423e4a979c06306ba15e400e92f31f0a3c4c18a852d1bf14bce21890812809469e1e383c923fe420418d87570842469a8ffcf851e8a3c4c296815118e1469e1e383bd05de46644d9801b026e317c8aad15523fe3c328aac151028e3c2a635c14b1e590ade8d38271056d316e0ef85790d1a007403183c7209e3d4c7e58fad1e4214b40a88c6b22aa316a615c52d02a230aa900c8830e9d431612890c49a7704d498587c11a7547ae1fa83f325414666177842121020c6c3ab89b315d5461667491391315455633b8c6ea103092468150718f8e07649ad8134a09f0d743c8811906361eac03182ef1a06477c21280e6a083039c681501587d21b6c4bd4deb811e4d9a6a6cd211c3635c2188cfcb04e23d9215bc2671eb10ab60318311018a03341de83c905de1ebc70d94bf045a12dc25c87dd14d2218415b82ac897312e49e344b7896e12c401a41ad87ea35340d64de5812a3bca683c04d07e60242346c06303be15bc1e483c717a600741de835d0d1a006c011802f018a15ec2b285790bfe17f42f484711a0e361c09d80b30eba1dbc18d924d04261d3c80a4d8787ea106c6a6c0090885341e2cb859301651a362b2806307920f1c2b7904f1a9a341c250868c9a0f018c1e4856f078e353482785c909621a363d587630eae0cfc3d7835d023215e418d84750d1a341a6a6c1df1a9a0fdc1ae886f0886361c17789b306ba04642bc8de49a9b018c0ef856f07920f1c5e9801d06ba37ac3c8830f1a99361e031830f06ba00740ef83c9078e15bc5e987911a9b15e42ff85fd077a0bbc82084210012)))) (q (q (ReplayFast.packedGroup 6 0xf9c0ec81d31a4104d603183bd026a330c34185791a6104d60d987810b56017c00c8063077a0e341ae87c7026a33341118cd310860ac498589cd116e26fc64a422383be0e342b281ed13e2332464882d901ca049c1f381d91982074e48a81bd0106170c0c541358f8e0ba43d187810b56018c1c6835503a60f9c0ec8911122e275c09a88430d06088c6f48565043622ac07285791a95088e2bc8d5683a71f1c3c085ab003215bc03183c9071a0d7411f841f03a6088a20fc91713ae04d442185790d06355a11fc01906ba07b434185791931088e0ef838d1af232841fa844305b2348c1f289f7035b04940d641d38f8e210c0e9930a836700640ef856f0ae6018c1de83c9071a331c6ae8d3306aa1f1c11f8d611086088c0d9930d028e3d5a0d9c1b3122108fe2b78063077a34cc17485731aba1e8c00c838d06ba37a42b281ed0436356464d83e703b20394a5742238ade018c1de8d330ae635743bc83c9026a074e4e981b3a41a061202fc56f0ae6088c1ae8063071a0ef42b9856f003206cc02f878103a607b411f884f0cfe0ac66619071192108fe3c0857300c60ef41c68d370f8e327c0ec891713ae04d438e87f683db077c2f08d8683a71e042b98063077a0e340e98d371afa21141f4897b0dbe1b6c6a641d3909e31e44e688b7137e19fc6698cc30f8232540ec8c90836715cc03183c919a219fc6bd405f8b56088a00cc41f0366006402f85ab03a621bc03184311082077c2b78573077a0e3411186af047e0ac40f68cdb0cfe36da0f6c4250ef2381c0f6930d1bfa243c70d89dd142a3642212c7f507d2381c33f8cfc8563051c7a2423f85860ac467c8cfd19b633543bc8e1b11e21b6c67a4223998e19fc6ae41ed87d21b6c9869045260d017e03184250ade00741e4823f17262e544118cfb27da03340628223297e1d8c02f81ec9047018c1c683c90ade210400c823f077a36e44378e09192626ec2b981851c0908fe0e980630ae60ef41e4823f1b86107c33f8ce0883f0074156c11927d908fe0e9886f1106018c2128431108215cc1e482ad1c561dec20f94bf0f5e388c08c857300c60f247158d7f003a0d748dd93ed03de3454161821f047d107e2b98063079238ac00e841f27da19fc68a441f867e018c1e48beb17da35fc1ae80cd018a21841118c431c46345437e8da30dba0b0c12890c8855b074c00c81b310de220c0318425086221040ef838d07d21f2420f89bb104620944ee890f261a051c1568e45297e23b411286fd1ea923b644185730af233aa156c0190366052c2d2886f1106018c212843103be0d7417787af227252fc11982ad2361208e2b9806307921b7c36d882318e6368470d8e209047018c1e4835d1046366c6848225297e35cc1648e5090470bbc70d913919ad107e45b89bf1955074e00c81b310de220c420856f0ae6018c1de83c9071a208c20f89bb116e26fc0e985ab1c5232ac6e041d39c0636d43e4930d27e6076409285cb03a6329a411ce250b5637fa20fc019036621bc4418063084a21042b783bd07920e341ae82ef083e208c70d88ed0b5637ec2bc866b1bb123b64418e1d0af219ac6f8482391da16ac6bb8d0d1b3a38a46e0913904a2208c70e48ed9ab633dc6c78e031b6a44e41288dfb10471b84381441f80c60f242b78841030b0d542bc87b70ef61de43418dda803321bc4418063084a10c44208573078e0ef41e4838d06ba0bbc20f8823190a30c46438c890ef21f1c0c289bb003230f412887030dc231fc89c8ca91835006603183c70862220c2b98823190a007470d935d18364fb411280c5003106161f487a305d222dc4df837b261a4fcc4128c3d024a172c36c81d3053e302410d8225030a306c1aa91cc90470bbc1ae8063078e15cc212888311da30cc33f8823181923b647682ef06ba018c1c683c9077a0f1c2b9856f10821094441886f083e27546458c8f182a26ec6178c1f104744e42bc8822982b1f241f488b7137e0dec4128c410db6386c64149d58f8e1abc3f88aab0ef231ba476c2ef06ba018c1c683bd078e15cc2128883083e274c4e6920d116e275411b8c15185e1f1c33f837b11da30fa617c063108215bc2b983c70792322c6398c70982b19fc61949d5939a26fc177835d00c60f241de83c70ae62104212888310de107c60a89d5186e30341f4930722721b6c6174c15983e323c89c83e90f92209436d8c8293ab27344df88b705de0d74031838d077a0f1c2b98841084a220c437841f13aa308434083e9260e386c36d8c1893ab27344df82ef06ba018c1de83c70ae62104212888310de107c89c85791046320464683e90db64c1a411c67d18c5107e6298c550cfe304489c857918a106ce441857300c60f1c1de8ca3083e06cc6298c550cfe30420d9c41f194631a4437888300c610c4420856f0ae60f1c1e4838d0366243c48b89dd13ae275470d85ff104630546108c1f142a303a60ac67f0586431461f4823990a31b4643877b1045275620f8ca3110615cc03183c7284d06ce20f8ca318d2220c2b98063078e0f241c681b3190e1f1c1bd8c3d11db386ca1341b3994621bc4418063084a10c400e835d05de06cc3d794bf04660ab48dd820d0af22baa340cc211966303a0d9c41f194621bc420856f0ae6018c1e383c9071a06cc60e8c19182a308460f877b202906ce20f886f1082) (q (ReplayFast.packedGroup 6 0xa26304923a841b075c045408786660cc419383350516021c7398289041a099c727428b86aa0a2c72543558512393a145c33105120ccc1aa8733053e1d9c3838e7b1cae4efc9dc8e5d1c5e137c3258047280e2504a524289841a0a2c3a08425051239ca212d0591c8d0a2e14583558d520d52145d0591c8e0834770828984d6392a106c28b051208343b8876d0ebe0cc419384250e821d0c3b3883924764efc82c863b1ce6122c7528d651ada35a4370884b1a360b6469f448b9dbe000476c44259cc60a2c14480890d1e1aa421042f3808e25d2145c20d1cf50a26106828906620a2c199829f27710a2e1458e87041a3b0c27382f305121c1c3b384b91d5610942458ea2884b3b0c56e93bf0ae50a2e1998331041a0a94144875f064e0cd42f28e850516145c74c873d247612242124517841a0a242f293bf1d0a0ccc19882a51cba192c68e428b841a0a2417985e5277e38bc7428e7b0d521dc43af86132a2218e4765828b0c96145a309c99312924a9c72e45e5841a1d9a28bc20d0e0e39ec13f84e70d1e1b944d089d91c8e145c72b446d99ce338c4218ce485e70a241068767064e0ccc9df824f00820cc4152846d00c212e417945739d86192c75c446d8666083419882a508da12e67428ec3229e3a1a236c20d0ece0a243af846d0e8e21f4212446d8e7a1ef4212cd1d1a3219ac69042f385e639ec3258e5c85e72b9c5748a2085134df4144820d06660c9c6d3824e85170104a71428985e60a2c10682890e91107e17782f523810bce10682f28517083414582f385e63aea145c20d05160bce04486a90e910a2e1068ee51d5a0834199833104fa0a7c66042898d52022417982ef046e08ec5418ea8841b107c739820d0e7613b41448e4b0516391c0208425090a4c0a212ce4f1cba395c23e82d304f638ba145c20d0e761cdc144841f064e1d7c91d877127721bc431c8e47277e4ee413c804d06620c9ca4d85f10bfa1224305892508860a2c75a8eb91d3e3b0475f93d31d1d0a2e1458e5685130c9c3af820d0e6e48ec39d841f0e0e1dc40f7863b084a07bc75283270666093c1448ccb04763aaa144c69105121adc13c899322fe534a212c4c71cad0a26193833303de093c35b8d691996346c4cb82b512663ad434194de841b107c770820d05124df4731833306620c9c19a80870d2210863b8875f1cae18e42408a01007600f471a8e470492456a144c009051108361069372883f1aa439983558112398a158c65f16a10a2e314828b17660ab63358bba851718a41698b4d1d66104c74e42899d623ad211fc58b133908367588e5681eb179420180f510761dac2ae41ed87d6037c8e641d38dfe20e20d9cf8b1e8a054478941379f0a099c7b940cd812a3bda062c0931f19019610682070f360bbc91c84b9096e0072031c13513e21d1c3a784ed0e0900763ee8a6880330074156801880bf0cdc1228442803315bc03183c7079204dc06281ad06ba007409b8065018a018c1e4948d03be15e41e3801900be15cc1de87f9027633ac0f68d871c3613c461593ba818b04dc00e879b0c7200742bc85730c3633aa032c57900c60c3400e879b0366186c320801d06ba00640ef806307921e6c2b9856f061a08fc0e9844307e606cc30d83f707ea0cdc06280cd05de0194615939b0da64b8c32d846d097108fe3d78cea83a7018c1de83c7018a0bbc1e4801d0f3615bc18684210aca074c630807d297e30d411f41d380c60c3400e879b0792111492f806580c60f24a46941f078e00740ef856f061a074c00c84a7094213340328de9047f21840d941d39a164f84222413782320d740ef8019026a017c2b7801d00c60f1c1de83c905de46ec11f820d0af204dc6858bd30bd217f46c3927f00de3f7c0288de90e0a1d3421081d3013e39140a18e38826f1fe409b859d24fe04f211fc01d0c360d748dd8565041a15e499b91290cae1bbc9a2422389421b4c32041d388422baa09bcd8724fe04da0d9c57319d506b668593e0830b1f24145405f8032077c2b98063078e0d7402f8e1b026a509a02fc063078e017c60781850af230e20c2c063078e15cc3418c3e80bf017c2b98063078e0ef41e4838d055e06146458c55183a0f9412891a1043a244c47a82890102302c630801b0046470a0c2c05f00c60f241de83c70ae615bc0d981d30af20e340d681850d0626ec6338c4f116e46820e9c1b300c60f241e385730ade074c02f83bd003a0064157879b071a307c608868118421f1c128891710861c0c4eb8f930db21b843f882df18321aa430d9129046654b47f8863a8367018c1e483c700be0d741de8019055e0e346f4856503da086c2bc81b3183e304460083e504a24684041891311ea0a220d9c7a306aa1a0c0d941d395561de463841b3855e313c6028c5d05d20f94128808301ca23ca0d6c1ad0d06319a0d6c68318c9017e03183c700be15cc0d68579185106b66198683181904d61f982d90885017e03183c900be334403183c90ae635ec2bc8c9c80bf017c2b981b3026a35d40d685651ac506b62b9806306ba00641de8d370f8e074c6be87a505d216ac0ef801d071a088c11f81ad261908fe28787810f36244448b892113ae184c3fb86a90c71088e2a28d7d07d22a2c64f812703b2039448a85c3037a06320e9c1df071a15940f689f11ac6327c16c80e5024e) (ReplayFast.packedGroup 6 0x273c41f4af3896612845794c9f812e3c221dbc37303ca0edc16582b903f209744684c9d803e009c88a4c9b8dee0d5c0709208992f325c7d84c99a6f24d6264bc60b003e009c8f68fc7046e009c25484bf0902025c7418e811e12022c88d819901ce3db47058f8095170524262803b151532563c98638992728bc59083a116b9324627c807d0b364f2a647d19f28123102646c0e106ae48bc3db490d865a2432645cfbf1e9e340404c80091f15320e79a8f1b02963efa625c7230e2e43c2624cc49188e213c6254b8b80fe165c5c54c8180822e3a63cc4cd0e821b4a63bc24900e531ce17a80b1274d31c6023940698d713142c192f498d327947e08fbf1e36160c29692f498cf135c9ca4c658e523e4a508c4c525e9257e508895f02a6053c78e4c63985e489437d4979898a25e48194c618b324e9a62ec59b274d154692a855098ab43842ab901c985734d466182cd1a5d2d5e19b86572481187622a861c8c3f195c32c861f106a13dc38044b589be2d5a1b3c3670969302e6358f8a97eb02fc6204b7f86c20b6c4f841bf981606fc81f4879879221e41ac82d929e92dee04b806b009a3bc2508c95f1e1a05547a742d3a0f2429484a82d31fe5267e3c6863892cb3c4c0a88f8a92c72bd44288af086471de497887b7064648221aec24b008201cc8ac835d041d257e7a38c2b1f35226603f804f29cd21d61fa8d068a67284418f41018a1e04044af85328ceb0fcc16a84428c2f0fc421e43b3869602ec3c183b324c516a64b188bb01f915a643a87f68643038419041ed8f2236b43c78ddd0f1637dc3dc857b0ad2371c0f683b11aad15a63c88dad0af62fd43c78ddd017e1ee4173878d1bce1e2c6fb8569260a23e447f8899233625842d441ed8cea36343c88dad05ce1e346f38df70f022fd405f834b12ca23e447f8899233625840f685a98ac62fd43c08b7b16fe377c3d4850f01c2152c2a693930c2e13742c185d70b5246420f6d19b0f2236b41a582e70eb630cc6f685631bbe1ea44cf81ed08c6086c32b45698ad2070c62a856d1bb931568ef8dad06961e2419088b523a623ac1d18d568ad3037c0728bf50ad2377a33ad1df1b5a1eac1f983650fee1d7c3ad878f0f1a377433a8cf305aa08942218343049e445c0dc80dd03de1c0c5fa46759bce19d43318df3263a37b2629c4c3112531460e4831e8c270f3418c43fb81c21c0a098c13107f6184a627c2b907be107243fc78d10fd0566a01815911962452621c7a9064a25ac2a7418d824e0632467c8cf012131061a59412987f16ac8164c39818202f44f94c359e2e3d240a18f3098671e9c11081ec985f1bec1188700985705440a98f149853313432b845500693086883862b2169280601e869104d6280260fc2631ee5307601e92cc98373e143058c1981263d2260ad3b9044a3fb2608c03d13ed155e13d827f219d0ade15b8f7d0aae3da2607c58b213930066018c00945316140a68275145216ca25ac2250e7906b640893e1096a06b2327c4870c9e4ef25dcc23b177111be3d887af08dd303619683290369302e06089648d871b0c36584ba980b0ca419681d1026206c2601cc031a8e210c6a24c039096211c6bd4c019afe35244288d7c97d720440d64bd386b20d8410a4b93897e45da579cadd0da51ade348826b0d6d2bbe00f802700dd2bae56e83ee84b711f412d4ae78aee2d0256ec801101a29a2567c7330da516d649a9179126e266c0aa87ef0b6a126c3594aab8b061fa42d643198f2e0c62545c0a10b0a14b4896892f126a451c457917926690e0e6018383184927de31792cc84b71a44133825a831b0f9c4fb818d0b8624523e1c3f503691dfe1ef92f08c2f1dfc3e186170ea92a0e2408a009443160c4304a15889213044ce49d78982160c4ce49d58b3a04e24e9c1391c2127363e381d89317025c7fb497ba02e2bcc819494d86c204d22a0d11b053d03ce07981b4896b12d42a0925a9283446c0d84651899a459a239c48f2afe2342169c27b05a5017602e865108e5245e2608acf0a0d0a3e325827d051d244e2c184c921a61fa496a899891eb014c94548f380a6121c7f848f18d2209b457748ed8d3a1cd49f04241a67e022a02ad18700aa0b7ca4b824090c301dca9c45c185ce0f848a987368b7317042dc482390be4bb23bdc3530ef6070c97b91d911d51fde1b2923a8feb10fc9f583f102751fc68778f988ecf1dec28789848e930ffc87d473d87fe532a39bc783074e0c02381c30523b20c82377c3c728651a0643283c9087918ee3c893e886bf1e441af831a81d303a400c410181c20402309c3c5256517969db895d0da515ce13293108a2f1b644208711104225746f98e1f0cd619bc71387bd1a1d12e626d84d91e0d122e03d869709be2532212c63f224d0a261448ce88843108425c42898ebe0c9c14444218912108436c80870ece1dc43af848b0c7e0c9c304923b1315108621080891cc617c42124421884a17c47258e630d221aa4727848b211a1082212c4250973393c2458e471cc6392c04486910d5209ac21044258c1639b48888e631c820cd47278009066206d472b8e2f089201dc2728424891741647274425810e0bc417a85fd09121824a95813f1cf60ccc1988327066a2c148a68e4b1ce639a4740809f097a1a442c187e9028e54f21aac8210d750a2e6e792791bad))) (q (ReplayFast.packedGroup 6 0x2b6202fc6750536290c02f8d110e66226a66bcac90cbe2afa44dcb5f1a26305444d8cd715ca197c5784d11948619d414d805f010e325c01384a90e9a344432f8d1516b249cc8c386f3243a2fa4197884717c62b746918ac89a2b290c68a4d1194861d3464b8bbb1a222d3468ac361049e02349394d11810e21444258bbf17861eb455f8add1a4533c625984a916fe0d8409a8704855b33c41568b6a99e31984678405f948619d414d8c9706d2093c68887330c1612245af805f1a2a104c5a686611681345622890930c964262688c369243a3452546cb650cc22e1a4a6cb0b170e280c5ce81018696040233ac29b010e290c019801f07de084c33a894d1532197c55087ab23be471c56e8a8d06ca07dc5488cf5874642c24a6c6630cda2eec8ef91c716160d940f88b4d057e42ba33acabf0cc62a2214dc6451486325c01384a90d8a19d46848ceb05362a8c55088430cd62a94549850b1a3a1d3214dc087003e009c25482c11d6e2d7c3999273230e023414d94f8820302fc080467599ea346c39994210d8a290c01384a91a221bcc7c28027095219d45649371058a022c5ac81d7129919d601384a9049634845669371058a022c5ae81d70ce9348664b80270952210c4288b6326e2083433a4cf59486346c39994210d8a191464b84b3095233d4690870524d63004691cf951f0a09bc7af4d21804e12a468ec6f31a2133d622a863f0f3650f45218d1b0e661b143228cf50de6290c68ac027095234468c3927299eb12cc01384a90e0a226c112921d05360d841e8838b286a2512673cb7716f2210c5c04cd784fa315265cc96315b52d7e22890e10c96436a521c02709522d7c65c87070e8233d46888cb919ae1b14228845516be194c5218c971a12339c6728ceb1a2a19b468e4ce599ca2a8a68ecbe307562d6268dc4511f4a192c7d74ce78e821c1c01384a905b2339a68ac45121e6192c87b4d1388a2433432590ce9a2332e466b86c508a211545af86531a22325ca1082db19c5344600f802715363424686cbc90d062ca45b74d0988aa00cc00f86d70f1a18fa66bc45108aa2d7c3298cb919ae2ecc383802709520fbc68482d7248e461c5e4867719d134265608bb30066007c54d821303e63d7a66bccb916be290c66b8033249933c632f8b7699af33c455f8cd71f2933c6383866119e132e615484210966128436884b30942325c5af86d3107e341c5218453274e336c65c4d0788a211543298ecd1dae192c3888bc4997320fc65c8d018066007c8ef9421041d32e625984a1192e2d7c36987d108a211543298ccd1a0233246818cb90cca2fa265cc84919722cd416a8cfd15e1340e5e48849179932e64248cb89a03325c5af8ccd0966128436987d108a211543298bd1178a2f7c598884b16aa33f457682d519f133f612886e1219d33ee5e88bc519f319b454f4cf795da2bc44278af496bf2d7c25484b30e6a4d543ddd1df18f233cc1b487bb09421154229944d0c7e473a679c4b30942471c91d878d0d9931e6193875f24752d7e25484b30e6a4d5452184a118f2191437f8b5f0df648b467b86690cca19745dd8aa1166a46bc9f78ac919e62d6267bc4a90e6a31e43228a4309661bec9168b5f0dfe4d542508bd11662197c3368bb7153e46bc9f78ac516aa33ce66d83911d8d31e625484b30e6a4d54521845508a233cc67b8bc5062e195c5048333185e31e45db4cf799e6290c1548421095212cc39a935508aa114467c83170cae28246178cf7177631e666d8c7899f312a4259873526aa128437d93ef19b6448a67bcc97109e19fc54c8cdb154533ce64b8a430552108467987291f4d33ce25484b30e6a4d54250845508a22f1418b8657141230bc5db93ef19b712cc2508455005a12a42fb87cb2415290e64b84b30952336c5218ed70e6a4d52521c4511d9a1eb43d583410f5e12c425480310c962f245e68843109620845e58b511da210bc1e083cb2876290a66dc0270952336c38387410e6a33cc67ac2d719cf461c6738ce899c7338c5e54cf3803e009c8f48cdb0e6a1c1c678c00919d133ae5648ac10cda2a22674c4511df63e947b98faf24ae1a5c143864b0969339e2288fa508fe3e9a672ca9110a22a82671cbc910a22d42670cbe30cda2a8a66fd267167d33765a08b7710a22de266dc2a908422bca66cc7cb1991335e7af82691ee5331e6638bd717a221445aa4cd5949629144278a4899a31f2c6648bdf10962f42666cad1158a21245644cc99992213442a8be89997212457d4cc996c621245ac4cc7998e2d744278b58998f21544298be29987330c4278853149207745ac4cc394962f8c0ee885516b932c641f87cb274d325e6588c9709123ec401384a92a9a29dc222940524662afa567c4b309422b745674c97803e325c6588e831d02012c6cb4cc186c219d265fc01f004e01b265dc665197319a45504cb78af2282a659c2290cb532c664b8fc7195f32ac78480091f2602647ab4cab812a3d5a654c79d0639329e580839b1641328e5db8a990cfe2eea650c0971de132764f68a1f01762ab264bcfb1283212fc64e8c971f26007c01391ed04923db4a6f8ca11fb228047c04ca1992e3e4ca0c84511f7a24bc49d8ca31fb61cd46504ca385e6328a650cc971f263284651c0091e113286497893b08a23ef47419419192e10847c982f31fb6) (q (ReplayFast.packedGroup 6 0x1f441e74d6385ee35545248cdb03a628bc02f8c9708aa114c3ef88471a0a293c1e98fad22021fa43c79049017e28da6b0cd550af629226aac1d3145e325c01384a910a2212c42a8a4b149e2914980913d0122288c6aa8a1a9abf07140418ef09aab020c77d4cdb83a628bc64b84b108aa114c01384a90062357c66d8a49109621545278a450f5a4c0489e87cb010e024451181391436200c53484930f2e28ac513838f1aa9336e0e98a2f1abe1e2c3d58455003e114c01885bd0af6034c51b89e70c0217f471d880314d218ec3e88a2719b628aa6afcc970962128452585c910a215b45244d5b97a22f7c4218bd69ab33a444014137826e3eb26aac083202535361e4917a9a97007c013806a9a8f12cc2548d3787e6557a68ec1f7216d34563558abe99f32b244278ac499d7049c0dd8f2690ff037c38141d380be21fc0e98ceb085e182c3a74ceb90fe017c0e98ceb1f0a1d3c0438f491cb2007c049804b1df533ae7d68033003e0b6c68e821300ce491455f41d390fe017c64b84b108aa114c0188cf903a60f041e5813d1a6e2b145228e571f5a3cc440181371f5210bc0a38f4883a734dc259887f159e017c64b8455004e12a42288bd717a233ac68a88430c7234740458bdf0eb20c5c8d783f703a5345664b8acf00be11545eb8bd119d6210c31c8bdf0eb2345269dc5e1143134de02f8c970e3a3eb2675cceb158934ce6988c35819e180461a4d31803e00c4691c0d10ade0362675cbd719d62eda690c4a109525052675c6b11f592b3e00f80270af615dc036487f80be325c019801f159e3eb46908e15151233ac8ef836510fe471c36b81f3159a1fac8584ceb959e017c70a8d21159233ac6918ad119e711542288cf29a47017c5678d211c2a2a2464b845510862b3433c8c95157d348622a8451062e226c16d8746959f017c64b84a108aa12a42288d231a42143456783170aee3854697cac90cca2b02567cc9700be348c690801f004e1c74388910b159e182c9c7806a9a47017c70a8ac49a431c74394910299472edc3588bd6941328246514d1d88aa00cc00f84450c720c3c1074cfb88aa114419583610cae33ea68ac5e118b5083601384a90419343606f83b29a0f2e445c6884917311bc622a84510de22f922d3c12720d507ce2d381f103e62c2a67ec3fd2425336e1c780bf208531562b58b8c831f02040c74aeb97d2211c5f14a43992e2144423901b17d121e664b8b5d16b2210c80d8b628aaf315443c8557050e430243cd00504fa402233acadb05a22bb2159ca0f10a227e20f6c7dd274e2baa080c4012431017e521845508a2017c33a810103da1b1466d82b310f219e433b8cf596de0c5c5494cdb88aa00cc00f845117922eec5648653062e1bc4550821315e207cc15590ae90f319d40f686c5010e017c52184b309421154019801f005a12a422882b30cf221e43d687cb0bee2b748fd821719b633ce376865299b7348c56048798d8a021c64b89f110961eec66d8a9b10f2142c56c874c90f30d84019801f10f2085c90e4cdb88aa11443d7865715ba2d5e195918a93e311542288bcd062e2a923ddc45508a22d4418b8a9085671b140438c9708aa11445d987af0ca6195c3768add06560cdc5e1843d10962d320f6c67508a21154521805f020207b415986530dda195c11b8c9713e22f8c5f488470f762d624f8c45108aa017c33a810103da0acc3298657066e0cac37687af046e021c64b801f0d06339c2bc907a8f770cdc195801f004e1eea159c237003e009c68641ed820219d402f8a43192e009c25481ed1792338c5e58a9b10860d845e689f103ae022c305927283db115422881ed0ca507d622a845117660c5c54c41ed88aa114418b86ed15422a8c4218aa4820319d4521845508a2040432983170cae4c7437691e106560cdc8e3923b03da07d4159844295cf030478b42b3803e11542288317004e47b20faca91169a19ec57341eda3be007c0198215192e2d5c0f68bbf15ea0acc85781f5162d07b664b8847178615dc33d81ec96af2a8c4238aa48203477c3d58675010e017c019801f161a040436292470f162b741098ac1153615a40f88cf516a104068ef805f161a2f2c3c1857b0ada158c5038b8902022e7a41fcbc90ce22eca33acc970cea1cac41f4acf89661154254845116ad20fe5218f848ceb017c5218455003e009c2288bc5062e195c195833719e6282433a8b550f77110c0ef806a80bf017c3dd8d15107e325c02f8cf90f76345465d8645148612cc2548cdb0e561ca43328eb516be43745ac924106c22b3c21e4cdb992e017c67c87bb1a2a32ec3548bb717a22d543358b7319fa336c04484891d9d33f625984a10da533e625984a926aa341a66dcac50f2612cc254845115ba29a466d926b0fa2318c5ef8aed19fa2cc265dccbb19f22f4268accf319620d945aa866915211eee02f8d150f561eea68dc57716e5345602f8675107f197c32e8bd08ceb101c5218c970cea20fa658c36919e520fe2298bd1198e2eec3958cc91d6a3adc6584675880e1aa464b84530f6621544258cc7176e2f7c3d687cb107e4e9c19880891d9e17c441d429b8f5a1f2c534405f853619d41f7924700be344c66b8a43058a3e12689cb591a23197c5a6405f853619d41f7805f0066007c10b86450792226c68d4737868e1cda44dd26b1fca) (ReplayFast.packedGroup 6 0x169c66d80ce8b4f074c2d3879f16022d6464b8b6310862d740338141003e00c42de80d915cd1e7e64b81d30b4e2d645b1884316ba334468045a7992e074c664803100ce050425882b1027a017c0138aeb0f3e212c59e8bdf010e1fac4a685a7150a17a42fe86010e9e1d144e881ae929b1154229880327161ebc5e1865f17991fae3f58cdb101d1fae0188067028212c4158813d19a2033a3cfcc9715d6074c664803100ce050425882b1027a017c59a8bd10726021c288852f06f61e7c067437b8282114c1bd87951a62150a297c0670282115400f845300621fac2de8803162a03645c880c11d251446033814100be007c01888190fd616f458a80d91722030482142b180ce05040e9805f192e007c0188d6519920ac457587d1129a4e1406c880f17222c545e880c1074a14bc4b190428563325c0e98d651992019c0a0805f003e00c45ac8b5516c6210c5ae87d1129a4e1458080d9168a2b9c060925305622d342888ab49acb019c0a08d1d19f9358e59081410962128409381d920da24542e488cb02b606ec6acc56f13f134762588031027a34ec09c4aeb95d621444258bec9a0300c403381410962017c4a6813d1869334602f894d00ce074c64b8cd110320c34680858d10962ad2668c031028212c409e801f1a3a16f40698d59061a33426accf9502223d240a28f309a3b0bbc3cb829b10962cf41c98f951a030bbc3cb829b061a16345684cdb80ce05046984ae783a6019c2de8ae7168933660438ed316aa1c94210480f992e114c425885520c2019c02f880f10323c5c5448c21948e019c0a084b10062033c09e90511431203e0338c97101e3084821840f074a0e4c81a8b1d15fa17bc50c4c21828212c40188a89227a04e42498c210b4e2bf40608b268b4f0e4c2d34c2194b60304535480f8962050422a84530062203c4b18a890f5a44f488088030272021c74d8a79024e2cc2544cb9901822c724b1c45508a63a4c6ac47eb80ce074c5ac85bd1722017c22a845305de253459a83930fd6258c50780bd1d26200c82149638f2e0bbc22a845324b23964401494d8f2e1f441e188148fd72cd41c98f950f3f0c344a6437b8282007c01880d906f514be5c8805f00ce0504019801f0062204c929879717762c5406c80c1042e2b24288c1f720710dee0a084b1006204f4067413781824122033ca890f3e14bc0f7851100ce336c0e9805f192e115461086390eb21e4c6638fad026e2c545f18aeb0fd61f8439b928f11f2258c45b8ac906f62cd491683fd02ce0e2a09bc05f192e308422a86390f2614442978851026d3086297801f151200cc10b4aad88aa493a544ca891a3a14ba544c05f192e1e7c66d80670a2217147d6852f041204dc4288cd91775267e22a899e8f3f2ab4297c06719b614bc3cf93e702de0d7a3cfc51100ce336c02f8c970f3e21442e28a888f3f019c66d85c50f3d25362c68ac88f3f325c02f85111f5a2f8c66c8c208a5f017c4a68acf0a5e3eb43cf8be319b31ac4564479f959e2534312852f19b6019c64b85110b7e1e7c0e9845508a621444258b1717da440459c838f07a242c40fb8acc98a731e4401494d80ce336c2e2894c984311145df885117752536288806719b6325c6108bbf161621443c18bbb0b7e158c2bd894c9843017c222451180be144422281d3184114460e9851118432d3402f852f16ba3eb43588ab485632d3422a8033003e114410a8317056114be03385c519b51446033805f08aa308464a81d300be325c22a8511133e331a288c1d303de017c64b8b5d1f5a1f943f587070b4a115431c91930f361e345a28b0116b2210ca088b6311fe33cc4b085e90bfa2d442978f9d1f3219ac288850f18a5308666d806702ce074c02f845518423364187863899b32d7464b8033003e0f44107942116b2210c67e8b62984311549c5406799b6074c02f8c970066007c0338c2116ba20641e68d01041e085c3c991fd2842204c66c8b549a03074c02f8cd18b1a2ad2610c1d300be325c6688445169a30843f48fac99a32ab464b805f0fbe074c6638b5910862d8c6798b510cda19ac6728b410492142c3a74aada3be00cc00f8d01042d019e0338c9700be3eb43f48fa88ef7007c01391b683e71634562406799b6074c02f8c970066007c03381f310320f343bd82170f2647f466888128ef7017c40c83cd071a325c01384a90b1a2b24556884b10aa2b44562913d261e4c0452980910f2a2aa455c877b13da076c6af41f383e604de02f8acd1a3a092409b4d6188021bcc6aac2d72431347602f84550066007c109924f041d2a262c68acc8f0f03ac2f081b48daf009c254808b230e1bcc80d46b981f2352a033c033003e019c68091df042d019e03381f3959a017c2c6406799b6017c64b8033003e20643c588130fa20f3436b821700ce07cc2c68abe83e70f34019801f0f161b5c10b81f30b1a2ab20f9c84d079a00cc00f878b0dae085c1c683470f0e3eb42c68ac5156221c454481f3216a42b418084c90d2223e435c88b713324c348bc934680cf336c02f8819079a00cc00f878b0dae085c40987cb15a22c740338bc30d5a347236bc4550c71019e3c5805f10261f2c5688033003e2f7c7d688710dae019a66dcd551492336c8ef8a2699b735545248cdb03a6017c00f803105ee35844f380d11ac6292c40c878b1026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193450c8b3905d20f748e64137875a032c5df805f0aee2de422b856d1729032e0ac81370196017c2b683ad06f615dc37881f70ac61004379928f203620f43ac87bf0fae172c2bd87bd07660acc1f08411152a2e244fe8b83069e2c9a208c45715322ecc5018b9d16560d3e1a7821f01c211941748c4287672a4c5b28b6b13f62d9c5918b6f069e087c3c080e10f52143c17483dd0c290dee1d68c9710a6017c1bd8d1a82b304dc065805f02b215b41d984110aee0eb40fb4411992e214c02f901b0aee0eb42088b7315262dac376866316dd10461bd86ed0822115c54c866f176510465468b888767017ca10857703ee0ac43ac87bc83ef2e045e184571731056609b80cb080e017c22a84510aee05641d583ad07de15b41d991df062e15ec20886b11f3e0f440fb84570b0e2e642f88a1883ef2b7c5338b6f160627ec3d38221068e07dc06f85c088232e1c5728a7117662c2c50183df0f4e08841738347260a037c8a943b3826e1dec06543ada84234220acc137143e04dc065857702b2009c00f818f00de009c254809100be50842b682b31abe2b9422b8ae0856729c422b8a6a831f009c254809115be357c5334159826e032c2bb8027003e2892075c45508a233d2065cc9710a2101c01384a91492331c57580eb14fa032c59a87d7251e02442038cb915d60ff43eb922d0716057c6af40cb81d6325c5758407198e21441ca81590566076c0c78411069e0d1c6728b1501964fb45dd83ef159235843588cb904a241f20c7cc9707660ba453e83ad031e2b221e9c08b0541063e64b8aeb2802177c5d380e5080e114422a913319c6063c1f08cc71ac2339410f82bf1156249c0e28414875b076c53e8407004e12a41d643b383b629f45758407198e009c25486f3075b32e40488d5e82b30ba42038c9710a22bac0c780eb14fa0f84663835101be056445581c783861bb43798ce3044232e20e1c21b192e331c22a84510cb6338c110821f197233942008d54831f325c663845508a21e9c3d48ce3174e1bb432d85df066e20f20accc9710a203ac53e80df03860d441ca83e115d6101c66388cd124e105415481590de6500415085cb031d056620382b9197103ae64b8aeb080e331c4288451080607445218d3b0bc203d497e86f3166a2e9c6718bcf1972360c1748395044203ac507835101c222ac4889403024a1b5c0d740eb992e101c6638aeb0bc2100c07586d7036904de09b8141003e00c40ac81c723be505a0e3c159016a0eb464b8851080e11542298cc715d633cc67187a70a7e15bc2af9101141e2e9c59a8351038e038417483dd01fe22cc45b91cd139a088453e8cb90de6290a158c403157905660a08c9710a2101c25884a1003e00c42e480d901a6477c6638aeb172233cc2d58ce308a215e42b28cdd174e11947da41378282325c42884b1094204dc15881590b922e440e9c5ab1e39056664b885102b2074c2af8b150ade2e9c50781c701c20eca1bdcbb708ae2e32158c13723be15b402f84510aee0ac423e8f1885630eb45818b650af60d1ca09856313f623fc5b381c711720c8209bc13723be325c428840700be05640e98b91017a0acc158879b1776115c2bc8cdc85632bac0a0840708aa114c88083d524b1074e229879d0a8505660a08c97080e12c425084510b9218042fe856f0ad6283c66e81c7245104de64b81370ada15ec033413790a2101c58a80bb01820acc2b78b9080cf30e458380bb13f9017e64b805f00ce05040ac813705620dec1e9852f1f5a074c5f687e9209215b454441d380be056464b83d303a6267c033814106f614bc1588847162e2efc1a383a50b4e284c0e380bb0ffa23fc46580cf024a055a2d3c57b02b1074e033814102b20f4c1bd852f0562074c02f8c9716ba2c047d687e9209202ec06089f90aea2d121e9c3d302b21eac22a845318a605643c5837b00ce050402f84b1006220543e8813d0a233c5c7ca81491e610f4e0ac878b06f6019c0a0805f096612842548819102629ec067437b8562336a09bc15923be05640338141003e00c409b941701b104de0e9851106f62c045ae815900ce050402f8c9708aa114c2978d0507a644043c78b450b5604da288c15900be1e2c3e5829b10260cc42f4882286f7019c0a0801f056200c40ac837b0aea036425084b10b923474067437b86f6019c0a081590562007c01880d10a5e017c2888fac8a5f12c4250856d0b91144603383ad184224721bdc06702820ac400f803101a2074c5098b17038e02ec1d29043206a0f4c50c90510bde033a158d1df02b3019c0a081d300be325c2588031056204f42d387e10f3e2cd417483dd07260dec6638be31f5a33cc3f48ce30f4e30d405a86d7039205640938a7d0806406c2f09381036e1bcc15980dd19720d4411082b90c850dee3f0806705621e7c59a83930b4e00c40a084b1027a144489e8a7d024e3a6c14d852f0f2e0dea3cfc7e10b4e1fac3cf880f05de25363cb829a8fd71f8464b88510b4e00c4033814109620ac409e81d300be331c6798ce30cbe2efc5568d328fc3169c0188067028212c4158813d03a6017c64b84550fd6331c5ae8c931f5a33cc3f087e919c6358c53184030bc220ec3ac86391a251fae0e98b590b4e017c64b8cd905361e4c5a686790cbe1eea3cfccd119b5169e0188067028212c4158813d0f3e) (ReplayFast.packedGroup 6 0x2d8c03182a90f4606e453180df07ce062c0e183e701be0ba41ab87a3064a22e4081418b998e1b6437986ed1972338c04186bc82b70074065818b16c503d604880cb003a2d8c0dc81d503b6347467e815a80c70074065806316c603d40c5c5f5143103d664b80910196018c00e8b63198e1e8c0dc845116420ba40c5887901ea075437986ed169227e465c8ce301c20d5c1f282211205062e0658063164202440dc8a6302b6076c0c589f882070d5c081418b81be0d5c3d191e301be0f9c174801d01962d8c64b8cc7239a070c37986ed197230cc671415b8196298c59087c7145e324c0ec812712222454465815b0b562d146ac83e705d200740658b63192e331c0e38d2680c70244031818b0f46007464b81d703ba077c50d8a4f19aa28ac4f383e7043a07c4174835701be1b643768a231482020c110828d055e287a0c5c01d096200c40eb81dd027201945274063812200740c581df0556075c10682a5192e213c0dc834500c62a121a2c1df0282007c01882ab01a208340f88a191622282c2fc80bb27ad018e5688a17076a0d5c06f806285570fc41ac83bd0879018e50b806316390a960a08031096204e41f8838b0fae2b445428afb01060a920c5cc970122213c00e818b16622cf40eb820d14be07c456b808315620a961578ef6843b460c2fc874c83e30fdc10681df003e009c37982a5044a01aa0c6c12701063bba0c5c3a105d202443d181b9003a009c0c68ad103ae077c1fb8a5313da0f9c09389cd06ae037c48889151156170c10d818b128a020c554418d80620504258813d192e0244427801d004e07c415583f7043a063457683d703ae2d5c4a242ab803e07c40138afb03be08348d7806a843b007c0f880270556077c106821d024e3bbc04b8f350a1601b2155cf2d024e08760eb820d23ca295a0c6c35905de007c0f88d5b15da077c10687ad235e41ea048c01d019612cc2508b5917d20fdc0488359031a10f456483bd166a08745e886d30d5e0b247c7421d804e07c457886f30d1a50020f8c2af04a23dba0c6c0cb16b207740658b59085e00745f48a4903ae347453e8493166a049c1d08f2e81232c54065818d16b101961fb921280c702ec048401d8196325c40f8acf06f6356c031884316b2007458a8065031b06e40eb81df03ba29f45078d0d149102468ee941280cb325c4218b15031a0244032418d8f060aa416c82db15922bc455083b1043a0d240f888db060102461f88b150066007c018844108860efc1b0836315922924550820f141e03440f880bb1e1d019664b8843166a01944868b1507360fa43c182e70f821e9422984511592063457883f30de204d45e4832b068a0d841b18091053e2a8450788f90db2087c4df8829239a172c070855d174d063664b884315922cd40328b1507360fa43c187c109621154018845123420944488890f11fa2774048844307ea29f409f818d062e33c45e486e120fe20a40bf9062831b2b2458a8033003e2a8410782ab140902461a28361060207c45504065962a00cc00f82d905b62b241078af1154207c41288f58803b2b3c0658c9700c6210c5ac881f06f6356c0438033003e01940388b3501220f1c8a488fb003a0b6c3cd8ac907de084c1cf409186b2019409a8071192e210c59a8af1096200c4524813d1592094401384a9230e50ac2fe921080e30d641f883bd087d019664b8843096200c40dc81d703be077453e8139141e292406f8065166a0fc41de919680cb1f041d081d9024e063448a85d111962e9c0ad85ab0abe2e42031cacf019612c4250801f00622d745f18063046a2e54032857914260d5c03881b903ae077454081390b92292c06980df017a384407f838d077a22cc59c88b70f920762038cc97159e207c1bd8d5b00ca142c0658b5d00c60d6401384a9026a2bd403891490dde0fc40488b3920ce2b32038c071192e2b3c40f837b1ab6032c5ae806306b204d4032850b046a12c42508027095200c42e486110ac2179c1fa93eb077a461c8974071992e2b3c40f837b1ab6032c5ae806306b201942bc8087003e0ce41a0890d05b641ea032c235172a032c5ae806306b2325c567881f06f6356c043805f08aa00b4013803119ce115c5df879b003a452403881df003210fc1a0863f077a0192038c01f004e00c406993ed00e1007625984b106760fc400e406380c62e5411ac56b03db007c013856f00d9018e1ee8b1701962d7464b8acf103e0dec6ad81ed046a018a0f6c3dd17962b3c670406381962d7464b8acf103e0dec6ad8087096612c4229836105b6093c0f7841100c6110c220833b07e207b2208c1b903ae077c540887f142508d625984a906560cdc11a82db044a110c382860b0e9908d619b832b0066007c013823505b20c5403543dd959e2f8c22a801f004e114418b8aa30d062ca45bc437b909221145f143058ada0bbc3d584b30962007c018857b0f2229a43ee83f1077a4524069863a82b30b9c317862726c60c1209bc3ad0aee2d3422b8b408197017c64b80cb103e211c57585770ada0eb45bc8b9508ae2efa065c407026e032c0ac837b15dd0ece663821f043a338c3788cb886f72f8c64b8cdd08aa114418b834f8cd6338a0acc0cb026e2f8c1a987a3192e101c6638bed19e615e42b0856b19c6284c5d58b9501c2143c0e581031166466c2a6854b0b96)) (q (ReplayFast.packedGroup 6 0x7ca20ac3e7049212cc25084150cca197424583dd0d9a0fac7d6448b89661284232c41b177510561f3845108aa0c5c12484b30942105420fc83f08371b4c222441587ce114422a8317049208dc208857707dd1046333867d0ce62f241ee81f487df2dbc332865d16ee0f745b543eb87d62b3468a8ac487d7328c35786ad177d0fa636e8bcc872b0e9c1ca8afc87cf007c0138b7087cb3e543f78fa887bb1e3422a863e878f107c99543bd88024f321dac86b0dad0ece3978c4a875b002460a43a184ca51e21cfc4c915550e6e2408a0086f71324478434f87ee1a021a5c44b09150c561b183148693014c31e434589924a42192c3ab154d056e426815a860b13cc32742e986ca30b2158c4c7135d0aae43d93a485471e2c2b4405d89e60172146c3f70545018e3ef8062843b0bbc744421b871a5622100c4c5214107662c9943883a701ec62241cd898607320e3c03d21a1070e262932c8377015c53f415b8e0e374a0acc7130d0d04de24089b4826b138c2c441158992546a081c115103503e6137820081bf41644e740bb88aa114418b4071827a1fe2031c0f90af204dc06f8063003a00cc00f803102b2056c50b810308822b4409a83f100e20efc2218b1d149e03441b080bb03762a941079030826b007403180df02b2056c50b813701f2142c0818441071a05ec02f84b100622cf409f83e719d6293c1e38b1d038e0fcc09a81c30656023c14e41c795a2285c57d8251191e15ac05f8b9882b304dc06f8063003e009c0ac80f9026e142c06f801d150a040c1fa92010387007406f806308860d84552832b159e2fa425984a108a21b54912866d1799056e09b80df00c6007c013815996fe01aa09bc0f9159e037c031801d192e009c09b83f702b6213c0e18159162201c48a48b3119aa34742bc8a0b19d629e480d85e113a24eb20acc15b01f2325c4278cb702b603e464b801d159e04dc2b0884f1746070c3d6805f0552108406f806307ee074c21f8af3071a1de43d1845501c2071c47c88ff233625842b58b8d0a1e02fc2a585310b961f8c62d81590eb218e45db41d382b6325c567884f19f6037a0e3cbf518a9070e64b884f01be0074567813707ee018c67d844282b712cc25086d3004e056c2549187159e325c67b8bd1003a04dc06f84b308aa114438e87111e0a3f5c04186ff14fa195c2f0833d0835056e5678c97003a04dc06f845508a244cc5e4815b05aa32ea0adcacf01be325c00e813707ee018c221845108aa44cc5e48361197503e656780f902b62f445bb805f192e12cc25084a908a2143467c86d30d5e161a0adc0f9192e213c5b9805f094212a4228850d294104de5f4884f17bd03e656780df00c6007464b845508a22bbc5bf831717d2339c3358bcc81bf037c06580f58ada2d1409b805e81bf032c5ac8c9700c600745b180f516021e0c663834d01f22864590839b02b6037c66e418b830e3c9a0adc50b0ac218445a485a50af215ac4fc8b45017e23ac9c9896111fd03e60658c9716b203d4580834d0f060b9c00e8b630b96177c2f08b4914c603940ad8b210f8e0e6c07c89f9031633740e3854b0385071e0658b59069a259c8e988eb038715ac5a2418b81962d64173834d02b62c8407287a3192e062c4b6939f076619ac3dd418b81ca017c23e854e82b703940658b590f46325c663801d16c6115422987d7220249dc94786ed1972338c1f58221064a25ac32f854b169a1e645a240f9819600745b18c9716b2177c5a485e114c603942e580f516020d343d18cc705ce15bc5a2854b12ce25b43b3939f19e6192467140f5a3be032c64b8cc7003a2d8c07a879b19e6344c67140f58f5a0bbc5348cc716b233cc6718d13287a08243368ce481bf33cc1a74091875a2d3402f8575168a115c2be8b4080c7032c04880630ac62d2407a856d168a076c4fc850f0f0206e464b91df16020d2c19080bf116a037c8e987ed11d503d604880cb00c615b45a287810ac62d240dc8a2f0b5615ec5178b450a1e27e405e80df8b5214c2048c063003a12c4250801f006215b40ee81df0b92034c04880f501be1db42fa8fe081eb12842b684b10b9200741828b99149e2c742d580c11e39037e211838d03ba00c42b681df0962075c09c83650f56009c2b180f70686086c90980f523be037a07ac0310ada007c06989f5164e28ac05e81d281bf00c400f80d3096204e406f8a5b13e6289c5838127017a30fa06fc2e90062007c06980f900ce3c742d589fd14d62e0c1a580df18820f9c07a40f985d228dc50d89e714760f9c1a580df17ea03d63d4915281230774018801f03be034c25881d702721eac0138e11149e0fdc4988563055203dc210913480cb384450f4063803a024403180f501f210bc64b884f096200c40eb81dd03be04e44f38a0b142e0b6403289ed13de23744fa40f9992e018c07a82a90842024442781d701f2062c0ad80df14f103e6018802701f2109c21a801f0436070c6ad87ad068603dc2b0902e8207007c013810283870b6c35c418b81220d5c03180f5085e325c42787a303ae056c6ad8a7903ba34742498cd51662049c17487c707420f9ca58415b804e018c07a80f9003e040e16d806a81eb018c64b8091003a032c22a8cc716c603d443c82b10dda1cd43ac8ce30c72344207ac0cb0122325c07a89f902b62c841748357003a) (q (ReplayFast.packedGroup 6 0x9f480341f184fe0c7a080c6dd1f2102ee22a8451196501a60758069003a2d54031823710ce1eec3328b5880d307c400e81d5020203ac03180910c1212a4013918708a20b4c03480bb2016025487140bb87ba025423e90dc80d30b4c0e584a9004e461c2598069201a02ec37f90ed063f0a1c86140698952009c8c384b3012a02ec37f9011063e01a45b986dd16dd0c7e50586dd140d0b4e2548027230e12cc22a84511de241d4143908b054b0c5c37f41f1803a075408084a9004e461c048845115b60a9484281c5063e07c2152cadb003a075408080eb01220b4c15281c5063f178452b42d38952009c8c381f1054b420c0318609210e11ec56f806910ce107c57841f1839607144f793f914ad075633a82b9057a2d52080c48b01d712a4013918715ea03ac065860d16ba032c420801d17ae0af404884511abe2a040808609210e14145bc856110ce17840348bab17c606d450980e10ce20cf40ea8bbf244a2f2a080c1cb0f0e284a075c86f06c22bd400e8bd7057a12a40139187012212cc2508c97088603ac5f180bb28421bfc5e586cd107a0ecc36e85f921d903ae64b8af517ae0af440f87b303ba075c6618d1d15020a940418b39024e3f9a00ec0eb05a60c8c07582d3063e2eac00e857717c6115422883171796024407081f101962d7442081d515ea1bcc07081d502022bd20eac1cb06ae1e9c11082b9189e45444938753241a07520f8c01d01d602444368b7f076a07740eb81f10bea292c68e8a8115ea28640c68b38803b03ac18f8bab05a60eac00e857717c500765ae8bed003a21041a9856b0af22e5450986f701c2072c90443ab81d62fb4441801c864701a4509431f8ac20b4e07582ad96f2115422883171796007c013806d0af619ac5f140eb80c6182407541d586ae1eda0dbc027095246fc0db8225230d03ae22880eb00d21044169806308aa0c5c048887d0ac215ac0ea831f055a2d2218fc7c100c6210422a8451062e0f8c0e581c5140e283c4f583530ef21edc4dd89bf077a4c1c4f786d9044a2f1a156c063108208dc3dd8b5913f22d143bc8c8d016a02fc58093ed1a250756031884103aa0ab45ac89f919362d12156c2ad00c621045c889fd06a60fba156c3e3055a283c97883ab13d90ab628783e300c621041a880e1104e22cc45d89bf2336271c983854d0dee192c5e441d580c621044ff8ba716920d4419183ab157503ae208806308aa114418b8237012212c400f8027006203ac197833f0f56093c03682ad04120e140ea8a610c0e076c1ec89d307d90906120918681d7021c22a8451062e0b4c20882370122009c254841501d60c7c36c86e115be32fc1b383d2863f007c013806d05a61044048808708aa114418b841516820f8c0318841260e207c25984a908ca0c7c3828f90863f277c8fb80631082021c1b38a67038a0c7c1d58ab688cb0b1455b4415803e009c036846508fa11fc20a90dd023e2d4484a81c5057229d41b38ae888cb007c013845100da528422890ff21b6026408f9092882b007c013806d08fa11fc32590dd220a047c48d909501264062156c2ad03ea2dbc33b8bc887db2924520866b14650ef637083ec85a7018c441806305a621ac11b8b6313e2072c50b887d17d219ac0348b8085a70ef4031845508a20c5c048846516c610541698f450917183403142d388a2021c11b89f1044a122c23c860d1de2025c84d864b214e1cc4169448b803e009c5c0806d096612c422a84530cc219ac5e18be90f1a1eac3ba926707f21f7220ac23713e212cc00f802709522bec38282b909162e040368b5f09021052245cafb00c621040348a1706a2107c6278be9124e159c8f38827175d11964358062883f018c42083530ef21edc4e391f7189e27bc19183ab1551105608f9086877b018c1de823710d627c45c0887d0cd62fa21dec091082212a40139187044a0ef4034806310822d8c50b81cb06a221f42b08be9175e0fbe3bc83ee8823220c03143ef81c227121efc54105410f76804847b20190e9e2a0918681230f9c12480908197032c0318b5c83e7018c00e8bec8123007c1f381f305ae12a4013918705b611542288317074e01b404883dd088a1cfc3a08c9700be528466e43dd812212cc25086d5055a0f7c6718c96812312cc25083dd0daa0f7c065809087bf11443a1924516d636cc55f43a780d215dc16b82db08aa114418b83a707be2d745f180cb0cbe1cfc2228bbe87bf11e416b82db0e0e018c39c873f088a33a46898cd7075648cc5dd8a0315ca072c3bf43a797962f245038b5115d22b041ef81cb07564bc20f9c3e70966128422a8451062e10540f98249083e12cc25086650cba11920f9c3e7049212cc25083e708361b340f9845108aa0c5c01384a907d60e9c16a91870dfe3f5c7be92331e0a0a1c57243a787ce106c0f984150966128436683eb003e114422a8317046e10441f7857d0ae20aa40189233177e280c5a683a703964f9c1af8a2d1ea50e9e031884114062e1c5a68b0b0f02072c1a883a6882b07cc1f384b3094210545e8841b0d9a2edc314862f04923da220dc4b3094211543c6941a882b114422a83e7062e2f1425984a10cbe2edc124841a83e7114422a83e7062e12cc2508249082a2f140f98bd10cbe106c5db41f387ce105412483dd03e50e9e1d380bf0a6507ce25984a10d9a) (ReplayFast.packedGroup 6 0x406913887b003e00c48a48d4d03be034a075c45508a603ac50487af01221e4c8de409188aa11440488652817712cc22a84a908a20d3442083e7041a02ec08082d5054904066a38361003a12c40138031087a110c1e583c1027a040411291af128a4b440cc81b718b60242080c4a90966115422882a481772104293801d051a02ec080818504420a8c1d58527108204040c287b3003a0a3466682af1f2106163d980bb003a0a3415482d508423334a8782a3075639fc0c28fa104920c8a151cccb15d9040600e8101072a543c16a82a3248e2bc2151c0bb051a0a8c1d5c3ab07d22f7a1d5c6df0dc22f121cad24715910c8e7b582691efd0a8e1518b3504a23dfa0c2c4b108aa007c2298031071a0f2421783cb1006036409e87f9144629145158a41149e061450f4101820208861f992188203007408083c1071a02ec146832317a22f245f48af1166a2b240c2c6db04420612191d2470039040605d801d051a0d8401384a929ea10f48c383f5248e2f445e48be915e229f436d82bd0201083600e83e708aa114418b8087069a2104191829b072a33c456c820d235d0e5600e834d07ce0c8c16d83611082149c019801f07660e541d583c9067e24021d9c6c50e8d0eae1a683e70646210429383ab072b0b6c1b088410066007c018843d07660ce410b8019240e23ec0694323803a2104019801f0eae1e4c3cb839506460eac10b83b385b621041b0923c87570b6c043801d15ba1d1a191c2db08aa114418b808706c212a444d8cf115b2108c1128322872b00743cb87930eae21c416d845508a20c5c0438033003e3f9456e8217056e335c560434d803a21ec64b4303a6fe3942174c09919410b4e871864b21d90b3e805864b20210ab66f590de8447077c8ae40cb811e3e1200ec0cb003a007c01391c281d732ec54d8bc50cfe2f22065c01d1a950246259801f005a009c254803108a230bc61486fa80d301a454f82cb16a901a616782d115210196032831701d5019622a845117a2018e18b82ac803b01a41ca83f306c20c0c0f7822305d21aa416980cb00c62104112801d012212cc22a84a908a20fac20d834d00ca0eac5888bd12822474c31c919318c626f43ab875f171a039c9f886f701da282a1d5c4b309521144390871f0e12318c876406580c612c4018838d076610ec35781dd03be075c3039353027201921a6c3eb03de11542289133069a0eac1d9cac507622c421a6c6a900c6210422a9193069a0eae3578d2e869b2c445e88b8d069a50449029386872b0c0c0f7822305d2032c031884100d2007422a845107d6106c4429133072a1abc5aa8b1117a2436439b439595822b143328ac886af009c25483de8607007417486a9088a0faa111c2e9003a12cc22a83eb04121e6c11142e9803a12cc25086d307560d5c181835b07b20074065806307560c0c1b4888506b60d5c1698091004e12a41e882e90bc23012181c069044a0244181824e86af0d5c7cf83ab0196018c00e836906b62214916839486af0b4c034822501220d5a1cac395194d0eae1818069044a024490b430385a601a4112801d012212cc25086d306060d841abc35726cd0c0e250801d09661b4c16980cb00c601a4112809107564d9c125830287571eac3d6888486af023c76a83039dc2009c254808b011e287486f909722050ba6045936685a7032c304806283e703ac0f942ad81d60eac5e241f387662f12075c357107d032e034801d096612a45eb80eb26aa032c1688b5d07e60c0c15682d30ac221bc0f98cc10eda17e47f042d3803a2f5c228845500d20c0c8998bcb012203ac06582d116ba0b4c1b084a909664d5443482e91962325c63c91ef0e4a4d9a181c069003a12a425980eb044a11542288302819703ac00e8069044a12cc22a84a908a2032c181c6570df5032e228845500d244cc5e584010122108400e84a9096603ac9aa8bd7044a0c0c0658cc106c20c8e892829c8607108422a845310561dd43dc82d283e708940138031019633041b081df03ae46ca075c06908aa11445f28bcb003a2f5c075841b05a503ae034845508a22f945e5801d06062f5a034c01d096612a40348701017603ac20d83230966007425080eb08361b3425480690e0202ec04883dd03aa07cc5ef8bcd15f60f4c5e141f3803a01a425484b30e0202ec075841b07ba075425086cd01220ef40f98bc5176e1b84870862921e107ce048801d095212cc0348701017603ac20d84a10d9a0f740ea83bd03e61b7c878871f0c1243b21decaed15d22b9436d83bc87bb22040f943d38dba0ef635590f087672f441d5c65f176d0d5e32e866517750c8e5eb8bcb060719745df42d38cca2f8a075c069003a0244075410181064042075c4a909661c0405d82d3095212cc38080bb01d62f145ef86e11f220abc56240eb81760af408082bd179a1b7c7c8406980d20fdc0658867106220bc1fe80310962100c09f84a9004e461c00e809103aa03ac1918adb15da2bd45788a5715ae071438f83028647114449680bb006212c409f84470aae12fc1918083201e4044801900b1fce01ec34b847b02fe162c4ce86dd0e1a2f2c5a88bc906062cb2191c0bb14f229d43328a7c81d707542548027230e182483290ed201a43ac0c381f114ad01a6075806310de01a218fc0931e990b4e5768af10cca2ba20f8c1f1201a)))) (q (q (ReplayFast.packedGroup 6 0xcec221401d805a018c0438069192e0074018801f0aee15ac5c8884b173244f498083b5053629ac57087931abe17d44ae86ed01b1007e00f8027057600c4016806300d2325c00e81ed1722212c5cc913d26020ed405e8a6b15c2035c2bf4031803a00c4305806500c6142c293802d00d2017c00e803303ee44f498083b5031e115c1598d5f15c900ce034805f00c6142c0168c97003e009c42582bb006500c6293802d00d2017c64b8091017615ec068803103ee212c019cb7708ae2eea018c091003a02ec2bd802d00c6021c019801f004e00c489e930105361ddc3cb80e116ee299c56f818f16060d4c1f082b903b628c4075c3a5037d038603183b5003a4c0489e852700d2017c05d80d1005a115c1598ae501af047c6af40d1803a01963c98064817b01a400e845308a21f2c93440bb997e024601685770ac215e4048835106a6283a048c02d00c601a464b801d012202ec3c980bd1776280c5ce82e70396212c1908bc3116644f49808a7115ca33cc6198bb2817700b40318069192e007422a80bb109646ac5dd40bd8f261e5c58540bb80c6021c00e829b00ca2f0a048c02d00c6021c0348c97003a115400f802708a21e14035831701760244425865f179a25345864091803a2c54507809106b602f405a8319079a292205dc06900be18bc01680d10cbe2e9c05d8a0e81a300b45cf8a070177072c1fd4091805a018c0438069003a2c545d38a0f0f2e072c070829b01fe2fa445988b511720f8c8cd92371252152c08293930b9629f42d2861103a2292456482c5075100b6031802d00d203d400e845501221e4c8d5409196b2344c5a686790f750196031801d08aa46aa031c02d00ca2d5400e8acf00ca2f440318069192e212c5ef829b01761082031c45508a21d7c3c9806301d501965678069192e00b400e845508a21cac6648421053603ac3c9806480d3007443b8873012201a43cb864508aa32ec0f982090c7d01a60688091003a218c43b80690cca2f7a034c01d10ee035c0168069055212a425988630122191437d810103a9035e06b818d024e0f8c0688353003a21dc4208199166204c43be841c826307240e28a45026229e20ccc0d10cca02420c6c0d10122007443b818c81af049c1f180d10122191400e887310ee21043e481b71622066406b41b788aa0e3c4c4892703e623f43c9863f03de50420ccc9df23ee26240c6c665162103460488127003a218c439887710822f445f482d10db60f8c0c68b1501a22cd43e493fb13110346093801d10e606344318be9012221dc5e886db05a212a425986450df61f441788b15068e0f8c42084b30942115422980d11592105c493892311fa26fc5f0882517761d443c983010eea07bc7628ec927ca19020c6c01d10c621cc5f4809110ee2f4436d812705a2210422a845305de1e5c0c68b350fa20f0c3ba833b164906361f187c9104a277c8fb819906a2283c97c8ac914920e446284091803a218c4398877031a02445e44199882e10741c981cb14924be4507418d803a218c43b818d01222f120c6c127003a218c43b84550ce219fc04881f515361e4c31c863f05a208244048ac104922c341d18f82824f00744398877005a2d545ac86650cfe1eea080c22506ad03665c88b890cbe2e1a06bc45508a240ac4128ad30db21b6c5f28b0c81a32c541d18ac881770b141688ac480cf023c7d3402d80ce0364068802d006212c41f8813d004e035c00f80bb003a409c03686010ad6007c0188a3701a6384206cc0d101ae378400e40d180ce0fd41f880270952446c198833b01ae007c01680bb003a115422980310792200c06887951a46150a033c0d7005a0074258845508a600c40db83c1027a019c0ef8443065e0c9c08080d910061fe450f4067836e047c03340d1806212c409e8a3714d62c9c55c818d024e2b8479691af05822a52033c43300be00741e480d7003e00b405d845508a600c406880670f2a150c408820d056e190464e8abf033218c474b8e951005083600e80bb005a007c06b83c90066019c3ca803101a2114c2a1881108aa444a033c031003e034451b8ab900ce3c4471c8f131c6a099c56e8f20836f035c00f801d004e21ec1118a0d0879061619f829e8203007c0188a5c81b30f24197836115ba513415b40d7803a21ec1548421003e00b405d801d08aa114c0138031036e035c11a8b99146e1eb41fb828d25da347408089d101b22c1c106842f030908361c38e11164e17ac2f783990fe106de1548421005a0074019801f08a60b6c0db85bd0f2a150c69883c92046503a0dbc02d006212c400e82d92a1e04f405d845508a628dc5938ab915c22374128842f1c9a200c90840d7903e0aa42108c97003e00b405d801d096211542298031041a21240db83c9078210bc09e822110060a8c2b6857b146e035c3fc42a3949234c43fc4221903e12cc25487af0f564d5468186db1cfd06de1068c9701760074229802704422b3c0db8d06844300b405d801d096216f45c88a3706ca34842bb860116ca1fd4282874a841b02ec00e8453004e2e342de81b78f2a150c2b58924805b007400f8027079607740db82a903be1084155802d271e283421f41df90f600720dbc1dd003a0f2c6f0402d879612cc25884a108aa00b4254833b07e20fd42fb9490833311542298e8b1d1a200a0c2c8030ff1) (q (ReplayFast.packedGroup 6 0x17ec7c941c585f600e44a8894f11a624ec0fc81c504a90e4e1c9845887671a742dd82ba8757011c1d183a9911a126c9d94015807200521d2caff23d90e8e0a480a100f207941b9888b11823fe20a2c17d06e6051409443a18a4612da1ccc00508b90e4e4ec8392872b4a6c95c43938d224b7494a4391829a54520d0c4a3093e20d40d085e686cb13dc1b24101829a04021c7c4f914b10e1e39c913a8707100c95e4375804a013ca23820e86cb166c35280fa86af07a4a634353903e1bf2190c3211f26103c7c143518b2213e407d434d93562db2198c04d04810c8e3d387a908cd0c2600d92c2822f53741a1811706110c8620592b68633330422183f513710c5e27b935522d203ea180c26f05f61fb41dd42fd80f24b2217cc481226102e605c8f4a845b011c116401d803a2262178c01d19210bbe00e86c285db00742dc42eb803a43e2173c01d0e910b6600e957c81d300740744227803a089a15dc01d22e10ace00e921a843b007410e42ab803a4482152c01d24710a8e00e949a853f00748d6429b803a1bd2146c01d0f99094600e92aa8417007491141ed803a427a093c01d041503ee00e84ba806b007401a40b981723d2427f922901f6049c0f6871f0492130c26a821f1e1a08d601d94ee843f01049188025023201aa0f6cf491e820e6c7a14127817213fc9148f49098613547a38f430d2209b438f899522f903ee27f86a900c902e609384ff24523d247a984bf01f6002477880b9099e20449f7821e817303ec7a484bf09fe48a426a8f4f01723d0412481ed2b1a3c347ab8233a25a24cc0fac729258d02e67a780091de2011c03b84bf1c8a112c888803d03ea3d5439a869d046618bca6f8729126e24bc49a8f5711ae227449d917926922024aa4958d2672507c13c8295046e26cc06885450df64d447a1882d02f607947a88109110e07f42c18f0d017202dc2d74233897e1354acc40fb803a13fc9148e45222208cc7a082350d3a03ec26795670c6e18d445e917103b503ee00e84ff245208cc7a0823500823d147a484bf1c8a13548888f4f03b6023403e804d09f6461c045911b02f61cb49338b7b0496039c3a492510b1e080c7a88f270a0e160ca4089511e1a25c4a3080fb275108d67a28f49097e13547aa871b0c963d0ca5289a912ae51d2119cf451e9212fc111d1771e85077e49989532991049e7a4801d08f612fc0ef8f530082049c786803b044609241198f550e6a08d4267852122464fbc7ab86250e521174499895305ca53249138f51041e00ac89042358446049c1198f550e6a002477882491e1a010423d817912be3d3c896892f12764d0432294270c76083c01291590afa2cfa119c0091de2011c23d864b0e263d0c116c2870d2e12d2111c01d024e3c347a3847b097e3d140ed807d045a08cc111912111863d443968955299108ce786803b1e8e257c7a7852d15163c9c0e1945b0b063d42116cf451e8e11ec26a8f550e36192c7a1822984ca09f434b91408447007426791711e8616042cb93091e4d049e7229111024e09240f684cf04461cd4290912327de0b9416f86370c6a1ffc14a8775087e14e4055811a844712fc0048ef103da11ec10fcf5505e624fc4a98713299217a47a841ed84920104722847b22223d3c0f6873505be0a5408c8b3f20f60094a5b41ed80123bc41248e4522223d54179893f12a6261c655873f02320b948c78b3e824f00740208f471c8a44447a281ed099e076c03e804d024e3d5404684fb22e244849e7911b0116164c2ca853d023247140d893a714e6080c87c41279e86135438d8127074215cca8b8f2683db3d147a38e452222076c0268f4304ca07b47aa84fb011a022c589817b1e4e10640ba8373070507b67a3826500f63d3c23d84bf09aa112c38d869713ae3d44a2d8f27083204020efcf4903be07b400e847b097e3d4c7a38f411e1a002417d8ef1008e087c26794df231224cc7aa89530e6a14849f78caf1016319c394831d1ea22c3c890422184d2416a10fcf411e8e3c3417d803d08f612fc4af8f4f0a5a44b449a88af0186003c31789a322d907de9d7953e83db3d240f681df1ea63d1c0fb8f40841b14f408c92a483ef0024778804700ee00f42678e3f1c8611ec25f844b03ea3d5439a91230c4a117449b892f11ae239c49d934126723d0c13481e5183a45b44438237043e0be417e80e30a2a0b7c13c825906ea552a0fac0091de2011c25f918883db3d240ef8f5300123bc47a08f4708f603d47a1826903ca07b40f9d4df22be24bc334919483db11ec0048ef1008e0464317918929be457c8b68f55125e08dc17b8735127601cc95293410ae219b46ba41df9e863d047a382691e923d1425f92b083b732847a241d5929642ca0e4d17f127642a4a7d9340838b198c9a041bf88f64db20dbc52d0b5d06662c28497001e41a20c7c4972999063601c82fb076d04c601e8bb8824f2384325810593425292080c6970b0a0dcc729834a81ff09a485940f589823d3a070c3f710ca4bb206cd251119d035e17582ed110d03461149224817b1fbc51440bb8a8e1132048c545173501a61ad8209288501967a68f491e8a025c7588ef080c7007411682330069017e00e8b33263e20ea019c05309e6121c23840318bc62cca016c971112e16cc89685832079009e23e904b221a25ec837401f865e) (ReplayFast.packedGroup 6 0x4d54088803f0e6a0f1c0f082e7070644d21d1c69d08c61cd41d1847f0d9e1f7c975896f12764d043228d24874750f4254883b18c50e2689182e3a87a482c9f741d59f363de47b28fa9038b09a4a3d41618c3e490204fcb1f015e00d200ac1e504d20bec01c81d4801f157415484210e6a1a74007801527c210bc99d940d049a3bfc23f8e311dda3bec78083e926be3bbc0af809e802b003c77f847f1de63bb477d8ef90b123bd2007c55d0552108439a869d001e4f84217933b281a09e414a8291049a00540af809f02531d5c3b1842526a9027e14883bc802b005406789e5190611ec0b0809f1e52052c7b2401582520fa423f8161002a3ca47af935f1ec900561f4804709c201dc225809f1e623dcc0508015228a25447d593950bf63ec204fc039008e01dc22582f9125e24e444e893b26a24ce40bd8545038a027c795804f021614e407b41c58072112c0df80a10ad23de20b0c04700ee112c7878f111c723c5c01e94df03ca2c7c497889d1276221c9a89339013a05ec2a283b682533c6c05bcf351f4e3efc23e89e526bd003e02384e100ee157439a844b0252003c0b0847f038a34e47ae8f151f2a00e431784bf05f224dc497893311ae221c4a99395016e3e8c0fe843925c107160078161024a0e240aa810d12d200e431784bf05f224dc46b860101fe3de20b0cf991e360554061c6011f7d003e27082e308fe003c7ae8f151f2a12fc30c8935126645e44a986011f364e547d185fb0a5a44647ce400f85c611fc0928389001e3d7c061810d8c023d92061c4bf007614b4896893522f255bc7b685fb250e3d9a007c2e3024a0e2423f873500720bec0b081c504d23dcc3178619126e24d449988d7115e254c08681fd001e030a086ce4d0552108411b92cf05ca0b7c7c08435146a319ca5c91ed021a3dea0e2c2fb07463dcc2a181e50389058628183e902c2165c2978c468a8713849ca87f2874700e431784bf08ba45b449a800f03ca22bc061c0c30a5a18047bc438988fe011c03b844b1e1e3c4478b8e331c6e00f413481e50c5e12fc5378619047208f449b892f11ce24ec44393390a2a038c05282831dcd0b8e7b18f990a863c6c1718f9905f63ddc7d381e50c5e2fec8b642e388fa3e9a094c04700ee157439a844b025214442c384bf08f60b8c69c8f5d1e2a3cbc01c859085c70b8c7858f2907463caa171c1491e1e3c44134837303ca457c0f9823705c634d2094c04700ee1574225858708fe04a41c48d391eba3e547978039097e1646050910f0c310e2623f812907123cc47948f2b0b1312fc1d1c62f05f609a49ef438988fe04a439a80a107463d7c7ac84bf00762a2c1b98f65099e148489193ef1eda18941c4872908ba2cbc49782ab228e24ac7b343a38142011c03b873508960bec1d18f73097e2a2c30c8f79125e133c290914722464fbc7c0892b0f261ca47bd831d161e0aaa094cf0b1e2a3c3c7888f170c5e00f41348373097e117449b892f11ce451ca8a80830251161e1d58f988afb13043f693c9272915d63068f088abb1574939847b097e13542ba8ef32a163bda2bac55d24e611ec25f84d5012e3d6c01e82f9125e24cc49d8953268219142ba84f7272a4a4c7c94575897e3d6c01e82f91266254c2b3457388f612fc2258077008e025c7ad8f13037e00f417c8f2d127224cc4a9856720a23dbc04e856983ca22422b3cf8d18ce158e3068f928abb180423192731f123f8c7b194a125763dda2abc28d23f515464258c88831b098c0c6454f899e165c15d454d9dee3bfc2a5c09901710ea623d84bf1fc63bb49af8eee874700e40f2837304d20e8c05083a8820f00fc083454384d23dda2a0c31f1f110eae1d58f348603055420687ed25d6247c1804539813a4b9a1d5c07908963d8c78d8f771dfe00e4050837303ca09a41d54533829a3cd2298d573123e0ee2084c545021114be267831d0f3a202c2e44473807a08ec27d804d230e3ddc13c826313ee11cc8bb40f9a2d603e20c5c183031514ae232802f2339143e054815d23950d96159859d13aa04fc2e386ce862f0d9418b45058dfe089411344bba34a47221cac07f015200d2113c6ff24820a720ddc4a91665032645690fc818f07ac021807d0376540c10a8227018e03241ca44b79e263c5c78892bb1e1d0bc615d82f118c112ce1318f7689633c3c1318f1089530cdc912924089433e2c1328f78892f3bd477b82651df1124e3509254891731cc09c4467849254ea232c30d02d24d4a22ad1d101f5114e29e952688a3092402080df23da0cbc901444d809a0e9a21fd5130ec210fa223c169233a0c3408894fe887f544c27d82bb23f21d946d285a28867133c9f1441f8aa24e9a20ec69d0e621bea20dc62d0a56116220bc7350d3a037c12487570ec24d54967940d102e507a20acf031cde544a208ce512a263bda205cf091d06544a1fdc4c12a5d0fc677a8e4d2a250fbe7358e692a263c021f6c30d02d24d4c06a802f0a4e263c8ce438182be0e0409d43eb850e3de21f4c4bf09823ea21f3c69f0c450f8e0a385850229018e0318c2887bf3c0c78085ed1e110f7677d91f91f550f4e389872d1f210f2e0048f068783064c4e443bd852a0d0c88b92fe822f045c2b5902e87771cc4910419b81420524061410d821a066ca7443b7a22e46ca0cec19d25410ed640893ee83f3))) (q (ReplayFast.packedGroup 6 0x499c9cd8161269e007205dc00f08c602e405d80950a9902ee00a800f08c602e404a86a90112135434e873507d211fc77d8c8b1de638c4a6f892f1266251c4a993951e124d24404958d2a92507c12680d10df652e440f882d1e0644fc2c185d70ba647cc0bd8108802b005400780bb016a3d8c77f8fa7001e27947cc8f4d2856029623e94df125e24ec9a0864d267213841918077007a011c22580d7228e24dc473826903ca05148af8887047a145407180a505060dc40c0914281773e648f98fa708fa322c896893711ae3d8c31780ff285502de2a0854c802b003c23180b9012a13543f88ef307d211fc77d94df126e24cc46b89530a0e00548f98e13007e1354a6f893312a6141c497893b126e235c317803d04d24b3411b866908d60464022806a802b005470940ad852a109c170400f801e043405682a31cce544a056c601001e105c9be92730606043477f8fe3017602b40e18f1a815b003c08684171f12071402384e100ee118c1c4844b0a5a44b401d8937125e24e44ad889d228e24ec9a8934102f6191405b8fc70e5602b479a80a10402405c44882571eed02b6231800f021a0e2499c85450082057c0728fc1056641440d08023015a04a2072d3410c9a191c99c80e502f639847328c6b0ba206242a387e30fce047c3aa81e1038f242c20387b510b502de007810d07761cc4404948d283e02dc20e815f1056122a05dc00f021a3bfc20b8f89038a3f8c231838924e63e640e38f1b1eee09943068fc7081a075479a8af70175075608890370ad601cc68c926b1a79071e0e28a8b0a5a44b401d81551e6a24dc497895b113a24ec9a8933902f64a1c2a28fc109ee16742fd85e71f8e207c39593da838b09ec7bb410d801e043430084fb0d520224a8987ad0f5e1074026918704f21a749aa8a5102f6020423f91f90782002421f84bd0d8e1aa4044841107e2105472c8e3d1d060fbc6339481129e38e4088852b1caa09941c8412b93b6319a086c6a901121354007869d08fe043409584cf076a559c408816d27c20c0c93986250c6a18dc38384bf117a172429394d08257003c08686a90112105c09581c3861a05a40888465029303542b590aa825749cc9ea83e908fe1354095809726d244b449989530c1a4e54205412b89aa3c4c896893312a64e540fc85668253039c8f6410d8c02003c3548089082e0fa49ea810d0252025c24b83f1025617d420a412b9dde3be41b9814d0a6215d2094c00f0d52022420b810d27aa11fc77b8f831e5a51547b78373025217d47c641298b0a13540c390470afa230446188bf1f2624fc450897d0e624d049a885d70c8a09e41a9410da4e64f541f4847f021a025c77c872d02564da454b90371e06149c30693590252102a095c1550a5a44b449a893322f2254cab793591e1217ec20a410da4e64f541f4847f09aa3e0c0868f8d152e17ec78982331f25043608681551e2640dc293860d1f264e54094c7ed12a225c41fd410d8b0615f42b141038a5a00ec0e140bb84ca05341dc9515123101262c18155122d003e00781290092118c0e24049801e02340948149017613ec528817b078211fc0248f5b0746040c794948102190126007808d0252052405d84fb14a205ec8fc83c100920e8c01c8103097e0be48bb89331e563dec4a9948118ce3de43038f808207003c0a4808d025202ec1d184fb14a205ec1e080811e620f74050872d0c023cc42c580cf1f5232640954049801e02340948149017601247b740bb968e5144081824e8093003c27d804d230e09e48fc83c1029204a434e8f85097e00f47898f2d037e012462f93e11f1a1c1c0ef82f88093028401e84bf03ca01ec26a844b0c5e0be48af916d126e24bc49a8239047a0bfc473893b110e42a412c83230092126c34c83771f1a14a405d4149801e04a42318149038b3e247d38f63071211ca0a4c129001e13ec528817b26260f048cb808d02922d1ca288237049e0d6c1b084790c0207141f481d504ba071c7ae425d838e3e5495d8f70838f07441d741c59f0606367ad8f6f1f0a0fa40e2414989f601348c3827905c611fc1d1818d1ebe3d747948f59097e520401d814906e609947b28c2504ba133c5d483b2831b11fc0c68f9517263dc20c6c47f04de0bec0e381e5031a144425f9280838f3dcc11d84bf038d063613781e5031a3cc425f92c487473c5c7888f0f096212fca8242e39f063d6c7b78f8508fe16247894129801e023498984fb08c61cd414b902913824af432b87690c1a20ea08bd43f291d003e2ae82a90e6a1084007812905c64cec14a82911cce045a171c46305c60e26a508fa685c70b8c7cc4383822200fc0ae850f049a1262171c601022200fc15484211cce3d8c7bb8fa70c5e09a40f289e5070504a6007855d0552108439a869d05c64cec14a82910252045e0b4803f022d0b8e0078111007e157415484210e6a11fc1718efb1df238c47798ef5097e18bc13481e5070729bc8b6823705ee2cec4f1807320f64a9451a857106d90b8e300855d001e0aa421085f505c5058627b9355048a26cc27b829502c10b8e1f4847f09aa0b8c7d58f670c3224cc4a993950c1a3f52171c38313c61cd434e82e3093e4d5451a82e485c7448c30682e287070fa423f8111007e1cd434e8237048a09340ea860d0712127c25383a30282472c011802f014e) (q (ReplayFast.packedGroup 6 0x3e120c4c00f013200247c340f5815a153c1e08f4901af00242408f4f1e8a4aec7a140ad81ae13c407a8f6301ea3bfc05681c501ea06244768540831302b406b80f5038a06240db8f99171618bc79a8fc1285607949908269118a235c12a81c2838b03d406b8fbf09e207120e4c5411dfd071607a80d7036e3d8c0c481c502a2070a0e2c62f1f82160c0c681c391ea3c6a0dbc0f51f4d03e607c9032831b13140c64189815a3d3407ac18901ae03d4278852102c1062606b84f1031203d40568095097e3d047a8803d09020be4499895318ce14847ab4189812a062207ac0d709e202b406b80f5036e3bc47808f03090244fc47a91f2836f3bec07ac09501e9068601f8394828b537c7b340f581ae13c40568f4f015a3d040c481a1015a00f407a81db090218bc17c8f51126e24d4499858311ae45e44a98c671eae10c49a4958d2a922024a1e8237052a50ac0f281fd028a0bdc0a083d1036e0e2c0b191f2834302b47a080d7015a062407a942b0fe218bc24081e504d2457c8b6823705f646a48f94189815a3d220c0cc0d27d50436007805481c7025477e40d7815a003c7d98efd012a02e2056c60101ae014c24389cb0ab6151427993bd0c8a11bc27880e3021a0604056860d174206220c6d033092206da0c4c9e51dfe3d8c7c48fbf1f8e3f0478d862f04761cac27285830a5a40cc49b892f126a223c4a391790d0a174c42185ac815b0aa421080ac8303043406b8053090e272c2ad84f308de038c7679273015b1cd4056940c821b035c0718f99021a49cc4f2860d09e23d8c7c48fbf1f8e3f041808ba11e3504367cc8053090e272c2ad84f308de047c34e82a90e6a423c2108a6121560934306810d136652e42138195257a07841fe8141027e16047d38f631f7e3f1c78d862f0fda05de296897882c33bcc77d8f031e1204b601e862f097e12049fe8c6681c71804071410d89e64d54029811f090e2e8403989cb02ee09342ad89b32972109c380840303c104263968c6481c7035c27983e901c6121c9de86450c1a49cc086803d02123bdc240812c828b537c49b88d70c5e00f40fe82f707b104262408108825b18bc11d81298e5a2642086c0ed1de5042626d94df012e24cc0fa8f92820f025c78140ed812e3d6a072c26f04d23dba071c0d709e61a7439a93550d520224029811f090e01cc4e5855b015b02b44d940d7801e01540078fb30e6a1a7406b93e1001e3e947b08f751f2e12fc240862f03ca09a4537916d046e0bec2298f1881af003c7d9800f07d23bf47d28f6109b6120401e82f91266254c9ca860d1f7902de91286fc80ab3ecc77e80971f0d00569aa8054801f02dc00a808d09f601f4007869d00820024151804d070a461c045911b24ce01ac12582e703d6081406b84cf0bee1b5206bc0b70082005402682a3001e00241c2808d09f6446c120846324ce01ac8c3808b00fa092c173820324a20a64073847902f6038c79a8f4d19163f047d3936d028e279406b8f1a81c702e404c8f851e5a322c7c683e9028e520478980d7a752149c94c40b7802a13ec026808b02f6446c05b80d7011a01f4007838501c6133c2a782ab057606c42c0832d066a093c0838f4d1f123cd47b18f771f4e3c6c87a823b04c64dbc60840e388c63e247b18f7719163e9c1c492ba81af005427d804d2236022c05b800f08c602e404c86a90112023403e83851eb63e1425f8619125e451c06b854f05563cb47c681b116120cb4789824f020d035e0078463017202dc04c8f851eb612fc30c892f228e11fc00a804d09f6022c0bd8c8b01ae00fc25b913f21fa3e34a2d8f2c81af003c05b8463017202647c28f5b097e1864499895308fe13549ca8caf002a01341c284fb2236022c8c386a90112023405d925d24ce01ac11b835b06c206347c1880907760f44a1a943d071502ee026911b065a03b4127907a816f002400ac00f08c6005405d80b70e6a416412482df05ca0a541488e67014b092402080a481770054007804108c61aa404480b9012a1534718873504920b7c1728295052202961ba8cde802b003c23180bb016e02ec77f800f01763d8c00a942b03ca1a7439a93e10fe209a47d38f4d01ae02d4052848d091e487c3a58f3502fa0dcc9da812c81af003c05d80150e6a1a749f087f11ec650ac1348fa708fa18bc7a684e103ca133c8f983ab05f642cc0f6916d11a23f04246848f128e07240c1881f0bad02ee0078463017202542a6800f08c602e404a80150d3a1cd49f0942b0fe23bcc13481e508fe3bec25f862f22da457c17b82fb046e08348f9401581763bfc00a8463001e02ec05b87351ec61a747d389e508fa537c497889d12764d04322942b01ae00fc7a680e3093e128c37f827926a205ec0be95591e69038e0078c8b1e9a3e9c01e844b08fa2794a6f892f008e01dc0f28887013a0aa4210873508c61a749f286d127de3f1c406863f01c60a0430e8051009e03947e084f702c2508cab040e5913a01dc0c18ae304a64d42071c1e508fa2794a6f892f12764d0449b88d70c5e30740f9866d1aa215dc6ba40d7801e005405d8f631f4e00f4225847d13ca537c497804700ee118c05b893b26821914a1581e5110e027499c8545126a45e444e82a908421cd434e91f301423d346458e671e6a483c7e084f70b3a1bfc920827905224d440bd83652b16) (ReplayFast.packedGroup 6 0x544c364935481d3003c164805501d2092404e40e9813a037c354800f0592036404f820115fe2d3c364869d01d201f427d82e30082540c15c805d1cbe17da171c09d01be0d4a100c0df0d52003c16480d9013e1a7410080e900fa13ec15c82e3185e1bec32b875b0ed20bb440b42e3a5da100c20089b88573559c30842018d52003c16480d9013a1a7407484fb26aa544a074c2010649037e354800f0592036404f809d0d3a18d431b86c50d9603a427b831700fa037c06886ff044a092411340df8d3a1aa400782c901b2027c36286cb013a18d431b80e9062e01f406f805481d30b24354800f01b2027c36280e90d9601540ddc69d09f60aec0dd8c6281d31aa400782c901b2027c3628b430139037e16486a9001e03648ea809e81b3022476d409f857217cc34e809f0daa027404f93ef01b20ae406f804d23f20bc4707832f0885037e04f93ef0649027e06c82b9013a027c06f80e9057b01348fc8e0f021b110415e844281d30b2404f80df0219027e253809d0082036415c82c9060e1eb441a8833274e027c1bb80e9061e01348fc82e281d3027c020820706b203a483d4377813a129c15c82c9060e20d43d68833274e027c06c86c7014a0b7a06fc7350d9d036615c837f013a0ddc34e80df0592003c1c886d50946397c121824b009a383c27b80e701b249442ac86f30bcd0e4615c837f23f2027406f83770e6a013470783850082013451f94f886ff0ddc39a832486ef1b3c06fc2b90592027400780df06ee0134707807d008213dc34e935518c620cc9d3809f011a53e206fc2c9001e037c39a805486ef1b1c72f82f081bf027415c84f705921a749aa8c63095220cc9d380df013e129c97740df81be0b940e440df801e0b2404e82b909ee1a749aa80df00a902de19b83f707e602da1b8cb1f23d90ae604e82b90e621b3c9ba84a70d3a507c9aa82c909520c1c41593a7013e0104a4683710ad615842bc8a4d0a490c3e9d5830e81ef155407b409f8082092c102809f01cd0dc604e82b90e621a74a0f93550d9e0b24254804100de0d7458f43658e622d0a15cc365099e0b2404e800f0d3a1b5431a863705720aec72f88bc86cb0274164800f0572397ca89861086a701041d243359f6e3ecc7da858311250c8e1918f9685730ae4192c2c902190c3e912830e86473e1c1328f74861f1a7424f86c7044d0c1e34e849f0d8e318a15cc09d0d3a1cd49f7941f099e4d5406f8610814b027414880a4847b1fdc15c421d84ae3f1a106c5ef0881064669b823c82770104a49807f02be0644187820322c608741bf8195027506460af80412926085c1ec83cf005e20341bf820d0322039a17fc04105fd0c066058f1285ff014c24391b885cf062c7f58ff285c72c6422142c9813a13cc02092e4823b092c183842d023a0db2085c10b00324eac88b42c58b32317215ec36128910ae6a1082e4852b31d479f4117885e0f441fe87d7085e045a145c3af1f3109ee5c781c880bb1b242ab821080b7017402d40f181e200d212ec48727790966201805e84af327c7c942558f624d920edc1db1f31090612082c9058a0abc6c242418482347c15c8d4284830b4415e8d1683b73e0c04b8ef883930724066c1db0132033211ecc2f053a1c02119c2331f3108e620183ff0e0108ce2998fbe841b458c09c42018e6a0b92015c6cb0082482c146802b041d07f60fe8d2d064a36ac1cb8db082b7373c1458dcd02b6213c6ea41fd880e36a4696405ba86e016c4e541f987ae0f541ac91ba81f318bc07c41f58c5e06320eac1510319070e3ed8b248313130497540bb8a8a174a056c585029a15f204ec09d031202b40e1854f00fa0aac0dc804d09f6121c4e5855b01ad02760ea89e50386062405d80ad009a002427d807d1ec63efc7c4803d047607d478d803f03f23cd40a384f1090e3f049de8f770c42098c4fb803511a2027493741f981763d8c05680091f1212cc056804d017606240e181d513ca3d8c7df81f51e3606840f1803f00123e2411d81f883eb18bc0a890330a5a24d48bc911909e23f020e1c0bb038618047a641c381763d8c05d80ad038607d40ea41f9a2be11e44d641f589f63d347df84730c5e0f0452884791e6a05eca2890cb1e35075605d8fa6838700247c441898176003c7d940bb817602b409481890c02529a0c4c0bb031202b40948f5f03863d9479494a709f629440bd928d17423c3a0e1c3c1294d062600780bb1ec104a60048f5a81eb00f425f862f0251035e4a0808a8177062427881c301ae02b40c480f5097e1aa4044848129be026449791470372522c026800909f63cb47c68b091e260234045911b007e02ec0d841c38386035a0e2c0091f09035e0c484f1031203d40568009038a035c0ea81f51e89075600481d503eb00f425f862f09021cb411d899103db19140f5c487032d075625f8f8d1f161204a6f893312a6319c3038f9281af169406b84fb14a205ec0ea8481097e537c8bb872d12663dec4a9935883ab0024796862f21962e8478941c5838a25a47a441c59e92013427d808114a20f740bd8f3109ae121c47a89cb12123c5a0c4c00f015a3e9425f80091f0e3dd4a50917681eb02b4a2d81c501ea02b42a78189007a12fc17c893522f202640048f8b090200247c6920f11ea12da0c4c0f5031202b20e2c0f5038702b400481b78132))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4ae830304820a0408f8b8f1e2601ac27e802502160bbc1079163079a302c03440f785720104a1091c723be03da084cd751096350a059c1090165042e365828d2415029e0b48801014e14aa06ac041001e03545a140e78fa20f0c40b40d5884e092406a957505bd03766e28def109637ca06ac427086a0372053c30d2b0e4d4c06a956b0716147419d93a680d332142a88c5880c727941f48fa6803b180400e8c8100d2039c5ab800f27e2196402a821d0216003c00e806901ce3204053821d03b6460c084811d0c2e0e740ee806319090476020836106b203de52a8772814f2d5c00793f10cb2101c28087b323be1fdc31b805524e6076c4f2821d014e08dc07b810b9f121cac7e281f10c96366207bc47f0212141c4ab888f12b61a2442e864b0fda439404b902081cf01a40078427023e092459f82df045e0a9a06ec249037502ce388872b21d9029e020922b23d901a6640801d001e1b3c5a180a7107a44ac2f29401065212f40ed82411f2602cc03481fc81670104007850123da009402291c9022201cc23c80551f121ca4283894f12763fbc7c840a79686029c0ad8f93001e0a8412040a78d9e18dc91d81210d9e50848ef8041041e00948da40278386465c03f80fa803b007407b8302803b1b3c31a801d27c205b42498d0a803b06b436786370c6a1894a46800f01ee010405991830846042c08e82050412090c073801d014e037414a81cf07ae0dbc9398257223e414c0138206839f10b42118b1f039e0efc05791d12815029e053846481bb02cc21181ad01ee047407380dd001e01043678205003a082408591830c6e1fdc0f781b900aa49cc0ee83d707161dac86a81e7190631240318c6f0e062fc2103d46d0205079e1d480971e263e2c0df8f2c823b02cc2168423163e5512059c0f70d9e18dc00780b30f7a082412183d124ee056c1bc81e6816706b407b8041001e140436786370c4a047419c8329054248ec10681e702b627a489588370bca1be41e8876b097a057c10380b3006a011402a927304823c4ca9b803b08ba24bc499893b12a611ac16981a321c908360b481112a510476020820d023a0dc2106c0410d9e18dc91d93d9040300948f641e784823e4a0ddc10b20f506b63678635283e003c17f8bdb04b903de2178b42815f02bc88b80f681eb120407a41a389824e520c7c71529c105d6004844c82df13240c740bda09a02f2052c26701490436262841a81df12fc17c40e9812e0c7a06fc2a32a25036e1ac834e81b318d41f340c78b96145a05ec16f035902de26480bc815713242da40a58e1e0a3a04fc267181d02763d1876680c71ecc676405d89ce49c200ac07f22c603ea007c00f0592018c00a86a9001e0b2406c809f014a219402e88090e62027434e84fb134e4d5463186fb189a0104a898bd30875029600a87310d3a029427d9355013a02dc354800f059203644d3951301ce013403e809f101202ac02e83230082201c7cb808b03460bac07792df083205d4101821a816f02ac05b809d002a1cc41648041042502de05586a9001e0b2406c809f002a2024398809d0d3a1eac42f8041014a13ec4d38c2f0df6313432b8215018e18ea055c69d0592005439886a9001e036404f86cb013a18d43fd88051012201c052807d09f6269c15d804d087e4d544a19163274e3e5c0ba8523054a0eba052c2c9001e018e02a805d813a1aa400782c901b2027c00a880510121cc434e805d10ca10dc03191270df64af462682d501b5018e02e800f0592397c00a86a9001e0b2406c809f10ca1a743988c63095e03a4365809d008210dc21487fb274e029458f86fd00c6313405584ba80bb02741b280158d52003c16480d9013e037c04e805d102202dc03e84fb002a0aac22081bb009a0d4c9359186816f1aa400782c901b2027c02e8811099e037c05b810d22460832086c2ab005213dc354800f0592036404f87ff013a1a7431a86c526aa107a05bc00f0592017426780b72246015205bc6a9001e0b2406c809f00ba1ffc06f8c5b10221b1405b810d16ae489414e86fc821b1aa400782c901b2027c02e87ff01be316c362809d102203a40f3845308a1017606f86a9001e0b2406c809f013a080403e801500ba0acc15e405d813a1aa400782c901b2027c06f8201002a13ec03e81bb021a1b2402e843f06c20c62086c4fb0d3a34dc9aa95130219017610883c900b906ee36286cb0375005627d869d0e6a0a5c00a4201801e0b24100805485671a7431a86370d8a1b2c18b4201840213dc06f86a9001e0b2406c809f013a1a7439a8d3726aa01041248417014a353437f8c4d041d080600782c900aa037c354800f0592036404f809d0d3a1cd4124841703ce449c1088d371a99079e04e824900821cd406f86a9001e0b2406c809f016e4bb46a6820f189a1bf472f80a481d3034416a86fc81bf03a4354800f0592036404f80df05560a047de40df81d2037c354800f0592036404f809d04020104171807d23f2013415c8e0f0566079c1c280e6856713dc10986c900ba08445a782b326ae0f3403187f9182d084e4e18c4d04250b8e00782c90402015215cd1df248e0842100c0df0592027439a8249249a084462691df138503a6354800f0592036404f869d040203a403e84fb05d9080607484fb0d52003c16480d9013e027434e8611087e) (ReplayFast.packedGroup 6 0x3dda034c16d1cce398c7bb827d00d23d8ca3e93e117d618d4249402b855209f401594011ba22d5c06e40ed84fa01a2073c0cf013601240318fbf1f4e160c2248f77017701ec05d40dd855209f48c68d9e81771c64271869704fa02ea067c09b01ba3e2205dcdcb16d9026e300809a813b13d402c871709c620844ab894f264e26a44a3864516da11dc24d80ba81370074420800f014e033c25f809b00921c5c410801d001e039c04e8717104212fc271847b2992255c4d4942d0c963f7437482b51a1d027638b8821023e2ffc25f80e717b2112427181b91cb63ed42c180ed1be60cd49d08b5b0aee15ac07e86930d2a389c701809d116903b62248479033e3d840e98f7481cf138c02c84f503d6039c8c386450a0e09e423c86e9136211c44d2817b0a8a26042ec40cf8c020074420800f014e026c0248717003a20845ee84e3001e018c7d48583019e03b47af81d31ee503b67d2804117ee50b2067c4f5274623d46d280cf1911026e04d812d038a0072073c1ed264d026e00e812901ce012438b8821003a210400780091f063e1425f804d0ee603bc05386011f16160c04081b91ba2026c204819f023e229c23c8bff23ce209c44940e780920074007838d0e2e1aa441080810372210402680e7107a2574a0f911a81cf35e413b809b115223ba053c83d28020672024c0d5014e007400780e701da3ebc300804881df47ac21e40499ed61cbc26b8fa11f9a01247918b4728a2090c23c8175095602b48b08f3c8093135c29681a90091039e00780e701db04b47d740e78c02003c00e80a70e5e3ebc7b58fcd097e067c08f84792992254444b912d07da3c8a06ec0090039029e00e800f00123e4200ec0a7003a3f02015cd9f2306361200ec0a70056037441084e301ce1c6400e80ed03e201a480340ed814e0374073801d0e32138c410827f1eee01a634b806924e900764208f631cc60072073c0a700563e2206ec0a701ab003c7e240af8d2e0a1c1a68220814f00ac05381071f19029e42086a90112007403080a7005604b47c240a790821aa4044801d1de600ac42086a901120074076402b8c0200aa016c2fb1b5d00ae0168fa708923f040078fc51f7e160c77f88410552108400e8f6300c600ac053406993561b9a016c8410552108400e800f00d23f4c7d58f671f9200f4016406980c621041548421003a01a406a80af1ec903560158069001e21041548421003a018c06a80af26463d7424093a1015a3c3c1c18f2880d3003c42082a90842007403180d510421c5c7af8fa91df6160c0158f950fda01a441e840312ba500493640699f2a2f740348f7281ab3ebc7b580af807a00be240812b01dd00b624080ef13b6261a015c8410552108400e800f085e4ceca069401005600bc12287df0059029e7cc80691eed020e9a1941c80d3139c0f28697050e09a4834402d823e0a9c1ff92af03c205040af802d1f4e01a47df8f1b28da07d2034d0bd1ffa42ec82f8fe9207500b6031872900d2120406e84870a02141c4a8894f112e24eca6f802d217e42e41798ffe80d31ca40318f7302c23ea47d58faf0d2e06242c1882112de2f74430402f8056491ca06402b803a003c01580b3005e003c1508f891f8a07c47b18f7704c6347a030c09702c100be00e802f00c200ac007918303ae0774211842d016601a46ba8d79108635da034c6cf0c4a52340078303163e49cc031801d18be01a447a89e30a020154a5082370a0e255c0b0888f012e05647c84069a87a49cc0fc838b0272006c5c780550ae60582030c02b001e056c41e8837066e0ca43b4943d0caa093c4e1402f803a477c367943d0f1a48ec3fb8329288100ae007842f0d9e50f441b815b0f1a08f200ec0d5043a010406a801d005e044401587ff02d6561418193a71d4d00ae017801d01ee035400782a100822574034950f0056111c5ab8061061647ec21e87cf07ea55e40ee8b8f0cb202cc0b4805503b614040418233159650b47f18f3d08fe02b2041cc3d181231fc1578083059d01862238041001e0a045c784fd015d00ae017801d001e00ac104830d23f6278c3e7802100a613f4177402b801e00740178041171e018427e821f005501a60178111003a03dc06a800f054201044ae80a706060a045c780b309fa042c1a9824b015e1e5c07391fb04061f3c1209579023a01a4119945527a9047612881d1080a2c7a057c10b022229cc98a856b14c100be300801d023a0d4c121824b01aa07bc0dc800f023e02cc057922703ba00bc924843d20aa0fd40ed812127ae05547f1412197de3024636887f188d00be08f804101aa108c98a821700da00bc0eb856106060eda057c00f003a04741a98041171e3f7406c80d50166047c12580f7054225740908613015d0486181824304960784034812116ea183a090c3030276090418040af801e00744ae80f701aa49cc181811d06a601045c78fdd01b214040598063023e090c12582a10282074405781db00824c54120806d1e2611e4093812102d335bc6ba865f1acd049e874928921d504862838951112e44b425040af901a20041e293150eea10140578342823b0474030c01d0d9603dc02080d5001e0c0c140811f171e13f4177828d274e147c291851b0afe0184093411d801e0354059801d0542010408e92270402083a08ec6370c6a007407b804101aa)) (q (ReplayFast.packedGroup 6 0x183402a40c3904203b202ac74f001e1d32024c47d026100b602a802d009213c400e4055805a012400e80c323f20154007812124e5030e7c48055805a012400e85ef005a012400e91f9001e030c04b80df00c649cc02a93d51e0e047407e898726d225440888a9712e2225c77783ed0b0a076c0a68bac81fb11ec9d040df8186025c024872f005a00748fc800f00c649cc02a8ef31e0e047409840c3805a012400e91f9021d02d60c390fd26620622030c4d508fe0182053c4db09ae3c0a04fc4db1df901a631590d280c318ac04f402d80c20ab40308f85005a3ac40308ef709b601dc02487230986120431480a726ee116401d85271e2640dc3008f2d1f1616140348a14814f018401680490e463ac477b848109b64f0204fc7230fd253140d140698d223dba033c4c309aa11ec8a58b8480c301847d68deb00c30184016804900ce010408f8e590e5e210404b8efb07ba01348fc80df298601ac7d78fdd014e3e94325942880cf0124016806124961cbc22288df1acd0186758802d0092019c2788c8110820182033ceb1005a0124a50809700aa019c1338ef480cf18a426a8eb109861cbc03389510a0d019e4ec90d30c024f52016cf89005a019c77f402d81024d9c01684f1009218047e084e51f4e112439282851f7e1fa42c18068805b17d401640699eee2fe44c98ee2805b030c0409367009200b43f485a501023c6c939803b071231a2016c049005a1c947e1402d81024d9c2d28081023e012405a809f028208cc9398fc100d200b4186814880d31fa401f80691ec618c4a75891308f2149c863409f8b4a018c79a8fc1013e3dda05ac7e9016a169408f88410372049481b815d0a4e14fc0938c8717fa03f47e088b5073e23244bb856b0ada055c4cd8df11c4a19dc139412790323a84409412180aa3bdc7c8847b07a6192c1168f6e823b11ec27880548093012408e91f904ae17ec02440f188e24f0c0784107807a041a08ec0490bf63f1a087ceff1f66003c7e283890e2a192c1168f7682070dcc61540f58d2e09f40cc934c817b160c23d8102809318347c98049090e047c7d88fc7017a067c0cb80731eda191411b80f4817b327c7e340498c1a3e4c02486a9017a0224007872d1f6252847ea8fdb1d063ef425f81310c963db412b8041033e013405391ed0ee63f741218e1f143a32d42b085d11c190416452935081cf05940824065925e4a72024c04901ce019406580cc81cf01247c440658ac6012608780e70092026403286071f61043e7d380e781ce023c06680e7011e0124303825681cf039c085c08f0391041e31894c1253903ce76e80f2820b29b476e94dd0369039e7e38607009301240738fac81ef02644c540ef82a207d2073c08f26ce012607780e700923ec404c860d0171012607787270092135c07382850892023c04b80551fc611ec2c1935912a24a5477a40ef80923e9c0478fbf0b063bfc2728449050a1c8431494ba81cf039c393809900ca03dc2438b8f008203ba07bc72724e6530c7af8271088a1252077c4450c5212046f140e7850a039c7d38f63007a18c4390823b11b23dda073c04101ce023c13d40e7808244dc93940dda6b22abc0c440d580a6147428c83490069004e27180130209033e2648fbe817b18347e340b389ba4a8a055c385066102761e7828a80d309c47b140598a5a02ac89640499f1a3f0404b8fab011e3c0a016c11108c9007e7aa80950795006600c8fc1003e006401680991f19007e00c8fc10032007c016c01d00323d4200fc09500123c0a00cc04900b200b400c801d10820354410809d003e110419084cf1082003c2f28dd10e323e2200fc433108215b47748811099e003c2f28069003e056a04ec01d003200b402c804901aa20842678841001e179404e8441064202cc6e8409d89c6208405e4069899e2044219816727c21b3c0ec879923a10126004800f003200b402c8049003a02747cc8fc51042103c4208711099e003c2f2806903063bfa04ec009013902f67338f35017a1aec78d409d9082003c154842101aa20849f0869f0d42133c2f28811283e1c4404e84332b3649546f9846f0f41027617381af1979012600c8fa6805b007400c8f4c80574edc41b87d501f5006600c801d001e026439780b905d23d2425f802b1ea9006600e8059009200648888841001e3e447a28821019a00b422083211ba2500480d92a0805b3e4441084d71ca202f49f08f130d421a7c35d925508663cb200cc0090092016400e8841001e50c4410809d005a20842678841001e17946bc90ef081e01a46e881bd038232245ff85c5021e006471483b11b5d00b6420800f2862208404e8f470172133c2f288f311ea121c7a08f0d03ee00b204ec4cf09ae444400793e10bca1a8434f809d012a38c405e92551dda10cc35d8eee813b3bc47229255086606bc0c58cbc81373bec04a8f4880d332f40c08dd080b30074420861080930074420800f0092002405940498e2e50c2015c02b09025322015c4f500b2208426b894f013a4c9c4a382790c8a26dc9a58476803b18040158fc1003a0124015800f1f563f247e9806927422da478f4069832611ec4d88fb6809300ac7e0802b001e018c7e48f3926463eac7e980790b0a1c5c7bd84490d2e12044ce402b9082003c024882109c6026c067871901ce01a47cc840d0056) (q (ReplayFast.packedGroup 6 0x18041f580df1f6900be39f92ce803b025400e802f09fe000c00787131ea900be00184ff001e1c4c3948e2c803b018400e8f411e923d440178f4f097e1204053402f9ea23d2425f803d005e17fc657401d89b613fc04f860100c623d45c78037003a02ac041860d015e112427f80630902537c017892f1f9e3af47c040af89fe000c007816081073d940418f0e8157027c00e88f50c02136c7e48f1f0107120404d401d89fe00b404f8487211e093447a86010006136c03b800f1ebe3ea47d78fab1ee61a5c143860d1f62007441080af05ae020c7ca8af9106e257408b87590635027e27f80030c02018c007809f1f5e3dac7e68fd3147a029ea4c9358813f13fc3008063013e528459b84ff00c6136c09c8f60813f13fc03184db02723e92030c4f10359008631780fe800713fc00180611d620084154802d01ed0086010800309fe0184758923e8043027c05380ab049201040308003011239dc7a98467041a3c8447986011f7247b47e581bf00460084012804f1e76435c9ec82d88157000c7cf809f014e092402084ff00c23ac425f80891ce239d473b8f531e0a136c479811f2a4612047dc91ed004601440278a350c023f2c0558f211efa02dc1ed85f51fa204e47eb8b3b0e723f6438380bd8fda01dc224935916b625444ab894f0d321a6c44b895b1276043499c93410a8e1524326898511121ed4204885c816f01041a1811b061615c40dd40ab80063f2c7cf806102aa02f42fa8fd0814f000c7a980031ed2018424084bf29be24cc4a984ff1d623c1426d86011f96068ca83409f800613fc0169088813712fc5d8406180063eb202cc4f50155007e0c982e4800f160c0ea400389fe0184758809f09fe0184758842101c61c7c02c8003003e018427f8eb1016e029c22484c3090206742838583129e2fe4709400380b2007c03084ff1d62026c12480b7019647c49c491a9000602e404a8006819718a424084c30076077c22e40b79e0602547a840598e3e180402c809b023e2cfc011952308f201045c7824909fe0184758801f014e11242618629024e044c232800301ba149c22c89371266266c4a980cb016d037627f8003098640dc5da81410256207406e412b9ef253cc79b41278c52548c23c84c3007650ba089cf1d1dda160c03b8a15016b1a4478840598136047c59f804f004a548c23c8041171e13fc0308eb1003e3c0c7378fb700b2119c9ec827929724aa47e94059803e026c08f8b3f1cde18047e480610c52013c028952308f213fc75880a70892130c7ce80591e3e04c47bd8993024e2fe479c858120ba0654089409f8552038a04dc71f00c2120400f806109fe3ac4919809f0136029c26180b522ea24dc499899b12a61adc05bd3591ef102d67b28ef30b0601dc50a86911eb1027e03084ff1d62180427f81a9073650aa04dcf6707363dea047c4ff00cf0aa4016854a80c313fc03082a900cd0186210801f1f0a3eac030809f1f52002477d80770e3e026c47995231f4a11e42258b5b0d223dca030c8df013e007c7d58fa91ebe002477d84d70e3e396404d811f011e10bc03080b502be07845be8f730332423a030cf5f0c1a23d47d88fa50b1a018205acf311f523c5c05a87e90fe5023e7d483e51f2a023c05b89991e6245e40c483fb02aa149c81b8f16813f0024300809a811f0f9404f8f94803f13fc00f812b011e042a095c4ff003e00b427881b70171042e27f80e3805a0722033c02d00cd027e13a86b4803f002400f84ff039a17d464584f10172027c071847b098613fc38f850712a205d4a1540ad9f0202b4795409f89aa027a00fc10b09e2007a065c26d2a41001e38f8e130d2213fc095917d1506264c003803b22fe097c8f9836f06e6490c777401f839a070400f81b5017200242e580e30012384c348847b09aa025412485a5098613fc31481bd04da43bc0cf9389195e47cc065803b27f906f638f847b09aa45f44cd8957037907060da84f1038200242d280b91bca02e400485cb012a038c26a847b170a24cc4a981bd87be032e2619524803f06d400f80ca821706d427f810b036a019a065c06709fe042a033cf4909fe033404c80ca803f06d400f81bd00ce002425c84f10385073600481b50135070e0da800901724afc071847b0e1a130c27f9389046a47ca033c1b5003e06d427880090e1a02e46f2806701c50706004809a837b13c40da801f036a002405c92bf09fe000c07180090002025409541bb86da41ea0dac4f1037206b62fa80b880cf12e426180671df604e47d741a99de602547a0413182623e720cfc7392aa9037e02384d90c96037c09c40ff8442238c07f419d89fe322a0ccc4790399064e215955681eb099407a40d7a506035a0c0c583017505d644b84bf089218a438f839282cb05947db416f914629920b6c03d250d05ae9d8896f241d05a63488bf925f505967ba8f3300f61a5c11f4161805e3f6a09dc6970275057619e94da82b31c4c7834157a2561be440483d4829b13e4775414997ba25745ea413b850e2db209cc71305e611fc9654027964a1f64013413186f63dea096d16320b902d60a580b4825709b477a4129903235aa093c26d02dd0496022897482430a1c7b9411d8232113a088c04d034e0a4c0d083571d5d043e2ce91da81fb136c04289590a0d03b65a5927481bf123c25a402d805a) (ReplayFast.packedGroup 6 0x1d5402985cd0b9e15249a882790506071c16e4033815a1a4401980538bd2026a019c4c70c521174497893b008e1384234844900ee22c444e85cf26a209e416f400782b200cc0038fad09e2182c7d58f4909ca060c30584f11f562e6c2a285fd0c123ea45238fb125a649ec1a24007a466014c0038f20811f024c7c740078c163d4c2788fd10bfa001c7e540538892131c02984f11e3e182c786818309ca2e6c2a280770bfa3c7405a92b480a7014c2fe84f10c16026404780931ea1023e04782710c52024c7a7852d122603063048f568133062c7c5408f9e82024c7ad40538c5213cc0298255088a2e6c24282a90e762c14210952b094a132c278860b0ab618242b28073215609344d994b904721c0450c813f02e61fe461d403382b2019c222803302a9016e0478098806702e404b84c70c52112401d805b090e13c4019908f046e020c04d80ad014e1a440d28a2111a100ce019854509e2026c2728077015a029c05b869103064ad202dc4f1013602b430084e5098e1124348805b016e52cc057405b8c52121c0408083016e09ac0c1805b01ba07dc17d8d2880b7079413585970076131c019855b0aa60c14278848709e6014c12a80d91006059c6e484a500b617fc055871d0d6e265c46a893303fe030494e405b89e631ec6038c0d00b6100c3e1823918fa315c39c884701550566479815902ea063c60d419598323e120c7c18f0c16064e7c780931ea5063e278860b0316063c0498f42831f1a44133818d0c521c8483b8f1e831b1a4426284491442264c930418b8b4a3e347a28f1312ca06263148583031905d630581610bfa05960498f4e82c317f47c5415991e60556016812a826f04dc0aa8a87058e2a72070c0e10321055609b82cd057e2b0a034c27100d105163f4871d0d6501fe03f859701f504e60498f90826f2a3c5a982c3156504c663184a925d903ce0b1803f2a5603ccaac412d84ce02b200ec01d1fa901d605c938308924a54056401785be005c172403d8d2218a401e826b03ca07cc03a409f89d21214029809e812302447c3412b81020722093c147015d000e2d280030171023e0be808e80271c3c00940eb868e03aa092c4df031d039e07392ee82431944007411f81ce0aea08dd173001d045e8a6800e82271ccc0074017802e0dd2088c71910b1043626f822881d70f8407540498e2a0122085c28d102503fe2d0838081fb13148c440f78b6e12342d8409983160262073c4cd001d023e0c1808e81c7024c7c240cf8b2e039a001c003019d0276001809c81bf000c3a540dd80063e6206cc0031cc503360018e608197000c7e240bd8006399205cc0031f8502de0018f4c815f000c79a40ad80063dda055c0031f8d029e0018fbe8137000c7e040998006428a04bc0031e350256001911c811f000c839408980063eca041c0031ec5019e0018fa680c3000c7c440598006399a028c003203d00de0018efe805f000c0168f4c803b3f3c9078f24800700740178037013213fc004802d0006003c7aa4037803a002401784ff0006003c7c8401d805e007427f8003001e3c1a017c059009a13fc01782a9005a1c6c0288037097e1364001800f0902020c020806709e2121c27a9391032e4f0c28385450c8a255c4a789a9128e52947a180611ef60e542ea8f2a80cf13fc033802e810700dc2408059009a13fc01782a9005a1c6c02884bf09b2000c007808f09e2121c27a93912786141c2a28951129e225c4a394df028a3d0404185d5007e0e54794405989fe00bc15480a6805f014401b84bf0892136427f8003001e01640048f8b09021c4c09b8f130a0e25444a7889729be3d6c7b7869727620bf4017405980a200dc26c801d09fe000c0078f011dee05642408059049202248d4809b1dd9022602c8037003a120427f8003001e05640288f01097e136477e81370a0e3bb44a781191276049459f4059812a00da028c0510156025c04c804109fe002401680030d52022402c80b880a302ac04c8037090202ac27f8097001200b425f8050815713fc04b8009005a000c01b84bf0d520224240947512a2225ca6f8f5b008202ac7c38059890e0162055c097001200dc24084bf28ea25444a7893b12ae26a4389804d09b2192c8eb8f6f0d2e468c37286e304f21734a6c9186812f025c154810a814f00b40664097806e12fc26c801d000613fc0078ef702b2120477a80950a0e255c4d488f3003a000c2ff8f0909fe003c0ac8efd0c9633bc2f48f02812b007424084bf166e3bca01bc095001200dc04c81c5012b007477d405184463d0201bc4ff005a3d22017cf2d02223e3200ec097006e020427f8003001e3e44a18803709fe000c0078faf090212fc00e82491cfe39f473c804109b61aa4044802f211e2e3c08f860123da3f6c7dd8bf71f9a008c0228051009e2bfc51a872901b218dc16e809b04f23c8c07e820d016e05ec7d085f507b604b405680bd1fa500de04a8036813f4f0c0d040619e2204dc7bc4037810213fc071801d0006010426d86a9011213fc007824911e602e48f68bf72a46047c0128aff01b211e410786370e2600dc26080610892027c18580a7146a41ec16e85f507fe04b409c8164814f130426d81391cbd027e00e88f32a4611e401b806109821c4c26d809b02723c62030c7130242037c7d24037803a23cc389952308f2)))) (q (q (ReplayFast.packedGroup 6 0x3eaa02ec09d001a000c06781830c163d2c7a480030c1618247ab844b0b061314388805c819f000c304800d050e1a5c04e80cf0b063ef405484c51f61033e2738099130626a4aa9409da55a000a006c003255a00347a184e7000617c47bd81830c123e0404c897f127e3dd46388f72801b182c001c5a500c6000c0068089019e026c0c3858301e6037a006c0ad001a00ce47a8096801b037c34b80cf0136000c0c384e700ee43f446380f6800716940318003016e033c04d80df012601840c18583001a23d44798097010603bc033400d81e60222001c00d0106000c067809b0b06037c2d2806700c6112401980ab0e2202b402ec4e700ee1a5c6e5813a806700b421c873f1685000e30680df01721c24067809b000e02ac3a288210fd2052405c87e9019e026c06f88210e121a3c001858309ce01dc48280331352256c371865f10ad00be14380ac801b02bc05681ef019e026c2c180df09ce001c03b8081050e1a5c0f2810501ba057c083800d04c609ac02e8061017210bc0ab860d01562084388813b1342269447089071302098457c8b1b01320dbcabd817b112a4852006c697050e139c834800d005d017617b81e501be1a5c14380cf0136160c273800700ee098c1358061017210bca478157013a1f7c404836f0156098441088e511ce45e44c089050b5a4bac04c8b610f1203aa017c15f0d2e0a1c0dc809b09ce001c8c0805d20d223840bd89a101fe00bc21781e10c1a15ec055883710422db45b0885517cd041e2d28062820b037c34b80cf0136139c03b822111d203de0118066819303240cd40df800e032a067c067019e24f400380cb09e231c404440cf819e00ec29684c5112e2ef422d40cf81be17d404b80cf0172019c02c8007019602040e484f102321cfc044804701fa020c1248017167d03ce05480ac81bf02ac06f8067000e032c23e864b0e2208b405640cf80ce001c06584f10112139c03b94a1019d037e278808881a711f4067cc71025e24f2063d39d01590316273816f010902c693d809881530a1c082834a80530bd401480b122c6115204cc5832679023e244908080eb14b4819849101ed01ae347803280cb1e4c063405b815e020c04480ad0b0a112c26f81d2809f09ac0b4403d8c02029a00ec60b0059001e003860b000e17d4033809b000e003c05c93830892183430080ab014e18a401986910159001e04c8007003a0652003c03d0be2007401e804f000e17f47d68f5f1f2a09d41f2860911be11140944007803a00f40278f491f56060c0408007035e3eb439d860911be11147d8871d1959001e003803d0e76020424480f2809f001cab1803d80ce007600e803d0be2003a01ec01d007a17c4095403d803a00f402785f1270602e405b80a7015e13c4314858502fa0224a5084e1008e01d444f893d010a4d0413c8645070e02ac1f1896f12e6451c4998399158d013e2f4801c807b0aa4210801d000e487c2f88007015214dc9c180b900b21344278811904160224a5080ad062600f404140238892131482b401d8132016c011804f003a04fc7a98f511e9e06347a1401d811e03140328175012611247968f6f028e182400e4065811e03140038065098e11240ba81890b0613940498bf904323e0a032c4c70152046401f844f02c6034c293806b00ca3e347b381071ef501960c4858309ca131c224809317f201947ad406b898e3e2c7b281071ef1013e02d82a908421cec2768007091204645828073124a1294122824d009e4d541a194b91a6e0b8202dc0230892001c0409383013602e405b80a709ca060c2c181c911ea0224a50862900ea227c49e897d26a24d042eb82790c8a207c37e8739015600cc348942a8067288401940238bfa001c29e84490102033c02d81af2706026c05c81c9016e02bc47a84e50b160224a50862900ea227c49e897d131a4d449a082790c8a045437e87070e7202ac2eb8023046e092416d84450d16212c6524023823200fc035802323ea037406f849d28550456272881f29e1001e0038099a666003a019c9930289007626486910126160c5108f9312de0452003c01d1f5a001c00e80670066182c7a440338bfa06e47d28fa90562291c22584e10be218247d58fb10b060d144b78bf91ee500760038033003a0264789809302b1026600e860b0326182c01d801d013204fc7a5825b1e8502662fe801d0c1617c4049809883170544296903303aa24d42c19179250a3f520c4c0931edd05d60498f8a803b17f400e81590076182c2f886091e9e3d4c7a58f511eae14b42c187e908fa284200ec5fd0892007478e8f211e3213242f8860909c23c7c79285830fd23c44314871d0d222fe44c986b2803b1cec2fe84ed091217c43048b05097a129400e8fb91f964f4c7e8401d803a3ed47db8151031100769aa803b05521084314847d08ba24bc49a893b22f24d0400e86450e3a1bfc9208de3052211149338c7682b3182c786413f8c163d12019c1550066001c03b80b9012e4e0c05380ad00761a4409f809b294218a422e8937133605142f980aa827f0224571892f016b528489640338172025c0038033098e020c04494a1007a02b2019c03b01125284263862908ba24bc49d93410c8e193402384e108d2112403b80ad0d2222c4289889d126e256c4cd80cd017a092401987070e721acc05587c50fca) (q (ReplayFast.packedGroup 6 0x30c063c2fb012d03161378060818707bc1c680e5003214ec18e85bf1845030600f80670186025c060809b02d602b2060d45b0181030e033801f1d62003c06540c1815e019c0608097013613c4a50936c818305fc94680968007000c24b40bb80063fea05cc0031dd902d60018ef08157000c78040a980063bba04ec0031df102560018efc8127000c783409180063c22047c0031ded02160018e308103000c77a407780063bea032c0031e0901760018f0280a7000c7794051800638ba00cc01f0032013e007804b9d62019a010c925090e01240444019815a00842ff80ab003e00240338eb1004201542f48018808f02ac27187190185008601081e50066098c03380ed019500ce00f800900c1008600f800900c2000401380dd0196008400f8009005a019c05b808328a6025c0b5809b09e2022405a8023813a24da010c0cb004e0374000801f0012018c01680b7010602bc09385850046026c278808923460082011c041003e002401680b700ce1a5c03d84e302d6008c04b88c7061a046496b88f6804f032c0008063004e00cc04d84e301ea02ba019c2650002018c2788089020202ba013c38d0002007c0048063005a0134023809b09f2069c1c7859d021e0fe4a63922d004e486411585e7006606842b081790612180a023c01f001200b405b826500ce138c2c1827d0d2e007c026844902d641a40f181a1012d00f6a2d801e806f018409680b88067128c24f931a805f02dc0578143012d00864d08124803f000c01b4001812a0004003c0071f15005e3a084892ac63fc41248041004a007c1ae91c8800f000c0048f008003029c000800705521b647da848517810006003804d09de446c9dc86d9002e39a4000401785520612000c5f10002133400393b90db2118ca76804d09de446c03e82a90c961224304804b0a1a00ac02083ad00e615ec18a8cff18be47f46008d4f08fa4422000c0011f95001e001800706fa3fd2003c0030c160142000c003014e1c3c34786a91e024ee4188827900023ea49df917d0c8a264c4a492e909e23f22000cfb500023ea2001c0030042001c03380170112528406340218006008402e40038bfa000a003c003000e00847e985eb0195000e00180a7004217c47e44021804200bc001803c805f008405b8183002e001c065804f01561c2c41080330112011c01780c4809f00840274033804202b40748061006623cc041404f800617fc0534033802e001c065828729a609ac8bf89932a22019a010c017000e000c2fe8fcd0d1e139430586091e9e3f3c0c1870b104200847da93bf173619142a28ba4804317f40018017000e3f343048fcf0c163d3c410870b0306011c1f580c4802f008403b80168043001c00180331f9a005c0108741099a17c49fa8fc90912182453b8fcf224e507c9dd8064806717f400b4021802e182c00b8003004217f47a74021802e000c0498160802f005c05c8003014e008430080b6804300cc05780210112000c0538053000e032c00180a70bfe02acab2897f127e31c403340338042000c05384cf00b203640038081006620440b384330bd2076429d84fd23a201fa019c0210112011c00380cb09ce000c05380dd015a079434b828704d2439c0c18052804307bc01980dd015a001c06588f500ce008404b40338006029c2ff80ab009e02bc01980070196139c1aa805d89e2026a027c05901b2000c05382470866566c29d855f23a2559c31f861b08e9005e027801702aa02b400180a70bfe02ac00380cb00ce1c4402e88f30111005e027801700ef000c3024017800617f400b874100ed005e00b85fd000601de7c580030c16059200bc0030bfa39ac12480172a9901ae3b7875b0c6a002a02ec64b08fa08b2027c083000617f47b2401d82160a34353400d8b361f4c07d40038006001c305800d0992007402784490c52182402e80771e963d5c278806b1ea101de00680070006182c00e804f0c52182402e8449099201dc7de806b0be23eda03bc0070006182c006801d009e18a4304805d0892132427888f500ee3c7c0358f2480ef0034001804f0c5218240c5405d9eaa3eec27888f503163c8a027c01d001a000c30580071f4a3ebc7a484f11736139c7d585450306024c9698f8512fa18249ff89d91f62237c0fd401d8006182c0278f4901c6013c00680030c123ec400e8625011e237a00ec04f001a00742258003099201ac2f88faa809f0074270800d00ee034a00ec003000e00742f88fd2803b001c001860b1eaa04e40038faf08fa000c3058f55227e3c8c2c1800d0c52138422584c90c12558c7ed8f6b0fd2013c7bf400d801a000c00e85f11fa1007600680071fae139c001860b1ea6060c3048fd90e2202644c189a902763df2006c007001a000c00e80851f1a024c02e40858be2000a00ec01d010a00340488f85010a024460c409d93520492048c00d013a1314224858309ce000c03b8f6f1e8a1a5c0c180a901224ad204ec4c50892160c00180931e8602ec0604085801a007409c8f54803b0074006c00d000e000c9568fbb008e182c7aa85f11fa6060c2c1848914ee134c7d784c5089211f489f8f232ac64f147b582370c5e186449b892f1efe235c44e8861183a094c042400d800617c4006405d8c163d42006c05d001a1a5c1438003013a3edc023864b0c123f5438884b508fa) (ReplayFast.packedGroup 6 0xb400e4037801200da04fc02d021500ae016802a813b002490c409b8012259204cc02d05dd025e00482b6812b21d40014093a2ca000a048c00918bd023e9948002811b047c001408ba71a000a044c2990005021e88d8002810b163c0014083805a0a6a040d3b9000501fe004909080fb00b4146407b811a000a03cca1d000501de8c3800280d700243a3405780ae000a034c0091f09019e0048e5080cb00b407d406380123cb2030c0090885017e004824e809b01340014035805a00d202ecad50005016e045800280b328e4001405580123e32029c0091f2101460048f12809f00247a2404b89de000a023c0030012011a024c36b0e79011e8b78aff074d01160018057044a28e2021c00906560cdc2214013805a000c12c801315a900f61a0833b036100ee00481b280730cb491a403389c6131405892ea800b3f547b68fcf1f62001479240098012000a017c14d000500b603e8002804f056c4f4805e804b138c04c402380fa13bc07d401f8c16002a007c8390356003a00cc00308420aa404387710ebe0ccc19382a3091218fc12782888017002c016401789f213ac00f40138802017a008c4ef01ae28e2007c40115a9002e004801e8007004c04a800308fa01da001c017003e122400880930026025400780ab00060194264800b0032023c7f88045252e160c0114019802602540088093000601940528080802f01ec040401380ee007c278805d0026182c05a40138026003c055913f0172004404984e30892000c032868f0992007c5cd809f0a8a527c0544015928e2782009c479003e13a400180650022024c00780ab0992002c9ff93bd09e2023c322805d0b06004c0404011803e182400c80b5003e13b400780ab00060194264800b012201dc22485f100ba160c314871d031602e402180110e76023c972809501660202008c00b0006019400f85f100ee003c0558019016a18a40c580b9008613b4972800300ca024438e80770c52007c2f88011001e02ac3f484ed012a11f46f88de302621a8c64a40118912007a001c00b003e000c0288085002d000e008809302420044049869d003e13b4266800b00a2021431a8637002a0044049811301ce002c00f84cd0022024c276802f011e1a7408980410006046c07d820f026e036c0c84003801e02ac03b80a90b0a18943ef80270172002c020808500a2007c008809309da00bc040808f0d3a044c3e782c5274e038428f8025061a2e5c04e800302050096005801f0022024c276802f0d3a044c107802503d2089c9128483139500be0088093003e13b4089869d0a0a13349fa80d10241009e0a581768043044c0734011803e002c03b8051010a0104244801700220254325847d0102023c36c800b04fa0a845fb8d888023007c028800b010a005c047800f015601dc262844909e2182402e809103020202005c0770022007c01080930e76002c04a84890c12045c04880bb088a019438e847d1bc5008600c80b50016025400780ab004202e423e801f227e008e2f8805c8043007c244800f0156002c04a8053124a011407e40198c16007a008c08f0022003c05540118016025402984c50c3224dc4cd80490126007c24481170c1201940348090801f17f400f400b80ee014c47a80b9003e13c4305805d016a00142fe80aa800b160c0774001800a00f404d8067004e032c271800b0106007c00480610892003c00089e50b06074c056400f8bfe011c05640058016009c00f800900320014000853d001e032c0308083015e025c04d8b09015a23144739274801f009c00285e9000100160058027003e00240658061000a026c278810700b5001605781270b4a018c0bf80270196138c03c800b010602f406680190a4e008488c915712de25cc00280110146451c4a38ebd204a24cc09a946929e21a4c2cf80671222118431989208017007c15180270012006401080dd00b2008c00580010a6a14ec40884cf001d002e01080dd0016047406040238096007a007c5ff23a20154369400b803e00240308059004e032c02082a30032149c03e802101ba019c758802f13ca4e2429a853b001601ac05680970c4a0a7c01d800f09ea117c0118088805f007c0dc80671d6202bc02c82a3004e0064293802101ba00cc00093890a6a14ec00584cf012e00bc8e88625014200ec01c8461013649bc4974033815e009c06580190a4e007c09385850066121c278939101361514271911902fe49f2019c0af0b0a007c033844900f2002403080270196022426f80ad0e2a192c70c4027809e007a010c021003e009c02580830082007c15180a70066019c007c05908f2133c007801f00fa013400c94a109ea035407892d900fd00ce00c8059003e0a8c05692db001e032c2678033003e00e404d94b5015e01fc27a80890e2a192c0864027803e0024030801f00ce3ac40078027015900e603e83508043008401c80a78a7a006201cc039029e025a01cc1b900420e3401c80c302e100e600f8009018a0e340f780191952031c6114021803e00840278000804300e400f80671d62003c262804d0012018401080ca80730064293801f009a029c04b945b253e0bec01c80af02f60322053c0cf014e026c069809700ce029c00f800901f20182069c0190a4e23d403394a102d9033e0a980a68187030c0a7921f012d030e00f8009243e))) (q (ReplayFast.packedGroup 5 0x5ec00d85f10062054478f8111002a0092018c00b0096013402d817b003600cc7b38f1f0c5e01d2003c001003e1f7c005804b00d2014c0278007009a006c02d809b00a205ec019928d00aa0024031402f811a3d7a00ec01b00150036025800c8037122401f40178016122404940138be2002a008c00b0096210400f80490002002c025801f009a016c4208087002200c43d6805900321224035803f005617c400d8013143200bc9fb883b099a1bcc9cc8017003a05cc613936107aa01fa00ec0010056006c01f813d011205e409192c107a1005e000814100e1004600585f10002007c00b801d186e002c244803f12be3524025804d00b60064420803d00be0004244803f00760b2c66982d11af2355c8fe80110cee35b201ec001007a01743fc401d8016122400e803f823200fc036401d8002007c005804b009a016c0bc81730266017c000800b1082005c2448d49009a01640308d7d10aa35e428480230d821bac00e40618af6491c039405f80323004a1a87ab00d60d7a00bc0170016012c420801f009301841b18067265d005e005848900be005caad804880bf000400b80490f56002c00c804b008a0da4026805b00f20214244805d02e61fe4618884d184d01269328108802f002c42080170a160124601806f10960046000850923fa01246b48d53008a0064025804d0102016c00885dd00be0d9c3d786611ae1017e000804d008a0204008804b00fa47f40248d691aa62fcc03681cb007e010402f835b1a5601dc04f8113005901de000875d0f2a168c6ae808f08ae02fc81a406f8002005c00588410092300c8fe850b1a7a351433b8d3e8093011400c87ab06d201ac02f40178016122400b800b00e615ec000884b009621046a98c03199e0b2c284806900fa15bc9298d5d08ae35a200bc0010016012c0398841198a34f400b8c030a1201f4929867b1a7d005e005804b1a7a013402d808100320124118866f1a810036009804b002e0032000c01f0bfa000201cd595007201b403980412439018604a806080cf02540414037806e019c73b8e7300ed019e037826700ce108401b807780d6025a037c037012e392c726806b809601340408489008200ac02d401180460044375806a80bb013401f805b00ee00ae037836700d9009e4208026803b12b400e400d801a00aa00bc01700b901263d58048811b307c034406d809a01b2037c04d00dd020e1b08060801f1afc222400d801a003a02ec5db0bc2020c02e402fa002500402e401180960234016400b8016000600080b680130024017400380120044001400f801e000a016c009074e000a011c02300050036016800c803b) (q (ReplayFast.packedGroup 4 0x3ec2002c6090015000600080031f9e3a0c792804b009a016c04080191faa44fc23c802b00820012001c00b009600440038037004201340408087013a000c2bd932e800700040058011000e005400f8037009a00240128841099a007401080030102012c01682310086021c04e805b004e142c006809b19fe304c0078133004500360058011000e005400f8081006e013401288410042012c0168043010e0274266800d08260b04236400980160044003801f006e0084004801a802b010400a80070022002c02580370042011c022802e802b0104005804b000e004401b8021002a002c0258011006e133431a863700ae0cfc0f480350052007c31b8841065648ec005808b067e133400680070032012c021815d02b60b1435f8064800f0044005804b000e00dc00b8057067e01ec022803303d200c402340338082001a018c04b099a01f400c8041274e0e8404c40178002002c0088037099a012c03e8841005e494c00b402f82420056026802c800f000400380110122007c012800b006e00bc3ef80310912045c00a8f6a8063001c00882630002001c0088091003e0094005802f006e1f7c2448117002a3dfa003c011006e002c9998006804b013c7a182631e81006e025804d010e016c2448081099a17c401c8092802b002c025804d00b6) (ReplayFast.packedGroup 0 0xa007c0018007003a004c000800a8007000c7ab40078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39296 : (runProg 6 (evenMask 217) (s39296,get4 s39296 0) p39296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h68 h70 h85 h86 h98 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3193,Z7092,(R u1 Z3 1)⟩,⟨Z909,Z4098,Z909,Z909⟩,⟨(R u91 Z1597 91),Z5057,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 (R u108 Z2474 108) 112),Z5812,(R u112 (R u108 Z2474 108) 112),(R u112 (R u108 Z2474 108) 112)⟩⟩,⟨⟨Z300,(R u112 Z3309 112),(R Z7422 u85 85),Z300⟩,⟨Z1160,Z4248,Z1160,Z1160⟩,⟨(R u52 Z1830 52),Z5184,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2666 52),(R (R Z6098 u6 6) u70 70),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3570,(R Z7739 u98 98),(R (R Z589 u4 4) u44 44)⟩,⟨Z1329,Z4428,Z1329,Z1329⟩,⟨(R u8 Z2021 8),Z5404,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2856,(R (R Z6895 u6 6) u70 70),Z2856,Z2856⟩⟩,⟨⟨Z732,Z3754,Z732,Z732⟩,⟨Z1483,Z4588,Z1483,Z1483⟩,⟨Z2276,Z5528,Z2276,Z2276⟩,⟨(R u57 Z2952 57),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3219,Z7161,(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z4134,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1634,Z5087,Z1634,Z1634⟩,⟨(R u121 Z2529 121),Z5866,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3386,Z7462,(R u1 Z411 1)⟩,⟨(R Z1197 u85 85),Z4304,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1890 101),(R Z5221 u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2734 101),(R Z6352 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3613,Z7809,(R u108 Z610 108)⟩,⟨(R u27 Z1365 27),Z4472,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2106 121),(R Z5428 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2872 52),(R (R Z6914 u6 6) u70 70),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z760,Z3820,Z760,Z760⟩,⟨Z1510,Z4634,Z1510,Z1510⟩,⟨(R u101 Z2322 101),Z5584,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2999,(R (R Z6990 u6 6) u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3264,Z7232,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1016,Z4172,Z1016,Z1016⟩,⟨Z1656,Z5113,Z1656,Z1656⟩,⟨(R Z2592 u98 98),(R (R Z6042 u6 6) u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z478,Z3445,(R (R Z7568 u85 85) u98 98),Z478⟩,⟨(R u8 Z1213 8),(R Z4352 u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1907 37),(R Z5313 u86 86),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2781,Z6474,Z2781,Z2781⟩⟩,⟨⟨Z671,Z3649,Z671,Z671⟩,⟨(R u91 Z1392 91),Z4516,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2162,(R Z5459 u86 86),Z2162,Z2162⟩,⟨Z2901,(R (R Z6932 u6 6) u70 70),Z2901,Z2901⟩⟩,⟨⟨(R u8 Z782 8),Z3861,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1530,Z4690,Z1530,Z1530⟩,⟨(R u112 Z2369 112),Z5703,(R u112 Z2369 112),(R u112 Z2369 112)⟩,⟨(R u57 Z3106 57),(R (R Z7011 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3292,(R Z7321 u85 85),(R u68 Z177 68)⟩,⟨Z1068,Z4210,Z1068,Z1068⟩,⟨Z1737,Z5152,Z1737,Z1737⟩,⟨(R u52 Z2650 52),(R (R Z6069 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3519,(R Z7650 u98 98),(R u27 Z522 27)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4388,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u37 Z1971 37),Z5361,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,Z6618,Z2824,Z2824⟩⟩,⟨⟨Z701,Z3713,Z701,Z701⟩,⟨(R u91 Z1425 91),Z4551,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u112 (R u108 Z2254 108) 112),(R Z5480 u86 86),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R u121 Z2935 121),(R (R Z6950 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z824 u72 72),Z3887,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1559 27),Z4722,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u112 Z2418 112),Z5774,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3160,(R Z7040 u85 85),Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3199,(R Z7108 u98 98),(R u1 Z9 1)⟩,⟨Z924,Z4106,Z924,Z924⟩,⟨Z1619,Z5069,Z1619,Z1619⟩,⟨(R u112 (R u108 Z2478 108) 112),Z5816,(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩⟩,⟨⟨(R Z347 u72 72),Z3319,Z7431,(R Z347 u72 72)⟩,⟨Z1169,(R Z4256 u86 86),Z1169,Z1169⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5189,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 Z2672 52),Z6162,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u108 Z595 108),Z3578,(R Z7758 u98 98),(R u108 Z595 108)⟩,⟨Z1345,Z4446,Z1345,Z1345⟩,⟨(R u112 Z2051 112),Z5410,(R u112 Z2051 112),(R u112 Z2051 112)⟩,⟨(R u52 Z2860 52),(R (R Z6900 u6 6) u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z744,Z3763,Z744,Z744⟩,⟨(R Z1498 u85 85),Z4604,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2290 37),Z5546,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2956 57),(R (R Z6974 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,Z7177,(R u65 Z28 65)⟩,⟨(R u91 Z971 91),Z4142,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R Z5092 u86 86),Z1641,Z1641⟩,⟨(R u52 Z2553 52),Z5871,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3397,Z7467,(R u65 Z437 65)⟩,⟨Z1201,(R Z4316 u86 86),Z1201,Z1201⟩,⟨(R u101 Z1894 101),Z5282,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,Z6370,Z2753,Z2753⟩⟩,⟨⟨Z639,Z3618,Z639,Z639⟩,⟨(R u91 Z1379 91),Z4490,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2126,(R Z5437 u86 86),Z2126,Z2126⟩,⟨(R u52 Z2876 52),(R (R Z6918 u6 6) u70 70),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z768,Z3824,Z768,Z768⟩,⟨Z1514,Z4642,Z1514,Z1514⟩,⟨Z2346,Z5596,Z2346,Z2346⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6995 u6 6) u70 70) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3269,(R Z7251 u98 98),(R u1 Z103 1)⟩,⟨(R u68 Z1027 68),Z4180,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5124,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2598 52),(R (R Z6048 u6 6) u70 70),(R u52 Z2598 52),(R u52 Z2598 52)⟩⟩,⟨⟨Z495,Z3452,(R Z7576 u85 85),Z495⟩,⟨(R u8 Z1217 8),(R Z4360 u86 86),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1913 37),(R Z5319 u86 86),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2793,Z6528,Z2793,Z2793⟩⟩,⟨⟨Z677,Z3666,Z677,Z677⟩,⟨(R u27 Z1396 27),Z4524,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2188,(R Z5463 u86 86),Z2188,Z2188⟩,⟨(R Z2908 u116 116),(R (R (R Z6936 u6 6) u70 70) u98 98),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u8 Z791 8),Z3866,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1539,Z4700,Z1539,Z1539⟩,⟨Z2380,Z5738,Z2380,Z2380⟩,⟨(R u57 Z3118 57),(R (R Z7022 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3297,Z7338,(R u68 Z187 68)⟩,⟨Z1100,Z4218,Z1100,Z1100⟩,⟨Z1787,Z5156,Z1787,Z1787⟩,⟨(R u52 Z2654 52),(R (R Z6078 u6 6) u70 70),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3525,Z7661,(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4404,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1985 101),Z5376,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2831,Z6702,Z2831,Z2831⟩⟩,⟨⟨Z709,Z3719,Z709,Z709⟩,⟨(R u91 Z1429 91),Z4566,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2259 108),(R Z5496 u86 86),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2939 121),(R (R Z6956 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4054,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z4728,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 (R u108 Z2462 108) 112),Z5779,(R u112 (R u108 Z2462 108) 112),(R u112 (R u108 Z2462 108) 112)⟩,⟨Z3172,Z7057,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3204,Z7116,(R u1 Z16 1)⟩,⟨(R Z931 u86 86),Z4114,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1625,Z5076,Z1625,Z1625⟩,⟨(R u112 Z2485 112),Z5853,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z352,Z3327,Z7441,Z352⟩,⟨Z1181,Z4272,Z1181,Z1181⟩,⟨(R u37 Z1879 37),(R Z5193 u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2710 37),(R Z6194 u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u68 Z602 68),Z3593,Z7773,(R u68 Z602 68)⟩,⟨Z1352,Z4456,Z1352,Z1352⟩,⟨(R u57 Z2070 57),Z5415,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u52 Z2864 52),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z751,Z3799,Z751,Z751⟩,⟨Z1502,Z4612,Z1502,Z1502⟩,⟨(R u101 Z2304 101),Z5556,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),(R (R Z6980 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3247,Z7188,(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z4150,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,(R Z5098 u86 86),Z1647,Z1647⟩,⟨Z2560,(R (R Z6032 u6 6) u70 70),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z450 65),Z3425,(R Z7512 u98 98),(R u65 Z450 65)⟩,⟨Z1205,(R Z4324 u86 86),Z1205,Z1205⟩,⟨(R u101 Z1898 101),Z5301,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,(R Z6442 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z647,Z3633,Z647,Z647⟩,⟨(R u91 Z1383 91),Z4500,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2140 u44 44),(R Z5444 u86 86),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2887,(R (R (R Z6922 u6 6) u70 70) u98 98),Z2887,Z2887⟩⟩,⟨⟨Z773,Z3835,Z773,Z773⟩,⟨Z1518,Z4674,Z1518,Z1518⟩,⟨(R Z2352 u48 48),Z5661,(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7000 u6 6) u70 70) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3277,Z7267,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1044,(R Z4194 u86 86),Z1044,Z1044⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5133,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,(R (R Z6056 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z506,Z3488,(R Z7597 u85 85),Z506⟩,⟨(R u8 Z1221 8),(R Z4368 u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z1957 u70 70) u98 98),(R Z5325 u86 86),(R (R Z1957 u70 70) u98 98),(R (R Z1957 u70 70) u98 98)⟩,⟨(R Z2802 u86 86),(R Z6552 u98 98),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z684,Z3690,Z684,Z684⟩,⟨(R u27 Z1400 27),Z4536,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2197 108),(R Z5469 u86 86),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2915 57),(R (R Z6941 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u112 Z807 112),Z3875,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R Z1548 u86 86),Z4712,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2401,Z5749,Z2401,Z2401⟩,⟨(R u121 Z3138 121),(R (R Z7028 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3301,Z7371,(R u68 Z191 68)⟩,⟨Z1108,Z4232,Z1108,Z1108⟩,⟨Z1813,Z5163,Z1813,Z1813⟩,⟨(R u52 Z2658 52),(R (R Z6089 u6 6) u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3538,Z7685,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4412,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1995 101),Z5380,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2839,(R (R Z6886 u6 6) u70 70),Z2839,Z2839⟩⟩,⟨⟨(R Z718 u70 70),Z3743,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1449,Z4574,Z1449,Z1449⟩,⟨(R u108 Z2263 108),(R Z5500 u86 86),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2943 121),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z894,Z4070,Z894,Z894⟩,⟨(R u91 Z1580 91),Z4918,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 (R u108 Z2466 108) 112),Z5784,(R u112 (R u108 Z2466 108) 112),(R u112 (R u108 Z2466 108) 112)⟩,⟨Z3180,(R Z7072 u98 98),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3208,(R Z7129 u98 98),(R u65 Z20 65)⟩,⟨(R Z935 u86 86),Z4122,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1629,Z5083,Z1629,Z1629⟩,⟨Z2511,Z5859,Z2511,Z2511⟩⟩,⟨⟨(R u8 Z373 8),Z3339,(R Z7451 u98 98),(R u8 Z373 8)⟩,⟨Z1193,Z4292,Z1193,Z1193⟩,⟨(R u37 Z1883 37),(R Z5212 u86 86),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2719 37),Z6240,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3598,Z7789,(R u108 (R u68 Z606 68) 108)⟩,⟨Z1356,Z4466,Z1356,Z1356⟩,⟨(R u121 Z2093 121),(R Z5421 u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2868,(R (R Z6908 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨Z755,Z3814,Z755,Z755⟩,⟨Z1506,Z4620,Z1506,Z1506⟩,⟨(R u101 Z2313 101),Z5577,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),(R (R Z6984 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3259,(R Z7205 u98 98),(R u1 Z43 1)⟩,⟨(R u52 Z993 52),Z4158,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1652,Z5105,Z1652,Z1652⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6036 u6 6) u70 70),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨Z469,Z3437,Z7533,Z469⟩,⟨(R u8 Z1209 8),(R Z4336 u86 86),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1903 101),Z5307,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2777,Z6458,Z2777,Z2777⟩⟩,⟨⟨Z666,Z3641,Z666,Z666⟩,⟨(R u91 Z1388 91),Z4508,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2150,(R Z5452 u86 86),Z2150,Z2150⟩,⟨Z2894,(R (R Z6927 u6 6) u70 70),Z2894,Z2894⟩⟩,⟨⟨Z777,Z3854,Z777,Z777⟩,⟨Z1524,Z4682,Z1524,Z1524⟩,⟨(R u112 Z2358 112),Z5678,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨(R u108 Z3090 108),(R (R Z7006 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3288 u48 48),(R Z7297 u98 98),(R u65 Z127 65)⟩,⟨Z1063,Z4202,Z1063,Z1063⟩,⟨Z1733,Z5144,Z1733,Z1733⟩,⟨(R Z2645 u116 116),(R (R (R Z6064 u6 6) u70 70) u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z510,Z3496,Z7640,Z510⟩,⟨Z1236,Z4378,Z1236,Z1236⟩,⟨(R u37 Z1961 37),Z5353,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,(R Z6566 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z694,Z3696,Z694,Z694⟩,⟨(R u91 Z1421 91),Z4544,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2203 108),(R Z5473 u86 86),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z815,Z3880,Z815,Z815⟩,⟨(R Z1552 u86 86),Z4717,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2407 u48 48),Z5757,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u121 Z3149 121),(R (R Z7035 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3305,(R Z7415 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1148,Z4240,Z1148,Z1148⟩,⟨Z1818,Z5180,Z1818,Z1818⟩,⟨(R u52 Z2662 52),(R (R Z6093 u6 6) u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z565,Z3563,(R Z7696 u98 98),Z565⟩,⟨Z1318,Z4419,Z1318,Z1318⟩,⟨(R u101 Z1999 101),Z5387,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2852,(R (R Z6890 u6 6) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R Z723 u70 70),Z3749,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1467,Z4584,Z1467,Z1467⟩,⟨(R u112 (R u108 Z2267 108) 112),(R Z5505 u86 86),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,⟨(R u57 Z2947 57),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z904,Z4080,Z904,Z904⟩,⟨(R u91 Z1590 91),Z5047,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2470 112),Z5803,(R u112 Z2470 112),(R u112 Z2470 112)⟩,⟨Z3184,Z7081,Z3184,Z3184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3194,(R Z7095 u85 85),(R u1 Z4 1)⟩,⟨Z911,Z4100,Z911,Z911⟩,⟨(R u91 Z1598 91),(R Z5058 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u112 Z2475 112),Z5813,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u8 Z308 8),(R u112 Z3310 112),(R Z7424 u98 98),(R u8 Z308 8)⟩,⟨Z1162,Z4250,Z1162,Z1162⟩,⟨(R u108 Z1849 108),Z5185,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2667 52),(R (R Z6100 u6 6) u70 70),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3572,(R Z7745 u98 98),(R (R Z590 u4 4) u44 44)⟩,⟨Z1330,Z4432,Z1330,Z1330⟩,⟨(R u8 Z2027 8),Z5405,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2857,(R (R Z6896 u6 6) u70 70),Z2857,Z2857⟩⟩,⟨⟨Z733,Z3755,Z733,Z733⟩,⟨(R Z1494 u85 85),Z4592,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2278 37),Z5529,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2953 57),(R (R Z6971 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3232,Z7173,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4136,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1635,(R Z5089 u86 86),Z1635,Z1635⟩,⟨Z2537,Z5868,Z2537,Z2537⟩⟩,⟨⟨(R u1 Z424 1),Z3388,Z7463,(R u1 Z424 1)⟩,⟨(R Z1198 u85 85),Z4308,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1891 101),Z5233,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),Z6354,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3614,Z7810,(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1372 27),Z4476,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2109 121),(R Z5430 u86 86),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2873,(R (R Z6915 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z761,Z3821,Z761,Z761⟩,⟨Z1511,Z4636,Z1511,Z1511⟩,⟨Z2325,Z5586,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6991 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3265,(R Z7238 u98 98),(R u65 Z69 65)⟩,⟨(R u68 Z1018 68),Z4174,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1657,Z5115,Z1657,Z1657⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6043 u6 6) u70 70),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨Z484,Z3446,(R Z7570 u85 85),Z484⟩,⟨Z1214,(R Z4354 u86 86),Z1214,Z1214⟩,⟨(R u37 Z1908 37),(R Z5315 u86 86),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2784,Z6486,Z2784,Z2784⟩⟩,⟨⟨Z672,Z3661,Z672,Z672⟩,⟨(R u91 Z1393 91),Z4518,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2168 u98 98),(R Z5460 u86 86),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2905,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2905,Z2905⟩⟩,⟨⟨Z783,Z3862,Z783,Z783⟩,⟨Z1533,Z4692,Z1533,Z1533⟩,⟨(R u112 Z2370 112),Z5705,(R u112 Z2370 112),(R u112 Z2370 112)⟩,⟨(R u57 Z3110 57),(R (R Z7013 u6 6) u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),(R u112 Z3293 112),(R Z7330 u85 85),(R u68 Z181 68)⟩,⟨Z1096,Z4212,Z1096,Z1096⟩,⟨Z1765,Z5153,Z1765,Z1765⟩,⟨(R u52 Z2651 52),(R (R Z6070 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u27 Z528 27),Z3521,Z7652,(R u27 Z528 27)⟩,⟨(R Z1252 u72 72),Z4398,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1972 37),Z5370,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2827,Z6620,Z2827,Z2827⟩⟩,⟨⟨Z703,Z3715,Z703,Z703⟩,⟨(R u91 Z1426 91),Z4552,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R Z5485 u86 86),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R u121 Z2936 121),(R (R Z6951 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z830,Z3891,Z830,Z830⟩,⟨(R u27 Z1560 27),Z4724,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2424,Z5775,Z2424,Z2424⟩,⟨Z3161,Z7042,Z3161,Z3161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3201,Z7109,(R u1 Z10 1)⟩,⟨Z925,Z4108,Z925,Z925⟩,⟨Z1620,Z5070,Z1620,Z1620⟩,⟨(R u112 (R u108 Z2479 108) 112),Z5824,(R u112 (R u108 Z2479 108) 112),(R u112 (R u108 Z2479 108) 112)⟩⟩,⟨⟨(R Z348 u72 72),Z3321,Z7432,(R Z348 u72 72)⟩,⟨Z1170,Z4258,Z1170,Z1170⟩,⟨(R u37 Z1873 37),Z5190,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2673 52),Z6178,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z596 68),Z3579,(R Z7766 u98 98),(R u68 Z596 68)⟩,⟨Z1347,Z4448,Z1347,Z1347⟩,⟨(R u112 Z2054 112),Z5412,(R u112 Z2054 112),(R u112 Z2054 112)⟩,⟨Z2861,(R (R Z6901 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨Z745,Z3773,Z745,Z745⟩,⟨(R Z1499 u85 85),Z4606,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2291 37),Z5549,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),(R (R Z6976 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3239,Z7180,(R u65 Z29 65)⟩,⟨(R u91 Z973 91),Z4144,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,(R Z5093 u86 86),Z1643,Z1643⟩,⟨(R u52 Z2554 52),Z5872,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3403,(R Z7489 u85 85),(R u65 Z441 65)⟩,⟨Z1202,(R Z4318 u86 86),Z1202,Z1202⟩,⟨(R u101 Z1895 101),Z5283,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2764,(R Z6402 u85 85),Z2764,Z2764⟩⟩,⟨⟨Z640,Z3619,Z640,Z640⟩,⟨(R u91 Z1380 91),Z4492,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2134,(R Z5440 u86 86),Z2134,Z2134⟩,⟨(R u52 Z2877 52),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z770,Z3825,Z770,Z770⟩,⟨Z1515,Z4644,Z1515,Z1515⟩,⟨Z2348,Z5606,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6996 u6 6) u70 70) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3271,Z7257,(R u1 Z104 1)⟩,⟨(R u68 Z1029 68),Z4184,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5125,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2600 52),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z497,Z3456,(R Z7579 u85 85),Z497⟩,⟨(R u8 Z1218 8),(R Z4362 u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1933 101),(R Z5321 u86 86),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2796,(R Z6534 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z678,Z3668,Z678,Z678⟩,⟨(R u27 Z1397 27),Z4530,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2193 u44 44),(R Z5465 u86 86),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2909,(R (R Z6937 u6 6) u70 70),Z2909,Z2909⟩⟩,⟨⟨(R u8 Z794 8),Z3868,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1542,Z4704,Z1542,Z1542⟩,⟨Z2382,Z5739,Z2382,Z2382⟩,⟨(R u121 Z3132 121),(R (R Z7024 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),(R u112 Z3298 112),(R Z7343 u98 98),(R (R u68 Z188 68) u72 72)⟩,⟨Z1102,Z4220,Z1102,Z1102⟩,⟨Z1788,Z5159,Z1788,Z1788⟩,⟨(R u52 Z2655 52),(R (R Z6080 u6 6) u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3528,Z7662,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4406,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1986 101),Z5377,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2836,Z6704,Z2836,Z2836⟩⟩,⟨⟨Z710,Z3722,Z710,Z710⟩,⟨(R u91 Z1430 91),Z4568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z5497 u86 86),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨(R u121 Z2940 121),(R (R Z6957 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4056,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),Z4730,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 Z2463 112),Z5780,(R u112 Z2463 112),(R u112 Z2463 112)⟩,⟨Z3173,Z7060,Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3205,(R Z7118 u98 98),(R u1 Z17 1)⟩,⟨(R Z932 u86 86),Z4116,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1626,Z5078,Z1626,Z1626⟩,⟨Z2488,Z5854,Z2488,Z2488⟩⟩,⟨⟨(R u8 Z361 8),Z3331,(R Z7444 u98 98),(R u8 Z361 8)⟩,⟨Z1182,Z4276,Z1182,Z1182⟩,⟨(R u37 Z1880 37),Z5198,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2712 37),(R Z6196 u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z603,Z3594,Z7774,Z603⟩,⟨Z1353,Z4458,Z1353,Z1353⟩,⟨(R u57 Z2076 57),Z5416,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u52 Z2865 52),(R (R Z6905 u6 6) u70 70),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,⟨Z1503,Z4614,Z1503,Z1503⟩,⟨(R u101 Z2307 101),Z5557,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),(R (R Z6981 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3251,(R Z7189 u85 85),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z4152,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,(R Z5099 u86 86),Z1648,Z1648⟩,⟨Z2561,(R (R Z6033 u6 6) u70 70),Z2561,Z2561⟩⟩,⟨⟨Z455,Z3432,(R Z7522 u98 98),Z455⟩,⟨Z1206,(R Z4326 u86 86),Z1206,Z1206⟩,⟨(R u101 Z1899 101),Z5302,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2774,(R Z6446 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z648,Z3635,Z648,Z648⟩,⟨(R u91 Z1384 91),Z4502,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2141 u44 44),(R Z5445 u86 86),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2888,(R (R Z6923 u6 6) u70 70),Z2888,Z2888⟩⟩,⟨⟨Z774,Z3837,Z774,Z774⟩,⟨Z1519,Z4676,Z1519,Z1519⟩,⟨(R Z2353 u48 48),Z5666,(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3052,(R (R Z7001 u6 6) u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3279,Z7271,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1046,(R Z4196 u86 86),Z1046,Z1046⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5134,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2641 u116 116),(R (R Z6058 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z507,Z3489,(R Z7602 u85 85),Z507⟩,⟨Z1223,Z4372,Z1223,Z1223⟩,⟨Z1958,(R Z5326 u86 86),Z1958,Z1958⟩,⟨(R Z2803 u86 86),(R Z6558 u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z687,Z3691,Z687,Z687⟩,⟨(R u27 Z1401 27),Z4538,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2198 108),(R Z5470 u86 86),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2918 57),(R (R Z6943 u6 6) u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z809,Z3876,Z809,Z809⟩,⟨Z1549,Z4714,Z1549,Z1549⟩,⟨(R Z2403 u48 48),Z5750,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u121 Z3142 121),(R (R Z7029 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),(R u112 Z3302 112),Z7372,(R (R u68 Z192 68) u72 72)⟩,⟨Z1110,Z4234,Z1110,Z1110⟩,⟨Z1814,Z5164,Z1814,Z1814⟩,⟨(R u52 Z2659 52),(R (R Z6090 u6 6) u70 70),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3539,(R Z7688 u98 98),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4414,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1996 101),Z5381,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2841,(R (R Z6887 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z719 u70 70),Z3745,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1455,Z4576,Z1455,Z1455⟩,⟨(R u108 Z2264 108),(R Z5501 u86 86),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2944 121),(R (R (R (R Z6961 u6 6) u70 70) u85 85) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z896,Z4072,Z896,Z896⟩,⟨(R u91 Z1584 91),(R Z4963 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 (R u108 Z2467 108) 112),Z5785,(R u112 (R u108 Z2467 108) 112),(R u112 (R u108 Z2467 108) 112)⟩,⟨Z3181,Z7074,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,(R Z7134 u98 98),(R u65 Z21 65)⟩,⟨Z936,Z4124,Z936,Z936⟩,⟨Z1630,Z5084,Z1630,Z1630⟩,⟨(R u121 Z2516 121),Z5863,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3341,Z7453,(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1194,Z4296,Z1194,Z1194⟩,⟨(R u37 Z1885 37),(R Z5213 u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2720 37),(R Z6254 u98 98),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u108 Z607 108),Z3601,Z7795,(R u108 Z607 108)⟩,⟨Z1357,Z4467,Z1357,Z1357⟩,⟨(R u121 Z2096 121),(R Z5425 u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2869,(R (R Z6909 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z757,Z3816,Z757,Z757⟩,⟨Z1507,Z4626,Z1507,Z1507⟩,⟨(R u101 Z2316 101),Z5579,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),(R (R Z6986 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3260,Z7207,(R u1 Z44 1)⟩,⟨(R u52 Z1002 52),Z4160,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1653,Z5109,Z1653,Z1653⟩,⟨(R Z2589 u116 116),(R (R Z6038 u6 6) u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z471,Z3439,Z7540,Z471⟩,⟨Z1210,(R Z4340 u86 86),Z1210,Z1210⟩,⟨(R u101 Z1904 101),Z5308,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2778,Z6462,Z2778,Z2778⟩⟩,⟨⟨Z668,Z3642,Z668,Z668⟩,⟨(R u91 Z1389 91),Z4510,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2155 108),(R Z5453 u86 86),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2895,(R (R Z6929 u6 6) u70 70),Z2895,Z2895⟩⟩,⟨⟨Z778,Z3858,Z778,Z778⟩,⟨Z1526,Z4684,Z1526,Z1526⟩,⟨Z2365,Z5698,Z2365,Z2365⟩,⟨(R u108 Z3094 108),(R (R Z7007 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3289 u48 48),Z7298,(R u65 Z129 65)⟩,⟨Z1065,Z4204,Z1065,Z1065⟩,⟨Z1734,Z5148,Z1734,Z1734⟩,⟨Z2646,(R (R Z6065 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z511,Z3509,(R Z7643 u98 98),Z511⟩,⟨Z1245,Z4380,Z1245,Z1245⟩,⟨(R u37 Z1962 37),Z5354,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z6570,Z2811,Z2811⟩⟩,⟨⟨(R Z695 u6 6),Z3703,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u91 Z1422 91),Z4546,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2205 108),(R Z5477 u86 86),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2932 121),(R (R Z6947 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u112 Z816 112),Z3881,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1553,Z4718,Z1553,Z1553⟩,⟨(R u112 Z2411 112),Z5759,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨(R u121 Z3150 121),(R (R Z7036 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R u112 Z3306 112),(R Z7418 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1151,Z4242,Z1151,Z1151⟩,⟨Z1819,Z5181,Z1819,Z1819⟩,⟨(R u52 Z2663 52),(R (R Z6094 u6 6) u70 70),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z566,Z3564,Z7702,Z566⟩,⟨Z1324,Z4420,Z1324,Z1324⟩,⟨(R u101 Z2000 101),Z5388,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2853,(R (R (R Z6891 u6 6) u70 70) u98 98),Z2853,Z2853⟩⟩,⟨⟨Z724,Z3750,Z724,Z724⟩,⟨Z1469,Z4585,Z1469,Z1469⟩,⟨(R u112 (R u108 Z2268 108) 112),(R Z5506 u86 86),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,⟨(R u57 Z2949 57),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z906,Z4084,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5050,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 Z2471 112),Z5807,(R u112 Z2471 112),(R u112 Z2471 112)⟩,⟨Z3186,(R Z7085 u98 98),Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3195,(R (R Z7097 u85 85) u98 98),(R u1 Z5 1)⟩,⟨Z913,Z4102,Z913,Z913⟩,⟨Z1603,Z5063,Z1603,Z1603⟩,⟨(R u112 Z2476 112),Z5814,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z326,Z3312,Z7425,Z326⟩,⟨Z1163,Z4252,Z1163,Z1163⟩,⟨(R u68 Z1851 68),Z5187,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2669 52),(R Z6118 u85 85),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3574,(R Z7746 u98 98),(R (R Z591 u4 4) u44 44)⟩,⟨Z1331,Z4434,Z1331,Z1331⟩,⟨(R u8 Z2030 8),Z5408,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2858,(R (R Z6898 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨Z737,Z3756,Z737,Z737⟩,⟨(R Z1495 u85 85),Z4598,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2285 37),Z5538,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),(R (R (R Z6972 u6 6) u70 70) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3233,(R Z7175 u85 85),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4138,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1636,(R Z5090 u86 86),Z1636,Z1636⟩,⟨Z2541,Z5869,Z2541,Z2541⟩⟩,⟨⟨Z429,Z3390,Z7465,Z429⟩,⟨Z1199,Z4312,Z1199,Z1199⟩,⟨(R u101 Z1892 101),Z5262,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),(R Z6362 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z618,Z3615,Z7817,Z618⟩,⟨(R u27 Z1377 27),Z4478,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2112,(R Z5431 u86 86),Z2112,Z2112⟩,⟨Z2874,(R (R Z6916 u6 6) u70 70),Z2874,Z2874⟩⟩,⟨⟨Z764,Z3822,Z764,Z764⟩,⟨Z1512,Z4638,Z1512,Z1512⟩,⟨Z2329,Z5587,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6992 u6 6) u70 70) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3266,Z7239,Z88⟩,⟨(R u68 Z1021 68),Z4176,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1658,Z5116,Z1658,Z1658⟩,⟨Z2594,(R (R Z6044 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z488,Z3447,(R Z7572 u85 85),Z488⟩,⟨(R u8 Z1215 8),(R Z4356 u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1910 37),(R Z5316 u86 86),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2790,Z6488,Z2790,Z2790⟩⟩,⟨⟨Z674,Z3663,Z674,Z674⟩,⟨Z1394,Z4520,Z1394,Z1394⟩,⟨Z2170,(R Z5461 u86 86),Z2170,Z2170⟩,⟨(R Z2906 u116 116),(R (R Z6934 u6 6) u70 70),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u8 Z785 8),Z3863,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1536,Z4696,Z1536,Z1536⟩,⟨(R u112 Z2371 112),Z5713,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨(R u57 Z3111 57),(R (R Z7014 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3294,Z7335,(R u68 Z182 68)⟩,⟨Z1097,Z4214,Z1097,Z1097⟩,⟨Z1773,Z5154,Z1773,Z1773⟩,⟨(R u52 Z2652 52),(R (R Z6071 u6 6) u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3522,Z7654,(R u27 Z531 27)⟩,⟨(R (R Z1253 u72 72) u86 86),Z4400,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u37 Z1973 37),Z5371,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2829,Z6622,Z2829,Z2829⟩⟩,⟨⟨Z704,Z3716,Z704,Z704⟩,⟨(R u91 Z1427 91),Z4556,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R Z5494 u86 86),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,⟨(R u121 Z2937 121),(R (R Z6953 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4050,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1564 27),Z4726,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,Z5776,Z2427,Z2427⟩,⟨Z3169,Z7047,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3202,Z7110,(R u1 Z11 1)⟩,⟨Z929,Z4110,Z929,Z929⟩,⟨Z1621,(R Z5073 u86 86),Z1621,Z1621⟩,⟨(R u112 (R u108 Z2480 108) 112),Z5828,(R u112 (R u108 Z2480 108) 112),(R u112 (R u108 Z2480 108) 112)⟩⟩,⟨⟨(R Z349 u72 72),Z3325,Z7433,(R Z349 u72 72)⟩,⟨Z1173,Z4264,Z1173,Z1173⟩,⟨(R u37 Z1875 37),Z5191,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2700,Z6180,Z2700,Z2700⟩⟩,⟨⟨(R u108 Z598 108),Z3589,Z7770,(R u108 Z598 108)⟩,⟨Z1350,Z4452,Z1350,Z1350⟩,⟨(R Z2060 u72 72),Z5413,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2862,(R (R Z6902 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨Z747,Z3794,Z747,Z747⟩,⟨Z1500,Z4608,Z1500,Z1500⟩,⟨(R u37 Z2294 37),Z5550,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2974 121),(R (R Z6977 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3245,Z7182,(R u65 Z30 65)⟩,⟨(R u91 Z977 91),Z4146,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,(R Z5096 u86 86),Z1644,Z1644⟩,⟨(R u52 Z2555 52),(R (R Z5878 u6 6) u70 70),(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3415,(R (R Z7491 u85 85) u98 98),(R u65 Z443 65)⟩,⟨Z1203,(R Z4320 u86 86),Z1203,Z1203⟩,⟨(R u101 Z1896 101),Z5299,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2766,(R Z6418 u85 85),Z2766,Z2766⟩⟩,⟨⟨Z642,Z3620,Z642,Z642⟩,⟨(R u91 Z1381 91),Z4496,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2135,(R Z5441 u86 86),Z2135,Z2135⟩,⟨(R u52 Z2878 52),(R (R Z6920 u6 6) u70 70),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z771,Z3830,Z771,Z771⟩,⟨Z1516,Z4646,Z1516,Z1516⟩,⟨(R Z2350 u48 48),Z5616,(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6998 u6 6) u70 70) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3273,Z7263,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1032 68),Z4186,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5127,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2604 52),(R (R (R Z6052 u6 6) u70 70) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z499,Z3463,(R (R Z7588 u85 85) u98 98),Z499⟩,⟨Z1219,(R Z4364 u86 86),Z1219,Z1219⟩,⟨(R u101 Z1934 101),(R Z5323 u86 86),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2800,(R Z6536 u98 98),Z2800,Z2800⟩⟩,⟨⟨Z681,Z3670,Z681,Z681⟩,⟨(R u27 Z1398 27),Z4532,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2194 u44 44),(R Z5467 u86 86),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2910 u116 116),(R (R Z6938 u6 6) u70 70),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z804,Z3873,Z804,Z804⟩,⟨Z1545,Z4708,Z1545,Z1545⟩,⟨Z2394,Z5747,Z2394,Z2394⟩,⟨(R u121 Z3136 121),(R (R Z7025 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3299,(R Z7356 u98 98),(R (R u68 Z189 68) u72 72)⟩,⟨Z1104,Z4222,Z1104,Z1104⟩,⟨Z1811,Z5161,Z1811,Z1811⟩,⟨(R u52 Z2656 52),(R (R Z6082 u6 6) u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3531,Z7665,(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4408,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1987 101),Z5378,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2837,(R (R Z6884 u6 6) u70 70),Z2837,Z2837⟩⟩,⟨⟨Z713,Z3724,Z713,Z713⟩,⟨Z1446,Z4570,Z1446,Z1446⟩,⟨(R u112 (R u108 Z2261 108) 112),(R Z5498 u86 86),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨(R u121 Z2941 121),(R (R Z6958 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4064 u86 86),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1571 27),Z4732,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 Z2464 112),Z5782,(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3174,Z7062,Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3206,Z7122,(R u1 Z18 1)⟩,⟨Z933,Z4118,Z933,Z933⟩,⟨Z1627,Z5079,Z1627,Z1627⟩,⟨(R u57 Z2490 57),Z5857,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z362 8),Z3333,(R Z7445 u98 98),(R u8 Z362 8)⟩,⟨Z1183,Z4280,Z1183,Z1183⟩,⟨(R u37 Z1881 37),Z5204,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2714 37),Z6222,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 Z604 108),Z3595,Z7775,(R u108 Z604 108)⟩,⟨Z1354,Z4460,Z1354,Z1354⟩,⟨(R u57 Z2080 57),Z5417,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u52 Z2866 52),(R (R Z6906 u6 6) u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z753,Z3811,Z753,Z753⟩,⟨Z1504,Z4616,Z1504,Z1504⟩,⟨(R u101 Z2310 101),Z5573,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),(R (R (R Z6982 u6 6) u70 70) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3257,(R Z7192 u98 98),(R u65 Z34 65)⟩,⟨Z985,Z4154,Z985,Z985⟩,⟨Z1649,(R Z5100 u86 86),Z1649,Z1649⟩,⟨Z2574,(R (R Z6034 u6 6) u70 70),Z2574,Z2574⟩⟩,⟨⟨Z459,Z3433,(R Z7525 u98 98),Z459⟩,⟨(R u8 Z1207 8),(R Z4328 u86 86),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1901 101),Z5303,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2775,(R Z6454 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z656,Z3637,Z656,Z656⟩,⟨(R u91 Z1385 91),Z4504,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2144 108),(R Z5450 u86 86),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2889,(R (R Z6924 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z775,Z3840,Z775,Z775⟩,⟨Z1520,Z4678,Z1520,Z1520⟩,⟨Z2354,Z5676,Z2354,Z2354⟩,⟨(R u52 Z3070 52),(R (R Z7003 u6 6) u70 70),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3282,Z7285,(R u65 Z125 65)⟩,⟨Z1051,Z4198,Z1051,Z1051⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5135,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2642 u116 116),(R (R Z6060 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z508,Z3491,(R Z7609 u85 85),Z508⟩,⟨Z1232,Z4374,Z1232,Z1232⟩,⟨(R u37 Z1959 37),Z5331,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2804 u86 86),(R Z6560 u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z690,Z3692,Z690,Z690⟩,⟨(R u27 Z1403 27),Z4540,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2200 108),(R Z5471 u86 86),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2929 57),(R (R Z6944 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u112 Z810 112),Z3877,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R Z1550 u86 86),Z4715,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2404 u48 48),Z5751,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R u121 Z3143 121),(R (R Z7030 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3303,(R Z7411 u85 85),(R (R u68 Z193 68) u72 72)⟩,⟨Z1113,Z4236,Z1113,Z1113⟩,⟨Z1815,Z5178,Z1815,Z1815⟩,⟨(R u52 Z2660 52),(R (R Z6091 u6 6) u70 70),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3540,(R Z7691 u98 98),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4416,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1997 101),Z5385,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2847,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R Z721 u70 70),Z3746,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1456,Z4578,Z1456,Z1456⟩,⟨(R u108 Z2265 108),(R Z5503 u86 86),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z898,Z4076,Z898,Z898⟩,⟨(R u91 Z1585 91),Z5020,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u112 (R u108 Z2468 108) 112),Z5786,(R u112 (R u108 Z2468 108) 112),(R u112 (R u108 Z2468 108) 112)⟩,⟨Z3182,Z7076,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3210,(R Z7135 u98 98),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R Z4130 u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,Z5085,Z1631,Z1631⟩,⟨(R u121 Z2523 121),Z5864,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z406,Z3382,Z7456,Z406⟩,⟨(R Z1195 u85 85),Z4298,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1888 37),(R Z5216 u86 86),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2729 101),(R Z6298 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u68 Z608 68),Z3602,Z7806,(R u68 Z608 68)⟩,⟨Z1358,Z4468,Z1358,Z1358⟩,⟨(R u121 Z2100 121),(R Z5426 u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2870 52),(R (R Z6911 u6 6) u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z758,Z3817,Z758,Z758⟩,⟨Z1508,Z4628,Z1508,Z1508⟩,⟨(R u101 Z2317 101),Z5582,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),(R (R Z6987 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3262,Z7210,(R u1 Z45 1)⟩,⟨(R u52 Z1004 52),Z4166,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1654,Z5111,Z1654,Z1654⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6040 u6 6) u70 70),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨Z472,Z3441,Z7541,Z472⟩,⟨(R u8 Z1211 8),(R Z4346 u86 86),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1905,Z5309,Z1905,Z1905⟩,⟨Z2779,Z6464,Z2779,Z2779⟩⟩,⟨⟨Z669,Z3644,Z669,Z669⟩,⟨(R u91 Z1390 91),Z4512,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),(R Z5454 u86 86),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2899,(R (R Z6930 u6 6) u70 70),Z2899,Z2899⟩⟩,⟨⟨(R u8 Z779 8),Z3859,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1527,Z4686,Z1527,Z1527⟩,⟨(R u112 Z2367 112),Z5699,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨(R Z3100 u116 116),(R (R Z7008 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3290 u48 48),Z7299,(R u65 Z130 65)⟩,⟨Z1066,Z4206,Z1066,Z1066⟩,⟨Z1735,Z5149,Z1735,Z1735⟩,⟨(R u52 Z2648 52),(R (R Z6066 u6 6) u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z512,Z3512,(R Z7644 u98 98),Z512⟩,⟨(R (R Z1248 u72 72) u86 86),Z4382,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u37 Z1969 37),Z5359,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z6572,Z2813,Z2813⟩⟩,⟨⟨Z698,Z3707,Z698,Z698⟩,⟨(R u91 Z1423 91),Z4548,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,(R Z5478 u86 86),Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R (R Z6948 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u112 Z819 112),Z3882,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u27 Z1554 27),Z4719,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u112 Z2412 112),Z5760,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3155,Z7037,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R u112 Z3307 112),(R Z7420 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1152,Z4244,Z1152,Z1152⟩,⟨(R u52 Z1821 52),Z5182,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2664 52),(R (R Z6095 u6 6) u70 70),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3566,Z7709,(R (R Z587 u4 4) u44 44)⟩,⟨Z1325,Z4424,Z1325,Z1325⟩,⟨Z2009,Z5389,Z2009,Z2009⟩,⟨Z2854,(R (R Z6892 u6 6) u70 70),Z2854,Z2854⟩⟩,⟨⟨Z726,Z3752,Z726,Z726⟩,⟨Z1470,Z4586,Z1470,Z1470⟩,⟨(R u108 Z2269 108),(R Z5507 u86 86),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,⟨(R u91 Z1592 91),Z5052,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R u108 Z2472 108) 112),Z5808,(R u112 (R u108 Z2472 108) 112),(R u112 (R u108 Z2472 108) 112)⟩,⟨Z3188,Z7087,Z3188,Z3188⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3198,(R Z7099 u85 85),(R u1 Z6 1)⟩,⟨Z918,Z4104,Z918,Z918⟩,⟨Z1606,Z5067,Z1606,Z1606⟩,⟨(R u112 Z2477 112),Z5815,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z346,Z3317,Z7426,Z346⟩,⟨Z1164,(R Z4254 u86 86),Z1164,Z1164⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5188,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2670 52),Z6122,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u68 Z593 68),Z3575,(R Z7756 u98 98),(R u68 Z593 68)⟩,⟨Z1344,Z4436,Z1344,Z1344⟩,⟨(R Z2032 u48 48),Z5409,(R Z2032 u48 48),(R Z2032 u48 48)⟩,⟨Z2859,(R (R Z6899 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z739,Z3757,Z739,Z739⟩,⟨Z1496,Z4600,Z1496,Z1496⟩,⟨(R u37 Z2287 37),Z5545,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2955 57),(R (R Z6973 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3234,Z7176,(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4140,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1640,(R Z5091 u86 86),Z1640,Z1640⟩,⟨(R u52 Z2544 52),Z5870,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3394,Z7466,(R u65 Z434 65)⟩,⟨(R Z1200 u85 85),(R Z4314 u86 86),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1893 101),Z5281,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2748 u85 85),Z6368,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z621,Z3616,Z621,Z621⟩,⟨(R u91 Z1378 91),Z4480,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2117,(R Z5432 u86 86),Z2117,Z2117⟩,⟨Z2875,(R (R Z6917 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨Z765,Z3823,Z765,Z765⟩,⟨Z1513,Z4640,Z1513,Z1513⟩,⟨Z2335,Z5592,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6993 u6 6) u70 70) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3268,Z7240,(R u1 Z101 1)⟩,⟨Z1026,Z4178,Z1026,Z1026⟩,⟨Z1659,Z5123,Z1659,Z1659⟩,⟨(R u52 Z2597 52),(R (R Z6046 u6 6) u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z491,Z3449,(R Z7573 u85 85),Z491⟩,⟨Z1216,(R Z4358 u86 86),Z1216,Z1216⟩,⟨(R u37 Z1911 37),(R Z5318 u86 86),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2791,(R Z6494 u98 98),Z2791,Z2791⟩⟩,⟨⟨Z675,Z3665,Z675,Z675⟩,⟨(R u27 Z1395 27),Z4522,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2181,(R Z5462 u86 86),Z2181,Z2181⟩,⟨(R Z2907 u116 116),(R (R Z6935 u6 6) u70 70),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z789,Z3864,Z789,Z789⟩,⟨Z1538,Z4698,Z1538,Z1538⟩,⟨Z2375,Z5716,Z2375,Z2375⟩,⟨(R u57 Z3112 57),(R (R Z7015 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),(R u112 Z3296 112),Z7337,(R u68 Z183 68)⟩,⟨Z1099,Z4216,Z1099,Z1099⟩,⟨Z1786,Z5155,Z1786,Z1786⟩,⟨(R u52 Z2653 52),(R (R Z6072 u6 6) u70 70),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z534,Z3524,Z7659,Z534⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4402,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1974 37),Z5372,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2830,Z6624,Z2830,Z2830⟩⟩,⟨⟨Z707,Z3718,Z707,Z707⟩,⟨(R u91 Z1428 91),Z4560,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),(R Z5495 u86 86),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2938 121),(R (R Z6954 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4052,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1565 27),Z4727,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,Z5778,Z2434,Z2434⟩,⟨Z3170,Z7056,Z3170,Z3170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3203,Z7113,(R u1 Z15 1)⟩,⟨(R Z930 u86 86),Z4112,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1622,Z5074,Z1622,Z1622⟩,⟨(R u112 Z2481 112),Z5829,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z350 u72 72),Z3326,Z7435,(R Z350 u72 72)⟩,⟨Z1180,Z4270,Z1180,Z1180⟩,⟨(R u37 Z1876 37),Z5192,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2703 37),Z6186,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3591,Z7771,(R u108 (R u68 Z600 68) 108)⟩,⟨Z1351,Z4454,Z1351,Z1351⟩,⟨(R u57 Z2067 57),Z5414,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2863,(R (R Z6903 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨Z749,Z3795,Z749,Z749⟩,⟨Z1501,Z4610,Z1501,Z1501⟩,⟨(R u37 Z2296 37),Z5555,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2975 121),(R (R Z6979 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,Z7186,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z4148,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,(R Z5097 u86 86),Z1646,Z1646⟩,⟨(R u52 Z2557 52),(R (R Z6030 u6 6) u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3417,(R Z7502 u98 98),(R u65 Z447 65)⟩,⟨(R u8 Z1204 8),(R Z4322 u86 86),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1897 101),Z5300,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2768,(R Z6420 u85 85),Z2768,Z2768⟩⟩,⟨⟨Z643,Z3632,Z643,Z643⟩,⟨(R u91 Z1382 91),Z4498,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2138 u44 44),(R Z5443 u86 86),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2879,(R (R Z6921 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z772,Z3833,Z772,Z772⟩,⟨Z1517,Z4648,Z1517,Z1517⟩,⟨(R Z2351 u48 48),Z5649,(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z6999 u6 6) u70 70) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3275,Z7266,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1037 u116 116),Z4188,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5128,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2632,(R (R Z6054 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨Z501,Z3465,(R (R Z7595 u85 85) u98 98),Z501⟩,⟨(R u8 Z1220 8),(R Z4366 u86 86),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1939 101),(R Z5324 u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2801 u86 86),(R Z6538 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z683,Z3689,Z683,Z683⟩,⟨(R u27 Z1399 27),Z4534,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2195 u44 44),(R Z5468 u86 86),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z2911 u116 116),(R (R Z6940 u6 6) u70 70),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z806,Z3874,Z806,Z806⟩,⟨(R Z1547 u86 86),Z4710,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2395,Z5748,Z2395,Z2395⟩,⟨(R u121 Z3137 121),(R (R Z7026 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R u112 Z3300 112),Z7362,(R (R u68 Z190 68) u72 72)⟩,⟨Z1106,Z4230,Z1106,Z1106⟩,⟨Z1812,Z5162,Z1812,Z1812⟩,⟨(R u52 Z2657 52),(R (R Z6084 u6 6) u70 70),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3533,Z7676,(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4410,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1988 101),Z5379,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2838,(R (R Z6885 u6 6) u70 70),Z2838,Z2838⟩⟩,⟨⟨Z716,Z3742,Z716,Z716⟩,⟨Z1447,Z4572,Z1447,Z1447⟩,⟨(R u112 (R u108 Z2262 108) 112),(R Z5499 u86 86),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,⟨(R u121 Z2942 121),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z883,Z4068,Z883,Z883⟩,⟨(R u27 Z1572 27),Z4917,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u112 Z2465 112),Z5783,(R u112 Z2465 112),(R u112 Z2465 112)⟩,⟨Z3178,Z7070,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3207,(R Z7128 u98 98),(R u65 Z19 65)⟩,⟨(R Z934 u86 86),Z4120,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1628,Z5082,Z1628,Z1628⟩,⟨(R u57 Z2493 57),Z5858,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u8 Z363 8),Z3337,(R Z7450 u98 98),(R u8 Z363 8)⟩,⟨Z1184,Z4290,Z1184,Z1184⟩,⟨(R u37 Z1882 37),Z5205,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2716 37),Z6224,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u68 Z605 68),Z3596,Z7788,(R u68 Z605 68)⟩,⟨Z1355,Z4464,Z1355,Z1355⟩,⟨Z2086,(R Z5420 u86 86),Z2086,Z2086⟩,⟨Z2867,(R (R (R Z6907 u6 6) u70 70) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z754,Z3813,Z754,Z754⟩,⟨Z1505,Z4618,Z1505,Z1505⟩,⟨(R u101 Z2311 101),Z5575,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),(R (R Z6983 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z35,Z3258,Z7197,Z35⟩,⟨Z989,Z4156,Z989,Z989⟩,⟨Z1650,(R Z5101 u86 86),Z1650,Z1650⟩,⟨Z2585,(R (R Z6035 u6 6) u70 70),Z2585,Z2585⟩⟩,⟨⟨Z465,Z3434,(R Z7528 u98 98),Z465⟩,⟨Z1208,(R Z4332 u86 86),Z1208,Z1208⟩,⟨(R u101 Z1902 101),Z5305,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2776,(R Z6456 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z665,Z3639,Z665,Z665⟩,⟨(R u91 Z1387 91),Z4506,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2147 108),(R Z5451 u86 86),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2893,(R (R Z6926 u6 6) u70 70),Z2893,Z2893⟩⟩,⟨⟨Z776,Z3841,Z776,Z776⟩,⟨Z1521,Z4680,Z1521,Z1521⟩,⟨(R Z2355 u48 48),Z5677,(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨(R Z3075 u44 44),(R (R Z7004 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3285 u48 48),(R Z7294 u85 85),(R u65 Z126 65)⟩,⟨Z1060,Z4200,Z1060,Z1060⟩,⟨Z1726,Z5142,Z1726,Z1726⟩,⟨(R Z2644 u116 116),(R (R (R Z6062 u6 6) u70 70) u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z509,Z3495,(R Z7630 u85 85),Z509⟩,⟨Z1234,Z4376,Z1234,Z1234⟩,⟨(R u37 Z1960 37),Z5338,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2805 u86 86),(R Z6564 u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z692 u6 6),Z3694,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u27 Z1404 27),Z4542,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2201 108),(R Z5472 u86 86),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2930 121),(R (R Z6945 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u112 Z813 112),Z3879,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R Z1551 u86 86),Z4716,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2406 u48 48),Z5752,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u121 Z3144 121),(R (R Z7034 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u112 Z3304 112),(R Z7414 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1121 u6 6),Z4238,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨(R u52 Z2661 52),(R (R Z6092 u6 6) u70 70),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z560,Z3546,(R Z7695 u98 98),Z560⟩,⟨Z1307,Z4418,Z1307,Z1307⟩,⟨(R u101 Z1998 101),Z5386,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,(R (R Z6889 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R Z722 u70 70),Z3747,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1461,Z4580,Z1461,Z1461⟩,⟨(R u112 (R u108 Z2266 108) 112),(R Z5504 u86 86),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z2946,(R (R (R Z6963 u6 6) u70 70) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z901,Z4078,Z901,Z901⟩,⟨(R u91 Z1586 91),Z5042,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u112 Z2469 112),Z5788,(R u112 Z2469 112),(R u112 Z2469 112)⟩,⟨Z3183,Z7079,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,Z7146,(R u65 Z23 65)⟩,⟨(R u27 Z945 27),(R Z4132 u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1632,Z5086,Z1632,Z1632⟩,⟨(R u121 Z2525 121),Z5865,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u1 Z408 1),Z3384,Z7458,(R u1 Z408 1)⟩,⟨(R Z1196 u85 85),Z4300,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1889 101),(R Z5219 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2732 101),Z6302,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3604,Z7807,(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1363 27),Z4470,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2102 121),(R Z5427 u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u52 Z2871 52),(R (R Z6912 u6 6) u70 70),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z759,Z3818,Z759,Z759⟩,⟨Z1509,Z4632,Z1509,Z1509⟩,⟨(R u101 Z2320 101),Z5583,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,(R (R Z6989 u6 6) u70 70),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3263,Z7230,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1010 u4 4),Z4168,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1655,Z5112,Z1655,Z1655⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6041 u6 6) u70 70),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨Z475,Z3443,Z7555,Z475⟩,⟨Z1212,(R Z4348 u86 86),Z1212,Z1212⟩,⟨(R u37 Z1906 37),Z5312,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2780,Z6470,Z2780,Z2780⟩⟩,⟨⟨Z670,Z3645,Z670,Z670⟩,⟨(R u91 Z1391 91),Z4514,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2159 108),(R Z5458 u86 86),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2900,(R (R Z6931 u6 6) u70 70),Z2900,Z2900⟩⟩,⟨⟨Z780,Z3860,Z780,Z780⟩,⟨Z1529,Z4688,Z1529,Z1529⟩,⟨(R u112 Z2368 112),Z5702,(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3105,(R (R Z7010 u6 6) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3291,Z7312,(R u68 Z175 68)⟩,⟨Z1067,Z4208,Z1067,Z1067⟩,⟨Z1736,Z5151,Z1736,Z1736⟩,⟨(R u52 Z2649 52),(R (R Z6068 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3517,(R Z7649 u98 98),(R u27 Z518 27)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4384,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u37 Z1970 37),Z5360,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z6598,Z2815,Z2815⟩⟩,⟨⟨Z700,Z3708,Z700,Z700⟩,⟨(R u91 Z1424 91),Z4550,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R Z5479 u86 86),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨(R u121 Z2934 121),(R (R (R Z6949 u6 6) u70 70) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u112 Z822 112),Z3886,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u27 Z1558 27),Z4720,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u112 Z2414 112),Z5767,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3158,Z7038,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3308,(R Z7421 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z4246,Z1158,Z1158⟩,⟨(R u52 Z1824 52),Z5183,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2665 52),(R (R Z6096 u6 6) u70 70),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R Z588 u44 44),Z3569,(R Z7733 u98 98),(R Z588 u44 44)⟩,⟨Z1327,Z4426,Z1327,Z1327⟩,⟨Z2011,Z5403,Z2011,Z2011⟩,⟨Z2855,(R (R Z6893 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨Z728,Z3753,Z728,Z728⟩,⟨Z1476,Z4587,Z1476,Z1476⟩,⟨(R u108 Z2273 108),(R Z5508 u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z908,Z4092,Z908,Z908⟩,⟨(R u91 Z1596 91),Z5053,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u112 (R u108 Z2473 108) 112),Z5811,(R u112 (R u108 Z2473 108) 112),(R u112 (R u108 Z2473 108) 112)⟩,⟨Z3192,Z7089,Z3192,Z3192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39296 ok39296)
