import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002361) (lf 8117504222524730900500) (lf 57349)) (node (lf 1335331) (lf 1134992877333479452) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 6862900447727854010392) (lf 17248559295) (lf 17248559295)) (node (lf 15772475619) (lf 9298239976024551850036) (lf 15772475619) (lf 15772475619))) (node (node (lf 11342651529) (lf 3490079) (lf 114362363281476) (lf 11342651529)) (node (lf 101166412513444) (lf 1026927928967725100) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794253) (lf 8486258964412544385052) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 1135043453861691488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 130855172161606) (lf 7822230218758660702340)) (node (lf 1098981675520925860) (lf 1116999922454822970) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134419) (lf 9298239962830412316700) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 140746616209416) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069845) (lf 711652313336627224) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 1080981571400237142) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070931) (lf 9297969755648862617644) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792886373586534460) (lf 81373390077966) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335431) (lf 3162371) (lf 107762474844186) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 107212987695134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910847266882) (lf 6862972505321892069400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134705543946405) (lf 8486529196882861523002) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 25840603750407) (lf 3375413) (lf 130855843250256) (lf 25840603750407)) (node (lf 3020201997) (lf 107214061436974) (lf 3020201997) (lf 3020201997)) (node (lf 14832738501) (lf 7895990175650529263644) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007367613317292) (lf 76974940848136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642887) (lf 3375461) (lf 140752387571806) (lf 14429642887)) (node (lf 1515577) (lf 1035935129564659776) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 7822230222052832739358) (lf 14832803989) (lf 14832803989)) (node (lf 7852564533) (lf 9445399575458545303564) (lf 7852564533) (lf 7852564533))) (node (node (lf 86322065875085) (lf 954870333587488792) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 138547794247776) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441861204) (lf 7896161321232462676012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104127525053) (lf 8707745986390446866446) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 108861986488346) (lf 4630618117)) (node (lf 125906229436549) (lf 864783496760524840) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 8855301930079440338968) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1080969471202164800) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 3277117) (lf 120958896275516) (lf 1812127763)) (node (lf 129754989961356) (lf 963869285632622644) (lf 129754989961356) (lf 129754989961356)) (node (lf 6375989263) (lf 7822257242551085383708) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735727) (lf 7305604282303086018568) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876937) (lf 3441009) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 1026930679290298440) (lf 12953526425) (lf 12953526425)) (node (lf 14967038151) (lf 9298023791147809767454) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756607032) (lf 114358605185036) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 1117019160754192486) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825498701911) (lf 9150422825756193669166) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 8117261028144852451348) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 122056797306916) (lf 4764803079)) (node (lf 11342766215) (lf 1134999474403246120) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 6198817663272125448220) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712165) (lf 9298239987019668127816) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 46732801187861) (lf 3227975) (lf 8707863109667572662340) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 878307492936286266) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 963856088607408156) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1657395039200723024) (lf 8117450172732132589576) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10404369013426501156891) (lf 3375485) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 137451705696443) (lf 1026937276360065108) (lf 137451705696443) (lf 137451705696443)) (node (lf 136353804878024) (lf 6641611585233067819048) (lf 136353804878024) (lf 136353804878024)) (node (lf 17114816747) (lf 108861046964236) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579343) (lf 900805696709787676) (lf 14966579343) (lf 14966579343)) (node (lf 17114341567) (lf 1144052853146370172) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915261587614) (lf 864790090944610356) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70927023808609) (lf 114359142055956) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286727) (lf 141304358969537) (lf 8191345242015231868948) (lf 286727)) (node (lf 15235063971) (lf 756691608145297438) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 711652310450946072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 8855301948771138011194) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3375401) (lf 129755526299716) (lf 1155211)) (node (lf 3959808045) (lf 1116999921515298860) (lf 3959808045) (lf 3959808045)) (node (lf 1794255) (lf 6641602571436743295004) (lf 1794255) (lf 1794255)) (node (lf 139104396091597) (lf 9298276032309361573990) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080579607) (lf 3178845) (lf 122059750096976) (lf 2080579607)) (node (lf 516153) (lf 1144021520219095098) (lf 516153) (lf 516153)) (node (lf 51132995625029) (lf 9372080982320913285148) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 8190993956846249820172) (lf 2056403) (lf 2056403))) (node (node (lf 33537050976269) (lf 878294296514854936) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1135024766928781398) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846119067) (lf 9297996777246626889772) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 90169483231246) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597579) (lf 3260675) (lf 122056126218266) (lf 1597579)) (node (lf 125905424130211) (lf 1080971123556745246) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377247941) (lf 8412526029114077249560) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 9150666026733141884986) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9961593105864873598982) (lf 3506485) (lf 130856648556636) (lf 9961593105864873598982)) (node (lf 7315234829) (lf 1116988374428614702) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 6862999529118679597084) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 7231763262812585050120) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759285257) (lf 3359079) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 1116999922857476160) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 8486313008707584557086) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 7305604284502109274124) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230797) (lf 107212585041944) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472885) (lf 139651063988320) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492374438441811996) (lf 1116987273641721900) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513899808129212) (lf 114358739402766) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 114359544709146) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 954855489308098600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 963853889584152600) (lf 127008023044231) (lf 127008023044231)) (node (lf 893035) (lf 9298185939426093072448) (lf 893035) (lf 893035))) (node (node (lf 14161191059) (lf 3440961) (lf 140750105870396) (lf 14161191059)) (node (lf 3154436111) (lf 1026927929504596020) (lf 3154436111) (lf 3154436111)) (node (lf 16040730831) (lf 9150422815860589019164) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 7231862342004387381256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268876937) (lf 3424627) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 1080973874818842696) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 9150548917749667250206) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 129751768203276) (lf 16712114361) (lf 16712114361))) (node (node (lf 52228882882575) (lf 878294296783290396) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 1144040758518464614) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 9150620984139798331438) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 9445426601454356086804) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355786375) (lf 3522841) (lf 8117414159328276348964) (lf 13355786375)) (node (lf 11745419399) (lf 810742500255236140) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 7895918118056491204636) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 9372081006510169096264) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516071190675) (lf 3260747) (lf 130855037943876) (lf 99516071190675)) (node (lf 11363464596172608667668) (lf 954870335869190202) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448521) (lf 1026906483659112476) (lf 14027448521) (lf 14027448521)) (node (lf 141303419347153) (lf 8191246156226359771144) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548349) (lf 1080980471888609364) (lf 1548349) (lf 1548349)) (node (lf 136353804779672) (lf 8486313014205142695976) (lf 136353804779672) (lf 136353804779672)) (node (lf 16846119099) (lf 114358605185036) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365592719) (lf 963877533110681628) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 6420169582758764707864) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 900818887963639860) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023611969) (lf 129752305074196) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224686273) (lf 122055723565076) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 878304192522305566) (lf 55528088969251) (lf 55528088969251)) (node (lf 680003) (lf 9297870665461944008728) (lf 680003) (lf 680003)) (node (lf 59930162274341) (lf 9298059835337991585850) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 147336437276676) (lf 3506473) (lf 122059079008326) (lf 147336437276676)) (node (lf 7181131811) (lf 1144021519279570988) (lf 7181131811) (lf 7181131811)) (node (lf 1925315) (lf 774704904257503260) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 5460866824533992112136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3162463) (lf 140751448047696) (lf 10268893331)) (node (lf 1396149973103722518) (lf 954870336271843392) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12544308438262509879316) (lf 9150341752166807830558) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 81373255860236) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020865789331144716) (lf 878300893584719896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570745373) (lf 125357412614240) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 8855301941074556616748) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 120955809267726) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7231970438291049119770) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1135014319085289502) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 7896044216647034552344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1612349146651181094) (lf 900825485033406528) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 1171593) (lf 3424567) (lf 1933420) (lf 1171593)) (node (lf 11068532865973856010252) (lf 837768496066019380) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436465223) (lf 810733701276532764) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 81372987424776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330428896601853558792) (lf 3539303) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 1144021520621748288) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 837756398552432670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 84671790792716) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 1035935126880305176) (lf 12684861581) (lf 12684861581)) (node (lf 103915996946589) (lf 1117018061242564708) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135028616763703452) (lf 9298239971626505338924) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023726687) (lf 8781650056275731136526) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 9445723842328297963546) (lf 11074117765)) (node (lf 2751782947) (lf 107213658783784) (lf 2751782947) (lf 2751782947)) (node (lf 8486466154191170060422) (lf 1080947480969609240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876643) (lf 9298276011418640646208) (lf 876643) (lf 876643))) (node (node (lf 945840594210685075) (lf 3178821) (lf 8191291225207982391364) (lf 945840594210685075)) (node (lf 61027123585039) (lf 1080971125033140276) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893165199) (lf 9150449837458353291292) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762365821102) (lf 120955406614536) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 4094124059) (lf 1135017070347386952) (lf 4094124059) (lf 4094124059)) (node (lf 14430150809) (lf 1080950779504492574) (lf 14430150809) (lf 14430150809)) (node (lf 8523849851) (lf 103363488743436) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777367054) (lf 783712101566103580) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 1135039056821846128) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424395685918) (lf 7822257255745224917044) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153061708313116862) (lf 7674584206371291693076) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13355901063) (lf 3277083) (lf 107763145932836) (lf 13355901063)) (node (lf 1384489) (lf 864785695783780396) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 9150296715071022415900) (lf 745551) (lf 745551)) (node (lf 13429734148749317144620) (lf 9372026969911710318676) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339658901) (lf 3211601) (lf 114362497499206) (lf 99516339658901)) (node (lf 103916265447589) (lf 107214866743354) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360118984) (lf 1134992876326617116) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140753663541456) (lf 114358336749576) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 6862900449933387776138) (lf 3441023) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 1135023667417153620) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869907) (lf 1035920280117837864) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492541) (lf 120955675049996) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1302681) (lf 1026906486276390940) (lf 1302681) (lf 1302681)) (node (lf 1581121) (lf 702645111196188696) (lf 1581121) (lf 1581121)) (node (lf 1585337444088905808) (lf 8855392017465150701620) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70926889525345) (lf 103364025614356) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1335429) (lf 1157564759124410560) (lf 140747421515796) (lf 1335429)) (node (lf 55528894341157) (lf 954849991749959710) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 9150341748868272947224) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 1035930175722487866) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11611119757) (lf 3309867) (lf 120960238452816) (lf 11611119757)) (node (lf 1342130966965354530) (lf 900827139535339566) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8634058124478226382986) (lf 9297933718055750565916) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368016167084) (lf 7231754255613330292744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546515) (lf 3408225) (lf 130856648556636) (lf 10671546515)) (node (lf 1564839) (lf 107215269396544) (lf 1564839) (lf 1564839)) (node (lf 121510330785941) (lf 7895990176750040891422) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566565) (lf 7674512144379207122956) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361557) (lf 878307490654584856) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472891) (lf 131948912312387) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057749) (lf 7822320301741961707564) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 130851414065166) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 107762474844186) (lf 2483101701)) (node (lf 125906229469349) (lf 783718703467708456) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 9150422813661565763608) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857387704486) (lf 954868680561950784) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1712265) (lf 3359035) (lf 8117450201319434911804) (lf 1712265)) (node (lf 130304812884109) (lf 900818890849321012) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 9150395794262824747036) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 8191020976244990836744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84122774184073) (lf 3309933) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 963880284506996808) (lf 12416622761) (lf 12416622761)) (node (lf 1540282755446259734) (lf 9297996769550045495326) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 9298276040562678857908) (lf 6936714439023520940044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506572181645) (lf 1116999920173121560) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084401006900703232156) (lf 1144039659006836836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 9372080991117006307372) (lf 1826911) (lf 1826911)) (node (lf 14093889002892771967038) (lf 84672327663636) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 13221798021) (lf 3391763) (lf 107763145932836) (lf 13221798021)) (node (lf 6912598055) (lf 1080956278874701864) (lf 6912598055) (lf 6912598055)) (node (lf 40136939708425) (lf 9150611964845915668504) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 1080973869248675912) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3293509) (lf 120959433146436) (lf 29139004497941)) (node (lf 104465350049934) (lf 1135014320561684532) (lf 104465350049934) (lf 104465350049934)) (node (lf 8781650092566125265038) (lf 9150485866255372320796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 130851011411976) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 3506553) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528627387) (lf 963886881576763476) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711852233) (lf 9150611968144450551838) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 9445615748240659480588) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966579355) (lf 837755301926486044) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 1135043454868357240) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530088654) (lf 8855274923874838855732) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023841393) (lf 8707601874500905631764) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740205143286557491204) (lf 3490077) (lf 122058407919676) (lf 9740205143286557491204)) (node (lf 10920724715757726105608) (lf 954870334929666092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 6641584557038233780252) (lf 876635) (lf 876635)) (node (lf 132507057873125) (lf 1117019159478976608) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 117110136348821) (lf 3342673) (lf 9445723866517553774662) (lf 117110136348821)) (node (lf 103915996881045) (lf 1035935129162006586) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 9298185919634883772444) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 122054918258696) (lf 1007715) (lf 1007715))) (node (node (lf 8043618172539877081226) (lf 125353654517827) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 117660831187030) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967087323) (lf 7084360466799689891884) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419772) (lf 129751768203276) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12953297049) (lf 1080949681804935196) (lf 12953297049) (lf 12953297049)) (node (lf 1441222253865320508) (lf 9297861658262689251352) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 6778806307) (lf 1135006070466150452) (lf 6778806307) (lf 6778806307)) (node (lf 70926621089857) (lf 9445615752638705991700) (lf 70926621089857) (lf 70926621089857)))))) (node (node (node (node (node (lf 155653) (lf 141304359002353) (lf 8191291198819703324692) (lf 155653)) (node (lf 2617548835) (lf 1135014318951071772) (lf 2617548835) (lf 2617548835)) (node (lf 12953559225) (lf 7379409281792660979736) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 9372026952319524274228) (lf 15504007331) (lf 15504007331))) (node (node (lf 13490135177) (lf 3195173) (lf 120959433146436) (lf 13490135177)) (node (lf 92919873962120) (lf 1080958477897957420) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925325) (lf 8855193845887406506012) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 1144050653250650208) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957683957892) (lf 3473751) (lf 140750776959046) (lf 7822230220957683957892)) (node (lf 1098981675520925844) (lf 1135009370007896122) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698569875) (lf 9372026939125384740892) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 5460875833932270125068) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025421) (lf 711652308504789016) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 1117010364661170262) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846151899) (lf 9371756731943835041836) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 84671925010446) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597575) (lf 3195139) (lf 108861986488346) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 1026907585788018718) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953868501719538221060) (lf 6862999526919656341528) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820260036) (lf 9150611983537613340730) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1216014782356905990) (lf 3391797) (lf 122060555403356) (lf 1216014782356905990)) (node (lf 7315234853) (lf 1026916381881040942) (lf 7315234853) (lf 7315234853)) (node (lf 15906480325) (lf 783712103512260636) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 9445363544462503018504) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3391845) (lf 130857722298476) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1080969473014235200) (lf 4362543157) (lf 4362543157)) (node (lf 16443416773) (lf 7896017198347805163550) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 84671790792716) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186389) (lf 963853892469833752) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 138546787385411) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839366271999406669852) (lf 954857685445673004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 8117459183229922230286) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 9445624763136495632410) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 878307491728326696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497927) (lf 9298023787849274884120) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1116998268757999680) (lf 7449976939) (lf 7449976939))) (node (node (lf 10109185061857406386195) (lf 3350935) (lf 122058407919676) (lf 10109185061857406386195)) (node (lf 1062952877763625100) (lf 98965375418420) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 837755299040804892) (lf 7449731087) (lf 7449731087)) (node (lf 131407411994799) (lf 84671522357256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416393365) (lf 3482023) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 1035937874786959432) (lf 16711688377) (lf 16711688377)) (node (lf 14967038103) (lf 9371846796239801221150) (lf 14967038103) (lf 14967038103)) (node (lf 206716307144760) (lf 120955675049996) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 17044242358287) (lf 711654512359882780) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808193998979228) (lf 1117019164512288870) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690001951) (lf 9371846805035894243374) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 8191048004439824875540) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 1343524) (lf 4764852231)) (node (lf 15503532199) (lf 1135014319756378152) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 6420178592157042720796) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930667) (lf 9372026963314640552008) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 8781650085962545086532) (lf 83417800140907063963435012)) (node (lf 1071961176664227982) (lf 900822189384204346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271052884099144) (lf 8412679153700431380508) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141303419363565) (lf 8191237149027105013768) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10404369013426366930962) (lf 3391869) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004373065261210) (lf 1035944471856726100) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 117661972889752) (lf 6862972514117985091624) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114816731) (lf 9445624755439914237964) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966841503) (lf 900827138327379996) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 1144052856904466556) (lf 12819325103) (lf 12819325103)) (node (lf 9371950412022486253726) (lf 8855301945472603127860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 120956211920916) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286739) (lf 141304358904001) (lf 120956211920916) (lf 286739)) (node (lf 124255955353763) (lf 774706006654812190) (lf 124255955353763) (lf 124255955353763)) (node (lf 1597507) (lf 8412426949922274918424) (lf 1597507) (lf 1597507)) (node (lf 59930162520101) (lf 9298023806540972556346) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1171595) (lf 3408169) (lf 130855037943876) (lf 1171595)) (node (lf 3959791651) (lf 1135001673426501676) (lf 3959791651) (lf 3959791651)) (node (lf 1925327) (lf 6862963500321660567580) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 9298276037806919712880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1677910023) (lf 3195229) (lf 8781650092559614853200) (lf 1677910023)) (node (lf 466967) (lf 900825487919087680) (lf 466967) (lf 466967)) (node (lf 64327672045637) (lf 6641584558137745408030) (lf 64327672045637) (lf 64327672045637)) (node (lf 1859795) (lf 78074720927756) (lf 1859795) (lf 1859795))) (node (node (lf 51129237020685) (lf 774702708119928856) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 1144031962425442390) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029675162) (lf 7379562415175108132908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 107761669537806) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1261594) (lf 1335443)) (node (lf 99517413499043) (lf 1116979578335592478) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 8486313005409049673752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 9298239979323086733370) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11745353871) (lf 3522869) (lf 1818718) (lf 11745353871)) (node (lf 33538124849165) (lf 1135002772938129454) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480269) (lf 7084360458003596869660) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 78074452492296) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330428896601853558792) (lf 3408231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 1135012668542779456) (lf 4362543145) (lf 4362543145)) (node (lf 121510330671253) (lf 8855247890182446678046) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114357) (lf 7674539165976971395084) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537312397) (lf 1026904287253135384) (lf 10537312397) (lf 10537312397)) (node (lf 106115557073053) (lf 1035953271707844708) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053717661) (lf 1135001672419639340) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 120955809267726) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 9445669799132769419290) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 954870334661230632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093634) (lf 9298122867041077215256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960547) (lf 9150666030031676768320) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403111059) (lf 3506497) (lf 108864805060676) (lf 10403111059)) (node (lf 4228243471) (lf 1035926879670681652) (lf 4228243471) (lf 4228243471)) (node (lf 14027448463) (lf 9297996768450533867548) (lf 14027448463) (lf 14027448463)) (node (lf 140203773255855) (lf 90169080578056) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393353) (lf 3473779) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 1117002668079775816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 999917328870719638) (lf 9298122870339612098590) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018041) (lf 130851279847436) (lf 17249018041) (lf 17249018041))) (node (node (lf 52231030431759) (lf 774704907143184412) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592287) (lf 1144040762276560998) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 9298194936729743179822) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153061709118554334) (lf 90169885884436) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 10134610055) (lf 3162395) (lf 8191201135623248773156) (lf 10134610055)) (node (lf 15503581351) (lf 878300894926897196) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 711654509474201628) (lf 14027399305) (lf 14027399305)) (node (lf 62129722662957) (lf 1117009263874277460) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516339626131) (lf 3293515) (lf 140750642741316) (lf 99516339626131)) (node (lf 11363716799950966136868) (lf 963872584167505978) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948559) (lf 1035913683048071196) (lf 16174948559) (lf 16174948559)) (node (lf 140753663541484) (lf 108860778528776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738222026805) (lf 1117009265149542484) (lf 35738222026805) (lf 35738222026805)) (node (lf 136353670561944) (lf 9150395800859894513704) (lf 136353670561944) (lf 136353670561944)) (node (lf 9372081034554964132026) (lf 8707800028486463782924) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140077751713934) (lf 85771235885084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 6641530511643681980440) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313297) (lf 9298059832039456702516) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590897) (lf 130851816718356) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 9445732846229017837588) (lf 1106053)) (node (lf 29140078370853) (lf 864777999202385950) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 6641584554839210524696) (lf 1614019) (lf 1614019)) (node (lf 13134604257418382426148) (lf 9371846811632964010042) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 147337511018500) (lf 3162411) (lf 1622086) (lf 147337511018500)) (node (lf 1342104577880981538) (lf 810743599766863918) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 8412490002516081475612) (lf 1925339) (lf 1925339)) (node (lf 130307497500845) (lf 5682227753418909384712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 3211615) (lf 122060555403356) (lf 10671562903)) (node (lf 1564857) (lf 963875882702389312) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 6641602572536254922782) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 6936642381429482881036) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478164998020038606868) (lf 837753102903230488) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714816837451367415836) (lf 126453166162016) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555816989) (lf 9150449846254446313516) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 122055320911886) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3449251) (lf 8117414153830718210074) (lf 1089541)) (node (lf 95119098552453) (lf 1144021518340046878) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 837753100017549336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 8855337980866691924032) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1712271) (lf 3473719) (lf 1949806) (lf 1712271)) (node (lf 103915460010125) (lf 878304193998700596) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 8412526031313100505116) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567834702) (lf 7231790284410349322248) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1261038683667218440) (lf 3178861) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639529) (lf 954873081494143048) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 8412553054010376405022) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8707556834106585333772) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 1080947482781679640) (lf 14832345229) (lf 14832345229)) (node (lf 139100905971885) (lf 1117018065000661092) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135028616763637916) (lf 9372026947921477763116) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14093889002893577404510) (lf 129751902421006) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 9445732849527552720922) (lf 13221601413)) (node (lf 3154452519) (lf 1026913083346157608) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 1116976278525444120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007723) (lf 9372062987713613070400) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 3195205) (lf 114362363281476) (lf 1220629)) (node (lf 11142328850567594819598) (lf 1116991672963498036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845519) (lf 9298023790048298139676) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 122054918258696) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (node (lf 8254873627) (lf 1144024265844047944) (lf 8254873627) (lf 8254873627)) (node (lf 16711868617) (lf 1116979577060327454) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 7674728317161321299980) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579287) (lf 878297595318222876) (lf 10671579287) (lf 10671579287)) (node (lf 8523341883) (lf 1135039060579942512) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 837768493180338228) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555359906676926) (lf 8117306064141126238228) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13356032135) (lf 3293467) (lf 120957285662756) (lf 13356032135)) (node (lf 22542605918217) (lf 878307491996762156) (lf 22542605918217) (lf 22542605918217)) (node (lf 876623) (lf 9297870667660967264284) (lf 876623) (lf 876623)) (node (lf 13429788193594314407980) (lf 9298276022413756923988) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117108525703317) (lf 3244369) (lf 8781587036667273412678) (lf 117108525703317)) (node (lf 103916265447573) (lf 1026922978950807610) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1144000075715575836) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525072) (lf 8191345235418162102280) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 8043492070650799079562) (lf 3506559) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 1144030862913814612) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255152219) (lf 1080956277062631464) (lf 8255152219) (lf 8255152219)) (node (lf 70926889361469) (lf 9445723834631716569100) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12953313433) (lf 1026927927893983260) (lf 12953313433) (lf 12953313433)) (node (lf 1441187619047702584) (lf 8412417942723020161048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1859683) (lf 963869282746941492) (lf 1859683) (lf 1859683)) (node (lf 70926889525313) (lf 8117450179329202356244) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1597573) (lf 1157564759124345024) (lf 90170288537626) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 954870333990141982) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 7379472332187444281368) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 1080966172667281466) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13758734477) (lf 3326251) (lf 122059750096976) (lf 13758734477)) (node (lf 1342130966965370914) (lf 954870335063883822) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027432133) (lf 9371720694350722990108) (lf 14027432133) (lf 14027432133)) (node (lf 8855504637150434525356) (lf 7305541231908302716936) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642899) (lf 3440993) (lf 140752253354076) (lf 14429642899)) (node (lf 1564823) (lf 1026926277485690944) (lf 1564823) (lf 1564823)) (node (lf 117112149942421) (lf 783713203023888414) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 8117234002149041668108) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 900803497686532120) (lf 10537361549) (lf 10537361549)) (node (lf 103916399665309) (lf 131954482479200) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555767837) (lf 900814489917128748) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 7231970431693979353102) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8707745992987516633114) (lf 4630585349)) (node (lf 99517413499013) (lf 810740301231980584) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 9297996766251510611992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008761233574) (lf 8855392024062220468288) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 114358739894408) (lf 3391803) (lf 107764756545596) (lf 114358739894408)) (node (lf 103365704188044) (lf 900827139937992756) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449731143) (lf 9297969746852769595420) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 81372987424776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893333) (lf 3285391) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 109960491696200) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 7379562407478526738462) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 103363488743436) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 1134990678310223896) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697964) (lf 1144039662764933220) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690034775) (lf 8486313017503677579310) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358985967) (lf 6936669407425293664276) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 108862657576996) (lf 1006706695)) (node (lf 6912532487) (lf 1080971124227833896) (lf 6912532487) (lf 6912532487)) (node (lf 44535120453641) (lf 9298185917435860516888) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943843) (lf 1117002666804510792) (lf 16040943843) (lf 16040943843))) (node (node (lf 46731190542357) (lf 3342661) (lf 8707854102468317904964) (lf 46731190542357)) (node (lf 130854635823270) (lf 1144013270727770164) (lf 130854635823270) (lf 130854635823270)) (node (lf 1712209) (lf 9298059818845317169180) (lf 1712209) (lf 1712209)) (node (lf 70926084202577) (lf 7231970428395444469768) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 50031738707987) (lf 3539321) (lf 50031738707987) (lf 50031738707987)) (node (lf 138001394393243) (lf 116557561462868) (lf 138001394393243) (lf 138001394393243)) (node (lf 14295834777) (lf 9150620975343705309214) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 7674737324360576057356) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546511) (lf 878304192388087836) (lf 10671546511) (lf 10671546511)) (node (lf 12953575611) (lf 1135043458626453624) (lf 12953575611) (lf 12953575611)) (node (lf 1004422578034032798) (lf 9150422829054728552500) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70927023841377) (lf 103364025614356) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205152082650513412) (lf 3359007) (lf 1540156) (lf 9740205152082650513412)) (node (lf 1333096278779019272) (lf 94567328907308) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1486246157188972610) (lf 6862945485923151052828) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091627) (lf 1117024657037197408) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 122059079008326) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 1080966174479351866) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698586323) (lf 9150620974244193681436) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 9445732839631948070920) (lf 1007699) (lf 1007699))) (node (node (lf 1286173) (lf 702645114081869848) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 1026938372113596502) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853203) (lf 7379508371979579588652) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 130851279847436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1581213) (lf 1080971123422527516) (lf 1581213) (lf 1581213)) (node (lf 1441222253865320504) (lf 6198817661073102192664) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7181492323) (lf 1144013269855109172) (lf 7181492323) (lf 7181492323)) (node (lf 70926620958785) (lf 8117459186528457113620) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 286725) (lf 141304359002305) (lf 114359142055956) (lf 286725)) (node (lf 303139) (lf 1144000076588236828) (lf 303139) (lf 303139)) (node (lf 17248559293) (lf 7822131139562495524888) (lf 17248559293) (lf 17248559293)) (node (lf 15772442787) (lf 9298276004821570879540) (lf 15772442787) (lf 15772442787))) (node (node (lf 13490266249) (lf 3227941) (lf 122058944790596) (lf 13490266249)) (node (lf 101166412513416) (lf 1080971124496269356) (lf 101166412513416) (lf 101166412513416)) (node (lf 1679499) (lf 9150341751067296202780) (lf 1679499) (lf 1679499)) (node (lf 132507057823949) (lf 1144052852273938528) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309060) (lf 3490135) (lf 120960238452816) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 1135014320964337722) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8043744303020015894674) (lf 9298275991627431346204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 78074720927756) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 878288798956634136) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 1117010368419266646) (lf 35738221912093) (lf 35738221912093)) (node (lf 14967070875) (lf 7084387488397454164012) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 84671925010446) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1204363) (lf 3227907) (lf 114359544709146) (lf 1204363)) (node (lf 95119098552483) (lf 1035914785042776094) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940559313576148996) (lf 7896017195049270280216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820260004) (lf 9150620990736868098106) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1216014783430647814) (lf 3424565) (lf 1802332) (lf 1216014783430647814)) (node (lf 4094009357) (lf 1035923581135798318) (lf 4094009357) (lf 4094009357)) (node (lf 13758931085) (lf 8486285986010308657180) (lf 13758931085) (lf 13758931085)) (node (lf 62129856929895) (lf 5460875831733246869512) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1080971125838446656) (lf 3825639465) (lf 3825639465)) (node (lf 14295802005) (lf 810734800788160542) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 6936669403027247153164) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230805) (lf 963877532842246168) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138605) (lf 138551552344160) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839492374438441861148) (lf 9298113870836938735660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 8191246159524894654478) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 8117504225823265783834) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 900812293779554344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 7896107267041817853976) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742819) (lf 1135012667535917120) (lf 7315742819) (lf 7315742819))) (node (node (lf 10134659219) (lf 3375425) (lf 129754989428796) (lf 10134659219)) (node (lf 1062952877763625100) (lf 107214464090164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448519) (lf 8412553052910864777244) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 9445426594857286320136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253525) (lf 3359091) (lf 1253525) (lf 1253525)) (node (lf 12416524441) (lf 1035937878545055816) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 954849988864278558) (lf 14430036119) (lf 14430036119)) (node (lf 206716776947768) (lf 122055186694156) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 34636696870927) (lf 878288799225069596) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 1135033559263707238) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1035923578652721198) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824415) (lf 84672327663636) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 129753378816036) (lf 10134560903)) (node (lf 11745419427) (lf 1144006673658003496) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 6641539521041959993372) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 9298276015816687157320) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 9445732872617296904260) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 900827140340645946) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756686) (lf 9298122869240100470812) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107217) (lf 107761266884616) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404369013426501148690) (lf 3416479) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 137451571470490) (lf 1035944475614822484) (lf 137451571470490) (lf 137451571470490)) (node (lf 136353804877976) (lf 9150368779262130241576) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114816699) (lf 8117504218126684389388) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218076303) (lf 954848892238331932) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 5829873772398985314328) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 9298023803242437673012) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023743073) (lf 122055723565076) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548883) (lf 141304224751857) (lf 8707854076080038838292) (lf 548883)) (node (lf 1351717) (lf 810734803673841694) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8486213926217247342616) (lf 565315) (lf 565315)) (node (lf 64328745918533) (lf 8855337977568157040698) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1269899) (lf 3424553) (lf 114362497499206) (lf 1269899)) (node (lf 7181131821) (lf 1135014320024813612) (lf 7181131821) (lf 7181131821)) (node (lf 1695883) (lf 7084324429206577840156) (lf 1695883) (lf 1695883)) (node (lf 132507057627309) (lf 9372063014101892137072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838675991) (lf 3277149) (lf 129756331606096) (lf 5838675991)) (node (lf 516119) (lf 900827140743299136) (lf 516119) (lf 516119)) (node (lf 51132995510293) (lf 6862945487022662680606) (lf 51132995510293) (lf 51132995510293)) (node (lf 137455329886418) (lf 5682263784414951669772) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 51131384569877) (lf 878297595049787416) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 1144031966183538774) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 7822284272944942678060) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 108861181181966) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 3318163) (lf 129752707727386) (lf 1597587)) (node (lf 125905692565667) (lf 1116999920575774750) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 9297969744653746339864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820014244) (lf 9298276008120105762874) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7600842271574514024582) (lf 3359031) (lf 129757271130206) (lf 7600842271574514024582)) (node (lf 59926403915789) (lf 1135014320159031342) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 7379508363183486566428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 5682263782215928414216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261021641035644936) (lf 3424615) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543129) (lf 1135014321366990912) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206549) (lf 9150395795362336374814) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 8117261023746805940236) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861589) (lf 1026927927625547800) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472877) (lf 1080989264223535204) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135028616763703500) (lf 1144008871808598060) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872510601273245884) (lf 8707854072781503954958) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 8191345245313766752282) (lf 13221568645)) (node (lf 8412526040113757855876) (lf 963862688562855976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7896134315035445444742) (lf 1026904284635856920) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 9298239982621621616704) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161207443) (lf 3522881) (lf 9445624786226239815748) (lf 14161207443)) (node (lf 7449468943) (lf 1035935128759353396) (lf 7449468943) (lf 7449468943)) (node (lf 14966972615) (lf 7379562406379015110684) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 107761266884616) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253513) (lf 3252619) (lf 1253513) (lf 1253513)) (node (lf 1531963) (lf 1117002671837872200) (lf 1531963) (lf 1531963)) (node (lf 14430150857) (lf 1026907583170740254) (lf 14430150857) (lf 14430150857)) (node (lf 140754200461496) (lf 7231970430594467725324) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10551816850382935736334) (lf 878296495806578716) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 1117024658312331376) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 7084387492795500675124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153061709118554302) (lf 6936714443421567451156) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11208351879) (lf 3195163) (lf 103365099356196) (lf 11208351879)) (node (lf 15503515783) (lf 837764098019508268) (lf 15503515783) (lf 15503515783)) (node (lf 936859236700815496) (lf 8412426952121298173980) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930605) (lf 1135023662652194900) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 3342667) (lf 8117504250012521594950) (lf 117108525670547)) (node (lf 11363716799950966136852) (lf 963877535123947578) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948557) (lf 1080949679992864796) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990160) (lf 9445624753240890982408) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026797) (lf 1117009268907638868) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 8486340035802906968104) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9445669791436188024844) (lf 2072701) (lf 2072701))) (node (node (lf 1302685) (lf 85768349966364) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 6862891440528599253016) (lf 17114325151) (lf 17114325151)) (node (lf 1585337444088922204) (lf 9371846808334429126708) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889590881) (lf 7231970434992514236436) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138821) (lf 1157564759124410608) (lf 129752305074196) (lf 1138821)) (node (lf 55528357437477) (lf 900806796221415454) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 6862945483724127797272) (lf 1630403) (lf 1630403)) (node (lf 130307497681093) (lf 8412670162993851039802) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 147337511141389) (lf 3195179) (lf 129755660517446) (lf 147337511141389)) (node (lf 1342130966160048162) (lf 837765197531136046) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794187) (lf 8855211860285916020764) (lf 1794187) (lf 1794187)) (node (lf 139104127393965) (lf 6051162634893771505672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 3318163) (lf 8707863122861712195676) (lf 10268893319)) (node (lf 1515687) (lf 963877535526600768) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 7084324430306089467934) (lf 14295916741) (lf 14295916741)) (node (lf 8121131093) (lf 7231790286609372577804) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478164998020038606860) (lf 878304192119652376) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557187765) (lf 126456924258400) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605909) (lf 9298023798844391161900) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 1163278) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3514795) (lf 8191201130125690634266) (lf 872488965)) (node (lf 125905692598437) (lf 774711504212951080) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 8412553050711841521688) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 9298059838636526469184) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155209) (lf 3506487) (lf 2097280) (lf 1155209)) (node (lf 130304812884133) (lf 864790093830291508) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 8486313007608072929308) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567638062) (lf 7305577260705321746440) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261038683667202056) (lf 3195245) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639513) (lf 954873085252239432) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755446358038) (lf 8486340030305348829214) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16443547829) (lf 9445426597056309575692) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607389) (lf 1080971123154092056) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971869) (lf 1135032459752079460) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298154428528259072156) (lf 9298276000423524368428) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14093889002893577404478) (lf 140747018862606) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 140747824168986) (lf 11074183301)) (node (lf 6912548903) (lf 1026927928699289640) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 1134990677303361560) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 9372081002112122585152) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 3227973) (lf 9445669822222513602628) (lf 46730922074131)) (node (lf 131403384938639) (lf 1116999922052169780) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 9371810766343270563868) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 1114120) (lf 1974385) (lf 1974385))) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104751533025091610) (lf 1144024269602144328) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14430052505) (lf 1134993975838244894) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 8117450174931155845132) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579279) (lf 810733704162213916) (lf 10671579279) (lf 10671579279)) (node (lf 4228243487) (lf 1144046256076603504) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579599) (lf 8412553066105004310580) (lf 140202699579599) (lf 140202699579599)) (node (lf 2105473) (lf 8191093040436098662420) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3375389) (lf 107764756545596) (lf 1122313)) (node (lf 31338833158153) (lf 900827139401121836) (lf 31338833158153) (lf 31338833158153)) (node (lf 745539) (lf 9371657643955939688476) (lf 745539) (lf 745539)) (node (lf 13429788191944845590572) (lf 9372081013107238862932) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190661) (lf 3260753) (lf 8191345269503022563398) (lf 99516071190661)) (node (lf 101716973625493) (lf 1026927929907249210) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 8486529180390187106332) (lf 6107619411) (lf 6107619411)) (node (lf 1007733) (lf 120955406614536) (lf 1007733) (lf 1007733))) (node (node (lf 8043618172539944263818) (lf 3539327) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 1144030866671910996) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869851) (lf 8486529186987256873000) (lf 6241869851) (lf 6241869851)) (node (lf 68726792364093) (lf 122055186694156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1581215) (lf 1035913685531148316) (lf 1581215) (lf 1581215)) (node (lf 11806492703664705601592) (lf 8486204919017992585240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6913040483) (lf 9298122882434240004148) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 107762072190996) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1138823) (lf 1157564758855909568) (lf 6936714446720102334490) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 963877533244899358) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 9297933715856727310360) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 1116994970223116346) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046286980775231620) (lf 3457325) (lf 1704016) (lf 7527046286980775231620)) (node (lf 1417261) (lf 963865987097739310) (lf 1417261) (lf 1417261)) (node (lf 14832771277) (lf 6641611578635998052380) (lf 14832771277) (lf 14832771277)) (node (lf 9298240007368015970476) (lf 8117197971152999383048) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546503) (lf 3490145) (lf 129757271130206) (lf 10671546503)) (node (lf 1368215) (lf 1026927930309902400) (lf 1368215) (lf 1368215)) (node (lf 14832804037) (lf 6862999530218191224862) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 8191020978444014092300) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 900827138058944536) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 136348770959456) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 8855337969871575646252) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 103363622961166) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 9445615755937240875034) (lf 1409392645)) (node (lf 125906229502117) (lf 878300894658461736) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 7379562404179991855128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857387475110) (lf 9298113881832055013440) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1204243) (lf 3440955) (lf 108864268189756) (lf 1204243)) (node (lf 129754989961380) (lf 954862086377865268) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302181903) (lf 7084387479601361141788) (lf 5302181903) (lf 5302181903)) (node (lf 132507192058031) (lf 84671522357256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893321) (lf 3309935) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 109964249792584) (lf 16711622837) (lf 16711622837)) (node (lf 14430134471) (lf 864777996316704798) (lf 14430134471) (lf 14430134471)) (node (lf 206716776947828) (lf 107761535320076) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 1080990363735162982) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690034719) (lf 7822257252446690033710) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358985951) (lf 7231817312605183361044) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 114360215797796) (lf 1543577607)) (node (lf 11342766243) (lf 1116985075893731368) (lf 11342766243) (lf 11342766243)) (node (lf 44535120437257) (lf 9150620972045170425880) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 1135017065582428232) (lf 16846282987) (lf 16846282987))) (node (node (lf 29138736029701) (lf 3162439) (lf 9445723865418042146884) (lf 29138736029701)) (node (lf 130853629116558) (lf 1144021519816441908) (lf 130853629116558) (lf 130853629116558)) (node (lf 62128917192777) (lf 9371846795140289593372) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 103363220307976) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001528610971) (lf 116561319559252) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711852185) (lf 9298194927933650157598) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 8117459182130410602508) (lf 16980599003) (lf 16980599003))) (node (node (lf 14966579351) (lf 864776899690758172) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1144050654123114616) (lf 12953575599) (lf 12953575599)) (node (lf 1144036915530088606) (lf 9297996781644673400884) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841345) (lf 107762072190996) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11342520455) (lf 3408159) (lf 129754989428796) (lf 11342520455)) (node (lf 92919941079177) (lf 107213927219244) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 7084306414808068325404) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 1135039055815114848) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 8781650087062056714310) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 1080971125435793466) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 9298194926834138529820) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 129751499767816) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 702645109250031640) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 1035945571368353878) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846135515) (lf 7822230229749414133804) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672121417788) (lf 140746884644876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1581209) (lf 1116978478823964700) (lf 1581209) (lf 1581209)) (node (lf 1441222253865304120) (lf 6420178589958019465240) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15504023779) (lf 9150620987438333214772) (lf 15504023779) (lf 15504023779)) (node (lf 70926084087873) (lf 108861583835156) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 155655) (lf 141304358969585) (lf 9445669795834234535956) (lf 155655)) (node (lf 11208532131) (lf 1144021518205829148) (lf 11208532131) (lf 11208532131)) (node (lf 17248559289) (lf 7895918115857467949080) (lf 17248559289) (lf 17248559289)) (node (lf 8634112179769926238370) (lf 864793389479493690) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 1605700) (lf 7379454317793297612932)) (node (lf 101166412497032) (lf 1116987274916986924) (lf 101166412497032) (lf 101166412497032)) (node (lf 1695939) (lf 9297915703657241051164) (lf 1695939) (lf 1695939)) (node (lf 132507057823917) (lf 9150621013826612281444) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3539287) (lf 9445723872015111913552) (lf 1237015)) (node (lf 1098981675319459988) (lf 1144016569262653498) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 9372062967922403770396) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 7305550241306580729868) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 756688309610414104) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 1135024763170685014) (lf 68723839311917) (lf 68723839311917)) (node (lf 14698569883) (lf 837764095133827116) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 8707556835206096961550) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1335435) (lf 3252619) (lf 120956614574106) (lf 1335435)) (node (lf 99517145063587) (lf 1035935127282958366) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 810731502253277208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1062975421309026468) (lf 9298194943326812946490) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1216014783430770703) (lf 3473717) (lf 129757136912476) (lf 1216014783430770703)) (node (lf 7315365933) (lf 1080959577409585198) (lf 7315365933) (lf 7315365933)) (node (lf 15906611405) (lf 9297942725255005323292) (lf 15906611405) (lf 15906611405)) (node (lf 62129856929839) (lf 78074452492296) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13745439023113) (lf 3539301) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 1116998270033264704) (lf 3825639449) (lf 3825639449)) (node (lf 16443416725) (lf 8412526032412612132894) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 7231817308207136849932) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 83572212629528) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 139647305891936) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839492372788973043740) (lf 1080958476085887020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345000124) (lf 108861181181966) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 8191291202118238208026) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 900827139132686376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 900803494800850968) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 1144019866924875840) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3408193) (lf 130854501072956) (lf 10403094675)) (node (lf 1433647) (lf 1026919680415924276) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8486340029205837201436) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 90169080578056) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715094446217) (lf 3391859) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 1080973871060746312) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 963857188119035934) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018101) (lf 1146892) (lf 17249018101) (lf 17249018101))) (node (node (lf 52228882915343) (lf 756690508633669660) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 1135033563021803622) (lf 4362592315) (lf 4362592315)) (node (lf 52232909938719) (lf 8486529190285791756334) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578824383) (lf 8707556838504631844884) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 130852890460196) (lf 11208302727)) (node (lf 15503515811) (lf 1144021519011135528) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 6862900449926877265948) (lf 14027399365) (lf 14027399365)) (node (lf 59930565189677) (lf 9372062992111659581512) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83418980840616371454885892) (lf 3195211) (lf 129755526299716) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 954865384912748602) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513271053890756680) (lf 9371909845535072895004) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363537) (lf 8117459179931387346952) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451705688218) (lf 1080980468130512980) (lf 137451705688218) (lf 137451705688218)) (node (lf 1117010369560772760) (lf 6862999535715749363752) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16846250171) (lf 8191291194421656813580) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218043535) (lf 954870333855924252) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 6198808653873847435288) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329693) (lf 7822320306140008218676) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023743041) (lf 1212436) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 548899) (lf 141304224751809) (lf 9445723839029763080212) (lf 548899)) (node (lf 24741763391523) (lf 878300893987373086) (lf 24741763391523) (lf 24741763391523)) (node (lf 581699) (lf 9150296712871999160344) (lf 581699) (lf 581699)) (node (lf 64328745918501) (lf 9150485882748046737466) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1155085) (lf 3457321) (lf 120959567364166) (lf 1155085)) (node (lf 3959808035) (lf 1144008872681259052) (lf 3959808035) (lf 3959808035)) (node (lf 1794243) (lf 7822194192156302082076) (lf 1794243) (lf 1794243)) (node (lf 139104127590605) (lf 9372081028500401651824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3342685) (lf 130855843250256) (lf 5838725143)) (node (lf 319511) (lf 954868683447631936) (lf 319511) (lf 319511)) (node (lf 64327135043605) (lf 8486258965512056012830) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569869) (lf 810731505138958360) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 125353654517856) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 864785692898099244) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 114358739402766) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597603) (lf 3326211) (lf 130852219371546) (lf 1597603)) (node (lf 125906229436579) (lf 1134993976845107230) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 7822257240352062128152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7822320312737077985344) (lf 1892455) (lf 1892455))) (node (node (lf 1171597) (lf 3408183) (lf 130856782774366) (lf 1171597)) (node (lf 59927477723149) (lf 1144009972192886830) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 7896017197248293535772) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 6051198663690790535176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1261038683667218452) (lf 3457383) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 1144019867797536832) (lf 8120705081) (lf 8120705081)) (node (lf 134704470204565) (lf 9297969747952281223198) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 8191048000041778364428) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832345237) (lf 1035911486507892760) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472861) (lf 1080989267981631588) (lf 139101174472861) (lf 139101174472861)) (node (lf 995415378645057692) (lf 9150666019036560490540) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 2089087) (lf 122055320911886) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 120956614574106) (lf 10000375941)) (node (lf 1368103) (lf 92368305651752) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1035911484024815640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909419) (lf 9372026958916594040896) (lf 909419) (lf 909419))) (node (node (lf 14161240211) (lf 3547567) (lf 8117504248913009967172) (lf 14161240211)) (node (lf 61026049777679) (lf 1080962875944468532) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 864776896805077020) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 114358336749576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1515673) (lf 3375481) (lf 1515673) (lf 1515673)) (node (lf 34638710399003) (lf 1135017066589290568) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711868629) (lf 1035914782559698974) (lf 16711868629) (lf 16711868629)) (node (lf 2056315) (lf 8117414146134136815628) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399830) (lf 783712106397941788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341807) (lf 1117024662070427760) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 7379535397975390371892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153061709118423230) (lf 7231862348601457147924) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355835527) (lf 3244315) (lf 8117450188125295378468) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 878304193461829676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 8486213928416270598172) (lf 647235) (lf 647235)) (node (lf 68726792429613) (lf 9298239993616737894484) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136283283) (lf 3178833) (lf 8191291226307494019142) (lf 117110136283283)) (node (lf 11363716797751741415444) (lf 102263910301754) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16174948553) (lf 1116978477548699676) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731837136) (lf 8117504215927661133832) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738222026781) (lf 1135023663659057236) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376104027) (lf 9150422822457658785832) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 8191345237617185357836) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953313437) (lf 107212853477404) (lf 12953313437) (lf 12953313437)) (node (lf 9371810785588751483038) (lf 7895909108658213191704) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585337444088922192) (lf 954862083492184116) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70926889590849) (lf 8117414150532183326740) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700928) (lf 130851816718356) (lf 1204357)) (node (lf 55528894308389) (lf 900827138461597726) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 8486258962213521129496) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 8486457139288823463994) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1206988891270258692) (lf 3244331) (lf 130855172161606) (lf 1206988891270258692)) (node (lf 1342130966965370924) (lf 864786795295408174) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925259) (lf 9150359765465805717532) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167116) (lf 6936606350433440595976) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429659287) (lf 3375457) (lf 129757136912476) (lf 14429659287)) (node (lf 1515671) (lf 105562445185088) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 9297933719155262193694) (lf 14295916693) (lf 14295916693)) (node (lf 8121131061) (lf 7305577262904345001996) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020038557708) (lf 864774700667502616) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115557187757) (lf 131950724382816) (lf 106115557187757) (lf 106115557187757)) (node (lf 51133398294557) (lf 9371810775139363586092) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653501) (lf 129751902421006) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 103364428267546) (lf 1409359877)) (node (lf 99517145063557) (lf 878296496611885096) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687899719) (lf 8486340027006813945880) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857387704518) (lf 9371846814931498893376) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1712269) (lf 3522871) (lf 130857722298476) (lf 1712269)) (node (lf 130303739076749) (lf 878307492533633076) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 8855247889082935050268) (lf 5436465167) (lf 5436465167)) (node (lf 110621361578709332299202606) (lf 8117233999950018412552) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893333) (lf 3244397) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 963880280748900424) (lf 12953526453) (lf 12953526453)) (node (lf 1540278906820018198) (lf 9150422816960100646942) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16443416757) (lf 90169349013516) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 1116976279800709144) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 1135032463510175844) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135028616360984732) (lf 9372062976718496792620) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 14093889002893577273406) (lf 6051225691885624573972) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 103365099356196) (lf 13221666949)) (node (lf 6912532515) (lf 1035920282600914984) (lf 6912532515) (lf 6912532515)) (node (lf 44535120453701) (lf 8486529178191163850776) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 9371909869724328706120) (lf 15906726115) (lf 15906726115))) (node (node (lf 15944596496389) (lf 3260741) (lf 8191345268403510935620) (lf 15944596496389)) (node (lf 131404458745999) (lf 1135006071473012788) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 8855337961075482624028) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202605) (lf 129751499767816) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673615379) (lf 3473785) (lf 32437673615379) (lf 32437673615379)) (node (lf 105016045559963) (lf 963886877818667092) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711868569) (lf 8486529181489698734110) (lf 16711868569) (lf 16711868569)) (node (lf 8255266875) (lf 107761535320076) (lf 8255266875) (lf 8255266875))) (node (node (lf 12819095707) (lf 878300893853155356) (lf 12819095707) (lf 12819095707)) (node (lf 8523341871) (lf 1144046259834699888) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579551) (lf 8486340042399976734772) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 90169885884436) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 40134926082057) (lf 3440925) (lf 120958896275516) (lf 40134926082057)) (node (lf 1333096278779019300) (lf 954857688331354156) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 876611) (lf 6420223628153316507676) (lf 876611) (lf 876611)) (node (lf 13429788193594314358828) (lf 9150621006130030886998) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117110136316053) (lf 3293521) (lf 120959567364166) (lf 117110136316053)) (node (lf 134702591025317) (lf 1035930178205564986) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 9150611967044938924060) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 9445723832432693313544) (lf 958547) (lf 958547))) (node (node (lf 8043618171440365453450) (lf 3309953) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 117657073090646) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 6862999537914772619308) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419804) (lf 9445732841830971326476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286297) (lf 1035935127148740636) (lf 1286297) (lf 1286297)) (node (lf 11806492703664705601592) (lf 9150287705672744402968) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181475939) (lf 1080962874132398132) (lf 7181475939) (lf 7181475939)) (node (lf 70926621089889) (lf 8707745989688981749780) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1204359) (lf 1157563659344281792) (lf 103364428267546) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 86870747512862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530236715013) (lf 9371720692151699734552) (lf 55530236715013) (lf 55530236715013)) (node (lf 130307497435301) (lf 1135009369001033786) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3440943) (lf 129756331606096) (lf 1171471)) (node (lf 4094009381) (lf 95666840535086) (lf 4094009381) (lf 4094009381)) (node (lf 15906513101) (lf 6862972507520915324956) (lf 15906513101) (lf 15906513101)) (node (lf 9298226494919463764140) (lf 8190984947447971807240) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429708439) (lf 3514795) (lf 130856782774366) (lf 14429708439)) (node (lf 104465954029718) (lf 1035933476740448320) (lf 104465954029718) (lf 104465954029718)) (node (lf 16443482325) (lf 7379508364282998194206) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 81373255860236) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345243) (lf 954846693215076376) (lf 14832345243) (lf 14832345243)) (node (lf 103916399599773) (lf 136352529055840) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 9371846803936382615596) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 107761669537806) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 8117459189826991996954) (lf 2483134469)) (node (lf 125905692565637) (lf 837761898996252712) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 864774697781821464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 9371900858127027437632) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 3506491) (lf 114361826410556) (lf 1812111379)) (node (lf 129753983254668) (lf 954870335466537012) (lf 129753983254668) (lf 129753983254668)) (node (lf 7449862223) (lf 7379535384781250838556) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 7231817306008113594376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253527) (lf 3342703) (lf 1253527) (lf 1253527)) (node (lf 12953526441) (lf 1026930675532202056) (lf 12953526441) (lf 12953526441)) (node (lf 14430134423) (lf 8855301933377975222302) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756607032) (lf 108861046964236) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 8117414155484147122316) (lf 1143997877564981272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401632412) (lf 1080990367493259366) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690001999) (lf 8412553062806469427246) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358887647) (lf 7674539170375017906196) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 120957285662756) (lf 2617319431)) (node (lf 11745435815) (lf 1116999921246863400) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 9298194924635115274264) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 1144024264971386952) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3211591) (lf 122058944790596) (lf 46732801155093)) (node (lf 130854635823246) (lf 864793392365174842) (lf 130854635823246) (lf 130854635823246)) (node (lf 12396716473473078771784) (lf 9298113862040845713436) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1657395039200723052) (lf 7305793433487435923464) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104466222637210) (lf 1026937272601968724) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711753881) (lf 9298275992726942973982) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 8191246158425383026700) (lf 16980598971) (lf 16980598971))) (node (node (lf 12819095695) (lf 878307490923020316) (lf 12819095695) (lf 12819095695)) (node (lf 12953575583) (lf 1144050657881211000) (lf 12953575583) (lf 12953575583)) (node (lf 1144036915530023070) (lf 7379562419573154644020) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70927023808625) (lf 108861583835156) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13490004101) (lf 3440927) (lf 108864805060676) (lf 13490004101)) (node (lf 101716168319113) (lf 1026915282369413164) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679555) (lf 8412471988117571960860) (lf 1679555) (lf 1679555)) (node (lf 130307900350637) (lf 1144046255204073568) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7822230220957885309074) (lf 3408215) (lf 129755660517446) (lf 7822230220957885309074)) (node (lf 846777897163456660) (lf 1116994971498381370) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698602707) (lf 9150666010240467468316) (lf 14698602707) (lf 14698602707)) (node (lf 1666398940121808978) (lf 130851011411976) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 33537051025429) (lf 878287699444989976) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 1080981567642140758) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853147) (lf 810742497369554988) (lf 14832853147) (lf 14832853147)) (node (lf 114852565098911132447113276) (lf 81373390077966) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105563720745112) (lf 1116999920441557020) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575613) (lf 6641539518842936737816) (lf 12953575613) (lf 12953575613)) (node (lf 15772459235) (lf 9150666023434607001652) (lf 15772459235) (lf 15772459235)) (node (lf 116061638510497148122693696) (lf 9445624759837960749076) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))))))
set_option maxRecDepth 524288 in
private def p38221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a7654e8a39947226ea54ec0df1fa63abc2cc8077169d295e013801d0f9a1f3c36086bb0a864722522c0270e56005439382490e521c944c38495090a2d5c5bd8b87042e2ddc2d68a398b3241ca316c98706420d0c1a48a390c5a15642a78b371626268c52e8077078e0dac8f181328c5b261c51c834906860c84189808d0c5a267c5ab8b0f0aa62ccc5ad80770fea1fa45b78b7302661d64431836710662b9c46483c706d60fca51cc33d06920d0c1908313011a263c55a8ac10aa62ae456180770ffa1fd43f48acf15ae2b6c099875910be0d9c3e6883915621b0445683c71526289612983108c5b0d0c18a8313130e022c5128a39162629743168253153a0b8c35e86c916fe1f9c5c54a39930e291457580df004a005419e834902020d0c00e8553010e28e400a801d0692154c0438987144a291457580df0e46009419e810106420c5c18a8313091a02340458029154e1c1c31d863922fa07ac52b87fd0fea29343ac86bb17a1295e59d8a57143d29363fa87e9106a1d7c5f04a25948a009400a833d0692040418b8313011a022c52681eb14492a9e189808d06ce261c5228aeb01be1c8c190831501162a9c41a8ba715de1f9c3168b9704a62a7c35e82e2906b1fa4583812f06d6219c176883511512a9e189808d06ce005400e83490aa6021c19e8749130e009c3e687cf0d761b2429d870d0bfa092416f87fd15f62a9c129862c95d70d241a18313132e26bc524c9a7236e1ff43f489b3137e1d6435d87cc948b009400a833d069204041a18313011a0954522862d14922976189808d15d60d9c3b2875f17161f745c34a25803a00544d78b7d144a037c2a980871686295e03b8ea4949b009400a833d0692040400e8a4d135e2df406f8553010e28245a14a4d804a005419e834902020d0c189808d04aa29143168a4d149329244c991b70ebe0d9a524c0df149129361898495091a023457583670eca1762524c3490626023400e80150aa6021c5048b3b15c61fa41b3876516a529161a48343003a005458989970aa6037c0438a399616282603b8eba8c5b1c8c1a4874906860c842428029002a0f1c1b58311115a20e445082ed05d6037c1068213042e268c4c589ab0aa610b48db86910c59261e0468a5d23be296452791e5148246e43f4872514ca1d343ac831306420d2419e87cf0f9a0d9c4c38a3b0b721b0435d8a3f1472295c1e38259148a29342a785d71492282406f810923d304bc8f3c31122aa217a522c10d062222d441a8905227e14e452484370ab229128f2ca4f23be29640468027003a0d0c3a687010e1e1c9c392872914a6298452487db14ca0f843e787cd06ce16e436086bb147e295c13787530bea0c7c0838543149a23fe27988ff227d478e1f991e190c6255446451df949e1ff43f88a4114c20d0c8eec7250e99476e75687ce955f2abc5478289160d4766198827b0266223c4a18864a3af449441b8930a3ab009400e854303ba048a8e9c7590e193ab624a848d03e6176a752c08d01163a9475c81c71d5947460a6808685bf121400a8029085e269c5ad8b8f15862cec20e821705bd473e24a848d03e2155c2ed51cd964e1ff45ce51cb82460c7a8e4c26f063d471e41a8866a38b2f648ca8afea387175c0f551c1973a12542468b2722ea1fd45ec87590f961f341f685daa37f1d9438651bda37a08541098ac6a37b29fc10b8a68a3772c6c10a8a70a373298452087f5149d46de4d389bb0fea265a8dac149010d46b604491ad23670a841518f48a3632f645ee87dd164d44ee3b2913aa35f2ec452e8027002a091c5438215235b02248d5d06505523cda8d4c089004e005416082bf04920e941d98b27234f1fd45ec51a5811602240a680baa347085413b51a1925225b4444519f85521924339519d92da23f2764c7590f990b7e03b8ec885bb0b7418c82dea337081c137485d927621728ccc57f02e5465e0eb81d3063d1eb63d687010f5146563af8364a3271c1c31251918e5e1eaa8c7c3c9231b0fec188918ba2aa23128c4c2670c0618e2313c6270e0618b28c3ce471cfe1fe474151859c963a2c3ee8e8ca30706bc29585aea3031ccc311517f868a0a128bec541089924de49b88d5929a23528bdc33f050a44d618c8408913f014c89a42d385a60c4444f917992aa22c28bbc415089d45d65ee8b9d0fd22c9a141c283062a0a1a8b9c26b22e317f431c489392ba224a413c093108e209c46a8424a2df16948b6c84922d724ec4865169881a18442124899881a18440238424905b20b444c51678caa12628b2c14101f5458e023840d084a088446c8887922a221a8b0c5810e19457e37286550d3522564af8894a293452444a515d8b0a126210fc03f043e024a8adc4c90d9d456629a88ff8dfe23fc4b2894691bb257446e5157862222848aac96d1159451e0178019228d454e03180a4a2a3210c8a7c95d109d04f609e831ea29b2574435514b90da45264af8850a28f126c217514592722454425421f843e2216423894d1109450e185830d07ed45062cc871b0ef5247648f891ca27f13cc29a513d84c60c7a89dc3e706cd44e61f3876506c544de26b80aca26b1294217513387960fea898c26b0c7d44be1318638822f152c08b856aa25b098c220863aa25717d4309512981320b12893c32306d60fd2892c5f50c61089611282330061) (ReplayFast.packedGroup 6 0x27f216fc987091a00a400e801505be14cc1a98537147215642ae8729089a2ae44c780870e9a2b0c03b83150686297455a8acb0ffa1fa431e8acf0d762b6a51cc53706a60b7c4c38ac314721c9c3a68343156a29143fe87e9159e2b6c34187590f4629243d24a398a6e2b0c55e85330052009424a8505092e009c5638a390abe263c0868a4d0e9a0c4c1a18ab5148a1ff43f48acf15b61d6438687cd0d76181a526c7010e4a291456b87f10fb62b3c56d83e10f9a1f3c35186bb0b722b2c89f8255224a240e481892f928624ba51cc537158e00a4242801508662b0c55e84950ac62ae41a4841d0e9a1c9456b85ad0b3243624d7c72715d60c543a645378e560cf43a64353804e0b9400a83530e9a1c9c12487290e4a1c3c3808987064a0b7c0468537135e28e45b78b5f0fe21f6c10b8b6716e60f841b387cd15ce1a8c35d837716c60bac12a91d7115528e64c382df06a61d3438787270e4a1ca401382e5002a09244d78537090a00a421987010a66007451c8bb50fe21f6c5d68bb907c21f343e786bb0d823ab413791d5063d28e624284950b5a14cc10b8a251472157c5a787db16a60f848ed4a39842e0c941728025002a040451c810d01be0bbc7e988a10bce20e452649af890a00a400a843305ca00945ad8b8f042e289459d855f020226bc4d345378052121400a843305ca009429b8b5b171e085c5128b3b0abe04048db89af81be3f5a29bc5370052121400a8433064a1fd454e8bb5042e26bc8db855f169e289620e9070935f043406f82ef128b2a940974537890a12542d68029002a10cc1728025161e2c5c58d8b2b042e1664837841d1616157c08091b701be3f4a1a9c987064a0b9416f8025002a0c4c1a18749069226bc2ac810106a62c3c58b899701be043429b8b2f128a1d643e785b911fb44fc47e88391367217c0974945961e2c5c24a84850b5a2cac2cc900a8a6f14cc24a848d0f5e17042ec901086a714cc0148025092a141400a82e502020c5c18989b3021a14dc5ad84f30e46037c1a98707128a2bbc3af91bf17421f745d349458e460c94046808b06d60bb47c08fc5114220e447e913f0b72071c0f58a1e86a70c9404683670e1a2bbc2f9836b05da3f144508353106b20e44a286fe8a6f043418a8313064a14cc04687fd0fd2289429b8367106a2d9c5b986bb143120d6086872301be04bc41a885f0f9e20e42dc8a4d91fa44fa29bc10d0e0e2b0431d84f301be10d40978537233a217a512c7e90052009424a8505064a28943838ac10e46037c55391bf14992b0654e875916e52a9e3fa83250e46037c097883510be1d6441c8bc5160622b412a8aa6944b123401487e9004a12542828325092e023401383670e1a181c56085db0f9e2892560c7f505ca2b045818a9d06d6037c0f683bd1fe12b0624a848515821e9c0f685ae958329243d1869103da0ee2524c495090a2b024d9c029004a12542828497090a009c8db89a714921ff43f489b3137e1d6438686070d061e8c3d28ac1836a16ba553c3c706212a965048860944b2dcc39180df1069286618a83130f9a1c1c31c49af86920d0c18a831305ca0b7c2998987091a00a4013801d002a021c22689af021a286403b8a5d144a2c7c5758249154a2c6a512c077091a0074014844d062e0c541898495011a022c5538a250bb207ac5608aeb17261fa45e44aeb8bfa18ea560c2e5004e0054124808d01163aac7618ef91d96071c10b8a22954f12342428029002a13c455387fd17263bac778863b08ae17f42178ee4954f0b940138015177a18ec2fe8249175a2a9610b8eca944b0c541898325011a2a9c5c987f502662f1442f875910720d9c3e688ad15ee1b041e38a2515492a9e35d863c94bb10dc7754a19864a02345858b3b0fea1ff43f48b4f168e2d4c3ac83670f9a2b8c35d83c706d62d0c12a831123160fca4d7c533091a0074014844d132e46dc4d3899b0ffa1fa44d989bf0eb21f3435d89af142b10dc8494a0992ca228a4d1c7650f9d18b641c88ad06210b7e16f874d0c5a0c3419e834906860c8450485590aa62d5c5608b1313461c8c06f8a5d06d60bb44518831118e0fca504c2df0e9a18b4187830d067a0d241a18321130e007400a80871412153c5608b1313462cdc52e807706d60fcc13d888d919225544464a098e9a0cf41a48025002a040450a8ac316b6269c5048b3a942b1d341a48563067a0d0c18b8313011a022c5538a15156a263c3f4810915b6470c5064a15802a00943a6833d069204041a18a15161e265c5858a0981be282250ac015004a1d3419e834902020c3c18683170626023404587e915d6042450a8a1923862dca575c7e906920c84189808d15d626fc3ac83670f9a1f3c4c986a30a761c341b585f307e618c4462892992da24a250ac10901be28545048b52942b1d643e785d714122852553c025002a040424a8485011a022c8db85ad0212291454e80df154e2cac51787e903d6175c5f04aa78fea16645538b0a953b2dbc3fa8b0e948b2b5c3fa8ab485bf261c24a8485003a005439287290e560b7c55e8ac115ae154c2ab808715722b0c2d6898f00ee166477a42df804e1cac00a872704921ca43928987092a1214012801d148a154c2ab80870b5a040416f8a9d133e2d7c599821700ee3b2a54eca9d042e26ac5da8b3f01be1664553c0771d6d)) (q (ReplayFast.packedGroup 6 0x29943e787cd23aa1aec36091c89f77009c00a906f053a3f6c7f78243238a41b43fb87ed0fc23eec5308a3b14b229942d591b90eb2271c3d291a90d0608645294fbb853a009c00a824323863eec8dc9056a387470c5c551c5811a2b028dcc08d0b56465475b91b913a9470e0468ad717c20dcc1f0835f160546e61bc8ab09f770a7410991bd159e3eec56d51a9811a02247e6901d02fa3ce2836c29d004e00541218a4f134e2bbc561821306e63f345c580d90b5627aa7edc08d10c616ac8ca8fdb011a465414e8027002a1fdc3f087fb165e29045918adf13ba1d641bc87a50d06091c8dd906c9fb702340448b1713d62bbc1b68fdb203e05f479d506f811241bc53d91a910c646be58b87f920e22e5a8d4c089004e00547f782bb058209248c5868717421fac5cb506f892a12143fb87ed0fc20d4c7f7906f02f616cc0469195004e005483987590f4a462c51a898b14da2a0c534824301b20dd434191bd1f99462e0448027002a0aec3488248a0e702245ea9071151d3fbe19b830286a73fbc1a9506f811241bc2d589f9139641c634582c0a0df0224013801515162f4415d82c10d0e09227f7c7f70fc21fec5978a7116461d6434587a49f771d64765c6830f493ade1c5837313b1228e17688a3106225443a14ead87520ecc752ca710ff629ea174c369092a12142d9886307560ba45e483a717152f2652787ed14c12e2e5a58b5795861fb456b4b4b86661c5c1098a258e860bac4c3ca0912a1218e1a98ba10fde2c5a1a9c7ed0ff62caa174ca7b0fda2a2a16fc98705be0d4c56982e910c607dc5ce89b7144a037c5b585ab169528965ce8a2516972f643fa81fb164d28964db81b5064a023404485ab232a2dac2b28aff0e463a945158109025e218441888a305da0bbc1b9820d042e2a1c5d886910585218e174898705be0d4c5698325092a12144fe85550b5e16cc43189b701b228945e488a3106221840978135021a01dc75b8b82944b2b4c06c808d232a2bfc1ba8ff090c70ba424284950b5e0b7c5ce848d005200742a8855b170611345a581fd03e247348e091751456176c5e686bb0b862f0421b90fa8aab009400a852102050ba61a982df130e12140148015173a0ba40a288630aa215545b58b4b085a28945ab8b8b179a07f48e64b5797b21fd459381f916ad2e2e39686830c46293638387a2944b2b4c01380151762092410b8a2490c70ba40a682df173a1234014801d170607f459391cd22ea47043fa8bcd17b21aec3ac8bc108a6218c2b08a150f461cb48d491ae942b121401480150d061b94219846c90c7156c50a8b4a85d30b7c4c38353136e2e2c4fe82e90ad207ec5c1810d239a45d48e08bcd0d762f0412a8a4d23b10ba616f898706a62e2c4fe89b7173a2b4c0468089004a00547528a2b02123ab40fd8b270fea0f2c5ec875905d206fc3d3852702010ba61928369076e2a1c10983f3118e232441888331146218c174813301be01dc5b58eb78a9a2d2a756c1fb22e93a960f78ea4971726dc569832502f603645c58bc9114620c4430812f021a04245c18a2b03ea3a968ba8b3787da2cda5e4c369064a022417482ed041a084c10b871d150e2ec45ec8691057d2e2e4fe8ad3011a2e2c1c7837523892e2e4fe8ad3011a02240128015136e03ec06c8f1316c73eec0c28fee86a70b7c046808916c627f45c58353037e0ed41d38bd9164e2b2e3fa8b9c86a72e2c16f8b6313fa0d4c24a8485004e00540da85ad0e620c0c1838337239a45d45e6875915961e925c5c2df16c627f40d782df16c627f40d681fb17152ef639887a697172e7459391750fea2f6439887590f4d2dfe41b88cc96c70d4c012801502f62d8c5bec14501f92d8e0bd8353092a12142d782df06a62d8c5b54b7382fa3dba5b3c5af0b362d4a5b1cb530b362e725abc9fd090a2dac24a8bd90b6a167c5a9c08d0112402c827817d1ee12d1e2fe862295ef25544314ac187b60d7a1a9c2df130e2e745608bcd06a62e0c2a68551169626dc03b8af7164e45d43fa8bd90eb22d1c1f583ed155228ac129810923b12d1e03b8b370f9a28ac35d810917822d0e12a91d895ef261c16f8353170615444db83310a9a2d2c03b8ac1179a2e7439b833716162f643ed8bdd07c2295c3b28aff166e28ac084813310be20e44568b430fa21b0457b8aa896871d9457f8b3714560f442a1831f049e0c4259bc08d0116047c8e14b0b866e1cdc013801516150d4e16f8ac106a62f32560cb9d0e6e1fc43f291cd17b22f7419b83a90eb20c0c29087a686a70b7c5ce8737130e009c00a8353066e2b045ee87db17b22c2e1d48301060614843d68acb8d061a2c1234ac18e6e022c1f08acb136e043456087cd0eca2bfc57b82dd15512bde198833704a60f3c18888ad1072217c57b830301a604ba560c3e10d822aa458583a5072a2b02585c33708112bde1d28289150d2b2e1f083370a661cdc07b8ead06061f441d283950d822a1c57f8aa785122aa21a9c533173a1cdc593917523821fd435d86c117b22f04554875904aa0f241a98aa7136e03dc18183b3073a2b06543828915fd2a9e3608aa907921aec5e082550a660cac092810d0ad2293452ed1e702652936045808900ea28e627780ba86a70cac2998495091a0234189833b06ce1f3c4db8aff0bb6043418888ad107223141f9836f03da) (q (ReplayFast.packedGroup 6 0x2d6c56181f10aa20c1450f8b77041a0f2c087883384ee0c448aa888887e70ccc046874312a620cc0fb81f1119227ac50f83cb07e60da41b7919515dd284e39883049397022c127825504a62e4c4e58a9e878b0b7c3fd8acf058629dc41883c50aa22c3c0a281f715f627721e2ca4106661d6424a848d162607dc0f889dd1426176c2e1810f0f9e0f141f383eb15be2a5c0a982531617073c188917910fd2bee24a848502f62d9a418d1c310612b3e0fe82c2951f063c7f84a83831a3cb253bc2c305be07f44314a6993d61fb450048ab87ce262a41bc837115529863ac87ca91f7259447d49f993ba1fe44fc4a599f7604c252bc3a9066e28fe3988302947725b44a74a3994721fbc3f58b2294732f443fc8b2a946b478409749cb8d760fac171488f9286223a4c5c08d0f531d941b345f3929e1d0a174c0890582022401380150d0e092415d42c385be0224013801505860ba42f98a4f134e29ec199898b20d21ea44318a3b07c23edc54f825313960b0415d84090d0e0cdc12449cb97421c444318369074a0eac1cb8b5713d62bbc06c83cf22ae0bb23d4ca7b1316269c5278027004a00543ac89cb162e1fe45cb868b0f521e8c7568ea50e5a2b0c4f580fb04922e3c06c8217147d272e1d687ad0f4e1cc48c5498b9fb62e9c3ef91c313962e5a2f9c2e905860b7c3fb87ed0fc217cc51a898b1fa62a3c1d69072946b298451a8a5913970eb434587ac931717cc1f082df0fda0ba4046833313162a2c51d89bb1f6e2aac12989cb147204cc42f8839115a0c441e78b03072e0d7a51cc08b011201d403b8a39169d272e0868109170e2cdc517498b8be60b7c3fb82e9058602340448027002a1d644c58a83075a47143d691df0f4e06fc57d86910e6227e41248bad159e0dd410b901c931717cc3ac82e905860b7c39d8027004a005452b85650e5e2c2c3d387a31d4a0eb434180fb1396262c1218a69237a03647eb4a578be60f843ac87cd05d20b0c16f808b0112007400a8b3714ae29dc397854d0f46021c37280ba94af0f8419b8a5694ef02340448027004a00540808b4b0f5a06fc345868314ee272c1218a69237a03847eb4b4b811a3a941cc83ad14ee272c5368a0b14d22c7e0708a718b36054c7e045f385be1fec3f087f705d20b0c39d886314e22c8c597868b0eb21ea43d183b70e5e159459b81fe85d30b7c17491c30be620c659787fb174d17ce16f82e910c60b0c3ac85f3149e2c5c3fc8b97066620c456187310f4e1e8c1b4839d0d062bbc5c783c70e26475a532c8c9137f25544a9483186fe2d2a2f9c2df10c60a7404687f70ff62c8c52085f3156a2d2c1b48373232a2b7a2f9c3330eb2125424687310f46197c34191bb16361c4c3a189511062248c30985f30bea1c3458f86bb0f9a1f2c1f6853b0bb50ba616f89bf17920b0c174836917163f6c1ca8a64a0d304340848b77166e287a7edcfd3174e1f5c5d04fd38fda1f845f04a65947629943f68b031f6e0a245554fb7811641b2532c08b15de0a248368a9e947728ec5cb87ed17a128ee3f587f7174126fe16f82c305d20da414e8027002a0ebc1d48399048628ec4df8a6516962ac24dfc015004a03ec54989bf0fc2269c7db8ac2937f26fc56d8fb781b2084c51f4a9393d61f845024a6587c21d643e68b4b15861fdc56786c105122a4a51fc08d01123f4c7db81851e1d28ee16f82c305d2293c3fb87e114ca0f843ac84031fb50ba614e808d0112009c00a91c505d21fdc3f687e123b641a45308a3f14ca1eb43ac91df0d061e9c0df824714a61cc44e38a3b06f2086480e5069853a0ba43fb87ed0fc2476c8e290691606478c5835069853a0ba43fb87ed0fc2476c013801503f641a41f091e314020de4204833704862d5c109901d811a022480e51e3853a009c00a87ad0eb21a0c3d382470e6246f48315069853a02340448027002a28145f083790f5a1a0c1238bb9042a4076834901d030a3ce28efc025002a1d643d3872f0e6204028edc497090a2f545e887ad0eb21a6c8e4c72d0f4d0ba60fd82e8a35f2e5c3ef8ba685d3471457789eb06f20ba419b840907ba265e1448a9e85d327ac527829d004e009400a8243158603ec10991a88587125424282e90b5e06bc16f82e9090a12542d685af132e3a940fd8089058646bc53d42c38112009c00a87fb06a629c4398872d0f3609241614ea5875e0edc752499785be1cec1748565090a12542d7899703f6470a4cbc08d090a12542d68a49232a16bc4cb8a4f16b62e9c57783330e2a2cdc50f83d123922c5c1b691d787e6232441989530e854726242849503f616ba837c1331f77471c4ac49978fee1fec4cb875903f62cba4cbc08d232a0a7401380151f761e6c0fd8b230d06091c18389969f7702348ca87a50e621cb40fd8997853a009c00a8243161e29044cb8adf156a46ec06f83731f990ba616f873b091a00a400e85210a3a147c7dd81b505d21e343d0906f03fe470c8eb87f70ff629044cb8b23165e0fb459b87cd0ad22c4c35d84ef021a472458f51d785be470c39d848d0052007452789a7162e2e9c3fc83ed166e2e5c3e6856916ee1aec277810d17264726229825523b201d423651c38fc21f8c58b51b989de1bca837c36905be009c00a83a9075a090c8d689cb14d2262c06c83290e2e228a836c6c105b93f6e013801d14b2) (ReplayFast.packedGroup 6 0xda41b5836d15ae2b4c5454b07865e0224388874112a6255446483f706d20dc41c18387156229b4569c23105752a561e383c915292ad61f88862955f097c16c831305012aa61f482d8954f06147de439d811a0e748ca4a87a13a424c22b9086944b098c31d4a0d804a00545be4997883a037c7fa483981b20b7e4a282ec850f0b0c14382df15b620c216fc28705860cfc16f872d0e9a20e45e68997152520e6161833f05be1cb43a68287132e2a4c41c4997867e125c246808b005200743ac83e10f9e3b244cb86cf04c62bac8be84650509265e12f82d885bf0b7c14382c3075a00541d4802704960cfc1408497091a0c6412f82630d9e3b2454991dd131f2f3441ccbdd0fca2e72143c2df0586009c00a8997067e0eb41d488390dd61bc4341824b01720a1a41cc2df132e0ea41d682c3067e125c24a848d0052009c00a88390f161e74341824b05020c6412f82630da6181c3e7870d0a7607d42ed483985be265c1d483af07320b0c19f883906d2125c24686f307fe02e41418285041a093c12f82630da61d643e785b9131d24661758a091231263e0fe81f5141a263c50989d4941b284c558498f931e26dc5098a0c936f0f440a989b6931f263c509c717144926de19a81091615265e41c82c315b60b7c1e2899706320fb450989b6949315042ed4a13876a07fc8bf89cb829a07fa4cbc2c315b60f143ac883905be125c24a848d090a022c0448029004e00943e687cf0d7629242ed81dd136e0ce439883b5150e0c7c4cb85050f46145c3728a1304fa02ea4dbcadb078a22ac3ac8369011226dc1dc868b057e083411a89cb0e261c5c5634a4985862b6c1e287590f9a1aec3e788ab10720b7c1b48497092a12140448029004e14ec59b8a87136e07fc1dc85510d160afc52487a3041a1c3c4e549b786d206d47528b0f136d2a1e3ac8731150e1c343418606950f1d6439883b50e1a1e8c30385af0a3a08e431349b7950e1fec58d89b715692a1e5618b8f136f1c5c10c89ca9317144c386483985862b6c0458aa7078a0b8c55482df10720ecc1ce8a8690730b0c56d8aa7164e022c1e282e315520f243ac82df06d202245698323155e2c1c59b83ed23822e0c4c586bb07722f0434582bf04b2083411a8bb10e420bac4508839115a0c4408681f1136d2abe1db83a3150f2a1c1448aae961f1cb434187a2960f28ac56983c5173a0b0c24a848d090a02344fe8b0703fe0d140a6828506320d9c3e78aaf0bb615442d78b1f16d52a9e1618adb05be0e641d683af07522bfc5438aa703fa2b4c4fe8025002a26dc07d80d903ea2f745ce8495091a02342ef8a2b0b8a054c7e14aa795b6022c1718aa69397272c512c32914492c1e012801507e5265e24a8485132d2b7e2b48561029214c24cbc5130b5d0b8e1f586c104be0b8a16fc2df0a6e0b0c16f83390e620c0c24a8485132e1d6458387a6955f2bfc56f87fb15dd265e16f82c306721cc41808231060602348ca8495091a0f14204814506360f7c1ee85df132e03e40d78b0f149f1c243d34997891a12542ef8aaf1626293c3f0899696272bfc3f08aee949f02345438b9d145627f41bc8a4e961f15ac2b2854b08ca45ea583c52115f706bc2d742df85860b7c56dc34723b92b3e1f586ce85bf0b0c16f8831067e2b6c5678b9d0fca27745ee4acf85860b7c418833f159d2b6e16182df10620cfc5e68acf93ba2a4a418c831172e2f343fd8b229063473441887f7162d20c63fc87fb172d0d4e3968eca85bf0b0c1a9883105be29de18c831305092856044907085bf0b0c16f875906a612542428027002a28542d787a70f5a1cb4345824b10620a0a50ac2df0eb21f343e782c306a620c40fb856b0aca150450a91b8906305342aac0850ad50b7e1a982c3004e00541e2833f08120c6416f81f90ad645ec140846b0de61a0c345824a85bf0f140469195092a121401280150b5e040c53b82df0f590f16418917486a70b0c01380150e5e0d4c2d587a70f5a1d642aa83c510620cfc54986830d16092c204831905012a4e8d787f70fc22f522aaca9f05850f160469195092a12340138015173a2bfc5698bdd22ea1f940f78bcd1456177c341868b0b8a2ec4543824b04320dcc83543538e5e02348ca82c3004e00541a98a930eb21e9c3d28555153e2bfc56989fd06ea2b3c341868b17620f145434acf979a29048e64a9385862a4c8ba8a9f868e1d32549c2c3067e1d3453bc33f092a12340468b9d15fe2b4c4fe8bdd06ea10241ef8a2b0bbe293e2e2815320690d4e012801506a60fce0a280fa86a71cbc1a987a70f5a1d6416f435385861cbc1a9833f011a465404483f30eb21e245278aef08120b041ee8997932e29ea527c33f01121f8420482c107ba2aba1f9c72f06a61e9452782df95260b7c56187e115b50b7e0469195004e00541f987f70fc22f5458386830d160dd4839824b05be2ee21f9c08d232a009c00a8aef174e0dd43ef83f2949f0b0c520c33f13bb0f84204435390621d643d3855506a6272e56187fb15690d4e41887590f4a02348ca8027002a0d4c57789eb162e0dac3fc83f3972e1a0c345824b171e0b7c53d4353811a465401380150fee1fec1a98b2313ba0a7475b868316360f1612582df843246a2161ca7705860b7c0a78145159e20c41e28a4f162e0ccc3fc8b9713960fcc38787150e2e)))) (q (q (ReplayFast.packedGroup 6 0x128428e8059085947ce3ba85a4849b01847564245849a00641224341866e0d0407d510b8af61c32877d0ef097212ec88548b78622233c45b5073903641cc40e486d92be21b28f8c02b020147be4b891ed937e1cf28f5c413093610b28f2c83d108b257c42251e3846a0a0a8f0c4170931477e2098059085d24ee58c8b310fc22ca2237c04508e211bc28685a708462436486893b11ad41362bc85ae9e5f41347b781871e5d41360c1818f20993ef60ea8fbca3b71d8c3e751d78eea19ca8eac7c105ae1b428e7c3e506c54736386918f08321262496c9551259471627c870c928f251c37f51c3809e06840638102a383008412351bd8042090a440c91f110146ee0118498a36f168c8d8c90b11e124d649a895f11e1216e4a6885aa35f26fc48d486b90d62574468490192aa24028d4c5790b65469e24c918f8cba196c386518b8a9e20628c1c2c1048d43ce209804d08d210ba877d0fd21e612fc87750fd896a12cc87e5179805a12628bac12501f945563e485dea0f31efc3685077938a07d44ef50738e4a1eaa838c4a1230541ae3af8360a0d3106438650358bce169280fc33f0811230649d88c0909b230c426501d8a3a16ba485c95f12153f6e2bc85de9faf15e45ee4fd38e5e1e927e1c08d1f7b031c8cc4eb7806a3ada765c03501253ade2398b869d5b00d403d4ea585520252438c93b10e12f860f08bdd8f7e177a5eac04d010d1e1e3c387930e192f46034846122ed2f3610682be97931d2c2b44bc184d60b6a5c3cb8701252e9e0a28b9d8a4a03f25cbc775055e063c339914501292e4e2008407063d2e2e0488b87a28a19ca5c1cb77226d2df60f085da948b01045224b7783b6077c18f4b6b84aa449249cc91512711786252809c8bbb178424485dc96cf122c24985da96771afc35c849893470f9c4d14b33809a11a42184b2f868e0a12595c0f1164f0cec1814b17811a219a581d1b116062cac3eb8b2e96071f8c3f78be0947328e45938bd90fe62f3256bcb3315ae2c0c0c290a4960702247a3421f840a087a55ec079109f213c4ae883a90c72af443191a717392b5e56b817b092a121429085b495af2ccc0bd8495090a022456b8f11030216cc7a14aef862e0c4c0f54ad7966605ec24a8485030a05f42d98fe294f70c7418c81ea91db23b423d4a6991a623c2505c041140b024c4e3c4e1115b213446188f890cf0f941af4741892a121404481fb0b66282c3a08867115a061c0c28f3a915b3d0c0c1907690cf02340448b3a8e83282c8e281f503fa07ec0458a0112f6270c4ec810907a229a485a8401080e281440489fd0e220cd43a0894f12b225b448f88ad10ce0c44099824f00ea0b644e78253050a271a502c9c313d61254046848d0bbe28142e2907906a240a2534ca010faa2d2c58b834313b9282e242849503f616cc0fe8015004a101420190b5141627ac5008a6912f627f43a687290e5603f44f289d514db166406f8fe294172b5c20290b507fe100c242849503f616cc0fa81fd011a123453d8a0b0b36179c2ce8b6f137628bc5818153205247542ed831f0a9e093c4db8bd8941702340448015004a3d0c813817d1fc603ec17c83a520be0a845368153141529ee0468089002a009450f8aef02a63c8c813818b1f7203ec17c83a520360a8453d4b578a6e03ea56bc405216a0ffc2018485092a07ec2d981f503fa023400a848d004a22ac1b383950bbe3f6c38080fb16ae2d9c5d08a0113762b5c2f380d91fc92d9e85a8b170b3a1d345ce4b57811a02240458f911e86409c8518fe3038e05f44e14b4f8126211c03d883f929a20fa5a5ca6913f92cee80f8f23166f063c8134b33811a40aa51dc2d904d61b324b5ca3b12d52c8e4af8934850f1f541434b1793d61f6c5024b13900e15a2583c5690ac6201c573c729153d2b8e0a98354959725b44b54abd90c62c9a55cc577038e057a55ac99f0125234e4af88d29563057c54ed14d108529165228090951714842d74a458846267e42688c311b5266e086918e932f23844a68852932724444ae88ee9233136c05d42e385c6233616190b4889f2334467896885c70b8c044808b09de021405d42e3932600a417183470e9a1ca424280150e4e10cc29b80251232469437881010d76113c4cf899b132e2ae24cfd0eb083a26ac563899781be4062227c01d005212342278485002a10cc5438b3292330b8c1a3874d0e521c9c4c98029090a005421987010e1e14dc24a8089004e009426d80b90b5a0a0c142820d04960c643e787cd0b72473c372810105820da44cb8b5b133e2af42f7832d123122964aa88a4932f29145458b3b169e266c4cb8ab8951710748754a45971e2ed44d58ac7132f166406f900e93270b8c4c984ef00520d1c3a68729090a005439384330e0214dc1f8802501720a1418c87cf239e04048db8a4516762d6c5618997171d264e17183470e9a1c9c394870f0a6e22ac0458089002a00948d280bb020201d40428a9d15162ac44c94a8b86e22a2a54ec025002a04041f891b7156a29160148485002a10cc1f887f5148a2a745a7899717692ac60148485002a10cc5718ab115ce265c5794ab5865a41a40998867123e22a45ad8ac3152b037c17642e385c62f6456590b4917325b445c42e3865e22ac04582e3152a2ad45838b031516254e1fb88c912aa254c3a24a8b8112) (ReplayFast.packedGroup 6 0x12fc458530d883a2c72985c2d505ae0c7a984c58909314c1e26a8498a60b12640bb876706c14c0e2bc85aca60325843bc52ff845e00c297ec8a105d54bee103831e80db01ac036831ea34309548d08b6aa5f3128c92152f780ae4bd6251852508594bce310921ea5e3008412452ef80aa0c0296dc41525b546d602491b4a5db04e418f52eb80e60c7a974c0c7009214840a480fca5cf14ec282515181464544048515d8caa02348ae52e58b6a05dc971c3e520d54b8602d8078a5a34b4404852df8bce168296ec4ab056e014404e52db8caa485296cc99f244d258e0e38962814f13040e380a6a5af023406380fb044e00c296ac0fb0e6e03f2969c09325a3267c21252cf8cb24b3632b870ca5971cdc18052c98d3a12643b6856d0b4d4b1e39a8306a58b07640b952c3817e05f455c52c18486091c30e8302a57f10f4163862f0d9d4af615092378c9e081491b52bba2161c3432c8498a573193c45a52b78c12109295ac41309461262959c05501f94ac629e8504973b015c5ce52ad89464ab294bc4c1252d4abe0158246a55b187c8ef4105887a265c8a940ff820a005c07f51e59d964794756529f894e187430b929ea557075405652a98b0e1c32953c5f504aa18c438f892b11d6184a952c4a70d2e47863cd87892216478438652a383aa48e2950c055048e00ac07e529fa21616cc2d7878913154a761f1906aa4a305f4928529b83161434522529991a620fc931d2631d952e9e02b8ba6a52f071c051520f80b2187c9075295885e10b424c86150c3613ec2c1870ca5270d1c14052918f1e1c32947c4a7251b1e5434b40099096210c416914f00114a2e25184610c3e487a944c50d08454a1e41092859086025a941c0590c3e10ca940c7590fa549fe0f680aca4fb0f9c3b287d291cb184c49188e4a4f720043d35279898649de1669126915f24bc45752758a4a10ca939c76d0b4d49c6438847a905f10340308459105e236c211526f89aa177a936c6590cae49ae28a85230e1949a62ba8162827b052c09e484d909a0242933c8dd11a149962a28122a4c7010422c824d24c308542125243809a1494921525f8e5e1e9a925d24b24a9497641788daa4b720b414a525988be227a92bc7bf0bb1495605f818102bd047608c811d0061494e8a780a2a4a302fc0af524f83ae05dc83585b2815302a48a48294a49b1ccc29846658cca169a925c86b244d49261028294a48f23442ba88b0a2bb134c8ae52458e661892921c469085949062a0844aa47f1924102923d905e23b291dc915125548e60cc9206a46f0b3414a52358da617743178533087d48ce2b788eca463081c018522f8a361c32916c18b007a025a915c05708653f5e0cc8fd68c431864310870ca45316144a552278a1a109a912c7270bfa189290cc0552431488e2ba9221817e058a903c0c702e5481601a8090a3fb128402b852b086547e62bb8962a3ab016c051517d826e050c18f5155899e1132893c05b014943f6227877aa1df134403780ac9faf031c07e4fbd8af615f430c870c97c31d941f3836097bb071c55c800701452e0e01580fa9563016c4218977a29e0292004c0a500120a524b6c035240925960458b82904f01044134963807a2ac24afc4b123f9257625891f892ab1034903494d89ae47524a5c4d317b9252626b8be0928f134c8aa4943899a45f2211c40d0845109e2068426884310342104425881a109221fc40f087d10f6207843c8877103c21d4925878e449a48fc1991f79233e87784b121f9230e2698fd690d3233c43446ff92aa1bfa42cc95510b120be461882e9137230c44d48579186215a45ac95f1169208e4af88229107257c4414905923e241243cc91f10f1248e4a18924913b250c44e491592ca251a061c965018524464b2896291d7259449148bb92ca22ea43dc96d10f523a648a8976904b253441248e1929a2382458c95d116120864ae882091cf257448846ff92921bfa472c94b0dfd11ee474847a916b239c23d48b391d611ea458c8e508f50c4645a8310915f22cc188485991620c42414c8af0621030e42c80c2802320a4008482390460042417c82f002120ae4158010904b20940084821904200428a9c4bd22a5487e026842e9667104c59945e181121782520c80b14814666046919882eb02340ba4171811a05c20bbc08d02ed05e6046817888a71054229444b882a112a89bc08b226d02b604580ac82e702340b94505882e141204ec089013910b6209842c88a31054228444d882a1132303c4190c0d10ae209842a8867104c2194431882610c2217c413085d14a62098528a43b203456d42c38faa0b0a44fc413113d486e28385ae956305f405f8ab1012d486618f814305ea03ea90bc57f203914a602c84a10a5218842195215899e1262885c57d22154076250901ca42713345244fbd81163ef2908c47d091216ba49ec91512792df626a8b7ca41f1284209851d08651ad63d886b4a41b13542bc8b7ca417013425084130a3a11a4216520980c6103c41e885111be01e403d80a3014a10ec08683d504a64812903c041055a1844413406780ca019c18f52059d5a01e4901c331106548063048676a3ff134c2bc85daa343468413b51fb88ae01048fd84e2a3fb00d48fe4841918621028fed1f923f723c44228090a3f3116c27151f7a18617a485f51f58826)) (q (ReplayFast.packedGroup 6 0x519e08b8560a8cb018422c8078a8c7017c31654618056006408051f180aa47c4125545f88aa4b42a2ec0990581516e9ba82ee91eb23d427049c7938e024290ac4152429213e02d84b723aa213ca1e545980de13442265179a2f205daa2bc45f0855515622e84e0a8a7004c9785451930e0bbaa27c055020251360158248a89712f49f25449896e1382a23c5410ac951160e391d4a887062404854418556025aa1fc4a1085550b60dd80fea84b1c5439f5415895206f404e4f31866a042442c4d77870a0e2c1bc8dcc991b35dc6bc8c8906d632326bccd7706de0dd46bc4f0ba85a3ea26c2d4151ec23cc47858f791eea3a8420684b900c219248d04d77991635dc1c08d849b1350946ca8d8106d63622a12d4251b0a0ddc6bc542586e20e0c6bb4a1386ea284a08ac0f72849044608a8111006150f622e803b00f150ee0208092a87312dc0525437896e2af602d8abd014950d60da94338f3216c2a18c8ef09c92f768a6914f09822f72a17c84511e2138aa16d109200a258c824542b8dc64e4a9d5c33501be4eaaa14c05b00c63a6a968c04125a1509e08d8030a84b1cdc1825057855e0ab482b5423a0fa0aac83254218b8244faa0fcacb122d3846024804f017533e61c783751c21331667c8cb306ee3312a0eca6909c5506e0228422a833138c02293d0a82f32c4661837719e14c9638b9324906f20dc4b45415a0723e7c7ab90df12c63fd2a09c041156a108aa08c4b109c5503e02d807aa81b060c04a540b80aa03eaa04cc7318ca0ddc6335407814e2ae68a58ab8a67b015499e80fca80b019c04354039086024aa00c54b088215aa9ffc4c90dce13c29fec643096a22c24f6c9ed0cc622c2929c05b24a6210a9fdc1c10a6617429fcc1c10bb54fde0c2857502bd4fd60c5864522da168a9f9c8f111a64a229f8c54522794fbe2b784b311694fb62a7844ca7d7211c46a84230a0e16c22dbc063087916c62d884810b6d4fa61548092a7cf1ec42e75199833e46629f2c06308754f8e2c281d90bb54f8691180e706ee169a92ac57524a94f7e48685a6a7bb108c9edc90d0b454f6645684e4a49f493c0b953d7806a016c89380a31d5a01e41ea810904a625b29eac2f301f54f4e32482988c8b00f40c58090838b018421d41c3807610342ba88f111de23cc46988b5229e20fc21186450c8e028c03c807b0a16142448a81c3038a0cc41298828a7a329a421153cf830a4f3602080908ccb1034020850d031602444218847109222c446a916b0cca109a13dc32b04f54f2e23280870aae11329e4c2ef154a04c29e3c25504f11a8629b82428d331a6424186a0a78b1af49e1c26b0c714f060868327025e217c430919d141214d437b82eca77f16140ba42658062099418f427b84f6223644683faa77b0424099475b8eb61d7424c53bb8c52189497ac05708be4bd29dcc3d70f694ede009802104954ed622b84e0a76712a40d985ae904f103422e8826a7631c5c3a153af8eaa0d529d6c71b065a0e0c54a53ab8e2a04bc7dd873ea7531f741e683f6a74f1aec3e853a587960fda9d1cb3b0f994e861da8b2aa73f1cc4595539d82124e6e06f812ea39f059c8e7539990f6217a9cbc3cb14cb1fbc1978a64a72b12dc27188f901494e4e32a869ca7231d643e7538f893e13c281ac56f206946860e3857711da028a8b4c847108a23548b491a108494e362bc938b89a612629c4d10b0f1216b29c3c03f270b0ab404953838bca137a9a6d34d12b94e061f687d2a6ff17ac36d84dea6fb237441f91588dbf1b7c4a0937b925a240431886fd0a694de61f687cc8403080412351a180c220f446f807900f610f419891a0a6ef48ec5b5515980c215bc8ac5375911e229a98fd31f240d222e13b888b0c254dce2c78422a6e3124c34d536f833e23ae2bf85ae911723ac445536d892616ba532c73f14ca0fd29b5c04f03720272917c5130a3e4b3a297c52f245d4da60d09206a6cf4d54270413f829e04fc18f525789a6495a9b2d25310754d8e23d916b0b414d860cc81d9240d08061008822a59b1a8434d875b25994b162c292c4a50f0a841029286a6bf2094423535d840a208a9add25311dd23e642b88f8a6b322c44775357817e15d491f5355908223e2061c823018620a29a9c7bf0bb93f361508fcc843f0a8410f53518f2a16b29a7d06b02f14d3647088f2a69724e447b84e2a28b00d4338914501254d264568092a68f15d445a526f83c249ba9a2c03d0125469e20a91a6a687007c0435341847a03fa99fc6550da123b642b88eca6571cd4995533d818a0c7a99dd27102c54ce6304876d0d3d0d8e3af836285a70f3c16952b989764ae2933d26708494cde4698424a66b160c2c09318a667011c3088426a6631924458532f80c612f4051532d8a8a11328bac03b084645d403c51598ae615c401d8459087601e40869158a2eb141c8ba5301906a4c028acc423084a10ec21e850b0bea4562995c23d06014ca632488b4a62b149498a51a7899e469a14ac64905294b8e0bb92e302e54c9e034841508ca250a992c3290e7d4c8e1669152a64316cc2d7872f0eb61c321f3c76507ce1f3298fc3e502ed4a260229288a63b24443bc531b8b12161c98cc6150c361c3298bc51d262b117c216531384ce180c1055309809a104c251921f085a1854936930924d54c463968624a61f) (q (ReplayFast.packedGroup 6 0x1a5c5d68b8f11562bcc3a987d501121dec3bc859d0cda27c453f83ab0581017e18588ab15e61db417187d5092e12141b883c700be2a8c14589ab065a0fdc53288c917622294403896105121a5c56b8a7e85170c2c4558af3078e0dc41458a6517610a2e5c7830b0eda0b8c24a8485091a201c2ae855f175a2d7c2d68b3f09e2166426e910480bf2e3c185876d05c612542428015003a123491e8807175a017c4d5855d0aae157c0a6843316be16b42268b3f09e2166426e90cf21da1164777405f971e125c3b6848506160b8c91e88070d2e2eb44558af3078e0dc43a987d512f202340448015003a1234045832d07ee232446288c711962bdc45c8911123a0d548a08b5f0a9e15645bd844d085e2cfc278810d09ba18b409781330be217bc02f80d3006e02fc03a856f0b7216fc1458f0b1b0948f618583f10eda0b8c7db881e92c32e3c18588ab15e60f1c1b8875305c61f54242848d100e2eb41fb88c7122245045af855912c12c5e5d68b8f090a12342af8961967e13c426e90be8617541c58d896115460c2c1b4837124792586a838b1b2a120c2c1c3950b14fd0c2e17195070eda20645c78b1b17721d443ea8b1706160cb44d5855d0aae2d7c5bd9141284246744b04b17962e541c58d93a917712c5e17195070eda20645c78bb916360f344628b1715962d7ca71854f0b822deaa85c36907062b4c5634b179772541c58d83cd0ea20b8c3ea88c5118e2b2c48894e3228217141b4837114462c5c5795509aa0e2c6c17187d514a6094c19595090e221c6c5d88b5f0a9e15745bd899b13555426a838b1b14a60cac5dc83cd05c61f54a8489f107f62e3c4628acb29c617140f68a22aa13541c58d832b17720f343a882e30faa0e241fa88c712221dec2ce8b8e9477125c246808b14760b72a83c76d0e810b8e85a8287176a0b8ca838bb885c742d41438741216a0a1c5da8b1b0fe60b8c5d655078fb62e3a91ed23d15e554169928ac6aa07157407d5501821a04baa7fc8b9114153f67dc81851e212b5e04482bf041a2b5c1d98801158e2ec419194f295af08345da8ad707622b1c191871d05d52b5e56b89f0a9f71c7417654e98eaa0f1c04594e8a9f30cbc38883710ea60fdc2278778a9ef2dfc1fb54f5918a2b2ca74d4e90f6a2a8c35182dca9e71c5c17554f1866e53be3988300a9db41140be9000a9af06d4a6b54eb82a627c2a74c6ad0fce1d549dc523d811a48f2a73c75306a953961f587d0a9c71f74a70c7510f6d537e3f983fca9bb0f8c3685253a4a648129abc08d07424652449cacb0f690a5e021935682c7224c8a68297052611e40058162a9b71cfc9c2c77b12222542999c041270a267c9994885910a0882532c71114c953663c38818a9af1e642d94a938eaa1eda4c7ca93131d2a5e30492d0939f2a5c0fd89cea9ab1b8c16e488d8656223413b54d1867a0c0a085c10b29a1534e19e872b060121c625e887091830ecc2da439383060d4404b8393118221224fcc9f913f95346084815f08e2028a569c08915a52e8639b80f91fdd2d6e4f28ba10b3e2d6a91ec3e306bd0a2e145828d24792dbe3d0869c93cb27942cd859d16dd27964f28599140127761a1880913b9533e3e181e30bbd533602582f104fe090aa65c1bd0d6553263cf870c82bf0304084815ea8c70174a3154c78a8a18d418f544589825112a62d1a90f1a1e7ca6246b380a21acaa62c5790b5e144ca61c70d231e10649c654c189221b4a359c2b3013911d6030845b08ea25722e7c06f11ee173c49e84790d6549062669240a8e31504a3851b1a3621692a5fc017013952f62488030a6b34d6426f4b2b8e562caa9b2d36500f152ee1f084d50fa147061a491dc927f004c8e0489b913624faa5bc06922ed21ce2fe863688ef12dc02d84e308eb4d5403d400d88ea003423b94b706a221cca5cc82d053152de1a8818702c552d606581d302e552ce19c82fea9630be412154af835a10141e154ad84fa081c12154ab818a04e408054a9a2da0252a53c61d0c2e1c3235bd3d90c89173e26888f711de24f447385cf0b96070429980ad08a60b1c31786b6a94b07842a080ad08a61774163862f0f5e1adaa51c5e509661392a1bc2cd286d528620286f0a1c712d425990e2a6e312049b8549f86520bbaa4ec4b5251229a49bf549b87a222daa4cc20724311ee61ec87b8a92f0eb43d6549589ae01bc3199176a2f312d436c84e486b702342c4835b22f1523625e948ca3bf126c8ef5493896a138a95fc6430c9a2392438c063229e237495f80a4869b1924153835108f622cc438882d02c6002c9e942e585ca0d343b683c0a92324d4338548f80761174211523b8082108a323c5f50c8e48ec892548d91ba453c03193e5014614cc9fc548b893a13c2a44c4a7092619ec2da443d80c210f2a43c17b24355216211890d0b41520e8ab93ac921f45cc215484d8b4a21344874943882a117c4a15481882a250a9cdc7970d314d462bc84a726a10b4e1698298a27f0c9c9cd4135821e44fa096c135061604b2a3fc7510f654bae03892eaa5df03fc063872b067a4bbc07e547d894a10b2a3dc03d012222b4a0848eb835223aaa3cc31d050951de5ee8842a8eb1314263854aa85f1b54a17547392b61d0aa38c579099a1762a37c18317b951b60298432a8d7016c25b9367a6ce01e2a34c1490ad5) (ReplayFast.packedGroup 6 0x684254857f26d623045dc55498016039aaa3c521177155169fe88eeaa87032c0bc554185ea090aa9fc0c70346502aa9ec57f02e94c8699084989de343c422c8ef0a92312a4a48479faa7216bc3cf910aaa7754e43c8910aaa7316cc2d8851f22154bfe12092fea55f005c957553780820614a9b916da2da025aa9bc575030a1692a9ac48109261a72a99c1d502e954c6253869929121a7a9edc50d27b64a22a97c097133e108a92ad28910d6495277dc5e50bd63bea834d069251154b602081e7a692138a09dc5d70ac901ae03581e70a86031409d8122a577129c95d552b894e1a5c24985aca9d711f4a75552989760712a93c2a51db95496259857711614c3e2b7864f261d411e2ba856f208d16a62d285a908e210742704119896a405a089c1190226502aa91c457282154860da857f0b65547e47385caaa3b031c0d1805505f2040a954c589255129a653484e6aa371204a8cc4930d3d545e22a9480aa2b23c4a5152b3828a4acaa89d3d90121544629e870caa1f006c0178242aa1b0bc4122550b88fa122c34f43018e6a0c02a84c7010e0e18a2a83c11f063d541625387a1036a46a235ac4bf0d69521e0208457290e5042a7ccb3f11dd53de21294f594d23bba9e5c2f904890e4e1528392a7930c9c9e45287807e4a1a8d0c4c1234120be01d882ea497011492546c594c21b12145c719051535e63f794f89aef35dc6bc539d80d24f2a4b1c57712c54e5e193939ca6ff1c449cb4b5b896a4dfa53fc4bd14fd232e19488ca801f05ec5ad400d801e0032a21c045288553c63898742a81b0abca06529b881a4a6a913c045244d52ae02494aaa95b012ca5654e3879a538a2dbc4bd0b6d2a4e1e98a92a93f1c5ca4f53b186524ec2973c58125cd4c5602b9314a453076491452238302488a0f4c4d503d20fac056536b89524daaa65c4a9299551f61d494f0a8db014ca3e433b894a51b208ac33b02294e8639893a0a9e71c9c54f54eb89161a72a74c64f053153568a58164a963521c2714b6f894e2dbaa48c57f2429521e5348424a5d3069497453e58afe067c2d953d58afe486a2e6c56f0b994ebe35380a4a36b01a423291b5082a012404680c70062097496b539f904a214a9b4c19903ae1dec1ed81fea6c31cd431152d78092031c0a08199010e03ec19c92d705014d5e02481411fad2b3e56786cca67717f48975317a2fa4f52972c46523694b6602a94b0a56f010496c8644a53b17ac2725283a2fa502a93ad23b290e4f32522c40d1489178602985e09f8706947e1523d88c2487a918c061287947b6258845b08790d5e0ce835703ae05c28d6c1d90b0a06740b951758ade4fd2876c4c7291541a64cf922c9e77115c44c4f0b894e16ba074c0e900613bbe25985e509c1361620b9068977312a40dc80c70afe4b949b44bb58342031c8ba4bb1856e1a7a5d6c47109c12e86a48895c971f21c441d4b7b80de250a5afc4b50db2138a59fc40f0ade12e44584b1b80ae49d258bc58526c12bce2bf819f203923d62d184b322d623d256bc4a325052b4e026846108592b1e250931691d712a44754aa3a51204ba53fc45927c9294e029851d28f9288e2a08562942b130405149f1809e02724d5d2b70d35261e2b7930e92f30e8494e4961899a134c31b48cba9e6261c99248c989560272455c3510c9e4cea3bdc0c702e11b2e20a8073246110a62148623094e14c2362c7d113460f841df448d8d8a1b2c24c43f78e321d4c3348778876f1c84176430b8b8604d207bc73701ee2c9a171c2590d564492145c3870cde1de2144c71306661cfa02fc08d05c61f5402f8bb505120da48ca8af3051629fc1b6837306f22c6c56389f1101e0c2c5d0939f176225c45af89ab137e0e7619a942485170a241b4805f176a0b8c3ea828b1636203c5d8830b12e226fc1ce8a5315a654121cec3330e890c2e046805f176a0a241b4919507ee2bca145c05f176a0a241b48a1500be2ed41448369011a4654579836b158e0dbc4f8939f13560cb41458bb907a60b8c3ea8bad07f6231456594e88517023402f8bb505120da48ca8af305c61f54402880116362ec41e3877b065e256c5bf83fa8513017c5da82e305161e642468b1b0faa0224045839d15e60f1c18588c511722b2c4558bb90eaa4ebc3da86a305ba2a8c14482cd14fe3c147c883b7030a27c2455c48d16360e74579830b119226fc3bd428b891a2c6c02f8bb505c61f54046919515e60f1c1458bb910021dec5d8895b065e53da145c48d1636023402f8bb5232a2bcc1e382e30faa022c3aa88ab175a53d414548ab80be2ed450a8a7f011a465457982e30112022c79d82a9051241f4a6a8aa28ef7017c5da82e30faa20045d885bf865e1d122abc52106051236171805f176a20145dc848d15e60f4c1fb896f11764ebc0fa81fb29d6288a246c08d073246521fbc2e300be2ed44028bb910222eb43ea83d30eaa10043da8a3b0d5a2a8a1cec05f176a0b8c0468027002a4d5c1ce919514fe092c3cb91ac86170b8c3ea83c707f10a2e046805f176a465457982e30faa0f1c1fa832b065e0cb45298bb11356487458b405f85c61f54185805f163620245d8871107ee0a2c8f6896687ef125c3b6848506160b8c02f8b1b10161a5c4558af301120da41bd82c114fd0a2e18582e300be2c6c4048bb10e22125c3b684851016))))) (q (q (q (ReplayFast.packedGroup 6 0x814a744fcf807e00f47e7488583120b9c4428096abaf24d4aeb541da83a2262b1ec8d5084d293e3828a4eac771ec436d85e91cfd2d8e5b18183031e3f029dac041108a234c0488425084605ec9da552182f205cc0ce8360a9931e64a90478d8f1a5322b1ccccf19e21f7467953d9a7b2024ab1bc519019203f2ab7c2f900aa55ba0b0c1ad0f4256f20aec15d02c2002c93ac47905313bee24e8efb1086234493a56358af2484aab7c42508461824283956eac670514a1654338a4250cab18c49d0afe2a2aa98c42508464ed630485072a6109a625893b484cb0994134831e9f9b0a947e6558f805605ca54bc4a70d3254d454b85b2a53312c402088f111de23cc42288d3107e498c94c84250846563c38f962f8a12192a128c21104a15826469957781b6108aa30c06908ca021c54f856aa3d31314b044efb898e55da77bc33100b6449c051825323d13bce77d8ef30bd23bda8cbd19702e50066015801928c207dc081562d8bd2282a57dc57915f545b6020818f22da58a22d4c5eb0ee616a2b15c869025d58a63b99034ac4f534c2b55625892616d27d8c4b51f61588e0208093108e2354212884511e2210c46e914f28265784b0e9448abab453c46e961c8bf3193caea425184a217e44454a49898a29228f4c10907aa47a2b10ce590fe638c254bc17b152d587e063819901f55876b078902a2cb0be496c802b22c929a653484248b27164c4585337a66e57a2b0dc7a1094e1a7aa49c6db29254f9e2618577038e4f9ab0cc7a12a614b9603492e4920716dca25932f22a6096489289030615585e1f086d0ac2b068c90355d580825752b09c367077558460e0932eac1f454c35585b6ac171314b05560d82ee033c386560b88c6522ab04c46309e1581e46e8842ac0b2b2c3db560391ba0712822c18f03064112b00c58b09314a16987818f2509579e0cc95e6abff118c8bb52b38332031c95955fd8c2224da26fc5e909bd57ee78084592205267e916899f244d57e60ec9212abef130445846d78ede1b5a977d2ef0ad52c9e39a8b2688f711ecafad16b0b4d49c62bb9271258557ce0348450a48f491c94455f18bd6168aaf7c49d0b6557b60c490c0951f2a3c805536580b64d92af5c56f0b415516aa28b5eabd320f442893d6ab2305140d785212b2256f2af3c0c7243155de2bc948c8daf1b5cabb55e58312025aaf1c5071fad4b4e30492d2abc312dc0f3496d8986016c4218847229e20fc05180a512da01e2aefc4cf103e206c3a587c1298f4bac22694c722ed57769759480abb7156440f55d98c861b6433955d78c861b6433855d58986574e16680098012024aae8d2a902f1573e28393d1a7a2138aae6d06b17c2206aae5c145170525b608483d5059e25b20b1c3510306058c94255c9908a234c93a498b8a3e262aae3c0410b5a16cc283817b2a5d54fe17c953eab8b05f4048541d8db212d4a0e55c38db212d40f355c184be2cbaa19c1bb2865209e413909cab7f067ca9e55bd8a4216c21ccc3db073241aaaddc1af0b6156ae0a281af0b6207fca3e80feab4b03142a55599828a1484ad2558783161dbc5c5558588b20932410c82100f147e6802910923f24122a92c419041200c2a0fc3350e85209e413845d2b65504699390aaa6931cb431552bf8f6e507c2f6516988ae11747754827ab5602c485893491daa554c8b482a9104d45a625995852aa256648554827a826141c02080931086209c33084d70db210348b48a0b116215b42c7909300de5674aa890ab214a5494a1a902b033e54cc95f93eb05ae41aa9a4d5ab21624d2415495872a594d2615484d7008254b495384b32126567485552a7a692504294cc8f111e64a6495355b9836a16c2925c575249556de17980feab6b13540f080acab6702c476a55b18a0e523a2d1d289121a168aad7c533038217322d1c5750a1a06042d155ad85ea03faad5c0af1e8d5676037959cab5317ac27355a7920e21a455155a5835e03f24b2c2d712c956660f09598ab470514ad0c1ad05f203faacfc775030e1692acec54103c2177422986c90159566e5c981fea57f07540cf92110159192e32592bea70712cc9c155998f7e15042ee559781623a82acac3dd0811564e9448f70ab2353bc07f4937884a24dc33a558f881a23748ac88b0ab1b190c25d88b0ab17190c25d88b4ab130f843e8557f8a2e55faa16c5212859561e25a90b29183192446054c38f0a1e44a6155858962424a3b3c76706c9560e2d6854f1029560631a8452a54f0184258803b11e223bc47988d311ba20fca478425087a4a9c03d557f81924b9aabec2090c0d55ee29d9256aaf301bc2a08452aaef190c33955759dba1dd477a55738f8a1daa9e4c109279155c63048420aadf040cab6c02b0495208606a8820925f24bc4ab45c78b8e22d2ab5c9290be544ae469948e924344ac8928929124155663d786d2828f051caac43b187620922ab4c57527f9559e2bb88aaaacb0e0c4655563912a0a52ab0c0cb0061039642e80e4aabf1efc40e555d8432232aaadc27f04fa0c7aaacc2f52815555e09c80c50245555632482a324910d362ba81870699554e36c90b2aaa31b7485a554f87c60b6aaa6c5d710315506025827f2a81552e0158242a85b0be4a1651c385ae43ba5dccbb921de0f7c1f6881897730fac1ee881891831dc433941a1a386) (ReplayFast.packedGroup 6 0x1d843e541bb83765862a5cc64929715b5e25385790f2a4d442d9850702f62912b6ac6e923d14a56266894308be4a540398601248151a62929468a61f103498753f58a1a4fd2b69c6e5271d459e04584d722cd5b463ca85b0a6db120c9b6531d8e2e4c94111d31d12a10876111800504395b3e1a89038a3271c048c956019bf20dac72255fd8e161c1c2c54605808e57f2105c02f04161c2c38386052c015b36864835120a9250610b9062836f06dc4a041c389c6070c9ca56c989620104b3c89f1948a4b448fd884513e25b22b65d32f11f209a2b64c8f104d15b1e32a84d32569596e2518ad2a7fb4ff4b2d41a18a420682961c5370ad5452e961914b288957e60c589c6abaf1614afc5179abae45e2b62c49310e15b0e26384f0ad83132ca4555d580f2572441e46658ade130433249f1abaa210a14bc063052d0b5e16b9136928312ac15c89f0925b1ccc298870b2301113e496894087ef1fcc1b883f5089e0fdaab2c2172ac9468e12991a2ad570ce4a7756a984be5aa23bec77d0dea1e022abc33d0aad4636195825523194a0619c831e87fb0fac94043f990022982184c3fd06120fe21c5c80728450de61bc8373071a0e2c665437986f232a41c88ddc86f30dec1bc8cba9b9b0e341bd8dcca367132c27851aba36646aab53c36d070e0dfc6ee51859ca65a9c8c296ab1c9d5afe0d992dc8a57128429556b9809a11840348086ad5b1844831507d854a41f2b53c7af2d595a7e3f196a6ab57129cb4f559d899a56728b4c5212b553bc68b48ef0a9230234a484d79878e35e295cc40f25715a1630b96b8ad030d0cb40531f818e4c7a9bbc72326ed56f625596849f9f01047e75557835e56f2a52c0652aad482625e9208a46b1334a52464789a648d2306c60d0c8d4c1604693048b9f12fc2e756218ec2126272ed6211cb95af623391f4ad77210c9e65407817e0604a03560380ae05142928fd6ab8b15e49d94903a29e2374481535b896e016c9ad9454953b170c861410580c61efc26986d10d9a0b1c31781048973116c25c85772b8a2a7442185c32c055636207958ca0fb0aa483e562388ae588a953c04108ae4a9a486c425121a1692b5cc2090c6659f2585c3d50662094c0938b0aad6f21fc0e7535589c64d54970459191e216448bc56b588be4ab2930c03b107e2354930940ea6cf12c422d93668c4b1c2c3124acf959e0b62b59c6cd159e476ab58c48b0d2d5a86374938eaba711644384e7580ae5a82738c455253539be15495d29c7f39bc7388e3f0fe639d2738c7d90fce38f2737ce6f1c761f74738516f831645bc91643b18762091aa11c6c107d61f3282bd05728455ab6b5891852d565ab2b58c7df0fce1f6472856af87d20b82b55c7f90fc65aaab56c7df0fae3932b55c7ef1d1d5aa61f49506ad4f1f5c3f08e449b631f7c3f38d929b2336446d887dd1b6558f6020963d012d5a961ed901ead43119cb5056a380f63bdc97056a18a4a47aa928c57f034a16ba361c6c304d61802472c5f711c92a7601e9251153a5712b4fc7950b655a762839174ad370ae40d885e0904300dc4105699a632227ab4bc7952d2b54d42d95693806a4fa290fc04d243e10b439985ff8bfe1892b48c4d30da61b3c3df86f2ad1f17f4935568d904e02ea94ac4130026007494a568b8a422beaa0ac2b928294c260469308a98701042068575298514ae2958afaa98722c442196788a7715e492b87bf0a76530cac15689806a2114b3c41e583ca177ab43c14514455a1615c942b8f2e50aa4b4c1852409180e4b48778834f069c359426784ce180c31d568385da064c43c88a8ad03204c3a6549f81b2527aab2c7ef2ac94dd6175937504f14dde19380df05dd41d62fa93769aef41d415590589a07127c277869c997b340c67f87e119d932366468d77197a32a41b68caa997b0dfc1b98cbc9ca75a047298e430fce3a0a729c7e50ffa394ab40c7f90fee1f7c723567f80aa0be4125567d8cae181a9f6c55927d9558eab18850a5e3012c9788086acf7012c12383392ab6019cab05679830a024208dc5010236034250ac05b14294d369a691ecacef120c24083e107b61daab3ac06f09a245dab38c1af028a59c2b39c1b125b946ee04584d7237644dab38c52101fd59be2699078acdb1e84adc566b83c243bab34c655094e4e32b33c32714b945d62f29174accb0ad41dd47d38fa620529f5c04125a2024c0bd93eaacc70e0c1b88dd8acc311e42d3565f86ee4f4ab2ec52528d9596e4779178acb30a942fc565780a62b1a931c84511a621049315655894e4b6ab29c7bf1035271e01e89c6aca3334c1bb8cbcac9f0ae44645285854a4a12b26c6090a0e10c2b25c059158d18063008638ac931cd4386564787da43ba5a7d5d9127223dc4ae44f58ada4ad225dc03508b6018425d840f169e024c0f38843108e211446e883f11e247b4a94807909c21a940868331116204bc27a85bb10be467429a5267a4ce0712ab4d56911dd2e863218ba0ab870ab4ae14ba18db22e82924c29f2491591630f84a31635093601a82f900aa0184126807904e204945c1cb8325b158f6b1e8846a6fb23c447788f31162234c9be552b8f2a129c917d52b245e1a5ab21c6092a554a1e05f9286ac83116c86954e9853e0d44a745441807e5102b1fc03f03cd264e5358217150117464c985d0a9d3)) (q (ReplayFast.packedGroup 6 0x39ec73e87ef1c815e362328633296d5e2e35d8818af131b6c85a578781723b0a3cfd5390f3e144c3c6417d82fa40aab63d1ab1d954c8688593209d0b062c0be904e9d073a0c74287ef1c8d0d161a283470ad136d633e868f093136561dd8d8920f5364e6da8d950fae364a6dac7e30fba36d26dccdb91b2e1fbc6db5335a66a5b1abc2c587294d5e0e32482a30ce15e0615a967eaeff1e0c3c78d84aefb1e2c3ce8d84a5bf15bc3b792dea7c302fc2ba850d2512234446b914d10ba45ac9f04fd38eb63f4a486c69d0d361db4304890caef712a404e52d380821e845b78697053a4b4abbcc2532eef22dc4ad93b08b7b23c447788b5229e16f4051577587a20d540e78881117d5dce1e48a64aee3126c2154bad8af2535a2d0c8d711aa45ac4798bad0b415dbe2f2856f26b15d9e28395c4ad8b010c05f815891eb17942b788f4852b134c46896c52ecd002632184b705520b34004800500025cd414a576d8ea62b8abb5c4c709da1262836c0ab20d953560e394450aee5352bb4cab928895d7612f975d05095d9e22b948d11a121ae911886b244d5d96263858109315d8e27f94a6aec3119c956575faebe341c3f48ceeaebf1f8c3fd8cf2a8070104a01515f893e457abaec31305c15d6e039863522ed500e4389402aeb3182494751d78c920a9c8eb4b8f80c22e3c03d53dd808206142ba93dca0f3134c3719078a57f16643ed92beaeaf03640978fbb26495d5619a871129b55d4e9cb8aa515295d461a1874cae9f0f848ed50fd8b3a43f49d457438b82538cba18538a6ef4ddc552913eae9b160c2ec574b879a1fa409787b71596217a37ac6f50df61442ba4c3b517795d1e0868132ae8b17241ec813529c25d0e4828972a9a301dc0955143865a218446391430255516e39594d0a84f059c43343a38e560cf418241218242509a13cc721042e516c13c436387460d8aba0c4fd01da05a406854b9adb2298434e5163896a1b6c94e4605854e08143088649113218148b188d906ee52e2b9fc2a10bf1056e2b785e5109905661518205247e056c4128851112e028c0ac93d29fb713540f08fdaae7b117cb3a5149a57a452493c4ab195623b2ab9dc25526e95ce622e8476ae6f56344215385a64a16749c25735a29250e2b99c1b50b650a5e20784bd052d5cc62eb83ed023e1f3c384854aa347117401d805b096e19ac271939526aa11dc47782530662453c8d180a311125cb61ea81090c59056e44a82052652208c0ad93d2ade711749aa4e73ade631d48724e6bae5a39cc2cf8e6aae5f174c8ed572dae5a3a143ef8e7cae5b1f5c3f58e7e9c3b38740a98d52addb1fb43a254bd85523cf255ac041156a109a67fc417082611fc2d985308cf319e467796ed19d919e633c8d050fe233fa680c241045e1cd497f94bd2e3a5caa33cc7f71a0117fe33c85feae571dac6c2462b882611fc34e862a99bf5c443888cdeae533d0cb93c2a120bd3d561f087ce9e4f1d8c8b04f159e4e3d540c08f14ae4b043c2e181cf10fe21f448088bb0a6a1bec57156f980965be29b2c4b708ba4d92b91c1811e4539ce740859b1ce55c86266846cae3f18448585355896e4d526d1c827211103d607a8da32e3e36aa6d1c59f0b3a368ab8fc59b1b4952f624b94bcae3b12542478030ae3715fc2bd80d0adf309f4b7c5271898249c2b8cc11b01a213f42b04f21ae3206140c08f20ae333dcc0be900eae2f121424b869eaa3311fc248869eaa17542cb8295190bbd5c560ba811aaa5b1174a96425d890a11fc12e52bf8ea217141ec92be95c70f4457157138b8a0f64a7051af8e7a278e8d785ec92d7276c4f38a0713de27fc38a896a80bf27cc02f803093c327844f18030a983121ca60496b8fc225aa64bccc91a0a0dec64b57118e2a1c6c6824a9395962a4ab87c7ed0fb6341a4b5c73d12d62a4ab86c4ab0d2d5c2e24284950b5d5c2683d818f030e3c8ab83c37d2df55c1623e84810bbd3cbe79790c2a3ef47dc8644163854a058ab81c2cd193d5c063f08d08adff33bc67887d719e5560603984cf2b0134063f68d00addb1facb7656fd882a104c23656fb8fda4322b7cc207048d5bde23f848f0b5d2cde0c18b369cdf130c3218e6e95072a0c7f88f5103164302b12c4832c4904d62e48134adeb062c7fa56f3997a5bb43f887d919e55bb668287f719e1590677896ed2c82432ab78c6cb0c712d8e20986830c452a0e5b18a831e1a061c78d4a8382fe2a0a5b1c18916c55bbe2cf859d16b95bb67788ee4add7166488c4ce78d3a188a670c3db06c131d663a8ce719c217246794ce78b8a170c6734c7598d631a42e08c74991f422c36c908084c31aac49040f5992232642cc8c8e81d303d4074425d84c20972b57c25f01565abab74c4b9138d5b260c296c8adcf15bc2f293f4a70715bc2f2850d2512234446b88d5167e45ac47985a10cc64e0ab72c6c105b55b8e32e84988897112c22685fd04da1c348b885890cba485280ec57903664072b70c7952aad271e22d89c6a7f3453c45880a30ada4fe2b6fc4bd28960414299849324ad3bee2bc8efaab4f1a9421e5367896200ec22c806104d24d9c47888ef11e6234c46e883f0846071403d8509021a0cc4ad38534adbb04942b456db896e234446a914f11ba23cc997944b0b861382b55c2312d55097612e8030876f0dd406c83b6adb3) (q (ReplayFast.packedGroup 6 0x284c6b38ddd0e221fb42ce8743219225648e3891d025e4ef42f885ed01ae036c0bf807709664f446e890510a3a40f21a9cddb199238b41c7907a85d30b8403f87590ec21d8c380870907c2202cbce8a4103f60ba40fe81f517c21024190831713ba0d4c1ba95890d7e30644a243758ec605d43ac87610e9e16e43e283752bde02dcbb5802d003627fc07d8a8286eb05d4377865f0d0e1a342d98375190a31c467b8cb917ee095410b85f50e422b34493861286eb0dd41db8d531c3a314c31fc1092ee90dd61be83751c090ede86490bf180217ac0a98d591a5a303c6af8721076e20dc3bf435385c20f844058a412f3a0ba4204807f0ec61d843ac870103f607f40fa8321062e27741f88a5d2b1218fc27683528c7f18fc27586f09803432485f85eb20652b36084949a8c7f16e424c802d003603ec67f856b09de1bbc3438acd1816300412a8a63139218fc51e4c0b935a26f44bf87130fda5bbc8d74c01980228c483b863f141d300608489b72936337ca394acd944229444f789a904aa26da52ec7590ec21d8c38087090d7e30643e2894589324854016801b0a9603ec67f856485c30f844058a412f3a0ba4204831500fe1c1c3b187610be61d640fd81fd03ea2f8419089dd1ada0b8435f8c19128a1262170c3e110165e744ee8a4103f607f40fa840906420ba45f0831500fe1c1c3b187610be635b43ac95890b721bac34689450932175426a82e1180229745668cfb18ba39dc06c93c0980334a46158d68959b29748648acd189e1fb462f4acd94ba2b343f688a319f92b366a78d711b8a3864675494593ee2f0c5e389b1159a18fe1be88a28be71aec9d3863f082a133424c976b06a71a34377407f87c2202cbce8a4103f607f40fa8be108120c844ee87cf28461f342dc93bf0d76306403f8d6d128a18243438353235217cc6008e791bfa33ec62e8d5b1d12167452e871d02a60364b414c019802302c1be83771969302e86490c50ede1fb48198d4f02a633aa600ccfd1aba372c70c8c5e94bb0dd41bb8cfc8be7302c6b4407f87c2202cbce8a4103f60ba40fe81f517c2508c3e68c190f9e102419089dd00fe17cc3438353237229746868c151ade359c6b18b6b84b22daa52ec255115e30047078c391b8201dc08483d514b9300612a8c011b9e308c6ee807702121c44609d06f0e8530065b58c3317da2fce62b8c3a96d704249d8892b129e0364b968c9e94270364495d3b11f7604ba457cd1d1a6e319c6008d39071e228a2f9c6a30be622bc68e8d371a66319c6008b6b042e24ac504949e915f09543518a131c4630e46e08b6b021222ba509c6a3142637545b587132ad5284e3518a1317e522be1ea88ae97e709543518c35184226545b583d5167624c42e988b7021e30c2509c2552762253c494972d16d636fa2f9cd0d182a35bc6b38d630e2e0964b9685f2920f011c9e8407f87c2202cbce8a4103f60ba40fe81f517c2508c3e68c190d461f3c9df85b908120c8418a831713ba284c6098c590d161a1c03f8d851676174c483407f8f9e2f84a1187cd18321a2c34386e50d46284c35c84d30b721ce403f8bf3016a0aea5f9c6e50d721a8c483972f16764b6c95a854d2c822aec4a08b40920f095460b83d118522fcc08488b7062224c448388810c62073c37e81530a6a338a03fc7390e1e46a412a86a3277e083496e8c5b0ba6305c2b49453226e02ec03a807f049200ac90c8a83196633149ba4c5b89a6176c8dd854d25e202ea62cc80b0582313605b86f297e7316c5f98c4d18b2315e3f6838f219130a661483d1021222dc1888931120e220431881cf0dfa054c29a8cae982f09545b58931293604240878c171849306604d868d0581305e5b58929129e24ac50482170e420bac1ba93b117ed304e1e88c131816305c6428d65183209647134c1787a2305c5f38c7702120964bbb4c1786ea054c81b4c1398f2304c6b58c171ac1302e605907a982f09644db4c0b86ea0ddc643835318fd284e5098c611a22342c5fd83751145284e5098c171816354c6078d5918e20364343835306ea357c2ce8c5729f5302e38b8c0b18d6353460483750d0e0d4c06c90c9218a3554176876f18af22a443c8197011e0b02605cc0b18da0d4c63994092df5302e1ba90c90fda228c60583531821228e38b80d91145305e6968d251a4e31941a997071a5d284e5b5892b125228244a78a1329e234b2509c721042e0bac1ba93b118e125163e686bb0f9e16e4a118d6d128a356c6878d2918de355c10b8a12928b315c6408d69182e35d406c83b70212251262bcc2b1b763a1c62b8dc71c3233d26ddc3d11b76372467d8c5d04a6389e1db8e218212455a6ddc2171b76284c5fa4dbb87a204245099779194930ae6dd8dfd196a30ac70cc253136d35b6bcf8dd7186e38946638d6d1c32042438b80d92eae04bc3f688611c4e28243ac835305de085c710579f97c234d2bcec337074a1022bcdc6cd04d61b42bccc4a30c3e1a6a706ce331cc20dc47065797807e0aac0495631894610b2133c2670c76106401851cd834a58c26dcc5190a5a4732545c49d15152a4e549891699130ddc6444d939b2636e2bcac54b28ea177aa57c56315ce15a2838c79705f20ad4a574fbd856a1a62294d1fd20e214a47de45b58afa1d6c2da579383c207fa9ecc4b727b15e463248b86af1f) (ReplayFast.packedGroup 6 0x59f40138b3a90ef21dc15f409b8112026c59d4877aafa5a44310823f2bde5dac496802501f517560fa8375032a0f84405979d00fe0da41cb83ab075a035c41c81fd0baa5d448dc856a8bab16c4405868d16765d444f28b4b2235167e10b80772e7512b638e87172d0234121bac3e110161f343b095892f3a01fc1b4839707560eb406b81f510721d04bb586f086ab04241e7887b03a20b24b96419587c2202cbce807f075607d40fe819513d62fc46358cb1115e04241938ca306aa01d405c813310be228c67586bb0de10d5603f83ab032a27ac4578ca3075a33c41f0880b2f3a32c438e81fd17e20da41cb80d703ea20e41aa95890f9a1d84bb586ef0d1a0ae424c84d501750d561938c6b13d61aec59d8ceb01361a34174c8a311422f3417541cda38e04ba0cac07f03ea035c1f0880b03fa0eb41d5839706d25e740ca80d301fe073450f8c091a4a355445783270e3a0bb43a98d1b114222a450483cf1172471c4a88354839b0f8440581fd2f3a01fc1d5819501fe141c06980d7075a0da41e8815305d231546fc8ba302120dd443b887f117a064c0e681cf15c613042b7875726c50dd61938af7025d0ba606b815307c2202c0fe979d00fe0eac0ca80ff01a60da4bb688bd117e229443c81910326023c2c68375184e53ec19482e918a50dd645280d70ea60f8440581fd2f3a01fc1d580ff01a60da41cb83ad03ea20e408497750b7256241768ac3167613b4346852509590bb619394fa832b035c03f83ad06d20f84405979d0b3e24bc0ca83751bde39b419380d90e3a5db4a7f82ec832b035c497815307c2202cbce807f06d20e5c1d583ad03ea20e40ba81fd18aa1d4cbb688bf10f21754346819502fa3f240c9876f1f8d065604d8195128a27222eac9a710160f8459d93a32b121d842dc84992eea17540878c489393026c3468f3286eb035c497815300fe0e5c1d581f502ea3ee440583e12f3a01fc1b483ab075a035c0fa839702ea24bc1ba810902a620e40be80d91bf22b0c3a9976d2eea22fc2dc88791eaa56240ca87090e021d8435f8b3b0a624ad404d8f33128b1dbc79a4375abde0dd42d9492f8b3e0f84405979d00fe0da41cb83ad01ae07d40fe8a1f181234946aa8d45064e03643a9871d29f622844548a091172471c4a888af1a360f3c1aac355025e04346a3854f0e863872457c3e110165e7403f8369072e0eac1d680d703ea20e4457459f87c2202cbce807f072e0eac1d680d703ea05d40fe85070b6224bc6048d5501b6167c7f148afa8461d84457492f82a624bc6138c5501c2167c7e0492f81b63ee241cc17507c2202c0fe83f1005a006c23f80fb0b6620e43e6870119fe24bc4d48a2113de2e945ae80db02a65bbc7e0492f925e251231fc1530c7d24be23f85b3003600b407d8175139224bc50d494592fe41dc4eb8a0313ce0c9c9cb80df154a53ea41cc47f0b66006c01680fb02ea1a8c35d86c1107225144e489f712fe41dc4eb89d304b20f44084832723ce4e5a4e4c59b1fc6261607080db1321251641c801b005a03ec4a28a31138a261450d875319fe0b843948a2c928b006c01680fb125e27dc4bf89d713a6279c12c832719fe2b343998931224a27ca497c47f0b66006c01680fb02a63ee449789bd0b3a409a497c0d915b22afc3a98cff05c21ca456a483993522e545108ac513de2e94550810904b20f4419380d90be7455ca7d45f19392275c10b89f286eb1a3437940d783ea01fc1d683ab072e0da41f0880b2f3a035c2f883751bb62c0469b8cc91c5a2bfc193810901b253ec45088a9238e04ac03a88390e0e1d8c3b088af1b82228c71286bb274e17ccbb5826d0dde56d415c80ba915f202c36095892ed61bbc346930705b920e6a1187cd1b821aec4518e2486eb17c41f0880b03fa01fc1d683ab072e0da4bce8839115e1c3c38087290e4e508c3e685b101fe1a8c4978375195237746e98dd10b3a036c805437580fe0eac1cb836906ea251445088a91252471c8928259272e36f24a2c32705da2a5406c8cc086eb0c9c70a8dbf152a09641ba492f8e5216c468e8d3118ce34e42ce80d9201522be40597509073202c1f097510e1e1c0439487cd0d76375c69a8e17064e5d4a2f8c07f072e0f8440581fd2f3a035c61c83ab075a0ba461d8bed1866308c2d880ff185e03841a9c59d20150ba6394968081af0f8440581fd00fe0eb41d5839706d25e7406b87cf28461f342dc86a30d760ba46118bed1876308461b8c3306521fb412c883906a50ba61b4833505d232a46638c6716d6327a174c33505d204242f842e9866a0ba46ee8dd30e221fb42ce89e30e7d228e12c972c90731be49928837925e18c206bc07f072e0f84405979d01ae0ca419a8c228be3228c68e43b7810a0a0c15a91b886a70d4c6118c3b0e2e1fb49c24375ae5a22821a9c2e11a72377408482e98e2e20e206bc74f0e7601fc1d683ab072e0da41f0880b2f3a22bc06b82e919961fb485a42e985d2308c61d87170fda1674a6d42e98212284c6ee82e18fda1674baa40d780fe0eac1cb83e110165e741ba407f87c2202cbce840913ba29040fd81fd03ea0c541908be100fe1d8c3ac817505c20ba41a988af01ae0dd66e98cc318660364084892a81af1b5406b8ca919962fb463d87170fda095439f894f2e5a5b9464f40d781ae2fcc61140d78212)))) (q (q (ReplayFast.packedGroup 6 0x38dc72f87fb0b7d064e2d5919083230e1c734836d070a384c66e816782ce0f941b1415787665aaa0aac39f284d04ae11894b281cb384c4bc8dc281bb1aac171844f0dc1035e3939680814311a45ea407f83f607d463a401187c2202cbce807f06d20eac0fe81f5001e5d3c2e985b90022034c05080d718d22f949e08c6481af01fc1d5880b001e5d3c2e983e10ec61f3435d80a103fa5e7400880ff01a6508c2dc80d7075a0da41e880dd17f22fac5f48bf517de22bc12c810f0be5037606e80e5193a04ac19a8331197231e42ac8b06825704241aa89b281cb0c9c17688a106aa4f0465040dd99764f0467240a187c2202c0fe979d00fe0eac00880ff01a6003cba785b9075a174c0fa80d706d2028406e83d102a604241ba81cf0df61d4c43f8af7120214d409783271be90376405974f0b72174c1f0979d01ba34bc9e08d4a81bb0f84405974f0ec61f3435d94230b725e743a980dd01ca1ae41748d2c81bb1d4cba785b90ba60c9c06e82ed079e22840958d4f1a8e0964086862c82575d3c2dc85d327820b841748d4881430f8440581fd2f3a01fc1d5801101fe034c007876328465d3c2dc85d303ea035c1d68369053a04ac0ab80a11812260c5fe8c110b3a0f3c0c88155032653ec45088a928c621e40cb828f006a4d7c765419386520c946078ae717f50646a73819310f222fa050c01101a6202c007974f0b72174c06b81fd00fe0eb41b483d102a60284047819110ea22e443d976d039e043c62540a181ae054c0ab83e1101607f4bce807f0756004407f8403001e1224ba785d30ec61f3435d86bf0b0a0da405084ef04b6095c820425b82a60f446229725188d095e22c85252071055e007880b2e9e161406b815702a6095cbc380a084af02d475e415787c201fc201800f0912202cba785d30ec61f3435d86bf03ea0eac1d68481235207f46048c11181a301c2ce81570142065605a8ed082af13bc05c8c03086e3b9a050c3e1101607f40fa800f2e9e174c3b187cd0d76004403f8403284606541d5979d1c2202ec07d8067294a00ac18f826f076e2c1a008c3e100fe100c007848910165d3c2e987630f9a1aec35f81f5284616e41d583ad090246a42c280d703fa0da4bce829d0daa13b43778075016a0044050812b02ae30246088c0d180e167443b8f210fda303c12b90011ff63c6c21b92a7180611a47f9425782fa03847ae8c05086e1564601415782a621dc0ab8c490b3a312a0abc15307a2043c1ba87532e4a3152095cc2517fe043c25640a181420394095817d01b6055c0a988771e6a17ac79541579a52348c6978d210ea616741708f5d1a5a10dc2ac8d1e825704ac0a983531a5d04ae43b8fc90bd63efa072cd251bf2054c08485d48143036419380a101ba0f3c0728d471aaa353c08682ed04b2455a072c0d927820d4c6a540dda7823462050c32701b20f440a98109039e4e64095401187c2202c00787630f9a1aeca11974f0b72174c0fa80d703fa01fc1d683ab06d25e740088c9d17d2318c65389d1194a3284193810907a21d4cbba93c1277a055c06e885f10f6467431681d10a72095c12d939f22a500461f0880b001e1d8c3e686bb2e9e16e40fa80d703fa01fc1d5979d002231bc65a8bf5064e0d54451401181ae0f3c03f83ab1016003cba785d307c216e40fa81fd075a0da4bce82590e8220e45f88bf917d625f45f7871d021e22bc316882910b20c4445088bb10fe2414a7d82eb03a20c2c10280430142539c0ab80e5002122be1f0880b03fa01fc1d5979d17d6003cba785d3064a22bc5f34839907224bc1988c79115f0edca5748a390be4ef241cc109064e228a3a0cc6917ca319408696668ddf13b41f0807f0806003c405974f0ec61f3435d81f52846065424980bb05725a4235fd2eb08a513b6405800f2e9e174c0fe84ef0ad2158c174c7292ea1026e18889050a71003e0078fb7115d003e405807f07c25e741b4839707560eb406b81f51072026c201800f032a02ec27684eb0e8258849d14025804a005407d419590160f8403686bf2975026e15c80b701361bba007c2e9032a0f84405979d00fe0da41cb83ab075a035c0fa883902ea07f405c80b529421bcc35d868d0b662cec012801501f6003c4c0815310ee16744d38bc5155609644a249a78bce17948254981945628bc4c0897b8ea60b824a2c15310ee16745ec89b71375003eba88729001e2d4a43bcfc102fa3cb235ccbff05c234ba256cbff095a30b22eac7532ee912b63a9837582a65dd2174c3e110165e7403f8369072e0eac1d680d703ea20e420181fd07e20dd435d86c10d7212b438087cf10ee0ba44bd85d485d31b0435f806d0e1e026c35c86bb064e251405d86e52ed6273c4e182e913e9251635c86c10d7601d405c96910d1a2cec4e789c313ea24be08488a39146217c099406d80da02b243bc6b90d821aec4ea85d5aed62cec3469690895b0f84405979d00fe0da41cb83ab075a035c0fa883906ea026c36086bb0baa3d543a78877095a2cec276880b0de512b60fa83e1101607f403f83ad07560da4bce83f112f627544e789c313ea0afc19384ad041a228c97e48779016197c3468b3b2ea2275450089fd16964c722eac3e110165e7403f8369072e0eac1d680d703ea20e41ba809b0d7e1ae436086bb03fa1f142ed85d509f21c3443b86870d1a) (q (ReplayFast.packedGroup 6 0x3d1c2df85d3210e117495b92d1030a2a3c8d68fc48ba743647b8900b08ba4b440bd92c51d0916863b685bf0a7243647b8900b22261174259842525a223540c488f3218213843cb85e9223514e629c8f1f1eae3dd4286922708ba17942d045398ba6437c29c8ff48ba7117495b842529ea40422dfcef51d423b9495b8eba88df07a433e868307f211ba29cc18b02b511be26986cc889f4f7c91344478026005c29e8505091211321fcc01b002a185c33e868f12c212643ad83cf8b02529a1a4c789002e185c1a494a713164b9a1a4c349079e1e2430b867d0d1e1cb422783f908de111c2e9446f8036005429c43f9889e0fe40f4804b00a2185c33e86830c7621ccbcd84c90175113e1a483f9079e1e2400d80150c2e187c33e868f0c12113c2df846f093215eca53446f80aa012c028846f091212bc0258051006608342f995c91daa1754af48fa68bab122401985d500c214ccb6e95d48be73a847b085d50a66174e4c585608b7f0f3c3c480130b7d113e1e787890026113c2dfc45109db14f4a53444f87f21e2402a804b00a2185c30f868f089e11be4c584ec889f012c1a483f90f121e543d081e900aa014434786910d0657ec22785bf0a26529a227c44f08de36b43ef8da886930fe41e787890f2a1e840f4824100aa012c028801b0066005400b86170c3e083433e868f0d221cb4341860923ba5d441a4929f2216529c4c5856302f6126497385330a7a12bc27685f30d72590426486c70dc23e9c7b085d31dd51b8622c8ea11e023aac77c8eff2c7a018c3d89151183e360c0e493768d8f3aec22c8ffc8d73306c6c58d7b1b3a36646cd80df0ffa40622f9c5bf1daa17549688f608bab12bc93344ed9eae3b949b784ec8b7f16fc7d38f611dd63ff42e9d0fb22964dbc82045bf88b2549c75043f98036005433e868f07f2126430b872d22150fe63c486171316134434183cf2d8213543c487950f42187c0259641091212bc02a80510066005c30494a70a0a14cc2e985bf219243ac1fc90188ba73d8475092671ead16feb2084af0b7e437c86590d321763b947fa85e90312271a2dfd2d102f648421e7c04b0036005430b861f0cfa1a3c39683cf079614e68858498879f1cb4347867d002a006c028804b0c2e442c1e78498899707dc2b2448da5a2432a237c7e50fee36da227cdaf1b661f846d343f983124b421e7c4e901750f2e26584d108d90a362a9850483d307a422a8759048201540258051003600cc00a80130c2e187c33e868f0d221cb43418609294e0fe41e7844f091215b41e5858709f60a348ed974f2216268c1f682d70f4e0ee402a817b08aa012c30f846f091a3b34276cf9f21be3fd48a59038891b014430f8f5688df01540258051003600cc00a867d0d1e1a44341860925a211bc21288d111ae453c8b592c90a1a3a447818f1d288a3c32237c0511ee10a363b687970f2a20140df8a8322723234861828d1fda40c485c8f4d1db6452c0ad8f9b016642fa146ca83081a4b447a78f251e2611bc486886b248e492c286828d0b863682227c499242a132423643cf8eb20154028801714c24e0493e87970f2a2014ae881bf191a42ec1e78f5087f33c9cbb2972109310f3e3ca87970eb201540288017270249f4ae88a8325a107a63ac824100aa014400b86170d221cb40f483cf0f2e1e5440283f9270249f4ae881bf086f323483d43f9879e1a3c9ff81e90eb2090402586170c3e19f4348872d0d06529c1fc844f2c810f3e0f487590482012c30b861f0cfa1a3c348872d0d061f3ca53843707f107a63ac86170cfa1a3c39681e90f921efc1e741e98cfa1a3c00d80150eb2012c0288013091a3b240f494a72eca02ea246c7c3100a1e543cb875900aa014430f86830c121234ae6824100aa014400b8691191a06fc2c281d92a41123685d90c11ea24adc7f843f98eb201540288017041a12341fc8a61270249f43ea87970f2a2014ae88538891b015402580510036005410684ad09da1f543cb87950f822014400848d0d8e41ac24c85870a7306fc2df448d841a14e42468587037e44e42dfca8319b232344658cac8a731b3c26b80ba89db1d6400983cf07da0b5c05d44ad89925b4a21bc3eb0632006c00a801308aa10dca5c844f2c8218ec8ad444f802a004c267844d09fe4b6a21bc45506321f24bb286392c82151c22843cfa722006c00a87cd1e4e4e2a1e5c75d2ec50ede99a84a3085d0e7e8c49171049109b6034826d0c750d8e2fa86fe86ab1d6439288010f490c362e08acb233a5384186942085ff254448888fb12ae248c3ea86d50cd2207c3c08777066e0da437c86f50c26034c17f43539d0a5c8c7a143258b56497a17fc20d05fd0a2e06f82ec83231fc40c84289842a19bc38c828912ae254449189110c261be4145430b85661782177c75f0f550b8eaa0802b028d09e63888a650e7e0c348374065811a0194ab041e58b0a13540f24217864e1c8410b82ef04f222a418791c729a10b8638a874285bf04241e5862c851f0cc4a784261864e036438e838f05bd096e12c8260832f203cba841918b321df2072ce67032e256c5bf8e371cbe1fec197825b01ca367c0c891331a85039672f8e371cce1fec85a8e5f1c6e399c0cb895b16fe1fec197881907f60f241e380e484b7397c71b8e67032e256c5bf87fb0611095e39b856a832f) (ReplayFast.packedGroup 6 0x15644d485530a6e2d742d68b790bb22b1408080df2022402c2e496ef144207bc4f742e9a16a1f6c3f789c905d22d724e4d0b50fb626cc20e8b3c8fdf1ebc54a90b4864742d41f883230f5e2a521e4cb71083a2eda191c7ef216a0c8c45f8a1e864742d450f89c917c6269c5e3853715b20c8c4ea8b510ab22dc44a08a9f0aa6157c3808b89137a0e2c0868aad227e0f2412c91e692832b645db802f0036298c124894093ab14dc5db89b3005e006c20e8b710e522a7c12489d4939342d43fa87ef1586272450f94230e022a7c5664ac38fde2b445614ae396aa2eec20e8b7495a342d43fa89b3083210544e48aa12e620f245bc8ad129e614dc54f8a2517222b143948b9506462d7412c841d167a157c4d4810d29052b4685a8acd143d2b0e3f790b50fea287c5508a2115862b365668b91117f290445f4acd8c122944017801b0a6e09244a08ac495870f2485a87f51366106420a94f30a6e2a7c5128b91158a1ca45ca832316ba096420e8b3d0abe26a471093ac94831a1c5204abf883210545a28a25148d2af620e8b9095575bbc8054aa78826105c39b853081c32b140708b5c930b261455f80d913412a965b480e115a12a564e48b31165a1f6c58c4a8194562cc43f28b2494e7540c0814a6b8e4a2602532c59b1749287e50f8bd30ffa2e92517c3a30d66516a3f7c7ef216924ee517893a94bb46b44d14a598832104c9b04a418832104c3114a2b94561ff43f38ba8924700bc00d89230495228e52088a3173529063fe87fb179d28be5178ba90fc62e7a517c7fb0fd22f7a515cbd70fd22e6a50fc7f50fe62e6a311c7270c45284e20c84130c4524ae51489b5179e2da456881090652037c4954a018fc22f3a4fec48f0e5233fa4fbd4bd211127d685a801b005a03ec081855d117521ae017801b0e5a21aa4f8ca7d0fee2a221eec3dd2c2d27ae3348a8093a311fc00d89d093cb04249bb49e3940627fc3f689ee934f106420a89a693ab298c5db894115b119be5d7866f17a517ce2f98f1493a7274c4ea8ba90fae2e924eac7e10fda2f8a4e9cbdb17be1f6c5cf463f944227bc578863f135127460fd809c939f1cbc29849938832105435e91308427264c1098215159127264e48be30fd22e924e4c7f50fba2ea23f7c7ef17b61fec5d249c3892211fc20c84130d3a1a5c15a892e93770fb47644945a1160b347c548bfa9e625123f7c7ef117d02b60fa80ac936f02c47cf49b38826421a4d3c6bb0c6d260e18a913493031d646c2497d8b3227ba4bcca4112db07ec1e0496188261054042846c92a335dc79e49458832104c017801b0d4224be3938628924753cc121490d8fee2ea2482c49108fe47743a687270d2d22fe3fa8b9e917722ec5cf8ba50fd62e6a45dc8bb17a61fdc5ed48bb8fe21fb45e748af958a1fa456e48a38ff22e7a43dc663167d05761a8815c90f3453c46e960e90eb00d455e486b8e62092241ccab706ee2b823d5d30d16211e063c0836d06e22a323c0ca7306f62cb23bbc77714e60dcc55b477786da0dac5354743ae5a222413b474188ae12f44f893cc8e2b05f4b7446ff8a1a506237dcb2d15b20dac58246f982fe01149f046f58e5a188a11dc4d50116160cb71422b845608ec01846ef821a0cd452c873e8dc33cac78c81811ec919f636e86db216d174eb28836b0706332a2d0c483243d14e60c4944089d3128428e9456898f02342bf9654895f0534236446f80aa0be415a81ad17050fe6a7986a0879700ec22e94f68693033ca5341d383a6550a0f4c3cb0f2e12bc1a480550c3e18241fc81e9201643040c486f483d30fe41e58797095e0d2402a861f0c1207a47fa8a8f28bd07a61fc83cb0f2e12bc02a804b00a200cc30f876d0c12062c2378e711dca42ec86f853921a613a400a867d00361a3c24c83cb0f061e5c1a481e9048201540288691294e161c27f9195037e01fc64643f987961e0c3cb834900aa014400d80150c3e19f4347876d0c123dc478f8f571ea2529c286818d089e15bc7ba976507f10f2e25784550692015402880330c3e1db41e58f711e3e3d5c7be850d0dde3dd4237c5a107f10f2e25784550692015401980170c3e182426383cb02f611bc86c900b084a3a1446886e102e607648a781c103aa444c50a8faa88df014402a8349095e187c00d8033002a005c33e868f0eda18240c58185151e3f148d686e10a72174c2748498879712bc22a861f00aa0d24263804b0036005433e868f0eda182496890d91fea43ac322846f10920f2c8b584990eb640d4a53858121bd131e257845506920154025801b0066005430f867d0d1e1a44341876d0c123bd47728ebb1e0210940c5850d11ae1bbc8b58ef92592131c1fc446f8c3e12bc22a8033041a1db47cf8091109225b48b590e9206a11bc86f46f588aa4b4486c46ef8ade179ca4245a18036005433e868f0b41137e25984de8dc31d74bc246c7a00e179c80146b9a01e17a480443f98c3e012c257846d002613342a083f908a517ce7428aa71fe51686bb284c70eb6529a257c34900aa012c02880330c3e083434786830c12168425745d3a20a40148699109031614342b7844e895f16fc7a385d3236613c425784c50be643647d590f708b24cda2f9d087256e1b1c99b8f808bab3da42e9d105200a4adc86945a18692015402580510066005c30f86090b42))) (q (ReplayFast.packedGroup 6 0x2f564098b4a979b2d545a888bd167a1244247847f090e18bc5e688130a9e2d24ac186cd166a1aa4b754bcd96a22d5445e87d5167a2d34388873d129e2b2c4e48abf83ea285a358cb5116aa1d4445e87d5167a09c419f8bd51692204c55f8b4d0e222f645e6894f15961ac44e48a992d52285a5e6ca7d17992f665a68711117a1f5459c85c123de1d4445e87d50d620f64a3f8a99142e1a8cb574bd596a222f4248847f090e1b542788815043219bc366869715fd2f360fe899c978b0dac1b68abb02ae29d21ecc3d90b9253825b1c41916c52ec6398870c96a70dfc5374b1d8eb21c9493d4893963a1fa45dd4309a17e224c18448c586d6249485f8893a18a231436c889295232c241b68a90964b0f341e38b08950303e45a948a391462c6459487f7164928ae5408a2b16312e8e5788aed0b822c225cfcb150b822cc25c1c01b005a279c07e8a828683006c016834087e7104c00d8417005a0fcc2984a0194021f943ef8b9e940328045cd40f381e61cbc5a94b6b8e5e26025a9c413082e16ac298490d8fbe24325a5c419082a2a9431b4b07854a41ea57fd09d15cf554c8584ad18b7217142e08a31151a2e22566d5751df92b0e5b8866916d12af602f8a02956f124423f869726561a7254ac66900be0df457a4839904e3e6238bc71715291bee41c86fa9557298c3348a5a954b124400d80290046121c01684152f36099c366405f805e006c011802d00be19a44fd4a3d8832105cb244839947a20e2434c2cd1f1d1bde086885f10d246744ad85350dee29f254ec31728f12a56194945126492a3620b8415023e152a544c48f090e07642ef4a7d866a1cfa539c335065a2ca248bc8bd0faa2c645888599061a245c2f646b18d624ee2536ca6d162a2e146bc8aec94db5d1c4cc89951af226e24f5c323082e105408f954d0a950c8e19188bd16590ba645e82e917c519be248847f0832104c4978727046a339a336c66d151a27ac542466d8cde19b43358bb687ef0f1c1fb4a5d8b862e3251ec38306e22aca1fac3c706e20fd2497c419082624ba51bc3c711191cae021872a944b0facb7247ef87c21fba3edc03b28c90c363ed830c943f12ac5d849fd88d251a24fac49f2da9275619a95008aaf1cdc2ab49d3870e37324e8c041084927263ed9712935f133cbc642e1866a0b82262c4c52bfd248e1be976c920b127482641978e4a065a47ec4cf2eb522f63b6801088e311c48ac48a588b24a62450c035241122160379234820b12f408247a9897e559a3bfc4812a751836321860c8e570aac442463f807a561a2cfc469261110a625891fa8757129cb4b4397807e570a1c7c40f2b150c9e39984288433106420a8a248427084c52a8a3d043228da145c9af0d9d038655e8b5c80230c8c85a848f08fe054c0088b190fe22c9419380e10b6614dc14540e182a614dc1918153002242d458c87f1164a0c9c55b80e105150c9e45f8b1d13661574588841d0abe2c32145cab7216a1fc4592801b005a26641458b11020229b2145c8bf163a104c20b87290ab214c454f8b0d01a6290c10bc077042d0386191801102a642d458c87f1164a22fc58e871905d22cc44d38b21091e11fc2d681b5033e157439485592272266454f8b0d15c20c9c52183770b3d00460a982e9091e105c243841500220c6c1f083df07b61fbc1ff8ba9161228cc2ef872b0a962b745c68377153900460a983430812006c01680e1071e0eacbce8a730756006c008964f189900461d5815313fa00b41cb88bf0c7e0da417489b3005e006c01188a10cbe22f400889d700be276c4f3871d0ea6166420e877f13c2259c2af88a5051625fa008c59d0f52004457147a98abe1ea245ec2e900222ea2450c8bf06861064017801b082a0afc1248a250de61bac05c828504be0044a6047a9930a402a31fc48f08fe5cca1c7c1fb071d0f4620984170e5214c21c7c2e902a622fca8c838f0a6e0f021c7c9d1005a07cc49191ab152229740fc40e182a603844e890b507a2124423f869d071e46aa1e8ca7d0fe22a12070c15306861024247847f07565e742d989f513fa0d0c85a9751120a1c9c07087f113f62a9455540e1973627bc0708b912dde19a4806438f8a6e248a1bdc48f08fe006c01681010b5a06fa176c2ed139a0df453742ed87220dec4ed4153a16a054c3f68323163242d40a987ed091e00b4130817b13a622ec1f0801103ea07f453e8a2102e626a41c881f915e21d4c1e8976d0c7e22f42dc8f312b124e9c3608b9504b22a82130c1fb13dd07ce1ed8337072a10220a9c2e906462ca45ef83e103e60cdcbce8409151227441d389ff005a123c1ca8177160211fc0fa8b9f0b6628b42ce972902a60be443b41f395aa0c8c59481f3071e1ea20f9c32316522b540f9826113720bb406c87a983f627fa130c32303fa2ca20fcc3e10f5107ce1918b2905d22f7c1f0848f005a228445c8261137207cc0fc8a2d02e627fcbb687a9160109861748bdf082a0984084810d145a5cc45c2426186462ca456a81fb04c227fa174d0b50f5e0ba44e947ef8922123c1ed972a85d342d417487ef0fb21f6c5cd47ef97a61f945d242e985d21fbc2af8559137a154c5d2853716e22e2456c85c1021a037c19388fc8fdf22fc17489d516a10ba645f90b50fb62e4485a87db0fde1ebc247847f0036121c01682e90abe) (q (ReplayFast.packedGroup 6 0x1eae16086228ddf124423f84190052121c8f08d850f0a42d48dc85c487e7055409a83f3216a1bbc0fe855f12751bbe09a8413082a11b409a815507e61bbc3d581ff216a00bc00d8085032e17145b185f1048e51f431147aba16a123c2098487005a10540fa893b0e9a20042a9846d062e0c4c3af85d9016205dc0f546ef82aa0fcc85a848f090e1c9449d81f50bbe055485a87250b8a24ec3978417082a15942a58317063610243ce86f287e7055409a801b005a1bbc408880d12c25dfcb7e808303fe0fcc397872d0e621e4c43592d50582084c2b28a8d15122e0c54187ab13990fce09a96fd0106106420b8787091e00b409a86ef2efe0bbc0bb880d1022055400d81ff07e62a342a685b901fa2a0c4b543f38dde20342b2848f02aa121c2ec86ef102207fc09a977f05de2d8c1f9848f005a05dc4b0802f0036209c577918325951bbe0aa880f2efe1bba407c48f005a05dc0b9875f03ea20041fd46ef82aa203c09a968d010601d43ea81550832104c20b8aa515fe20dc39785590a6215348c08bcf01a62e045d787130dde26d241bc4190036105c01680fd0f0e2a0a407c9fb154a2bfa401cfb920f6061c7f148018e4a36123bbc77715c22d4c55947b993e22a123dbc41908264d221c0c38113ae0dbc559438187020dac4ed42e1882e10542b281ff023e04ec2a541558eb20f6409a89611b0a055443582e1100617c431147abae5214347e68f0e8be31a2c37942e1805a1d641ec8135082610542368083003611544b08a6b16d604046c2886b02aa1db48318213053a17c441387ab2d5a22641708b61135a2b24468862f01be23747fe85b71f0117c60aa875907b236144358a6b20c600b400d8b6b02021e3c3cd977d216a1edc2f88985151e02d478f47b783f6228a3d5c213053a00b400d8101082a209c87f910d202a3ecc4c296230be202647bc42e1a0c6011cb56893716c22ecc52a89ad1756190c2fd82e104aa20da3a8c0e10ea21eaa3bcd4d3035a0e8a16fc2df10bd0e6e248847f005e006c0148023005a1a749608243100e0e6c68047518fd22b8a39ec1fb07e51ac620c84170f0d1ab63968b628cdf07eca9c46238426418a2e4c64f298517165008bdf121a2f5a1fdc8a3103a42d21fac3f51752297451943f587ea28842e08a1c87eb17142e48b7887b3106420b8bb087af101440f4191891e06421e6c4592125088e388832f04461cfa187c1fb14050c262098a3d0eca542411e8a6e83231ccc67f41678b3242920aac72d130104d607980f78826105454390930172116476a40f383220f5c07980f7022f201c535832281ef0f5c0c880f3161a2cf45a687fb065e42d44018b51022e04d4b76895b16fe055450b93a506d20e0c07b8aba82ab0f5c0c880f303e2045a09acb4d16a22c341978b3d0ff62cd42cc942512b2247459e8417082a17b42dc9466822f15ac5868b3d169a1fec85a880316a2106420b811707060dc455d8ae50e6e46fa08bcb3d169a2c343fd90b510062d449bf9773142e41b454c40f3961a2cf45aa87e9079a42d40aa8b4d10320cbc4a98b3d16aa05545a6832f0fd2123c20b8487082a0c240798b35284a253c8ce830f27422aec1b58ae502ce177c50b8117026a2ce2187c369091e11fc017801b004600b44f085af07020e141b78abb14ea2b94398868b05dd03ce1b4802f0036008c01680f301ee27841c08aba86131064017801b082e008c016856b0e5e1c343af8ae506d60dbc55d8a8113c105563f490b5005e006c011802d101a2d441848369070e0e241c1837114ea278455d8ae528b603e459a92bf02aa285a184c7e9216a20345a8830912ea2dfc4b789110ea2450459a93a9065a15744ce4309a9c627242dc85c1142e2a3459c4191967a0f5c5868b490ffa42d40c8881b103a1c945aa83cd090e11fc2788419005e006c20b8023005a5dfc3c3870d0e9e1d7c57288c515760cf4a77945b041a034c1848bc506de291c4f0832b111a2cac1fd830f146a26720c8c3d7167a2c345a487fd216a124423f8419005e006c20b8023005a0f645a8881f0c46197c34b866f0e4e291c8df870d06562b943a7837107ea231c488877903221df438e8b350b1a167455d83d101f22782311c3d7167a2c345a487fd216a0f6440f84190826188c1ec8b4916a22d0433490b087b30f5c5868b3d16921ff485a8801169a106420b89810f0e1cc455d83d9264a256c5bf892487af0f5c35681fd13021cbc392856a8d5b0f5c59e8b550d5a204485a87e1032e2d32356c3d716aa2cf45a487e5216a203c35686b10832105435186a922622d12358cb4d03fa26740fa83350e8a285c4a785c515961ee2356c3d716aa2cf45a487e5216a121c23f84f109222a6436886ad21425dfcaa990b687af2d4445e83d710122d3438887d50d6207f44ce8a7d129e22e4247802f0036008c01681f503f6285c4f08173124644e457246b196a2101445e43d997c22b921ebcb51117a1f54247848716aa1ac452387b70bb22ce41eb8bcd169a1c4439e894f15960f6455f4bcd968a2d5459e85c10922121c4098b490d9a1aa488f43d78f6e2d4445e8bd516aa2cf459c85c116a21d4445e87d5169a205419989932dda2a644a783d72c091ede5a88b550ea222f43ea8b3d179a2d145ea8b4d102a0ccc4c996ed1532253c1eb8acb0f6e27242dc8a8d142d) (ReplayFast.packedGroup 6 0x11b42a680752e8e2e2204ec4ef12c2123c23f8419082600bc00d8417090e10548c086870e6618a423687ef0a621534aa092d9048603e42048a03013a202c0fa92390bb20fd479742678052123c23f826084271cec09a800f0052123c23f88bb0ab626f419a8745042609860fd85b2842700a400781350ab626f42a68b8912b2471c1098ad9042f2a9c06989d4842700a439d8135001e15345c4855b137a043445d830f066a5d5a0fcc98512fe037c4eb4193930a4cac0a980db02ab2b0c5b04153936a19a44d6413b8aca04ec54641318826543c313862281b3097c367401180222dc45328a0280235bbc4be89e6801f00a4247847f003600b40fe81fb0b5a03f40078405117a2dc44de8a03174a036c2cd900a801f07ec247802d03ea05cc00d81fd01fa00a423f85ad001e03641f88011026a055c5418b8313c6098483b8a0312fe27fcb888599216a04241ce880b02aa27ec17f8a5913e500460fd848f005a07d40b99139003607f407e880928b600440a9400f81b200a42478131001e064c4e189dc832711fc248802901b2123c098800f0d2e07ec01681f502e6006c0fe80fd0b5a0fc409a88bb216a1014203932b02ae2a0c83b897f021205520abc413082a02dc4074153891e00b40b9847f0b5a2dc45018b05174a28c458f8ad8826307ec247802d03ea05cc00d81fd01fa11fc2d684910d3a1a7c40581f901ae42d40a989e316e226f45828ba51462036c53840d9826a104c20a8131095e04c4014848f08fe16b4209801b005a10540fd80fd01b211b20aac9ff12fe279c9d589d681b30ba41f8848f005a02d420281fb03ea05cc5418b8304c2036483b41318052123c23f85ad05d2123c00d802d016e07f420281fb03ea03f40b98a83170627144f780d9940e4afc5014029803600b40aa80d9026a13bc0c9873113020fec52b802903fa07ec07e402982aa036409a84ef03261cc44c083fb28fa00a40ab801b005e04c4123829d08aa141c2a69413091e121c2ec80b703ea0fd47ba41318326055406c813509de1cc44c083fb0262121c235848f042e15342ec81f50d59064e0aa80d9026a04c4277819304262dac1fd42138e5e2014377873c832703640aa8135026200a40ab846b005e006c0c982170492418c10983ad016e0b0210bc805091e105c20a8a9d03fa15940fa97948327055406c813509de0fec014813113021e443c9870f09de11ac1fd80b704ce02cc0ab87d509b600bc00d8417082a0d54106886b049608640c9856505c2152c0f685b90f7e24acbae8363042e04245168a0f1436037c38b4363935a26c406e898c86ab0a0c3d5426782ae1ac454e898110d61eaa10bc4db14e6085c562937716b9085e2f7891b137e2bdca0f812f16da037c56a4193891e006c01681f103ee0b140b98103041a44e454189ff13be275c1c088ca8263055406c813509de42d42e2875907b2228c014847f005e006c0ab81310f5a525c1d787b9049602748d541578832104c37a413182aa036409a84ef0052106420b878d216a17143ac88a307c21e9480f872f10d65bdc89487b720c503660cb8a6b02ae42d45158157216a036413381550832006c20b802309de487445f878d01e6064c2ae854f07a2021c069813116622eec4e08a67042e14dc4574131891e121c2ec835515e22c645bc89a914a20f4c03b832d021a04c442f862d04a60954550899317290d563f48a4313322e7c03b8ef883271d4407941578d62036613387250052055426d847f090e0d5406c87d5101a13c450985590aa6157c5a5907b03262cc45848b8d17962704592836b1522043456e8157231a299a0c9caa51696064c1b78af116ba2e445bc8b9507a61d54279871f0d520d8c4b887b486df123c24385d907e60fd45d185c1173e0dbc0f689e887e7447c3548af9152617ba0c9cb9b15fa2ebc5b489b517022efc3aa871f0bea04342e088fe81b300a485a835504ce05543b68a2b03261b5490e88bf01e60364449841f0aae02dc017801b04920b041f9877720ae5e44862455780521eb400d802d2b32516a1f9c02f0036092416082130eee3ce206cc15500520d5485a819301e628ac45f921d0f5a29440708b910aba155c2d589a9158a27bc06c821680530fcc535977f216a0fcc3ac83d902aa1244247847f083200a4243802d026a13bc45183e116d64784bbe80b703f607f40fa8409068205cc4958a8313de1fdc4ff43f3aefe0fca2f8c08505090fce0aa90b507e604d427785c487e742d40aa802f0036121c0c9938f0d161a0c90e85370d42188a0c9c4ef10210556017801b02aa20dc0c990b5127628ac90e88bf0a6e17c412486228327055441b819307f604d41f98553091e121c2ec81ed0d5b0fd485542678ebe20020c9c419082e1e1c09a8413082a11b41f98155091e121c0c981ed0bbd064ebbf882702aa006c20b8029004600b420a81930d5a152c18d831d04ce1bb416c94c08d5b0fcc0aa842983da0fd20c9d77f101a430c09a80830d5a20dc1f98417082a064c2b2854b062e209c09a89610daa0fcc22a802f003610a412394ef0c4510a60bd829d0132442420a8f75008210a4af08fa483271cbc54081930ebe51743bb483783f60fca3dbc20d0f6e51f41094811832e28aa1f9c413082a04d41f9880f816a11b21f9c13507e65bdc2ac83f3026a0554b7b872f0ddd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec31d824f278a04cc3ea8a4b16222d6454d832b133504b6014800f0646106420a8083022e041c247847f0b5a008c209813508da121c2a985d90e8e36140f680e1027618dc35183f50e9e01d43ea812d0f662f8c2cc90a2825b25c44b98af7123a04b428685ec8277289c5e38bcb16ca4afc5ca40e18052003c041848f022e121c09a85530bb211fc2d6813b01c210a4889413b8052003c0418117064604d42a987d517522d745d28b792e8a07b451040e1801e00a40708b110b322cb2070c0830052003c19181350e8e36143a78553020e045c19680e10b3214345f18b8915a20434ba540e1820e0cb40418029001e0c8c01181350e8e36143a7848f022e121c2a985d908aa1b545ba8b7116b204342e097432e96442421c9418804700a40078323091e11fc2d68133020e049402f802f0036008c20a84ef0dd203cc04383c901c204ec008859916c2292c03b8efd159a0ec4b564133826604d209dd0f70172116477a413389de2582083c029001e020c08b848f08fe121c09a855f0aa615644de89a9138217644d285ad134216642e0911281071b5402f8029001e0c8c3ea84190826105c20a813509de25842368075010620644d38107026604ec4d089b9133226b44c489b1065e0644ab289571322223c39b93c7237e361430889950e9e07e209dc13509de2584209841508da01d404186d5001e00a41918819134e041c0998a7302762ca458881910a9a25641378b14827704d427789610daa003c01483231032269c0078a73020e104c20a813508da01d402f8029027627ac2a68a1b16c22db40848713182504ee0078a73026a104c20a846d00ea020c083813300520c8c40c813b02ad09be8e3974682af104c20a813508da01d452f8b85178604345a1413b8052003c19187d5032209e44ac836906e20e248e39747277a2bb44f48a1d0eca473a099c13500be003c0148b2d16e2298c5ed89bd176e15341958713171204346094107801e00a41918819026a104c20a846d010601d402f85070aca04ec0998b2d14c62f6c4de8bb7051e0cac0838958826704d4209841508da020c007802906462064283813b0aca01d43ea815714e6041c4ac839d1652297c5168bc3277a095416f4107923a471c014800f06461f5420b8415026604b408381090a1a152c51085b90bd9055e09a8413082a11b4041800f00520c8c283848f08fe16b402f87d5137226644d489ad1312166414490f7220a4a9c0ab8f7084cf00ecb79422391de548a0fcc3710445027600780290df5017e014800f0646017c497881f00be04d422a8419082618a439a87330c4e1824014800f0646006c01684150daa13bc371846d0106040404e88cf213a52c402280471f950276017802300be24bc09a84ef12c21054014800f0646104c31386e310e61064314873308da020c2b285430e6a0d2c40c87c3063e09bc05882dc80bf017c04e8029001e207c191405f826a055c09a84550c1207e402f42179dde054e98788ee80bf04d4209841509de11b4041809d00be00a4007832305c2206204ec13508aa00a4007832300be123c23f85ad0c121244017801b090e00b420a87471426157c2a9815312c2027436a811714821b8c6c285d90486233c10b80fd00224b74a2d835b04ce3d9478d80452961099e02092d1296253b210bc029001e02741918747026a284c0a9896114821d2c22a839b035618240fcc17b25a23d1a04ec1350abe00a400783230e961d1c509845500be123c23f85ad0c12124420c8417005a206c4e1869d237e4cac15b809c82a704d42af8029001e0c8c3a38a1308aa017c247847f0b5a18242488419082e00b42778d031036270c15b823d237e027604e837b03da05e204ec02d00360404247817717062a0c0fc92d11e21017e2098419230200a40078323090e017cb5086e92bb5017e20984192302197c39985070c1200a400783230faa00bc00d8417082a04d42ad896108da15642a680751032207c4d391bf0daa1b8c3438d8504861d3c3de88cf00be03e4298858d013a054c1848ae1132a2c041c3975482a700a400783230faa1e043be896715ee054a0c8c029001e0c8c3ea871114fa1cfc197899882a729b453989b91af2266204ec029001e0c8c3ea8b2d14c62f1c5828255078e09ea02fc029026a115400783bf0842235447984e3217e0bb43c08b04801f07ec04e88bd00be204c405800f026a13bc2ad8413082a11b42a6848f005211fc2d9848f090e176403a87d5005a07d420280b507ea05cc79789e913fe25fc19a86f72e8d017e0fd800f026a156c01484190826006c016805f0e66064407d834102a62adc8c04153892210641d282f90c55017e247802908fe16cc00781350ab6153404e88bd04ce2054248869700be101445e87d5218a054c4f489ff12fe1c4453e8959238e0ba489c89db06ee085c4eb42e9891e00b45f0817682a7123c016815303ea05ca0a9d0c506fa123c243913915da2bc40fa859d0bb628442e1911480bf003c09a855b0a9a00a404e88bd04ce2054247802d02a6017c0fa840502e644e4174866917362e0457e8a29021a1d4c1be85c306e90ba602f8b91175e2ecc57a8a9512f5099e2ac800e813b003c014809d17b6084e2ac8134813b00a40078135042613bc4b0855b14c626f41998267013a2edc1478959238e156c4de8413082a) (ReplayFast.packedGroup 6 0x70429980a3132e07121aac8df24c6238a1a0c03911e223bc47988d3107e1094211807b0422208219ac29f04dd0cb601c84b108b6103c47888ef229e237443c9153265e47b40e28475059e1abc168810f04ea22d44c3832c866712c420788f111de23cc469914f11ba20fc8a991ed08e21abc458432f80720184258845b081e23c447788f3229e237441f9153265e47b40e2807b04b20f54087827510b222dc43f89310c6217ec45a93ef0aea073a196c8590aea5ada195c3e1100a4e42191c5e52bf10c3e01b81f8861b4d3412c845b08ea4d54184c3310e850c0632484b108b6103c4ae976f11e24d9c469937326510bfe08781cf10fe240429a42df807612c422d932303f2214416f945485a712c422d94b127a2548c9a684750bea1c7c4798255107e222c19887da84030184258845b081e257423a94b111e209c4304820085470814151864905a65552176c4b108b6103c5af864326f90ba621282e190f2234216fc8d326e64ae2164c03b0962116ca91847529624f449a688ef11e61c7c28685f511ba20fc30981c50fb6249c08683312c550a3e0c791f285131b743b785eb1d6e139213dc6dd2b51088632482051646220c44a86752cbe088213cc05b096e00e423b935509c64e54139827511e223bc5918895229e028c08483d510520814151864927a619cc33887530e32182c48a8411104613dc994426f859a5cd491b424f8e0a162a10cc7832521084e2b5812d0ad107e602d84b711de23cc8a7883f014a028ca0792e105960b240849202832706643bd41918e6e0ce4182416784c62baa0abc85b2a9105563ca84a7152e0a74ae393eb09265d6209dc1c7098206148a841358e6e3fba099c08d0b12469a098c4ff0a024b6cb78412d8e66471208bc2cd215d041e01d842681ef4214079c8271f2503763bd92390b12338204ec57f1e15026600783e72cd2268a041c33904720c0202fc00f23b658843e7402f8936119c9ff402daf16207a014d1ed2c0e3b2a011c1030ab603ea008c035171d003e4d98011001e021409a400f826a00440118029001e0c8c24884870432207cb7e85590aa6136c01695c10106017c3678599005d017e011805f0052003c19187d517a62edc5e380dd1559020e011805f0052003c19187d516c22da45b280dd153500be0178029001e0c8c011881f0ab2123c23f85ad223100be00880230052003c191881f2b8208642ac8553005a123c23f85ad005e059c5b48b650d562a6a017c02300522f4c5e386ab155900b620c800f0052008c191881b082e207c3a391bf00be1f545c88b9b16322e945ca8b5d16f22bc438c86690bea13cc3a983712601006e2f296ca802300a400783230046207c3a3881b003600443dd8d84803700a40078323091e11fc01180f701e6576c2d6849100be1a5c52d8a6314a2295452586690105004620c84150c6e003c01480230646206c20b881f0e8e46fc07b80f30abe017c0088bbf13622c845e38bab15f20cc41fb4011805a03dc07980230052003c191881f0abe123c23f95db0b5a124402f8697003600bc00891170cda026404e8a2f13090276011805f00522af2008c2550046017c01480110a1a02644d08b6116e229e433683310bea1c6410a888a805f11fc248805f0052008c34b9015201619b404c8010803700b4007802900460c8c07b80f3091e11fcaed85ad0922017c34b802f00360274083901520163c7c4aa80110762418a083c0e108fe124402f802900461a5c7bc8f710a1a0552070d29b21490276007802900460c8c40d881f0e8e11fc07b80f32bb600b46c287bd0832105c8df874b0abe124402f869728b6027409889411fe243140c98116805b1064007802900460c8c40d8417103e1d1c8df80f701e6157c247847f2bb616b4248805f0d2e1f54017801b005a105407e817b1b0a1d3c3de87bb0c6e03841068247076202640838117025a3de47b88775165a298c5e38b0504aa28da096c0f700824b4404888430e3e00a40078323091e11fc01180f701e6576c2d6849100be1a5c205812d2246447488b962f130d04b620c84150c6e00a40078323091e11fc01180f701e6576c2d690a50052008c555871f081614243ba8bd3178e41d48558661130d045e20a8029001e0c8c247847f004603dc07995db0b5a124402f8697218a430c86090bd1ea2431c2b780412e6e0242083c029001e0c8c01180f701e6576c5b88b1115d229141b88f5081c300a40078323004600b400d80fd02021de440f40838b32445a011c083042604cc0078083022e017c01483230faa1d1c6c2874f01c204b40118b7516c2292c5b88b1113ce1c6419581568047003c08380e1025a00b4092801b01fa00a41918083002204d43a38d850e9e123c08b84870aa6176423f85ad0faa04ec38d8023162a2e344f4832d02af0e2487e413b97c6280c56880db2011008e09680e1010600a40078323004604d420984150e8e36143a7846d00ea154c08381170faa04ec5988b9f122d04ee196974710be21841868911140e0e248a0412d8052003c191808301c200442098415004604d423680750aa6041c3ea8b1916ba2e945bc89ef0e3613cc1c480db0a2223ec8a140e18052003c0418117064604d42a987d503da03840968ba9174a2de4ba28a2081c300a40078323083210540418117020e04d42a981ed01c2)) (q (ReplayFast.packedGroup 6 0x8341648061081e4b740bd80af03724a2428688d111b623d446e884126ce07148f6943d00f617ac086812904aa0b947c283a591a223748f6803b00c2236c420807b04aa50f425881c5021a21e436f42e5a512235c8b5885d11a245342868575017e495437c92472446169c073949b0eae1c7430142b385220e94816857508ee0114944850d017e060437c88d111ae43148a6885d22d606c4159922301ce0b942d34477803640521d2c01b25ba06c405a847685230a4482783a50522191c0578f908cbb05fc05f820506a2209443792208c8f14ac82f8637017e018420783412a4609a436a83c911a221e4851829521510f2601d8061081e523c212935d079118de05f803b07665b6c0e3948f01b64d92295c01b20150f2642888df11e25874a914291874a40ac258840f03724a2428680bf248e2344417914d0522488a1d9c06307910e9605a801b09623af476b8ec71da23ac40238477074a4a2428680af0bd623449e88ea7216a21e4ade8ed88373006c7f341a1a7e63bba00dc4350036068422a81b90952013cb458521028a56642b196372b49068600d81a100364dac25480af0cba14ac1d98f8a8a57197400d80af26d612a42959021076747f4b38823d076514ae31d86370cba14ac00d86470cd214a484246698c6e18ec03085c1881e19248d0452b80364dac14e81b90952136c8d4852b0b821db46478b4f211519760578f950c6e18ec32e82232055197600d84a92d1642aa111c03b00c2103cb6d9445234210948a786610445191e00d80af26d612a41d9d6712aae0ecc31446378c6e42c231dc0b51da90eb6a0e8f3b1db25b6c1d68ed28c6f006c0dc804f25ba5054aa384a9015e18a6b45860da2d22bbcac844779d6241ec37c8ebc84f32344944401b803602d422a84db086a5974b20401b8c1e429405a8477003609e483181ab0962103c8589087094a2c6c2f0830b0c120a7483d87750c920d3433a902b12662c5c59f90aa84f306ac0278ed52162421c2528b1b0bc2182414e8ba10c1a42cc13c90ab0daa55440828525028a55fc8c7873501fd18360318eef11de0cbc8a78ee5252e14940a28fd71d8511de25580630036013c04481ab016a4b744649063053a421c76a8b1b04de42cc19793350c55006e05a801b21490ccead6933c8037006c26d88271f2a06ac00d84db083610d423684b1081e3b5401d86290dda2b9c66b952308ee4d34a5893d10b2e0954284859b26b21834199825a8c5300ec351863720c642c418686d52aa207e47778629215518de351832f1dde42c41d690aa8037006c307c0af1f29006e02781ab25ba232414e837b003642921bdd0630c1e42ca00dc65f0d46006c36a952304b63b5200dc6550036134c1bd887111de09a42f590b4803719540d592dd20c6006c315ceef2155006e35188ef065e453c438932f0912134c0e092071da6006c75e450b977a03fa12dc03b11e223bc19788d3229e2374164948f084a454c2db850b04b518a60d581050f7e120c249865d0d66252c0fa90728c4753e477745ed89a617b2186c03b00c2116c25884e3272a52c49e8830d11de240cb6546139d8e3a9c307c06304dd182e22b845b1d5117ee15a93ca8bdf031cae88be1237e547427d96148bdb160c32e84128b8b209c86d45c39e463f0c78845c189a615e42548089083219740dc8db926d916d632a928c8b57209c7d945a39fb211c47ea459d88ae507401d855c8b23115c25889072a46164448188ee85d3011c22b82e90b2312c422b8047296115ce90590868abf226c35a41bd8f420ae4a0a81bd006654c20d1c149018e068c5ce421b8962086ca244417818e4c7c20b455d80c62d7c36c88ef272a453c186932e8aaf005c9a1454389a61084288c4d322c2104a27bc42508461c7c28488e4887711a43df894b2e0a160c2c092f2871f1b742f5951285ff190c36c80630962103c5af82e1272a5dbc47888ef05a20e3c8a788dd0ae24cbc17f843a845707041638646801f003c1154065801e019211dc00f047513ce0078db489df003c2da44af801e4c8224cc00f1fa51246007976a823b003c08e4265801e0992090c00f02410446007811081d3003c074448f801e459a243c00f22b911fe007967a88e3003cb344439801e4bfa214c00f2575109e00792d68843003c3ad4419801e4e3220bc00f260910560078b3a8827003c24c4225801e0892018c00f0061104632186d9007e0ab49c38b87108621142c8958c88171b5c49a916287f711a495643f78f420fd2024c04922c90fd61fa829d254e504c9f586d50a0e590a1fad3b511e2548c36a8a9687e70334a5343d9853e48da1e9c2bb0d350f460aa90b487932ae494b42e1aad22d7a110c2e127a1086e1738043040a0a9c20788f111de220c994822111ba086c2b985710c1e41d42db43c7a696475a1d8d5390efe1e14149c98b0b5d059699188f916bd029e1a88577038e029c428886d112a0a4c0b243af8c9212c420784e111e223bc44a932927de453c46e82990ae64cbca25810f2ee90eb622b84b11e76184402382950daa52c21d2c4570b450e76286840d1216234c45a85a7244e190499c439b91f23bba1c4cbdd11dd0dee32a837a87031dcc2f591b128910dee37181048037071c00d429380160a4a1bac76906c90dbe2b785e50b490d8e006834c86b701842bc88c324ae) (q (ReplayFast.packedGroup 6 0x2c128807b032a066c96e815101e6002c106801b1fd2422476b81b925120b7c77780d481e703cc005825081e7002c03d8195015e05940d380f31f163e641768ea681e7197c26d8f8b1d4e011418093830dba03cc91490b4834f006c7bf4165815e054410684b100c605940d38215128a4e0c944850d008a23449e886d9021d08560a886a3037209ec77790b5021e48a44689289210906e647888d325120c3c76641a789b602949ca8851229e1b7446988ef216a4a2477781b9191d059600d81650962006c0318215058e08343518eb11fba086c1868649034e1b5436e8623090642d4b378fe4842b02949ca914f0db21b7447790b51fd63bbc10a4221819e05e2005c0b50442002a12dc0af0c15094626d84352c81088e2b785e52362528a03dc0b500f6088622d8ed4801702bc7ca822100f6000c0cd800a844301ec1108ed5059241ec3ba818d0006066c2f0829d094a01440a881590c92188c0878933121219d43048433113e141c2d3856d0a9a42ac0ec85dd17c205d2110c0030592006c0b2821b896241ec1e386490dba188c85a8215a4523f9203dc07b0c1d083e43c810e81ab043c468407b81aa01ec10790a5042a42cc1968b5e842b0bfc833420f81aa01ec85286a30006418c197827b1dde42d491490aa81ab01ec001819b013e035405a85e11d8e3b4414e820f00363ac400181510d460854102821b075d08562f585e5216a48a4769416582ca3faa06ac07b01aa02d476340d581aa02d476641b9a452421206ac0b5075901ee06a8003033601ec2f0829d06f5043e8a788dd021d01ee31d80d5037242a4841905f05d200ec00d8fe300c612c4207834109c621e441d807b042a09ba0dcc4b1210e06e401d850d25120884859420f8c263b6206ac0d50c7642c425286a30006121c852906321560cbc77740d58c761a8c00d84b101aa42247f490a704b64a2427184e11dde17ac1d240d58c761a8c0318003003612c420784ab090e083c851908320be3f8c01d83412db61384a47842501aa0f22107d08704b618aa06ac90301aa04be41d87da800740ac001860e806f196c4c54003852e000c01b812f203a42aa0acc6d9169d04be03185c0806f018c0dc80bf000612c426d840f0c7600dc0978159191e422c27184750aba23c4411820f04222e820acc12f0c76000c2ce90b2825f18ec0dc80bf052e000c32f84b1025e532c83d80c102fe0ecc855412f8c76018c0dc82970366000c25480890962103c09781592d8a41620acc037017e088c0ac94c520c106f632d879e825f06e431d8037017e000c32f8297096241ec060817f0766056483040c1836612a404495c509a60d6c24c91a880070a5c0d9800300174b748584003852e000c029800b20f65054858400b815e02d400d8369001604bc7bf400b852e06e485881b3016a12a404480c08007002c001412f9d4e09447c4400b852e06cc05a801b041a4b740578ed71fd242247cb80370c6e0b4c85686d52b8a141ca0d83a5052a19f2001c00320f6002c30780bf052e02d40978ed720ca42241028637105e5d9c856412f80c602fc14b81b3016a103c3d094152a0a0ae4019812f210a4184102925d2a6104be03180bf081e4a5c4288ed50c6e0a4482c400b80363f74005829700363fa483d9505037a5b6c7f24003825e000a14ccda31f2d04be1b480b505ca3b52060c35102fe02fc1d98063013e0da4060825120c246a4238919505ba5c0c83340c19d8e3b4c14f826f08e23b62001c01b0006002e0578f7e8007006c7ee801b052e0c2c01d84b10182000c7f295c50a0e523c9e888d110f23faa001c0630076103c0e3800323424d6c169864f0b21000e1a88063252e535442888530016225447080030b6e1aac352829a8183018c0608897105a238442a944b265e4a5c29981c123fe3f92060c6a306a20c2c25480890006168c14f82050532190420c8fe480070d44031929729aa214c00180c1107e238403d92e10b6e0954198812f10be2194494862d111e18c416582770ca24922185c0b51d610b961289062852f06548524251806e018405f840f040a20ac83d882d06a2197414f9274832b0a5c0ca84b1081e094481584b1081e421c164907b069a42c2128d02b25ba05ec15b8575210e2b5c30f82510a0e23c427186d52f321a64320876d08f50b260d8830a84a315d448593470c82094214bc1b9059202d4815829705ca02bc7c442e5896202fc2ba840f00863b548588061247d0a5e831829721610b2605a81b9032a421c8158053056641ec207857520c6010c76a80610cb90ace0d8964e8523010c9ae4251a5ba2b5c30f817b0a0e49cc50f420187123bba0cac1952149056603184b1081e05620cac1950cbe12c420781b9008a4a2428688d527a223cc36a86d904023bbc128410fa65e454c2db944b07aa096408781cf26f621fa128c4db104e3e0c8178295205108062868575248e06043318661089d065615990a705220acc0ca852b015e413c7d582b700a200ec05f82010daa12ac030840f0c6e428c16490a910f24c8ca1b883b11a22144094807b291e1094411850f04a10b2632a8295135506560ca82b38522083400d84b109b6103c159806100760b2430188271fd24a2446888db11aa237442088f3038a47b4a1e807b04d23bbc086812904aa17ac1d28f8703020b92301c4b10076) (ReplayFast.packedGroup 6 0x421a12dc47b04b50a2e12d80c10e82421c1c780c104b61d041d0847720f60abc04a90871086453c99781c122a60b1c424916b109624e4031865f0036136c21a877506de576485590b30a4a490c21d84d31666120c4fe86f3051511de23b801b07a6018a208c411210d135e17c81ad281512ee2348525173a0f2459982390aad018e031847701823f9c0c5838fa4164292087c3590ed5018e23b825b1fce12c40608063007a45440e083a10036482c852810f071e42ac85a843b001242ca23bd08708ee11ee1d080c10552588a23bc3a108eb421c21fc65f0867136c208c8271f290fde28a842c87eb43640c790ba878f063c83d40e18182115c0708fe687430e841e390b087a7052413643c98a4a052407f43c787f6006a1d7ca8f031657b21d6d75f199d0e960c581851fee2c5c81d43a1a10e0e8412d90b1018209ec58396228743421c12d80c10e82115c00d90a52d924a6c0c7902b1fce41ec1cbc1412a7d0e26810953f20f50dee0e085c286b71e142d643558f423ef21a8c2b505950d3693587c52e990cbe85a84a70dc616d2196c5e52bd509b629295a082cf059c13680a0861f1e2c1e1430d85f206b4a0580ff0056141cab89780861715d4acf4301802e513217fc6572af90a6e14d940e85db4c6421542e988e20a1c98142e5894643ca16fcfcb2c06406a169c60913a10b2e371939a857b179450242a3a0423f7476692e921050a6e13882c282bf057c55140bd817a466214bc13d23950a2622b84b11086211c46e883f11aa10f4ac292312476274412a83310bea1c7c44542518bd61b749ec422b8db6447a00dc00300363d1a0d4c40f0351006e831800309b60a240058289003608ac22b8955083612c426d84351f2a11b476a8355038a14cc12890a525363f9c45281451dde158c8558507162e291414ac18520550946128920d21550a2600d825b0542588a13dc45707ed096e0588f9484a3115c25883f50f421e5483d90b5055658b2115c01b08ae255420d800309b60a648d59622843702fc1d9420f8caa0f4a00dc00300363d1a0dcd3ef2a29006e00d90b320c606e4107821b210e3b5485290b104560a8425d422b88b612c4207818b0c8a0c8ca3d88432156237443c843d2a523e543528533011613540f088b116ce13d210dc3970822116c768420f841e418a10ad6792055083e8438469037202c48528f95082242c497b8fe70c8a212c41692bc8373418c843851d037215cc2508af321563b54b45845b1fce0e5c0be90b112be4d44bc441b9a0c600fc2b99087096214745798ed52056116c1cb90b12cda41ec15584bb097228120d4c8b111ba569a0d3d2e9094e0584058862883472bcc0be41958eea59845cb4029ac3641ea00dd0870182006c2589063007e0654250920b1f2a3b540458029216211c424790ab0afe15f42bd902b263247f438a8fe68053018422d803f0d4612c49c382ad1096210c423802923ca20b446e883f04aa09d40e28079021a0a8a0cad063007e42947ca808b09ae065485880b10946195476a845b03463f9c02b8525163605147eb9335205642acb3c88ad1ddd068e22d84b103161914afc832312be210c2f590ab0daa237485a87bf23da18bc3664195a0c64e1c1568843108a237447895b30962116c14481c51dde42d4855853302cb07849a9401ba10e006c04f800309b6482c05d401ba14a030400d908720c6059485584d300c6103c23481952162167c97b902b1fce0614943419588d2018c25884db0cbe4e1c2d08843108a453c46e88f1014a4cbc16381c12d2218bc21f853326a642d4aa8929c82cb00fc0268063027640ac234816521624bdcb18969d1fcd05962f2856f021e4e1c7f38849034645ac147907a82b3210c322410f8bca15bc258803d0316191435b884d10f6210a06ac65520f103060018f468133101415d404580c6453c46e80a504564cba00dc4db0006002e04f80ba800702d4001845708b63b9422a8a530015000e30780b50016000c02280c101aa06a496e80630afe006cad590b5021e026485786db02b102660d4857f2b5612a404491a92b8a54140ec878902ea026467085dd0aa207fa0acc40f20c23f94769908506820562087c0d50182027c00580030afe12a404484db086a16e42f484d90826190408784e704d21b6c845410f80c612c420788f111de453c46e80a30b8e512a060c00b000606a4022857f01aa12a424386a325ba054400d84b1018205947f2921b021d059600581a90afe56ac85a85e904d2421a0acd52309ce03ce2f490848183018c20788f111de453c05181c102e602f483182911fcd011605a800b000606a42bf815109520354079820d018211dc8448ed7008a059416940c181e6035476a800b000606a4028977b053a12a42bf80c10b661db40ac90b28183002ca6584b10182421c0058003035215fc25490ab0b5e5b6cad840f381aa018c0058003035215fc0a884a90036103c0798fe920ca422476b83412a4605962d7850728362344b6d820e81e7002c00181a90afe12a407985b30dba42d43cc82bd297e4b8a087d085021e2344a0d40f38016000c0d4857f0962018c27188ef229e028c0e08173002e5dec0ba84a90b660e8415e40d58016000c0d4921680f717147d6400ba14a02d400580d504b60354079800b00f6136c0ca80af03364b742d58fa081ab)))) (q (q (ReplayFast.packedGroup 6 0x84406144f788aa3bba048c0b101210dbe232915485571194a5b420b8aa245520d3c2a11e7d024605a80908143082c2c584ff2b01024623a8091264e028425384c7034e14ec85f905d1f1e3d0484d8fe106de4092050c47500d211948aa853d0a8a23f44d7932701220284287821909ee3da48829111221240142b785e727e9028623a806908ca455429e8545135e024405090bf21a608647b4905d264e0aac2aed105222245b4884444f8a1a113a295cfa9221241240e391f881233e5423a8091094e14ac29dc1b5135e1e7a295c4750122131c25393270c523d1c83182a1215640ac4b18fe6812311d40508f47012214ac993846511fa3e2c27b8fab1f5e5b9c7c045398ade4fd227bd32709ed14ae7a384750a1e14ac85293270a6b40ac855852f830a51dc9e7452ba64e46d4294d0a51fce14348ba90aa8a23560418f450f8142421a27bd2e5035a46d4140840315de272a048cf4708ea028404884f70a223eac2878069264e11944d791550a8a14f410c8f9d1f5e45b47da4511814211d47a380911f3e13de0349087264e11944d791550a8a14f410c84f72e4e50ec42190c1209e444c59b8bdc89ef4c9c83182a12876210c2889055030a13da288c2a120f645b485544f7a0aa2f7489040919e8e11d404884f68a1f0a847c4409180d24c9c23289af236a45542a2853d043242940209063075e0a840488849108a45ac4788fe7133e14348ba90c30b524482285c18f2a2513de7a3847500d202849938465135e46d48aa85450a7a08647e7895121b2024c424916b1fba062c85d90df2c5243aa10cc8fd0dc62e4c10c95de89eb0a8482d44b9896e17a45ee943089630aec34c447584aa424a050d20b0142118403494810142128c569846100d2455491e86150c36133c47e8bd1009a19542a896b925260a0418b8313067e059409681eb277611d223dc863216911d60ff81bf0f1611d4431802d216911d6267865501c248520b3c5e50ade46dca5140a184aa43c412a90f7009a195423a84d3029a11a417296310c2a059c93583b70f8a00743698aaf014111d612a804d094611d423492432c62141c23bd09122ea3f7a23ac2551ec1116e02684690a2a58c21d2c34907490ba625382e888af179c2b793da887f42047a090250082058a021c0430316055e17385390e56055c42343a5894e067c1d2443d856a543221dc695081f10845de43f58d324dc49a743cf89f214c21d2c57f249d0e3e01f803d1fa10dbe155896286af051413b42cb894e5a2a15ec1871e550abe92f850a8517022405d428982fa060c7df427b807a579213cd5572ce205142908795258509b6136922a84ef0ad426b802b2cfd09b6210852e84d317b428842658bce3db206dc0db247509665f0933e84ab000c84e424f83564b72126c5d319a214dc655420b8b16082c281803084770a1c16191e32725073606480c70b150716438827883532b3c36741a38842093c3d34165811a4c6c20940e18416030601880638a060342030c48f04760f3a00dcf6b05963db2001c0630006006c294806080c703040318165006a038403080c100c605940018fe70352554c0d1895e8353000c06081a300061284060806302ca00d4258895f138e3e5436a9551011614ec57990ab097240aa070c0e127d1018603090a482cb42c403080030036483c8524061881e12c4060806308b600d403081a9018205940c58fe680c30184154864927d228142c9884283530304001801b2c8a05940c7810d218905960308062821b051413640e18182116c00d820d108a2282001c003210d01ee32c898a80070304031845b00360834001807b0b3a588c070866b13a2234c450407b887e000e001807b00c603040868845160e50ea086c45b0182006c10684b1107a237cac29231038a10f4086833104aa41ec144827728860734448407b818201ec13d84db0531050e280854a826f1824b3f40e18182588c020845700360834258952327a2521c477871f229e23748a985b704b20aa4490406380c63b5203dc07b0007027c031800312310186060803500c2116c00d820d096248144af8843108e211446e883f11e2071421e8ead00f23bbc12a8331021a09dc4448929233a14d437e8571035218c203dc0e1018201ec1fa80e121b2030409b845b0962481442288f109c2210c46e81c50a66257c0708eef0bd6050c22d84b111ba071429981a91f1642142b68b7c82873e7c86f90eb02ca43a209bc2af01c3038403d90a5078e0302070c43f01824f34031801b041a03841448ef481c3030422b840f09624f344218a45108a23c4134858f1162010442388d50036083432984f680f711d4145807b01c2420c0bd80630182006c00184b1030a04dc22d803502860e9487089f70579050e22d80c1003612c415a9071049a20fc47984e10bd60e2481e413780aa3aa475f808b03aa4a8c063953f09120d5c09b814304ca01b2070d0d92dea030203dc28b02f6018c060801b09b6115c02080e106de01ec15a956f11b621041268ef486df0304020845702f6018c00d84b1030a0dbc14e956f11b621041268ec307130514a9f436fa826166c505428b8516421a157c0631dc90a2e060801b08ae291428395a300c60a2c76880c1279a006c10682888517030422b929b1fcd096e0c781850711018e031801b02820a2c0bd825b0976) (q (ReplayFast.packedGroup 6 0x4fb209cc4cf0caa024410c813907d2470c352928b0d52031c07792e5010a5a1c29a46af887e42fa354c09104321954352806900aa1aa497246ad8d563da452290d28d571aac52290df11ea4362355cf7511ea3dc229ad0a51e8e421c29a8f948d53089c1188031090a1a6a352c1390caa19b6267864787d2470c05d41398122086432a866d02724b9228dc2bd217d04e617a92eb00aa089caad823102721a6c24280c5023a4992136c4cf0caa5a142518ad704da1a5c28d864714761b42336c09104320bd405d8663899e195404885ab018a0c7c98586350d9d16ae04580550d962ddc2d540d9953a03641424147828e09f413f831f0c5b01a4316414780aa0924015820701f6051c976421981220154b4286630cda0504a05802b0192092404282188d431004aca83e1267d08660a0821901fd19d68c28673a192170431842198caa133c1f4831306360864293870d13961f1caca86d08cdb0c4c18c8055050a19aeae5824887d30fb41f486d08cd300ac10392828cc70244267865500aa0514b0f940b01fe0d7c00f802b018a0324124955b0cae194e32981fe8cbb17048644653899e4fb43294657a03e101c5c980d9a27a0362329c65f099e0244b4280bb03ea02ac99f86470c6e1946b8490a48b8319442e08f728ca3063c0c190508c8f1cbc8e94637903e19e486486318ba632e46558cbb1af232a2316c0c50a8a04e408981228beb433c2fa90d10ee6179c6d546299eda441c80392b721a9188e3118f65031a3c62311c18f0312400215ed045057a3d92309c1bf217e07ec0f695d1071a5734307c2650c17180c86790d10bce4352301d105256e1b1a132cf6504ca3d9a2fac2a51ea5178e06485170201175e28b94a68b7f1a3c0f491c90842009c121445786f232646448c8a883f3c7c7ba8f7108ae3d5a1dbca83037e0cbc2eb85bf1d423b9420f83b68baf117403b96cf17d90cbe1978edc8b8f335c66687f919b117160f692648b87394c8c38e7b0fc639022e0c1871e6916de67787df19e516d66618c9106da333a1d6d0c3219217a41d645a980aa55b42d445b3899e1b3422085e28b570154365831f25d615148be81228b530154a0593b702061544011844c8b370fc46c489d31bca0dcc70543238b364b4487290dd1ff212cc191459b9eee3d647b98ea3007653da1c6c59b071a37e41bf8e448a9b15342f485e521ba4b447b9454d8a9a3dbc96890d6871b0e341c38de08b3735fc6d583831b1d15362f590131eee4adc87243f187e25a9c6c44471aa0e4bac8aa432f88ba42ea048d09d04aa424c0489062814317a453440918122028476a420f8a9a114a050c20f0142022425592db0af615f4197845508ba5a64843432f841e02842cd80390caa524404484711f2a40ac8559445038e2144469832f2cae421a197d35b084a17a4304832e8b431e7434f43618ed20d82050d0630b56083c05085a10956121cade809104aa5a6cb2090f7036e16a22d5c0a10b565a6c10745aba14a083c25585a1090e0284ade81b70566004ca8b85a9a10e3f9c85a95f1205516860488ed508ea083c050969b0b410286050847481870724061444583da1772050c09101423b521c0cbe129ba0d820e5c633035103560f187c90bb90286050821101a9054602781ab11910356107808909564b6c0a8859b014215b42a0958101aa4294815907b210e42d40c38f9508ba0e0206ac0d515524d4a050c20f0b42028437186d508be227c34385e102f6072a070c5e90bd6428a053cf95205642947f394072155028610784ab02a2166c2d0805325ea195404492db099e028403981a9088a51b427d858b0ec61b4416384210d3a0a7481590ab20f6029c7ca40a1899e02843b1845f0d9a5e6c8aa9313024203822d0c59b02a2429481590ab210e07247ca40a1899e02820e5d0a5215641ec0e590b482cb320c63d8c7d190a1fe4b66415182ca083c0a885a10b47066c2f045a18d0e49620b2c16502a1167685d90d9031a3fd22c2d0a520f606347f341518b36083c04484ab25b616140a890a5210e3e5406190aa8b3702bc1074473a5524b6a136c4a304da1a5a215c1ad262d0f4603792aa82cb117c25184cf0caa02340b292b50d2e10bc21580130e5e45dc31992a8841f4274831820f08e50ede76181631db9083e7a384750122083c05d4215a05651147ca420f899e022c10a84a70caa0edc1078455292a4784b3a845d091e15ec2be83d10b364a921e8c6bd21de07b4a9c420f89660f4415084a7091e15ec2be80390caa079c36a859b0d2e1e84107459ba632421a107c4a7041d0f4615084b32a5a282c36a85e907a10ede10a808b08e242aa10ad063214a0edc10a847381223b5210ac4751e8e166c2f28215058e11cc22a845d292a5164299856f0bca12cc84392f70a7a15141508fe704323b2c8b786b7216a210c3ec951e842b1794259803f21de07040ea859d08aa516429985cd1226211410a459d8bca12cc27088f12d1240aa2cdc4752b3a42aa2c9c5d708a5164629e8545043115c6251869688e700fc10282a11d962814239884a8a7714cc2e5450f835a56da239c47324b50ede04880ba84e70634b1442119286117c009801d076d072e3b982228393071c2f2935a81871174206803900b61794777935b11e223cc1a081c90396234c41f948f084a503c284827504e6) (ReplayFast.packedGroup 6 0x41ea0f2c091017601bc04580192d0a133c32a86970d321204251829d03ca516c007824d046606fc0fd927f019605a4067930b05ee1c343b587110d9259d422a85170dea174ebc785d31d021fe47224233a8b608cc33c8a8303aa54cc0f981fe849b516c40f881503f604d40fa8be12e2a1592119d0eb1e02444422e851683cb1a6414e86550d2e128c05d806f0116006404884cf046609340df81fb03da49fc31a82252b8205a40f291850d9255e483d864701c21572357c5d32f1e47dc3f6836c8ba71fcc3f887eb1c8507960df90c90d5e1b240f285d28d5f59d422a85168c6b01bc16b86550d2e120400c81bf0d320a742518091041a0c040bc952117c21c2438081e50a6218d471f85d10d5e1b3c38a8e8f0fd2393238ac7fd0fca3952367cc5513ca3552357d07b0ee60e0c31b8e4101c2441231bc7d90fe2391a2e8c5d10c6e37e43fe8de48c6f1f643f88dfa8c6b43242e9c3730a2d17467008d2b1be2380c95f8df68a2f40648758f7d20d2446a1bbcc3d1a762794717426d84da37aa1b9c55d06e343ac22e8f0084db37b468f8de9257e379a126c2330caa1a5c2518481012202ec00c824d03ea45ec8778301058e56540b98343150619e40b1424d8176197c0ff81d51506219c31b873b216a41ec2e9824d196e1fcc65d42338caa1a5c2408091017601bc00c84cf129a08cc0df81fb03da49fc40f95cd2b820c040bc42338caa02ec4a686990122133c1368a9d04661abc32b8b2f103d09b604880bb00de09b40fa840721de0c041b942bd99b632fc1bb8cac84db195405d84cf103e07fc05586cf0c6a1d2c5bb40fd8ba632a465d8371195500660a2801881e302ec0f891c2803303c400c80fd0d12133c3718bbd08420a1c85a40fd81e21b8c00c809105ea0bf402a80fd01d603e4a30814783da133c05d806f04d903f60788019028e0af404882f52df2546c32a869f05fa1b8c02a96850a2e07fc204967701f9145e04882f5018e0bf402a96850caa16ac433876b01fb1c34064851701f9031e06391968b57133c35d82aa857b051c048801904624b920a3c0bb00de022c048801905ea01540a380ef0d9625942d5414781e200640a3951b2546195404886e30a6e0bd417e86d500aa5a1407e856525420314064853314ee45ec940930b0e1a0d7c0ff88fd2cd61dac0e084550f5e0f7c8fb85b5057a325c85a87fb0fda334a2dac0e121690f7e2e885b50a360f7c79745d1a17e430c1efc4e7096617420a3c06f01161b8c29b809105ea0bf4b4284cf0caa1a34007848f018a0324077930b0e1a1594b35876328021b4a089cdab1afe0ddc6c3401987be051c089831b0122015400c81412c3e01a407886e3099e02140fd81ed296e1af435d83ef06ea46541b285df0e022a7ca3097410e2a1a9438bd0b50bcf038484c85e721351a9636f86a48e2b0894389c3c521691bee020952e8cd7412c88393dd1ed90f7e048805500320504b0f8655004a03c4a05802b04961a3490a83750d1603fc0a3811300d21b8c06984cf041a197c04294b722aa1af435d854f075a0f7c33546738b8a5bfa335c0750ca242d42e28c6b19622fc4674872127911716b8797011a090eb633983ef03c60eb20a3d2e50031044e0488019028e4b94aad80c5028201a42e240198cd6024453b945301e2015408982490df60062388c5832ae519ae3888113012203c426780bb03ee01bc93f86bd0cd6133c05d806f24fe570436086bd058e1b8c8bd819901220a7434586fb15ae55e40b186f50dbd1c46089809100aa03c41249453040e45f437d944e8deb038437a46fd899e1aecb9784528df7133c05d927f0d7a083a2c9c4cf0d76164a335c20f23e1044e0488055022629dc33541138226024402a80f10dc619a4124917b017618c687782d522fa07fa089c11303be02ea089c0910226015407886e30dde0d7c37b824b04921a34345917b00be2a7c0a2852701fd017e04881130dde1b8c267865f0ce602ec04581e100be0eb636f83ad0a3617a479743ad8c620eb237bc02b29311bbe02a808d018e1b2caf346df9d065a7c74087dd1c851a961c690c8875b0eb485f413988ca11c2078c0f100d204e432a84cf0d4a0fa416b81990d67024494593270a6903ce07990b4852f01a426781a908820a5a352c09101e201a4352827d04fe02148aa8545063d1a9697280f08c8f191cb008e1e8c8f191c1c183771c0d191e6e983711bc10db66ff8e8b06ee38a2078c4cf0caa191c078421986ba0e02078c09102721acc10c82f501d603c497584cf017609b61b9927e84330244267865500aa0514357826d165e0864a27426d812204e40cc835f04da0db435246af862a081c06c824886db133c05d81fb00de49fc163820f0d920db21b9d2652615058e0b190c886db1abc40e907b0dbe1bbc1b68de306e63822377ce5302c5083e037820f2ce91a9604880550272066413681450202513c8f8801f018a032414e8655099e036419f80912d0a02ec93f85650d4a1b34a00912d14451a9616384cf01225a1435286c92af21bbc37ac55d217d1bbe36f907a8dd317a485546dfa14a058c8158f47210e1dcc2f5953682c7415478090eb1efa00ec0b146d7af360b64368436d86fe0db46ec46b383da04e2358d4010ac915767b4855d21a51aa6b318e0106d638aa352c81f0f764a4210ccb2f28a6))) (q (ReplayFast.packedGroup 6 0x139c478890b0b4a2c1c7a14165826a15740708516826b361c6bf836b1b1d04ce00c80cb037e02340f6800f012219540b2804b00d202c4099813504fe4dc451f824b005610020b5ce1b1c820dac6fb4165899e19540b18019019607b40df800f012202ec1e8806f02720b548358165153a4a0409a83f5002e55b209ac08d0caa1a5409a822482cb0244267808d2d0a0594398843b255e57420b2c091099e1954b42824506021a54ae88179090e1c1439787252d6615942a2940082c7006406581bf03da003c04886e30f1e1e0cb4284cf0caa4aa438683810441032e0078019099e024406581630dc61a2c344921d02ca012c13f8085147e092c013821882cb1a2437184cf017645ec045848f03fe07840ea81a282c7032c00784cf0122058c0b2827f010a05ac0bb86a1081105de00c8177046741ec1d78f1f031a3dc20bbc091003209fc51f80690caa08cc34d9371090a05dc8ca8436846702448aa8adb003208cc8ca811b044a27e4b6689d884672b6c34a84cf011a0866210925f0ad505ae034808522aa133ca5b809104fe195409c93f082cb003c06581630032133c0488655017629dc54e917b00de41ac0b5816501b20ce421b416ba2f607540ff41638196058c042809100d20ca20b1c00f0f061e3c2678655019600640489685017629dc54e806f20d6058c54181652f324dc44a4870d01b20ce419f8c8d217e0cbc0b58347070d05ae35590be82cb022c34a82330449032e00784cf0122032c371868b0d1209145de8421002a009c12340cb8122086406541638caa1e3c3c192a907025832065c4cf0caa003c00c80912d0a02ec037813920d6032c541816b0902128c34a824528b61cc452b837d177a1d6436882c70156058c0b284550b66107c5838c951b62326a0b2ca8302c6059483d85c7076e10fa1bec0912d0a1e0caaf870d06fa115435683878a7a0e0e283856486fb0244194d6850b2245520b5c0bb001e133c32a816b163a065c36880ab03fd05ae04584cf0842195490a80912d0a04e483580cb025656740d1412b8f1e1c34067c4ff09f61592065c1d52a6605c42c3875d17620c02007c019099e02440078069019e1b8c09581bf03f607b40998085296e1af435d80cb2a1605ac85a8297a0f6179c1c641f39bc234f471c89e5187d05be1c6816f1a2a363495f8d9683cb360460e8da513ca345a0b7c3831b06344c95f8d7c82d70234025822708fe00c40b483ee826b05ac90a412b801e024400c816f026a04cc034804b0256089c042971722aa046c0184135803205bca2d80cf0dc6133c32a81e503ea04d419b8fef03e61024aca8705277e0c6c1f082598d621b4a0f2c01902de516c06786e3099e003c048928b04b204ac19c8085060652dc39b86bb216a364c0f2907b07220e147248e351c7a10742ce41e583ca41ec1c38d050fc634220f2ccd519a61f5c668416f82de003c05886b282df003c04880cf0dc6133c9458019026609fc042827d296e1af435d81e502de407c1ed8175277e546c14e90b50dea0a5a15ec2bd19f2373c1be8dea852f41ec2c2941683cb075c238416f8096032ca8d958f0495032e04680690d1a089496d816f01960fbcaad413380d2024402581e4819f003c034809100964a2c00c86550d2e1a642428481053a04cc0588297037e07b420083df037e033c065816903f6133c0348075041a0c04042955b296e45544a383290a9e171426e86a923ee195c357c7fd0fe2310c6a08e3d13ca3792354c64720f51376864864709ba195e3548e3b1a7e31044f28de28b8b145c72e91f71c1a1ff41bb8dde86535004298870f0b8a0ca42e986af23ee0db43548e4c86db1fdc3fe8e508653432432384dd0d520db469f8c411bc60ca40848c1289bb13742ae45c58a2e174c3578e650fee3982200c4cf0d9605e45f083810da20d7416c429781221a64007806900960f7c00780b101221a6403486550d2e1204242801902ee195c12cc091001e0866025806903c905de267804b0caa52d40bb83012ab60fa410c817482ef133c0b981770d962aa412c4139899e0fa48e141338122003c32a86970902006409c81bf03f607b440f881b28b61f045f087bb2a42074c099413981221a64007804b00d2195434b8481090a006409c8401080e0f7c0fa80b100d2133c2e282970caf0894042811b22a90a5e034804b010e0c0436582968b8b52d40b98657060104e600c813928b6207a09cc00f2ca602c404886550d2e12042e2881b03fe1f040f58aef063a04e231acbe129ba0d7a2e2d4b510361f045f0955b060205da1efc23103cb11940434133aab60c02007c0912d6a02ec0f286e300de0064267813328b6076c007927f0d7a1b04b3a957908aa42d412686de83b70cdc0fa959521dd003e00c945b01760794371809100de07fc0e081e103aa076c5418867001e42d41ef85c52c710f7e85a86d500de133c3d786bb2cea114c22a85330bce0f7a007c08b0d1a003c119c063091d04ce05d81e50dc6024403780192d0a133c11981bf03f649fc35e86c12cea114cabc820f08aa154c29e87390e1a04cc34686a5216a093607090812132099494d86c6846702ec0f286e301220064b4284cf01fa07d48bd898321de091451286bd2b2a0a7434696752af2083c1a1848f08aa1ce49548a830a2e1bd4b7f40fd83fe0754541886701fa) (q (ReplayFast.packedGroup 6 0x4b740cd8375035607dc0fd80e901e2024496d83750c3e033c92694a70aca1d8c221854500c6032a074c0c1014e1a0c048800f056e12ac04492db25ba066c1ba81ab03f603a4078d45b03dd03a647e80c1014e1a0c37180910caa003c15b84ab01124b6c96e819b06ea07dc0d580af03f6187426781ef06060c5c189806305b2476c09986d2814f024432a800f056e12ac04492db25ba066c05784cf0356030430e869d0842529c27d84ff2d0a09a40fb8565163a1b4416380a681af1b04b2391da8183003c255808925b6024402882b725ba133c32a8a1f0d361084371816524be2ef40b6824b040e45fc0cd9447034501fe03484650ad6455427c924c80c710e403192da804b17b4a534019960642d2007c019029a009400c80690122012c007861d0c3e5a1423291550a7a49342c8946080bf04f4034804b010e455411481212ab5009600c8091001e017c01280190122003c30e968500fe1b8c34386850d0607ec0bb8ac1264e41ec1bc84570226146c07085c080ff00942678019012219541ee81fb0c5a556c9724025804a0064048800f00bf08e4972402580320244007861d2d0a195402f80250dc61a143418177018201fc2cd8be106ea1c4c90a40c1a9e64b9203fc5ab0d4a4c9c8fb402580be0094048800f099e066403f80c10d1e16fc8e494f3084220c485a40c1899e195431a81ee80ff00640a08091001e01fc3c194a70096178a03fc0190282133c03480910096003c40d881f0f76529c06493ed0201017e00c809100be003a012c0190122003c30e807f0dc61a1c342868305c61d34048862d099e0b8ca56831f2d0a05dc371865f028200942d592db08ca0dd4a5b86bd075901fe0078019012201fca5682e3012218b42678655063e0fa40a081fe80ff024402fc23525c90066048800f0c3a5a1403f868500be05dc0df8a8300323fbc37180d701225a1430e868502ee1a0c34380bb03ea01bc247806105ae1bf41af8457219247dcb7f401980be003c03f86850122187400c8303045e090418b80bb011601bc060848e8033017c007807f0d0602ec00c80fc80bf01fc371805f001e1a1c04881fb22f603a2077c163004503a605d81fd03b6058ca05405f801e01fc02f86830d0a1a1c3718091099e02ec0cc806f24fe123c03083750d7a1b04b3a84530aa6151498582f50197166c8fb86a4804701540818023281623f48bf82430042082a02fc00f00fe1a143718091099e195405d808b00de123c03080cb0056032406281cd0ec6017c17a853701d203bc985825880bf0244007807f0d0a02ec24780cb2d0a18740bb83750d061a1c371816314ee53cc02f8630819702ec037808b00aa10e4b8e940b01e219a203fc07f03f6032a0e9c3230c5105ce2a4812282d318a41b88322826711242b440eb86e218a2065c17300fe05ec26786550122003c30e861f0c125a1405d808b00de49fc16a80eb037e4aa4279813328b610e4065816906921c443b586c92cea115483d81d30c52174c2fa860304c9074e2a685d3064504ce00780bb0116133c04896850caa03ac30e807f037e4aa42798177027201bc93f81ed02e6187c304907b071a04cc0b48be12b9a5c142da861282670e3495482d52ba2074c1f88d8902c64c2c4e98347026639341b690b481d702ec037808b00fe003c048821901d610e210cc655099e02ec03f81990c6a05cc04581f7001e05e40f7c59b20f505e60488055099e195430e96850d1e13cc2a18421039a175c080417380fe07ec03f80912d0a003c30e84cf0caa187c34981770c6a06fc348823f047a08b405d808b00de49fc247806100620b1c0e68763103605cc32385b5087d05ce8fb86a882c7005caa5412b94ee0cfc06c407f82f20244007861d0176022c03781ef02c601fca2d8303164e10e418b811b01a213f42b2407f83de024400781790176058c5418655099e18d4045861d2d0a05cc0fe807f0d1e13cc2a18197084204ac0d1407f81221874a9a845700fe4324ba8867880ff07d487782d500de133c4a48b932186151422986c900fd05ce0f78091001e05e405d81630caa133c31a843682c7022c26786550c3a5a1495481d52a6613cca5a817317c2058c00b802b0442516c7f782188443090c1a3833f0433461440b90b483df195405d8139012201bc0bc84cf00aa198c0a2831705ea587c07d80ff0dee18d40648243067e194a0bcc655099e0244b42800f0c3a1a4c32f829d02ee18d4348823f047a08b405d808b00de04e424780610062140c2c5876302f2046c0689155062e11540f7874d081219d20f7ca83103601fc30f8f472022444c83490de82f302ec32a84cf001e1a4c2478091045a022c11f806f0062140cb42861d0c3e0a740bb80610b161d8c36880ab0d9a5e6c09c86350d2208f411a8663028a0ccc28393ed0696101c83d81ef057a11040bc865d00fe39cc37d8f7683df0dcc0bcc6510cf105de046847282db2cbcac0855311f905963458689081e09120b1c3810eca0d74bcd831e82672cbc065c81f102a07bc5f095431725003e007814d001e006605d80f103e243bc16a813e801f006426780910caa003c3b680cb02f606fc0fd808d02c604cc3458689090e4854210856d02da5d2419287a7048a2b5c39285550daa133c05d83d10d7a59d422a907b02ca42d41268177213242049ed8fe082ef) (ReplayFast.packedGroup 6 0xad4b0940a78d0a120426786552f365c14368926f1551008e26794c68037024400796730046024400782b5003650ac2678655019e1a7c3c583a91eaa029c12240cf8122003c01182b5003650acb4284cf0caa1874ba880cf0f1607a434183a91eaa0f7409582432f361b3438686d7004e04c424784fb027e1592067c091001e006c01182b5272602ec26783ff080607d487786bd2616151435f40a7867e040a011c01b01ae024400782b52856133c32a80230d361a7c3ce878b004a033c07540238122003c15a801b2856035c05386090c3e03c407e878b03d2162c28182b301b20be40d6802281fb003c04896730122003c15a801b01ae029c078942b0c3e182405d80d905f20eec3b4811306cd03c600d80eb8caa4854247828a81af024400782b52d0a195404692db0b0e162495494a70b41029e048800f056a006ca1584cf0caa029c34d869f0f3a1e2c01280d725b6033e2c584ff2b02033c8bf8245127e0ed422992dd0d7a02ec0f890ee81af005401383c5048e29dc9c840a78122003c15a801b0caa187c05380d70f1607a4341823b294e4b6c28186cb01d601bc09c843906ce0ee4078917d02f103c6159817b01e23d0484c8fe125364202078d0a50d563f9c286908681d702440f482b30175035e00d8091001e0ad4a15939301e24b6c30e80fd01ae03ac29b874d07760c4c3b4836681fb04cc04840a78122003c15a801b285603f43c58683294e08ec96d84ff09f6115405391c10ac503f6048800f056a03f417c81ad078503f600d8091001e0ad4a15939301220ad4078845501fa04ceb3980ba81fb133c037967528b21af408d927f08720f0a078c015004e0fe443140d981e20362053c4550ac1006e048800f056a133c32a80a70f161a3c344879700360ea47aa82452f360cfc142401b801e029c3cb86890956195400d866d2721009629b8a9f0489006e00780a70f3a133c32a86890f160244b4284ab0e1a1b443478481056a006c0818245255e24fc1da853d089a14142ad81ff015602ea00dc0a70d1e024400782b505e2133c32a86892f3610f48bf879715b61e743c596850956009438686cd0da2128c1b4865f017602ac0ff817b033a03f429e83450aca115428385e70d56006c52290d481fb170c0b480f101fa44b41c186ab0cd6435207ecde91cb655746cd40f186e24442077c0ef0dc205f4363900081df04cc2f585e910ee2dcc35c40a7804a12042428091001e0ad4b4284cf014e1a1407882fb05e203bc1ca83a702ca1b0435d83e1028e1afc9758227046e03f401841658caa029c048800f01e203bc1ca82f105f61a142558481056a5a1426781030ed64abc49f870d03fa02ec0fa90ef02e64c2a077c0a70dc603c4007809105e20bec3428025056a5a1426780ef0d821aec4d183bf028e08dc53b82850d7e09740ce811a828f133c49f919b08a6151429e831f0f8e1c32077c0a70dc603c429b80ee82673c8479a817d1f91044e1f291c2822307dc0a340f1814e1a143718091001e0ad42678655048a03c419f8103134625e2081ca77153a0a1489e825f0da503c60078091056a029c3718685048a05b404882b50776268c077d0b501d7179c36f40a7804a12042428091001e0ad4b4284cf0caa1a6430e80a705e208bc12080eb072a0e9c1ee81fd25d600c407780f11eaa5d4438483270aca03f608d81f502e903be32a979b0ed60fcc18f40eb8122003c15a8699014e090411782f10c12195401284a30956120424280eb01de03c63dd87c1294e4bac01880cd0a021442077c655001e024415a84810956128c01286990c12029c178822f048203acb4289a30a6e0efc0ce866d090a4bac3e780310e12046c19380d102221592075c4cf2f361b4440d8537230a032c0bd8f21077e18a41f1831f296a17cc43b8ec50796414a06cc1d30be63c8443b8f35256e3f22053c091001e0ad434c8609099e195401284a30956029c0958a7701b20f0c1dd834702f6032c40f89a28197205c07540a78122003c15a81630caa029c1ff8403080a032c4d1896c8197133cbcd86cd063e4bac0658441027e07d409140cb899e018a053c091001e0ad40b186990c3a1204b4283bb014e032caed881b103e0a348df40cb8946029c22a800f01220ad41e1817b07761a6430e8609099e195401284ab13465e6c36881d3230a1d3415a83bb07c604fc4d1845507861a643048369041a0c841a5855902f6074c065854d0c1d032e0f680c0814f003c04882b5078606741dd80a72276206a053c8fd001e024415a83c3033a05ec1dd84ab004a1a6430e8609099e195425189a30da20f8c06580a70e9a03ae8c28168819749343848366814f0c8415a83bb07c6268c1e186990c120da4106865f027e032c0bd81ed014d03a673f8e7d0fba3902065c1ed01d638fc2e8872305d6229c44e80c10d5e3644158860b1de6117407940c18ba238fc39182eb1412231c45491c70d9e0304a6f8636818335449cb8c50814f09b40e983771cba1fd438a8e6080c74bac996831e804b003c0d68091001e0be415a806307820f0c1ed80250d0a17ecb3f8a9d067e4bea012c02500c7003c04882f9056a133c34785a8804b133c32a800f01220be415a83c3025603ba007c00f016a003c255808925b6024406080630b020092031c0c1014e1a0c3718091001e0adc255808925b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c06c40658092003c03284ab25ba0adca5c869d03f6066c34c87670c3a0064033d1852169006600c907a80cb012403380bb019a01ec4c1800f251601a4032958903f607f4053833f203e077418d94b7089a44bc300870b0e061a5ca0084810a62031c09c90b4819b031405d800f0092019ca758699130645c4155408181ba08ca032c5372ea21c0c30e869900f6032c4c1917b0c72514c03240678092003c03382dd01760334053827d04fe08c403d800f0196012c94580690cbe021404094b7225e180438587030e0e1a5c3e58485044a033ca30853101da46d41b283ac819b019c062c0c50175032e062807b014e2a7c2328703225e52da062c04b046a0182060c7d10f960c4c380874c81230244956407b88fa5ac2033c00f29d61a6430b80bb014e44bc155406588a6154c8bb4049856a1a6430b804916de06d403d9624809359cc05d80c107fe07f4024955b00ce019485a4067818a135a032c0c107fe0ad4b3980cb01760124aad804b0d3208a403282390c3a5d4430f83ff001e562434c81fb07820d9c384924d01dd01260608403056a59cc06580bb07fe019c00795890d321874ba888730c3e1824a9a865f009207d40fd82dd23360c7c06694b5249a0364077c65f0cf204440778e6b07424262060c2b52ce6032c05d86990c3a187c304800f01822a7c11c83bb07860f9c0d691850cbe0362060c2b52ce6032c05d800f0d32187430f86090cbe030418d83130e9a012406c91850f961b14384854b249a132a024c1ad0091030615a9673019602ec34c861f0c12003c32f87d1018246140a6846f01b303641d0862881830ad4b3980bb00961a6430e861f0c120da4106865f029a1d3419e846f064253341e1802102f606740438aef08aa156409883a10c52179c06040cbace60ad4a9a80cb094e5cca065c0cb07fe100c97582b529d602ec23280cf22ee098c07e40cb856a1a6430b94eb001e032c18c863902460aac53b40cb856a1a6430e86170c3e1824a75800f0fa2048c8978a9f04720f0c0bd81ad0556032a091c0a701750336066813f024503760cc80dc8037005c00d4149829212ea0f4c57d06b5077619f85f083b7185c17f41d3811a112a0e6c4c10b79068e25391e082f3129c969417784224a520b9c65f235505b6206924682d343d481f8bdd1f45047608e81ea8287158ca558143020105960fb82128297063c426414783f64b7209ec14d131615aa07ec1fd01f90446088817d1ff9039607285c31ca61fa471941398ca219ca099d45b067a0504a0241238a7e048a098c48d1ebe3d6c7ae8f0704023ca2095d08d0bd24242089c14d0ad1035e089830101ad048679f83c7211d044e180940a82233d7478b81811e51043e2cd96652179040e8468f3f08ee423a07ec04b280a021c19b91bc81e30a9479f40eb8ec61c3427f84fb0acd036687c8f63219a4adc7ff401b8a02006a06bc171150503467b090f721f6432c8b690bc801f003c23a40918ab22b5a013c455255a590200dc1210a95006629b97510b35003e267801b0122003c25396850caa0064068879b0f124784885870d004e01a402584a703f607f42d7963709f2295c226808504921a4412140d1801e129c04880192d0a19ba00cc01b001e00643cd80912d0a1e240688795009646944c594608033006c00c86e308ca577a00cc0d10036003c253865501ae1a5c24a8069099e1194a5b91550b5a1aec2a7801881af024430e80d10036133c034804b029a51849f6847a81a3024400d84cf00d2003c25386552d0a478490a857d0af6529c34f84c7014e089404291552aae046a02fc3dd0dad006e00784a70122006c06c83130636035c15b84c72d0a017c382879b2aae54e4068811081b3003c00d809101ae131c32a82b7094e5a14267805f0f36147c34b95572a72036497580bb24fe044435e811b0d7d03663a482f70e71017e04884a72d0a017a06bc091001e19542539685099e1a7c8f0808b0515017e885848f0175006e00780910c3a129cb42910b253e123c0d980ba801f006c9938091001e006c02f82b52df2133c06b827f01b20ffc06740d98122003c02f83510e2e024402f800f06a242d400d8091001e0ad402f84cf00d2035c06c9685010a52dc8aa80eb0f3a1e2ca8840eb8d321aec36f40d98036024406b827f0162003c15a80b500be0d44945853723ba0f0c0ce853481af024400d80a780960186034846523a1017e048800f099e006c030805f0122133c1ff80a704fa033e2328062814f0ffc048804b08ca01fe03488fd027a021a02fc091001e0ad402f942b0036187426780610e9a01a4025928b056a5a14232814d28c201fc8aa82f9035a0c3c0964061809609fc9ce827f05e2100c0a5834a80bf024400d800f00be01a43478481099e195423288fd00c6455429e94a70f8e043a02fc01b01220c4c18a848508ca017a00dc01b0122003c15a96850caa029c030869b0d3e1e743c5870d099e151c2c085db242a176400e859280c3003c0489673014e006c04880610175029e255801b0902029c05d926f0d8259aa053c091001e029c255801b09020ad4b4284cf0d321e743c5870d0a8e176c0f080ba814f0244007801b0902133c05387c90f8a529c2a395810bb6077418f8403001e024400d80a70f921f14a5385472b02133c24085db03ba0c7c17893e30d1e) (ReplayFast.packedGroup 6 0x42047c78019081a417402380cb016a0364767907b00b63e3c25f8869053e081432783d90152225c0e081c7104a02f481240cb881a42642b78f8f097e02d4767805b10d2029432788ec818f01243ea801920ba3d047c780852e7e4202042c049001e4282024c7d5001e00640248085018e02d406c90c3215e41847c980d71da5031e00787d50032012404290af0db6179c84290611f2612d427288f3016a3b4c22e805b24c209ba042c7d50032012404280d9016a031c3d886db0bd212ac007907b01963e2c7c48ea708ba137c478889529d203347c140cb8faa00640248085018e036483d80b50db612cc2f484e511de453c06592771d8d03660d984ab0f420ae4b4a4085818e021406c8f8a81bb054ca5140cb8c9e0b342af83d8810b1f5400c8049018e032c36d84b30bd213944788895010a0f6483d40d780b60cd2042c7b10db617a425587d5001e0ae404240cba0be416420680dc818f01243ea8019001e032c05a85e921163e648338ed926b607040e380c71f8640ba065c0490faa0064007908b1f32419c05a80ca80931f5400c8049001e447c84290611f265cfc7a240c585ce0624bcb884710b6210c8a6914f1096221c02380bf01c6039c085841d043a1cac10191d88093003c02490b3094e031478287b10db612cc2f487d509ca23bc47393e71e46033673f8a6127c90316066800f009242cc3d886db096617a40628f8b09ca23c442282a12875031601f86db094e1f5406240cd801e1f5400c804921661ec436d85e9094e1f5482c8f371f120104062c0c527b103260bc85072c4901263ea8019001e012406490af20c23e4c02386db0bce035c7a240c98faa006402480c9019a036636d840d01b23e42066c0cd0092011c3ea801901921b6c2f4840d01ae3d0c06ec6db01b3193c0dc40d785424f62068c6c51cfd03363ea80190092032436d85e9017612cc82f8f370ade0104a8993f5000606147e5905b236a406a064c00f20ce3e64064800f01963dec00190a9212e46d4297902e819742a40618ed88193003c7bd85e9215214e47f540c7896617a4206845d00b651541a08fea80934214024800f21161b6c87184e511ee24f400789450c9e1ad2062c29d010b52e473f40818ee6052a03ec5eb0a150196261914f275e57da013c3531fcd006685a80272ce6006496e819b0956465400781b3149e07b40fb81ab03f60adc530820d014e1c94a2d92cd0c3e49342f3907b03e605ac09a87e706fe37ea013d0b50176009c03e8065010a09e2032c02700fa06bc05d804b028258dc00c879b0f421e24007806513064b3ca53870d2afa012c030863c80cb009c06280190f362a7c29b806480fb006401387a10f1202ec0078a610102031c042807d014e0e640fd81f5203e54f44c7831b009604f4b8c9524818f009c00c879b0f421e2425380bb0096003c06381fb1306295c1cf81db22160a4a063c02701020316007801914c2029e72985c3014e1fec3f48e8c814f170c7298e4f0fc2392a048c0c72139020600c87a128b62b6c032c0bb00321e6c025800f23ba0c541438061073e13640ed910b034613cc3408024804f02ec00c800f004e0e640fd81f503fa02043bd819701220abc1cc8a610eba019406380e10ca233b2048c1fd03f61e743c582f904ee11bc26b80ff0c3e185c04280c9025a2b7a040c02703fa006405d8081149e065c0488085255a273c2b5409194ae065c0078a61131e012c32f83fb00c213640488245053a029a040c027003207f405d879d080647740408085255a15ac1e7811281030ad4013801914ae091405d878b010102463478421239101ee8da8534804f02ec00c807b0bce003c53085c30e4a1e9c3ae804b001e2b6c0488061050e136401384f3053a009203dc5e7001e0064530807b0b8502061fd804b001e182430b808121260184232912f09da57ca040c0030ba901ee00c878b0f3a0ad405d804b001e2b6c0488025294e0a1c03084d909e6161c29a40679cb238c43f38e5e80cb07d40fd81750a3632f42db87f70fca341a024c5eb0bd2435a013d07b0aba000c847907f1e7e45b48484019804e5afc01384a70032098425384930afa15eca538696803342d4013800f0032461451c87cb0e121c04383842909b2129c007918529725b6406286968033009c2538049001e019426c8019245e129c30b861d046a19fc88582c30825006625386990d3a1874033801880cb003c0138065019602ea032c4a729d61a64a9a869d0c2e187424b865900c9019e32c83a50ecd019629b8a9f0852058c4c592b0804f009c0a3802700ca01240fa81fb03fa019c0079589216a19cc040813880cf02ec1a185372ea21024382861d0e5242d418d83db0a96158c042807b01ae179ca0b402780ca0124007806709564b7405a82b729721a740cd80270d3219641b2861f0c3a11b400c80e52169031e36d90b280cf019c0328049001e0334b6c80c70c3e15c2063c0bb053a197c06340cd8176019432f80cd230a440c1d09110819b019c05d829d00ca012432f8091018f42d4053c07b01a20e842ae407ba17e000c85e406780ca012405d800f0d32187430b861f00ce1f4493e83ed062601ec18185ef0a6901ee32f859b021e0e8485f406780ca012403386990c3a1d340a7869929e614dc0b1861f0c12197c05d804b0486008404385590202)) (q (ReplayFast.packedGroup 6 0x72422e94550076419481688f128d6014446981252512523caf18fe88013002485840e18006014c5639092819301a41b74009801242d485580c901c103967ca90b3246e418a064c053213a032409e8ac72149032623a845f28da0224252889f0a46032484e85e50ade039407680972165039684e84750c76117ca368089094a227c29180c90a2a141c30485e50b1a0394085907b0362178414e917921664914086d5fd234d042e3ba832d1212453c10a40e588be51b42918515113e18242d1829d22f242cc92284cf11fa463c0e540e181ca42ac85a8009021a421c23a909d104e042c852840503620382085c10b20f612cc76a811309c223c447788d3229e523c28390a511d60852089c40d02263e54852805b024642cc32481cd16bd044e3029062821b42ac0729087213a042c206856f09663bbc99488f08217117476a40eb8006416a072c0b50011038e0d581450a4a042a070c0eb2869025e36c8134801311d40048097216a03840728f4681c350d407080e327da01bc05d40e588ea0024855909d012e044c02b845f214a42d420280bb01ca554c0a9405788be06b498a8057028a04342928ba708fa10c42b5801f244a45da089d0b50012025c20290ab213a044c852856f0bca052c8434113896606b40a281ff2d1a02ec0ea8ecd2106408401a856f0bca25a40c2815b2a2627b44214009a156427404b90b500123d1a00dc0031e7d002600480e301c250d409e806927d9002608980b10036002409e40e785524f62004c461080a039caa981531f2200248544153896615bc2f286b7026a3faa00dc01b021a036200dc1ad0035051e1cb9022803705042348525173a283400d85628227051c0588112828f000c20284b3028e053c8418fdd0bca1adc647846501cd053e852856f0bca052e9fa8fe6828f41fc84781030a1a3f7a089c07b0279038e23e848929ad025e85a90ab012e044c071909d210e04f4250851d08be13a40f491f5017659d42fe922502ca0ec209ec0032125044e2b980e381c6427204bc097216a42ac84e8f47104e5a3483d811302633e54098902a8227000c849819f055241ec8da8fe7031204f40258112827b106c16296ad0c4e324a04bd0ab012e038e83d90a51e8e0aa42b785e501c504e6001907b211e04843ba8222812f209c206907b21323d047c7856f031e010415484c1012e4cc4421413597324ff203fd55b00fd04c6a378843281904b601d9738824706cc028977b0952022426783b10e161c0c104865b0c66181c8d381a9047a0c7436596712e3503ae07087990952576c29095df103628bc0754115829a067c8cc95bf13965a942ab4113821e018206bc50701ad043e13e819f0afe52d4aad8b9303ae272a085c5e126820cea076c45f28da227c39985150112129430c80ec81cf01a48aa89af0a7a039a06cc52501b10406a2c95af21dd03f60c6816681df1dd40c6822280c7133c22f93150a4a051447e84830ad625343a5806281db1c34267918f0f76108402f881a81d749f41de40e78f0e577a072d5df28b2525429e878681c7063ca54828e81c31e641eb40dd8e0a189206cc46901a227f2064c4d100de5164b3a93ed0aa217f4064821281af06240ab40d1809a2b4c218847d244a2f42043c1150322021a00dc02b0035033627491732ce9032e2968519095d032621088150ec203ac20940bda13a00e600785e9017a00e43d890b2818f116c98c82e48183000c79f963f20b502f6007809080731f5401c40a9854a0572050c03b08ba52c2023c4d100de1ec425985e911de011c2e788e7058e18bc87793fb08a500e673f958914c203042e940198072442401c8019015200e400c800f0142430c84290af019612d436d82a52a59028605081b5001e00e400c9085215e1b6c25a80cb00821e8422e80c927a1028601c9109003200e405080a9815e3dd2050c039210a028486190a3008202a436d84b500f9028601c90a3009212d400c8039017a028484280c720c20a84a9680cb81623b4a063c5eb00721adc1c48fe4817b00e484d8039003202bc7ba80490c9e012425a803921464214a6190288153003c85740a18072003c115403980724272023c4d100de1b6c2f484bf0f6223dc47785cf127a239c31786b508a611e429d403980921b6c00c87d5001e02a405e80470072129cb1d87d12db22984a7280b103be1a5c87786091de2028201cc0bd0072012400c80b10db6037476840398152012436d85e9097e1ec400c87d5001e00e405e845d09be23c446984250c1239fc3e896d914c253940ef970d0d3243bc14e8003010a3cfa05ec7d5003201243d885e90db6003c73f87d129ca077c877800320fd02a605e80a9018e006205ec0a9003202f40578f36817b02f405480490db600643ea800f015e3cf401d845d09be23c4469948f084a141c30480cb1e86129cb1d96d914c21a5a065c6db09be23c4485907b293a58a478892b32e1102f60548019017a031e0579596817b006405780a91e6e006405780490db63cf401d845d09be23c446984250c120d547a1949d06ae3c42054c0a900921ec425f85e90db602f4ad98018817b00d4272951311e223dc42288e9012641ec1c883850ffd02a6831908700920ad402086db0bd212fc3d887d5001e544c0bd80d0810b11745054049801e42ca00cc0492136021406380490faa) (q (ReplayFast.packedGroup 6 0x1ec064804b00361bb406884a320f6013423483fb05ca10b430485070006423c79f8fdf0086416a068c07b0096006c067d2f90dd9032600d86ed017b02f405a8f40817b012c251804d08d20fec1729243085a41741c7860901ae3f8203dc04b2416006c03a800f00961b5405e80c9245201ec05a907b1506000c84a908f1e7e408c15480b18aea02c203dc0bd20f6426484f807b204a15d405a907b0096006c36a8f41055202c2064c01b00ea02f436a80b5019e41ec025801b0daa3d0484c909f213601ec154856f016102f60258469009a006c36a80b5248614944fe847d09022ccc9ab8807017a534c04181330292533c0bd80c9019f000c84a81392121032683d804b00361b547a09099213e0aa482380b080f702d4311403190ae5842016c04d00c209fc064854508d201ec2678bd10d7a1aec0a688fd172614f405a80692416033c160802d16662b4c2b5808304521884242880d0062166c1ae811a805b148c2a78303005a0bbc1f781ed1919033e106814d0a4a27f40a48b33101a07b4041823502de079205ec525248611a40a6804d0792050c0f6970481630254424916b109624e40ca8123051d012e058804a80ff429c84a94a3264e42b2025c04b016a3d1a025d087009602f400d8075213a000c84980cf00fe41c40a79410819f006c03a803f0dd90316af081e7013312d47cc404ba13a000c83d80bd0096010400d80750daa424c7ca8099054a17e4859800f00c24c9c858810f026242aa05ec01b00ea02f4067907b286a141c83180c50542003cb8f8ab4819f006c36a9063018a5e5c007884b21625c7c49c9782817b006c36a909d08ea02f401c80c59f2a418cb9f90b2817b41ec02080988073427409e801b007201d204ccf95214a12dc0c79513264e1794855407f894e1e5415a94d70afa15ec03ed4a72a3501ee025807e807f1014267804b08ca26bc0648061296e4f1429e85452ab61aec01f4039899e1194a5b86bb0d7a00e203ac6f3001e1bc201fc787005a1d1c386835907de07b41de8231077d00e6034846522aa151447e8b930a7a133c8bb89af0f0e00b43a3874b0e1a033c140835925ca0fbc1d181ed0779006e03a920b00ea006c01f84a3247a185430d928b016202d403d807d001e024499393bb007202642f38f4521461adc7f2407d803601ec03a803f094605dc03e4075807e006c03d9327003100fe00d807501620fec05a80752416427400d800f00f6024412a8f8d20b63cfc847803f0bd6069c9ec407d817a426a03ac01b001e01ec00c8075213a02d4058800320fe3e3484b8f3f096e1b6c020807d211e5414060d65920f501f600185eb0d6e01f4a898fdf20f606140a340758036003c03d807501a2000c36d909680eb006c03d80190162003c3ea807501a2000c83f8f8d212e416c25b80e7016a129ca828f3f20f613d40608455022a5a2c81180c51fbd039e001905b211e458c47880b5108a3cfc0d3943a81a3420405a8f41003641740588f8f001e5cfc850401ba16202d4079920b00f6427436e80f30162006c07593270bce03443b787711f223d0c83d83d31fc600f407340d1809a01843ea81211cfa2b6c06841218f5a39f2075c0030dba3cfc8478f8d0bd612dc35b84e51fbe23c41e9884502423a92068c469029a1f5413e85690ad6151429181130f461d64053401b816a03cc90580f300361184058807b213a1b740a693270bce03ac7a1814b1e8a1dbc27288f112160cb428380d10ad503ae36e80eb20be3e24830876f096e088c35b818505bd03ae156803f270e4f644228f912a2a3e4a00dd09d01d6427400d80b100f64274156803f00063e34128908e829712dc2598f0881e702d485881530296427403d86dd0faa26dc0a68f3d00ea12dc001907f264e421407984e511e223bc422914f297a024c9a2809500023f7412d92970545054e7a3909d0822010403d80030dba424c99390ab0bd2039a0a5d0871e8e209c84e807b00063e5402086dd20c6424c15693270dd24f6209ac18b0ede48b431f884908f257d208ac1d90229048e283859924022cca03dc07b213a000c99390928227100c1ff831e808b12f40224111aaf6463a03dc0b500f5042e9f2817c813312dc7d8407b801201ec85a804d08d258c428384a3248602c4905800f0132042c7a081038006040a085c00f09b2013423496310a0e0b9430d86150946490c22d920b0216000c2cf870d259e04443c1869d053a0254421847702d10266234814d009a58c4172861b0c2a116c1fd84a32d7201a499d8451296e153c245870d0f061a7404c881e8217003c26c84a324860b9430d861508b6167c38692cf0f061a7414e852a80f742d47a38009022611940a6807b094e1e5413c952b27ca02c430481230a0e144c28f92cf0d3a0a7455a90851fba3e2c4b1902080f7421c0858529016201ea091c795094e11942d6856b091212542bd8747296e17f4214410b801e42848408f412136103409a84050f2e207c40d87470e9649f4091810b1fc202c40ce864f1f1e49c48124135801e428484d84bf1e82103423290bf026a129c3ca827927ca3f8414490250aee02fc4554135a17e3d04020840d21424a1484c4123880a05349729071035a02c48da828114f607fa089c009213a424c32f83a082170ef41df82b5060903b676b909f0bca12cc14c90890186) (ReplayFast.packedGroup 6 0x21e25481b32352571439785790112134c20c81110931020e89588f080ff04b4184826680ef1b6425a845d16be23bc8a7941d00b604b4133939523aa042419882d1059e20ca03ac83f009f013c5da4067896e15d41ce816d10a21a9ca1c4063896e00ec22e840d0db22d7caa293d1014223c42ca8b232346576201cc56f1dde0194477402d80b612d422e84e3025a099c47888ef0662234c8a791d528720f5408482cf23ce2a8a00bced5002e421a013d14920b1005e0318067002e00b409e84db001e42c4b258f4709b6003c0b98ecb109624e45bd80bd20c6009c274402d827a005cb25801700ce04f425084e90072117c877967503da17f401693112a71019e48c806381c2005a02bc2cd2165005e00b90a480a7558c052404b896a1b6ca89403988be0332016c51d158e117c27484470c2a186c28e84a327124c6200bc0171da9009e3049782802f04f4843802d002e015c22f88fd292a5164b3a8b7b00a602bc26d8b7703aa070429e85450a66003c01c8027022607b402580090bd601fc676404b80ea1aec3a594d8804f009c489804b2155014e00b845f28b2151447e967516f6136c00790ef23861af4364813f00121f542f5807f00a6044c0338083014e03a403b8adb1ae5014e3ea805280af149422f88fd09b6003c268806f028a018c877927f03be03fc19980572c4d018e0a2852508be51642a2967516f6136c007930b0d7a002403185eb00fe143c029d07b0ee6014a041cc5100ff02f485840439e96011c7a240398b1a0d4ca7e4027ae1241ec422890b240a3d147918f490bca0c2a00bc0af002e010c5bd84db0cbe1bb4aa9858d00121f542f5876f00a6015c01c84d100de49fc0138cec80a716340904043802e2dec268806f2556136c32f86ed2aa6163400487d50bd61dbc01cce7d2e7a4f0c3818a4c802f005c8588b7b09a201bc045858d0072117c97a967528b24ab429e8043256a57f42c586390e021e2c3b4831527860c1493f80ad0779010e251865924da0bb201cc4d10116163483d845f25ea59d495681bf057601fc268806f21de02b40f88867191a516c12b8306802f42c45bd84d100de4aac2c6801700721b5422f967528b24ab49e1917304d6020c2a284b10e0e4fb492f83fd1726207200bc4a309a201bc95581d5033a5cf48b9826b2a9e05c400b845f085d00e67a390b3215600d425a85e52946544c35b8047031e021c7f390b520f628149518797053a010a016c0951f2a2464029803f012e136c007858d0072038c164907b005a0634401409789b6003c858406987365112016c775096e136c00780bd044600b48144053923200fc26d800f216202f402982c9215641ec3ba858d0446580c2c2405389b6003c85880bd00b6133c02984a50112117c034889f28da1ccc922918f234e074c319856d0a6642ac25b85e5294602d4477407b80f641ea04acf9512320254064803f018e136c3769029001242b485785750bd6025a063c4db0dda2b9c2dc80c7294600242f088f102f606c40d5890b097241ec1398fb88193025448c85a3007e0a7426d86ed018e136c85690af08160022063c4db0dda0a742dc80092166102c85840959232014c159907b018e40ac04a81872ed2080405f8086818f246402982b320f6168c15b807b80f642ca05ec4db0daa1b7400440b5a29e239c05285cb058e5562058d1491f95026625b8098812b00fc855408788aa4bdc7f3406187d2047201fc03f00c101fe9e186c300fd020e251890e80ff57f495a407b80b60cd4831406988be0fda030c45f099a250c2a09241002601cc8b88639085e1c1c24092130bb2078c3e695dd027e2f22026c5e50966210c42288e711e213dc080404b896617942e64043a636546a01fc45f11fa133c2a0924101aa18cc09f834d144500e6252808908be227ca3680dd0e664914086845f28da227c2528089248217b4b47400d8aea193ca74829f105a0034459402d854e0d8a00dc04b2416006c01c86ed00ea00b4025803f00c200fc00d80390dda427402580b500864a2c03d8ad6808700fc00d8075005a00e437687970096128c202804d00fe01a4230965b247a021c3438615008501fe01f801b00721bb484e804b016a0134234963100f7141c081406187f61e5c202804d08d20b9406396310d0e1ef440c854f074617740f683c2807f012c00d80cf0073006c03a802d007200fc23a4039807200b2021c061077644bc93e918b2be500b6025920b0096010c05a907b009a006c36a802d0dda128c945965b247a141c30480bd25ea0184993827100f63d0c78880fd1e8901ee03d821f20bd01ee0c78167215500b600d80750096010c007807b010602d483d86d5264e00b47a18f491e2203bc7a2402d88c223f403484cf22aa15145c9804d00c205345e886bb016a10d483d86d500fe41f4016407fa0f60b1414094b320ae1d2c2b588190a461db41778c8d02f602544258845127223c48cf807e81070504b5c806908c2455447e80b520f64c9c2a2852501b227f45c98b33005a203411a808320fa3d141c685e51e8501ee007804b0086118405a907b009a006c36a9099213e3d043ba82a9031e01ec7f0803d04f62e2c425884908f224e48b586772c9a169a03dd07b0096010c05a8f41031e003c84f82a90036118447e80690daa109c05890248087012c90580b520f6)))) (q (q (ReplayFast.packedGroup 6 0x544c021d3d101420a740c185070c12013a014c4db001e00b402e8007002e00ec22e8029009a42d436d949327a2028402388f10086141c3048fe5108a50ec9e69443053a05ec027d61920f5013603784d10116136c007805d007611743ca804d0a0e4fb4289851f27a22ee421486d50e0e1f4a026c4a70f2a4f9426d800f00ba1034a1a96d120f605ec0248f451e463c4405f87a88093117404b942f279900a626d800f005a017400380170076117420d81af123e00e485a80190db6524c9e880a1008e23c402185070c1240a442293cd287652240c1829d005100e60d784d10116129c3ca95ab2b76124c107850701964f442fe86d5251d00b60038017005a15e426d800f007611740d995c5015e56ac2838099216a02449e8402d800e15e425384db001e000c00b845d2a0a41ec01680391e963fac84b96d70312291428385ad0f1251c49bc96348073001c2bc84a70006005c22e803900923cfcb6b95c9216a23c4a494049896a541483d8579094e00ec22e80492c6a07048ea88512b923d1a024c4db001e3c14b6b82a5216a1b6c0624039896a001ca82907b0006005c22e84db1fb600e479f80f12dae5e24a96403989aa003cb3583eb05b609acabc402daa0a41ec2bc84a709b6003c22e8afb035e2c5c28395ab291e42d446a88f329263d2c81781831489003601d845d288a02fc0e388512ed258244274007a14a003400380170076117420d84db005a209c055804d017a138c05088f111e61844469883f007207e4024403988ba10cc02d804f0071013600b841b09b603b48564039807200ec22e90291dde030c0fc403980b6106c055845d039242b405e81c2805b003400380170076117426d800f00ba02bc016804900b6013401c819b25ba018c94488d111b623548a7884111e64754a1c92e1281e3bbc58540639fca030c7e5403980ba103481790291f7200e437f404d80b6017422e81c9215e3f94944850d283205b446886a712ed01267c981a11efd00b626d800f002e11741278151053a00b402d80491dde01a447888ef11e6234c03a930f205d0126857826f20c100b67c982171f3100360038017001a00b409e80030b7200ec22e85412b02035421984b700b6012485a85eb28aa51ac9ad88f111de23cc08488d3229e20fc21184252872503c283971f04a60f541989377013604fc2b285371be5012625b803b08ba10349a99257038215b48ea8851229e234c45a88ef2162109433084e2805b136c4138003005a42547c68063212d00b626d8827013200ec22e95d7005a012457393d10a1a02947f440498a82136c4138099007611740d5814515ce138c9e888ef0a0e453c07f856523aa14dc0e085dd101207fa016c4db104e106c206829910720b847c1400d801a136c024400d89b6003c00b845d000e02bc04c80030b7200ec0168f8d00b600347ef92890a1a234446d93d1229e21048ea943925c20b4416786a70252049c188888102da073a006c4db001e026412781b7162e416c83d800d204500b626d800f002e117400380af013200ecaeb8f9500b600b4255902b1fce1be4286818120f64f4415c8066805b136c007824f036e01ea003c01709b6001c026806b1e865a3485a80170836136c00780191e961b5422e8b5b1e8a000c0168f3f008e3c12035c4db000e42d402685e7002e00ec22e8081214612cc042945511e2234c212806b09b642d42f390a309665154479883f11de453c0428003211e117420d800f003242a436a8047012a3e42040c4db000e42d402685e7002e106c04080ab28aa029c04140ab89b612dc25980f6814f00ec22e841b081a136c042945511e223bc479884511a6453c41f93cd084a165c45a86670532025693093d68103005c26d8007216a013420d800f00db1bc400c406b904e429c8d18f90809b3d1c8528007216a005c26d968d09b6003c05d801708ba4a6c001803b009a3f7c7f595d70101013600b803b03c2013483d84d50006117458b814500d606b4bc9811307fe100c036826b010255e484b40818bd6000c25a94930db6012c47b8185127a2214811404d8bd6000c040818f0ada012c9099096800f3d1c8528919000e02540019093002e117494d8fe7080a005c0a281ad03fe07540558295279a01348554095802e029c00384db001e117404a8f431e96085c7a24095a0f6005c00390a508ba063c9e6884511e218aa02ec4b5096642ba003c9190006136c05381e1000e1e5c84984d5001e1504b3592132af21774240826b144a0252003c91903c2135400184db014e003c056800700ba423a056c1e109aa000c26d800f1e7e017603785412cd6177422987c31781001e83d891903c2000c26d80a7001e005c22e929b031e291496885070c12001c25a8119212e05142a0966b24262d9c2ee85650b060e2c02e4007802e41ec0c793cd108a23c422e92d10c122914284871f0a0e210c94d80a70b72246404f800309b6003c20684e328aa1b542c788b10c8217dc02e90971fbe19343258835122a217c43e8007162e408a003c18f279a210c8a6800680bb078426a806f0a8259ac90985dd08a612043e1826b0d2e04fc58e8564800f02b4003805d27ee49a41a781d0815b15d49e6884711aa20fc421914d08ba3ab4a1e827502bd029e00b84db2d1902967f18f7f00c63faa04bc45d02a902568b886c30d2d) (q (ReplayFast.packedGroup 6 0x210cae9803b00b6127cb6191e908aa4a6c9688a4500f2182428380df0d2e1db487b800f093e0174b61845523d20124a8296d705d243241c99042803300240108037001e127c02e96c323d2115405b8083001e017405b849f23d2195403a8f61001e127c02e96c308aa00ec00c803110760a6c7be402180423f9a040c091001d008601b808b0012003c24f805d0042018c8f48455253643dc00784c900ba195443880811086234406d93cc8043003c24f84c900ba1954036960b004243ec8a5904081170024045800e81073d8400784c900ba195443888d12b25020600784c900ba195404a4037806e0024040800f093e132402e86550172018c8f484551d6a019ea018871053a234416980668103002400780b9016e3a4203bc46b291500de004800f093e132402e8655006e0124b6180b908aa01dc0be929b279a210c438808108c63b9a040c00f093e0174b618455099219549e6884310e2291428380b92dae003c24f805d23d20ba477640778106003a01bc009006e01dc00780b900c6115494d8ed080ef003c24f84c900ba1954a45806d08aa02e40be93cd108621c42318ee917ba3b0201bc40d0012003c264805d0caa00dc007849f0992017432a80b9016e47a40318e9d1d3611540e24037893e01b405c80b71d263a7c05f81c72c16130474d942901460ecc428817f1d2e2dbc15a82911d290086007849f0992017432a948b00da11540be88712d7500260049086803b432c86c887102b1002600490b08033134c22c807680133f9c0048037010e134c00c92b72536025c30496ad08aa424c2a0948111fa0354009802100e20c7c09f83450ad20cf41244019801200dc0148087003200748524019879a429477d90928013022c01b800901021504ac095d701aa026494488d722d614340168575030249542d381c10ede4d4c00c4099abae15042c68455290200b409f92eb0aea06042b18569068a24b43a5833d0032514c3b796ad089d020604380370012005c26980968013011c0408008812f116494488d111ba29fc29984bd00b6103432493f8806f3f9c01b90aa812b574c0974037806e023433290a4806f3f9c0148087011a00dc8a590aa806f00dc8154091816e3c7a046c029011702dc7a34037893a132404693e526de01b42108036810f022476a4081895206cc04381bd0101022605c801a803b118ca40801d093a582ca3885790829021605b8e98810702e405b8ea080bf0cac02f4081811212a420c407f8026007c21592ea80f719241548b8680ef523424995d280eb127420c40318dce13243df803080df10348d0406b93a20a74035406d811a15fc209406b8c12019a029c49d2991001e24e84c9000d00c608296df0926238c01885de800b5cfc82f400189860b3473782a9000a00040294069830602a2033d15f001d018e256800e80930124243405d8dca003a028d021009f59e4026c843229e49e2025cecb245a3aba024c49f001d000e001910e808f000c88240438006434a01cc0031fc100b600190248053000c84e40198006444200bc00321e100360018ece80133da4001c00309b6006a003c57f034a105a001ced5002e106c00680030156002485a84db104e001c22e80290366006405e80a109c6184447888ef1646453c016805b025a099c8ea939504a60c22016cf8900a2532cbbd907b053a230200cc1b3095200ec22e841b09b60a6485685e928924d6c47881c711a640b49ea84228007001c2bc800309a600a404484a92b8a17b401b84128007001c2bc8009216a136c00b800d104e00ec22e8099000619f49e884e30a0e23c4ae2884500324f340bd85b1242626eca3840098faa136c00b800d000e00ec22e841b005206cc01680ab00121b549e880a10a0e18249d9936d0b621e4488580392e3e04f4319957d2d5a419201cc4db0dd900b625484db104e00ec22e95c5175a141c043809915ce4f42014c4db002e0034b46400389b6209c00190951f1a01dc84b401989b6209c7a58f4900ee3c12006c4db002e00b4006800f00510036003800d0032136c00b800f005a01743ca84db001e00ec22e81b325ba16c4283948f27a2236436a882d07560a7407240298836013200cc0af001b00b400380170052136c007805d08ba106c2068043001a42d400c86d509c623bc8a780391e223c1402d812d23aa50e41a0825300fd00e622e86d509c623cc41f88ef229e23c442280a10c1200ec9e8850709b6003c9e680c502f60a74a44961b20f60a84a2193d71efd003602184db001e0174253879527ca00e47a28f111e0a00347914039807205ec024404389b6003c02e845d0836034cb7090b500321b5427188ef229e010c7a28f05288a0dec8ea404388ba138c479883f11de453c47888450142182401d93d10a0e129c26d800f018a4f3414e81bb20f60a840c1936f27ae3e0a014c02d0006001c00b80291e7e136c0078003212e017401d845d00863f7c02390b502561b6c02593d102f605f4283809c8087136c0078003212e017401d845d035e247c8118039216a04ac36d804b0086021201cc03b08ba1e5404b85b10daa573a014c4db001e00b402e8007002e106c0148f4b00723fac023804d80da42d2023c4a70f2a042c0244039805a136c0078029215e3d2c02e8007002e00ec22e841b035e247c01c902f216a00642f486d5010a) (ReplayFast.packedGroup 6 0x248808b172152005481740098006022400e8000800b39d480b4001802e000400580231cea001400d8ed5002e42b4844902d239a00248534023800a004480a80218002005a002c00b1daa005c00880051cea5d840584005a156002c01080230056005c01780c1239a0e24002402f9daa002400b402b80223f9a013c03500b6004441e88512d45008e01180c1002d008e00d8ed5002e00447dc902902c2002481340218036408476a8017098600841668ab080430044583802107123fd2010ced5004e005a00dc01b0042430c0c1800b1daa005c26180111fca39d484293cd1086453c93b40219daa006ca228851112a21b40e3806920f5006e76a8017009a3b5401a96790022006c7f18ed5006a59e400d802310a2234c00580211cea4362010c1451daa3b2c010829d2b46135c283802b026e041a011d4452145008676a97271d95006e0058011036a006cb5e9633004240543d0966d056a57bc289857d00f9008676a805b002e00443218fe500de3f7200dced5002e023c00d81612d8d006e00880b08033004401c40098986193c0049278802b00d4b3c8847107e210c8a78011097a1f6c77b9584802300440144003800e000a008c017098600440038087214a1914421914f00ae449a008c019004600540089086802b43b42bc849d0a3a5af4a1f91eb2606005439685ff0921004600c8007002212748f480232c6a4904a38802103c62864aee40118036001c0439093097a11640178117002100be22c8efa8047006c8554021ac6a51c42a081f11625006e010801b15e6421a010c01b002e008402980c08043005c24e801b26de144c283857f033e52d49f285b9000e00640438a61216a1ec401086eb0cf613ac0364021893a522c8f49475079a103402d923b1cae398c72f88d10b76019200dc087229640aa00cc017010e115426180190022001c02b401988ce421a00bc0072165004601e912710ea214442288d32aee4f32007c0b91da9001e003802908ce018c85880070052006405c8467001e132424d84f1007e1b5405b8e7502e6023400b80211096210c49c80110c12451cbb8842f0a2a148c00a918f0bda49ac30386bb008a424a00cc00f011a00a4003849b0992119c27886d5016e018c05c802f1cea05cc15f80170032141c010801b006a00dc85a4021a70e012a00dc849216a45ac09a92df1d7100662c684672ee2006c8c981f7161e03d200bc029000e132405b8467001e018c0b9808d093613c436a8e75002e0064852401b88ce47acbb8856b0ac6004c06e87270e9a489418b84c50a9500660b98ecb109624e415f8af30a3a50fc30491930cee1db4adc85b1258e0d940fd8d94802f02e42338ed10a3a50fc8f586090066024c425893900231924338400f811a0aa4003802908ce39d401780b90992126c27886d5011a004400b91df0c12003a00bc2a900b247ac2838eb1026a42d2008c0070052119c8ef86092d7a023424d84c909e21b5405c82a91da2003e32491448013215c00840078012005c003957f0042008a003c00f002e133c0468009013e008c2318063000e00c402d80350076006487090db09e2130409d8481207648e400d81c1218a063c929403b801e437c01d808d006200d402d809f0012008c00b846300c6001c0079083027640e201dc0310012008c00b808d001e051400d93692d26210c8a790df142a07040c98361247100c601180b9001e3b32011c043001f002400b80232afe003c010c46300425a1c92085830a4e18cc38640258a820514b439241290215a4aee8527168e01fc3a582c10049008e004808d002e003c04f846300c6001c011808f0a69008e2318063028a06649b4801b00460c5c377905725de141c55a96ad2161006e0a29369099e118c0cc8023062e1bbc47e80b900fe100c17980ff05064fb41a5400f801e0234047801b2d19006602e90e6802f421c00c805d0daa0234004809f0062005c373800721fe010488190f7006f1dbc03d4017802e00c600c8029011a017485880b9006100668439093003202340318455001e132432a80668033421c0468089006e42c2003c521003a1274003925100321832003c145003a50b40034037a12600c676a845912aa228442296928017023c005402188c65204009801f028a15042b48a4924ae07b45ab401d835e1484482400780aa13240a281af2ce2148424e80072aae566417e936d2e1613bc3d2802b0dce017c03081fe803306b40a296710a422a2c8b494330a6e15ec2b2856b023e118c2a54011881a48ca004c0191fea002400780370116127c02e96c308aa47a400c84c90caa00740458009001e127c02e803723d25b0c22a80210032195483f8075099200c40088271119900de00c8009001e127c02e80b700c647a422a803700923fd401080190012003c24f84c900ba19548a5803b00da0072024c01921bd00ee00c9038806f00647ab40218012008400c800f093e0174b61846b1d99008600c8009001e008405c8eb280430064004800f093e132402e8655004202e403191e908aa3b7c01b887102b23b8201bc06d2c1601dc75f817d1dbe086c77140218032002400780b901090066004803700420064007849f0992017432a96c323d21154040803b2ba63ff201dc84311a201ac76540198012008401b8019009205f49e68847107e195400784c900ba))) (q (ReplayFast.packedGroup 3 0x3422a8279214a1724815400d800a00ac004800309861a8c02b802710ea4524b2c88d3024a418c186907a801702240008b17005500260078007800a006404480010596011c00880390112003401a8003000e013c016400781122c5c0004005804242c2001c0070006022477f40038012000c008800521d100260048011202e0224000800308c65204009801f248215040a296870ad2149c00589f50a6e1d3407d8a190889002e04480010006118ca408073248215040a2856922e25a1c283841b011e2cbc00591232666418a005c541028a15a4b43948100e201cc012945303c603e4acd8536801300447f580890002) (q (ReplayFast.packedGroup 1 0x2dc7a3800b000e00ac73a80890002001424f80032d16420a001c089000200ac58b800b000e00ac73a8009006a0144001400b8056001400184c30016) (ReplayFast.packedGroup 0 0x1016600a2000cf950052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38221 : (runProg 6 (evenMask 217) (s38221,get4 s38221 0) p38221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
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
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h72 h80 h85 h88 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6477 u24 24) u52 52) u88 88) u116 116)
  have u89 := (R (R (R (R Z6478 u24 24) u52 52) u88 88) u116 116)
  have u59 := (R (R (R (R Z6479 u24 24) u52 52) u88 88) u116 116)
  have u123 := (R (R (R (R Z6480 u24 24) u52 52) u88 88) u116 116)
  have u21 := (R (R (R (R (R Z7574 u24 24) u52 52) u85 85) u88 88) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3291,Z7266,(R u1 Z3 1)⟩,⟨Z830,Z4182,Z830,Z830⟩,⟨(R u80 Z1642 80),Z4925,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2525 121),Z5648,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 Z184 72),Z3465,(R (R Z7644 u24 24) u88 88),(R u72 Z184 72)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4348,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1891 101),Z5083,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,(R Z5850 u112 112),Z2788,Z2788⟩⟩,⟨⟨Z509,Z3719,(R (R Z7792 u52 52) u116 116),Z509⟩,⟨(R Z1355 u89 89),Z4504,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u121 Z2106 121),Z5188,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z678,Z4054,Z678,Z678⟩,⟨Z1512,Z4636,Z1512,Z1512⟩,⟨(R u101 Z2313 101),Z5441,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3184,(R (R Z7049 u52 52) u116 116),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R (R Z7333 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z908,(R Z4228 u112 112),Z908,Z908⟩,⟨(R Z1733 u38 38),Z4967,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2587,Z5693,Z2587,Z2587⟩⟩,⟨⟨Z317,Z3563,(R (R Z7665 u24 24) u88 88),Z317⟩,⟨(R u21 Z1101 21),(R Z4396 u112 112),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1936 101),Z5107,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2805,(R (R Z6727 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z558 91),Z3775,(R (R Z7845 u52 52) u116 116),(R u91 Z558 91)⟩,⟨Z1394,Z4536,Z1394,Z1394⟩,⟨(R u108 Z2156 108),Z5238,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2955 57),Z6916,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z702,Z4088,Z702,Z702⟩,⟨Z1535,(R Z4666 u112 112),Z1535,Z1535⟩,⟨(R Z2350 u38 38),Z5473,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3204,Z7134,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R (R Z7366 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z929,Z4270,Z929,Z929⟩,⟨Z1799,Z5008,Z1799,Z1799⟩,⟨Z2700,(R Z5734 u112 112),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z417 1),Z3602,(R (R Z7719 u52 52) u116 116),(R u1 Z417 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4438,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),Z5129,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2841,Z6770,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z602 80),Z3828,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1426 91),Z4568,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2201 108),Z5266,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z6974 u24 24) u88 88),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,⟨Z1551,Z4698,Z1551,Z1551⟩,⟨Z2388,Z5529,Z2388,Z2388⟩,⟨Z3246,Z7182,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,(R (R Z7507 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),Z4306,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1848,Z5057,Z1848,Z1848⟩,⟨Z2754,Z5784,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3645,Z7760,Z478⟩,⟨(R Z1199 u88 88),Z4472,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5165 u112 112),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6842,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z642 u5 5),Z3873,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4600,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5327,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 Z3142 121),(R (R Z7005 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4150,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1586 91),Z4730,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2433 u112 112),(R Z5601 u112 112),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3270,(R (R Z7230 u24 24) u88 88),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3297,Z7278,(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z4190,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1654 u88 88),(R Z4930 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,Z5659,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3508,(R (R Z7649 u24 24) u88 88),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),Z4360,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1895 101),Z5089,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2793,Z5866,Z2793,Z2793⟩⟩,⟨⟨(R u27 Z518 27),Z3742,(R (R Z7808 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z4512,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2122,Z5192,Z2122,Z2122⟩,⟨(R u121 Z2940 121),Z6896,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z688,Z4060,Z688,Z688⟩,⟨Z1516,Z4644,Z1516,Z1516⟩,⟨(R u101 Z2322 101),Z5452,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,(R (R Z7083 u24 24) u88 88),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R (R Z7338 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z913,Z4240,Z913,Z913⟩,⟨Z1755,Z4985,Z1755,Z1755⟩,⟨(R Z2591 u116 116),Z5702,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3569,(R (R Z7676 u24 24) u88 88),(R Z326 u5 5)⟩,⟨(R u21 Z1105 21),Z4410,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1940 101),Z5115,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2811,Z6738,Z2811,Z2811⟩⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,⟨(R u27 Z1398 27),Z4544,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2160,Z5242,Z2160,Z2160⟩,⟨(R u121 Z2975 121),Z6923,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z706,(R Z4096 u112 112),Z706,Z706⟩,⟨Z1539,(R Z4672 u112 112),Z1539,Z1539⟩,⟨(R Z2355 u38 38),(R Z5491 u112 112),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3208,(R (R Z7148 u52 52) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R (R Z7373 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z933,Z4278,Z933,Z933⟩,⟨Z1811,(R Z5029 u112 112),Z1811,Z1811⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5741,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3616,(R (R Z7729 u52 52) u116 116),(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),Z4448,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1987 101),Z5135,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2850,Z6796,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z606 108),Z3837,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1430 91),Z4576,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2211,Z5289,Z2211,Z2211⟩,⟨(R u108 Z3094 108),(R (R Z6979 u24 24) u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z742,Z4128,Z742,Z742⟩,⟨(R u27 Z1558 27),Z4706,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,Z5578,Z2401,Z2401⟩,⟨Z3257,Z7187,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3439,Z7516,(R u65 Z118 65)⟩,⟨(R u91 Z979 91),Z4318,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1859 108),Z5065,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨Z488,Z3666,(R (R Z7764 u52 52) u116 116),Z488⟩,⟨(R Z1328 u25 25),Z4480,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u72 Z2044 72),(R Z5172 u112 112),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2899,Z6851,Z2899,Z2899⟩⟩,⟨⟨Z650,Z3879,Z650,Z650⟩,⟨Z1500,Z4608,Z1500,Z1500⟩,⟨(R (R u108 Z2274 108) u112 112),Z5347,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3150 121),(R (R Z7012 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,⟨(R u91 Z1596 91),Z4907,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R Z5610 u112 112),Z2443,Z2443⟩,⟨Z3274,(R (R Z7235 u24 24) u88 88),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3305,(R (R Z7283 u52 52) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨Z887,Z4208,Z887,Z887⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4935,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2560,Z5670,Z2560,Z2560⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3514,(R (R Z7655 u24 24) u88 88),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1060 21),Z4368,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1899 101),(R Z5095 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,Z6714,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),Z3750,(R (R Z7814 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4520,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2140 u44 44),Z5205,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z6905 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z692 u16 16),Z4072,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1520,(R Z4652 u112 112),Z1520,Z1520⟩,⟨Z2332,Z5460,Z2332,Z2332⟩,⟨Z3196,(R (R Z7112 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3331,Z7343,(R u65 Z34 65)⟩,⟨Z920,Z4248,Z920,Z920⟩,⟨Z1762,Z4994,Z1762,Z1762⟩,⟨(R (R Z2616 u52 52) u59 59),(R Z5710 u112 112),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3575,(R (R (R (R Z7682 u24 24) u52 52) u88 88) u116 116),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1121 u24 24),Z4422,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u37 Z1959 37),(R Z5120 u112 112),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R (R Z6752 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨(R Z589 u44 44),Z3792,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z4552,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2168,(R Z5251 u112 112),Z2168,Z2168⟩,⟨(R u121 Z2979 121),(R (R Z6928 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4104,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1543,Z4682,Z1543,Z1543⟩,⟨(R Z2378 u112 112),Z5504,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3219,Z7165,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,Z7387,(R u65 Z67 65)⟩,⟨(R u27 Z938 27),(R Z4288 u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1815,(R Z5038 u112 112),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2719 21) 37),Z5750,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z455 u89 89),Z3632,Z7743,(R Z455 u89 89)⟩,⟨Z1168,Z4456,Z1168,Z1168⟩,⟨(R u101 Z1997 101),Z5145,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2856,(R (R Z6823 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨(R u21 Z1455 21),Z4584,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2253 108),(R Z5294 u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3106 57),(R (R Z6988 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4135,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1565 27),Z4714,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,Z5589,Z2407,Z2407⟩,⟨(R Z3262 u123 123),Z7207,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3446,(R (R Z7527 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z989,Z4326,Z989,Z989⟩,⟨(R u37 Z1879 37),Z5070,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2776 u38 38),Z5813,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z497,Z3690,(R (R Z7772 u52 52) u116 116),Z497⟩,⟨Z1344,(R Z4488 u112 112),Z1344,Z1344⟩,⟨(R Z2058 u112 112),(R Z5176 u112 112),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6859 u52 52) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z665,Z3883,Z665,Z665⟩,⟨Z1504,Z4616,Z1504,Z1504⟩,⟨(R u37 Z2281 37),(R Z5398 u112 112),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3173,(R (R Z7023 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4166,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1606,(R Z4914 u112 112),Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u44 44),Z5621,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3278,(R (R Z7244 u52 52) u116 116),Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3313 u112 112),(R (R Z7289 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z901,Z4218,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4949,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2577,(R Z5688 u112 112),Z2577,Z2577⟩⟩,⟨⟨(R u72 Z287 72),Z3524,(R (R Z7661 u24 24) u88 88),(R u72 Z287 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4384,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5100,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2801,Z6721,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z550 91),Z3759,(R (R Z7838 u52 52) u116 116),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z4528 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2150,Z5227,Z2150,Z2150⟩,⟨(R u57 Z2951 57),Z6909,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4080,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1530,(R Z4659 u112 112),Z1530,Z1530⟩,⟨Z2341,Z5464,Z2341,Z2341⟩,⟨Z3200,(R (R Z7116 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R (R Z7358 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z924,Z4258,Z924,Z924⟩,⟨Z1782,Z4999,Z1782,Z1782⟩,⟨(R (R Z2642 u116 116) u123 123),(R Z5718 u112 112),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3589,Z7691,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1141,Z4430,Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z5124,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2834,Z6759,Z2834,Z2834⟩⟩,⟨⟨Z593,Z3816,Z593,Z593⟩,⟨(R u91 Z1422 91),Z4560,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5256,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2998,Z6948,Z2998,Z2998⟩⟩,⟨⟨Z715,Z4112,Z715,Z715⟩,⟨Z1547,Z4690,Z1547,Z1547⟩,⟨Z2382,Z5508,Z2382,Z2382⟩,⟨(R Z3236 u59 59),(R (R Z7176 u24 24) u88 88),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3403,(R (R Z7502 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),Z4298,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1822,Z5044,Z1822,Z1822⟩,⟨(R u101 Z2734 101),(R Z5770 u112 112),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z471,Z3639,(R (R Z7755 u52 52) u116 116),Z471⟩,⟨(R (R Z1195 u85 85) u88 88),Z4464,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2009,Z5154,Z2009,Z2009⟩,⟨Z2862,(R (R Z6827 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z634,Z3863,Z634,Z634⟩,⟨Z1477,Z4592,Z1477,Z1477⟩,⟨(R u108 Z2263 108),Z5300,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z7000,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4142,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1572 27),Z4722,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2429 u112 112),Z5594,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3266,Z7212,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3456,(R (R Z7638 u24 24) u88 88),(R Z163 u8 8)⟩,⟨(R Z1013 u52 52),Z4336,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),Z5075,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2780,(R Z5844 u112 112),Z2780,Z2780⟩⟩,⟨⟨Z504,Z3696,Z7786,Z504⟩,⟨Z1350,Z4496,Z1350,Z1350⟩,⟨(R u121 Z2093 121),Z5181,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2923 57),(R (R Z6874 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z670,Z3951,Z670,Z670⟩,⟨Z1508,(R Z4624 u112 112),Z1508,Z1508⟩,⟨(R u101 Z2304 101),Z5432,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3180,(R (R Z7031 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z815 80),Z4174,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z4919,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u57 Z2497 57),(R Z5636 u112 112),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3282,Z7256,Z3282,Z3282⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3292,Z7267,(R u1 Z5 1)⟩,⟨(R u1 Z833 1),Z4184,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u80 Z1644 80),Z4927,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2529 121),Z5649,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z185 72),Z3489,(R (R Z7646 u24 24) u88 88),(R u72 Z185 72)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4354,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1892 101),Z5084,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,(R Z5851 u112 112),Z2790,Z2790⟩⟩,⟨⟨Z510,Z3721,(R (R Z7793 u52 52) u116 116),Z510⟩,⟨(R Z1356 u89 89),Z4506,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u121 Z2109 121),Z5189,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z6884,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z679,Z4055,Z679,Z679⟩,⟨Z1513,Z4638,Z1513,Z1513⟩,⟨(R u101 Z2316 101),Z5442,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,(R (R Z7056 u24 24) u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,(R (R Z7334 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z909,Z4230,Z909,Z909⟩,⟨(R Z1734 u38 38),Z4979,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2588 u116 116),Z5695,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3564,(R (R Z7673 u24 24) u88 88),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1102 21),Z4398,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1937 101),(R Z5108 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z6730,Z2806,Z2806⟩⟩,⟨⟨Z560,Z3776,(R (R Z7849 u52 52) u116 116),Z560⟩,⟨(R u27 Z1395 27),Z4538,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2157 108),Z5239,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),(R (R Z6920 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z703,Z4090,Z703,Z703⟩,⟨Z1536,(R Z4667 u112 112),Z1536,Z1536⟩,⟨(R Z2351 u38 38),(R Z5474 u112 112),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3205,Z7139,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z7369,(R u1 Z43 1)⟩,⟨Z930,Z4272,Z930,Z930⟩,⟨Z1800,Z5010,Z1800,Z1800⟩,⟨(R u37 Z2703 37),(R Z5735 u112 112),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z429 u25 25),Z3613,(R (R Z7723 u52 52) u116 116),(R Z429 u25 25)⟩,⟨(R Z1146 u85 85),(R Z4442 u112 112),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5131 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2845,(R (R Z6775 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R u80 Z603 80),Z3830,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1427 91),Z4570,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2203 108),Z5276,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z6976 u24 24) u88 88),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,⟨Z1552,Z4700,Z1552,Z1552⟩,⟨Z2389,Z5550,Z2389,Z2389⟩,⟨Z3247,Z7183,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R (R (R (R Z7508 u24 24) u52 52) u88 88) u116 116),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),Z4308,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1849 108),Z5059,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2755,Z5785,Z2755,Z2755⟩⟩,⟨⟨Z480,Z3651,Z7761,Z480⟩,⟨(R Z1200 u85 85),Z4474,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5166,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2887,Z6843,Z2887,Z2887⟩⟩,⟨⟨(R Z643 u5 5),Z3874,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1496 u89 89),Z4602,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R u108 Z2271 108) u112 112),Z5328,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3143 121),Z7008,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4152,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1590 91),Z4732,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2434,Z5604,Z2434,Z2434⟩,⟨Z3271,(R (R Z7232 u24 24) u88 88),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3299,(R (R Z7279 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4194,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1659,Z4931,Z1659,Z1659⟩,⟨Z2548,Z5661,Z2548,Z2548⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3509,(R (R Z7650 u24 24) u88 88),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1047 21),Z4362,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1896 101),Z5090,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,Z5869,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z520 27),Z3743,Z7810,(R u27 Z520 27)⟩,⟨(R u27 Z1365 27),Z4514,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2134,Z5195,Z2134,Z2134⟩,⟨(R u121 Z2942 121),(R (R Z6897 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z689,Z4062,Z689,Z689⟩,⟨Z1517,Z4646,Z1517,Z1517⟩,⟨Z2325,Z5454,Z2325,Z2325⟩,⟨Z3193,(R (R Z7108 u24 24) u88 88),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R (R (R (R Z7339 u24 24) u52 52) u88 88) u116 116),(R u65 Z31 65)⟩,⟨Z914,Z4242,Z914,Z914⟩,⟨Z1759,Z4986,Z1759,Z1759⟩,⟨Z2592,Z5703,Z2592,Z2592⟩⟩,⟨⟨(R u72 Z334 72),Z3570,(R (R (R (R Z7678 u24 24) u52 52) u88 88) u116 116),(R u72 Z334 72)⟩,⟨Z1112,Z4414,Z1112,Z1112⟩,⟨(R u101 Z1941 101),Z5116,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2813,(R (R Z6744 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R Z586 u16 16),Z3786,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1399 27),Z4546,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2161,Z5243,Z2161,Z2161⟩,⟨(R u121 Z2976 121),Z6924,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4098,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1540,Z4676,Z1540,Z1540⟩,⟨Z2374,(R Z5492 u112 112),Z2374,Z2374⟩,⟨Z3209,(R (R Z7159 u52 52) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7376,(R u65 Z64 65)⟩,⟨Z934,Z4280,Z934,Z934⟩,⟨Z1812,Z5034,Z1812,Z1812⟩,⟨(R u37 Z2712 37),Z5747,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3618,(R (R Z7737 u52 52) u116 116),(R u65 Z443 65)⟩,⟨(R u21 Z1162 21),Z4450,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1988 101),Z5136,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2852,(R (R Z6802 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z608 80),Z3839,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1446,Z4578,Z1446,Z1446⟩,⟨(R Z2222 u123 123),Z5290,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u108 Z3097 108),(R (R Z6980 u24 24) u88 88),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z744,Z4130,Z744,Z744⟩,⟨(R u27 Z1559 27),Z4708,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,Z5579,Z2403,Z2403⟩,⟨(R Z3258 u123 123),(R (R Z7203 u24 24) u88 88),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3441,Z7517,(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z4320,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1862 108),(R Z5066 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2766,(R Z5799 u112 112),Z2766,Z2766⟩⟩,⟨⟨Z491,Z3668,(R (R Z7765 u52 52) u116 116),Z491⟩,⟨(R Z1329 u25 25),Z4482,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u72 Z2047 72),(R Z5173 u112 112),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6852 u52 52) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z651,Z3880,Z651,Z651⟩,⟨Z1501,Z4610,Z1501,Z1501⟩,⟨(R (R u108 Z2275 108) u112 112),Z5349,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3155,Z7013,Z3155,Z3155⟩⟩,⟨⟨Z776,(R Z4162 u112 112),Z776,Z776⟩,⟨(R u91 Z1597 91),Z4908,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2449,Z5615,Z2449,Z2449⟩,⟨Z3275,(R (R Z7236 u24 24) u88 88),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3308,Z7286,(R u65 Z19 65)⟩,⟨Z894,Z4210,Z894,Z894⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4939,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2563 u52 52),Z5671,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3517,(R (R (R (R Z7656 u24 24) u52 52) u88 88) u116 116),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4370,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z5096,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2798,Z6715,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z544 91),Z3752,(R (R Z7833 u52 52) u116 116),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z4522,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2144 108),Z5209,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4074,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1525,(R Z4654 u112 112),Z1525,Z1525⟩,⟨Z2333,Z5461,Z2333,Z2333⟩,⟨Z3197,(R (R Z7113 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z7347,Z35⟩,⟨Z921,Z4252,Z921,Z921⟩,⟨Z1763,(R Z4995 u112 112),Z1763,Z1763⟩,⟨Z2632,Z5713,Z2632,Z2632⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3577,(R (R (R (R Z7683 u24 24) u52 52) u88 88) u116 116),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1138,Z4424,Z1138,Z1138⟩,⟨(R u37 Z1960 37),Z5121,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2827,Z6754,Z2827,Z2827⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3810,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),Z4554,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2170,Z5252,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z6929,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4106,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1544,Z4684,Z1544,Z1544⟩,⟨(R Z2379 u112 112),Z5505,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R Z3232 u59 59),(R (R Z7167 u52 52) u116 116),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,Z7391,(R u65 Z68 65)⟩,⟨(R u27 Z941 27),Z4290,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,(R Z5039 u112 112),Z1817,Z1817⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5751,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z459,Z3633,(R (R Z7744 u52 52) u116 116),Z459⟩,⟨(R Z1173 u24 24),Z4458,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1998 101),Z5146,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R (R Z6824 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,⟨(R u21 Z1467 21),Z4586,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2257 108),(R Z5295 u112 112),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),Z6993,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4136,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1566 27),Z4716,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,(R Z5591 u112 112),Z2420,Z2420⟩,⟨(R Z3263 u123 123),Z7209,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3447,(R (R Z7553 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z992,Z4328,Z992,Z992⟩,⟨(R u37 Z1880 37),Z5071,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2777 u38 38),Z5814,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z498,Z3691,Z7774,Z498⟩,⟨Z1345,Z4490,Z1345,Z1345⟩,⟨(R u57 Z2067 57),(R Z5177 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6869,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z666,Z3885,Z666,Z666⟩,⟨Z1505,Z4618,Z1505,Z1505⟩,⟨(R u37 Z2284 37),(R Z5399 u112 112),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3174,Z7026,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z809 80),Z4168,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4915,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2488,(R Z5625 u112 112),Z2488,Z2488⟩,⟨Z3279,Z7251,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3314 u112 112),(R (R Z7308 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z904,Z4220,Z904,Z904⟩,⟨Z1712,Z4956,Z1712,Z1712⟩,⟨Z2584,(R Z5689 u112 112),Z2584,Z2584⟩⟩,⟨⟨(R u72 Z289 72),Z3525,(R (R Z7662 u24 24) u88 88),(R u72 Z289 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4388,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1932 101),Z5101,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2802,Z6722,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z554 91),Z3760,(R (R Z7839 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z4530,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2152,(R Z5228 u112 112),Z2152,Z2152⟩,⟨(R u57 Z2952 57),Z6911,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4082,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1532,(R Z4660 u112 112),Z1532,Z1532⟩,⟨Z2342,(R Z5466 u112 112),Z2342,Z2342⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7359,(R u1 Z39 1)⟩,⟨Z926,Z4262,Z926,Z926⟩,⟨Z1787,Z5000,Z1787,Z1787⟩,⟨(R (R Z2644 u116 116) u123 123),Z5721,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3591,(R (R Z7693 u52 52) u116 116),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4432,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z5125,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2837,(R (R Z6760 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u108 Z595 108),Z3823,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1423 91),(R Z4562 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2197 108),Z5258,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3052,(R (R Z6971 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z716,Z4114,Z716,Z716⟩,⟨Z1548,Z4692,Z1548,Z1548⟩,⟨Z2383,Z5516,Z2383,Z2383⟩,⟨Z3239,Z7177,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,(R (R Z7503 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u27 Z956 27),Z4300,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1825,Z5045,Z1825,Z1825⟩,⟨(R u101 Z2738 101),(R Z5771 u112 112),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z472,Z3641,Z7756,Z472⟩,⟨(R (R Z1196 u85 85) u88 88),Z4466,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2011,Z5155,Z2011,Z2011⟩,⟨Z2867,Z6829,Z2867,Z2867⟩⟩,⟨⟨Z637,Z3864,Z637,Z637⟩,⟨Z1483,(R Z4594 u112 112),Z1483,Z1483⟩,⟨(R u108 Z2264 108),Z5304,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),Z7001,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4144,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1580 91),Z4724,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2430 u112 112),Z5595,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3267,(R (R Z7227 u24 24) u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3460,(R (R (R (R Z7639 u24 24) u52 52) u88 88) u116 116),(R Z164 u8 8)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4342 u112 112),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5076,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2781,(R Z5847 u112 112),Z2781,Z2781⟩⟩,⟨⟨Z506,Z3708,(R (R Z7787 u52 52) u116 116),Z506⟩,⟨Z1351,Z4498,Z1351,Z1351⟩,⟨(R u121 Z2096 121),Z5184,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),Z6877,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z671,Z4050,Z671,Z671⟩,⟨Z1509,Z4626,Z1509,Z1509⟩,⟨(R u101 Z2307 101),Z5433,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,(R (R Z7032 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4176,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z4921,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u57 Z2499 57),(R Z5637 u112 112),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3283,Z7259,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3294,(R (R Z7268 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4186,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u80 Z1648 80),Z4928,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u121 Z2532 121),Z5650,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z186 72),Z3491,(R (R Z7647 u24 24) u88 88),(R u72 Z186 72)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4356,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1893 101),Z5085,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2791,(R Z5852 u112 112),Z2791,Z2791⟩⟩,⟨⟨Z511,Z3722,(R (R Z7804 u52 52) u116 116),Z511⟩,⟨(R Z1357 u89 89),Z4508,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2112,Z5190,Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R (R Z6889 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,Z4056,Z680,Z680⟩,⟨Z1514,Z4640,Z1514,Z1514⟩,⟨(R u101 Z2317 101),Z5443,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,(R (R Z7064 u52 52) u116 116),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R (R Z7335 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z910,Z4234,Z910,Z910⟩,⟨(R Z1735 u38 38),Z4983,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2589 u116 116),Z5699,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3566,(R (R (R (R Z7674 u24 24) u52 52) u88 88) u116 116),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),Z4402,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1938 101),Z5110,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2807,Z6731,Z2807,Z2807⟩⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,⟨(R u27 Z1396 27),Z4540,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2158 108),(R Z5240 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2973 121),Z6921,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z704,Z4092,Z704,Z704⟩,⟨Z1537,(R Z4668 u112 112),Z1537,Z1537⟩,⟨(R Z2353 u38 38),Z5479,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3206,Z7140,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z7371,(R u1 Z44 1)⟩,⟨Z931,Z4274,Z931,Z931⟩,⟨Z1801,Z5013,Z1801,Z1801⟩,⟨(R u37 Z2706 37),(R Z5736 u112 112),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3614,(R (R Z7727 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R Z1147 u88 88),(R Z4444 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1985 101),Z5132,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2847,Z6778,Z2847,Z2847⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3833,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1428 91),Z4572,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2205 108),(R Z5278 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z6977 u24 24) u88 88),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z738,Z4124,Z738,Z738⟩,⟨Z1553,Z4702,Z1553,Z1553⟩,⟨Z2392,(R Z5567 u112 112),Z2392,Z2392⟩,⟨Z3251,(R (R Z7184 u52 52) u116 116),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,(R (R Z7509 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),Z4310,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1853 108),Z5060,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2758,Z5786,Z2758,Z2758⟩⟩,⟨⟨Z481,Z3661,Z7762,Z481⟩,⟨Z1307,Z4476,Z1307,Z1307⟩,⟨(R (R Z2035 u8 8) u38 38),Z5170,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2888,(R (R Z6844 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R Z644 u5 5),Z3875,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),Z4604,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5337,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z3144 121),Z7010,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z765,Z4154,Z765,Z765⟩,⟨(R u91 Z1591 91),Z4904,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,Z5606,Z2437,Z2437⟩,⟨Z3272,(R (R Z7233 u24 24) u88 88),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3301,Z7280,(R u1 Z16 1)⟩,⟨Z883,Z4202,Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4932,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2558,Z5668,Z2558,Z2558⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3510,(R (R Z7652 u24 24) u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1051 21),Z4364,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1897 101),Z5091,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2795,Z5870,Z2795,Z2795⟩⟩,⟨⟨(R u27 Z522 27),Z3746,(R (R Z7812 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z4516,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2135,Z5196,Z2135,Z2135⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6901,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z690,Z4068,Z690,Z690⟩,⟨Z1518,Z4648,Z1518,Z1518⟩,⟨Z2329,Z5455,Z2329,Z2329⟩,⟨Z3194,(R (R Z7109 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R Z7340 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z916,Z4244,Z916,Z916⟩,⟨Z1760,Z4989,Z1760,Z1760⟩,⟨(R Z2593 u116 116),Z5705,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z352,Z3572,(R (R Z7679 u24 24) u88 88),Z352⟩,⟨Z1114,Z4416,Z1114,Z1114⟩,⟨Z1957,Z5117,Z1957,Z1957⟩,⟨Z2815,Z6748,Z2815,Z2815⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3787,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z4548,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2162,Z5244,Z2162,Z2162⟩,⟨(R u121 Z2977 121),Z6926,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4100,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1541,Z4678,Z1541,Z1541⟩,⟨(R Z2376 u112 112),(R Z5493 u112 112),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3210,Z7160,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z7383,(R u65 Z65 65)⟩,⟨Z935,Z4282,Z935,Z935⟩,⟨Z1813,(R Z5036 u112 112),Z1813,Z1813⟩,⟨(R u37 Z2714 37),Z5748,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3619,Z7740,(R u65 Z447 65)⟩,⟨(R u21 Z1164 21),Z4452,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1995 101),Z5138,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,(R (R Z6819 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3854,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1447,Z4580,Z1447,Z1447⟩,⟨(R u108 Z2251 108),(R Z5292 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3100 u116 116) u123 123),Z6982,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R Z745 u16 16),Z4132,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1560 27),Z4710,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,Z5587,Z2404,Z2404⟩,⟨(R Z3259 u123 123),Z7204,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3443,(R (R Z7518 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),Z4322,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1867 u116 116),Z5067,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2768,(R Z5800 u112 112),Z2768,Z2768⟩⟩,⟨⟨Z492,Z3670,Z7770,Z492⟩,⟨(R Z1330 u25 25),Z4484,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u72 Z2053 72),(R Z5174 u112 112),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6855,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z654,Z3881,Z654,Z654⟩,⟨Z1502,Z4612,Z1502,Z1502⟩,⟨Z2276,Z5358,Z2276,Z2276⟩,⟨Z3158,Z7015,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4163 u112 112),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1598 91),Z4909,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z5616,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3276,Z7238,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3311 u112 112),(R (R Z7287 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z896,Z4214,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4940,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2573,Z5674,Z2573,Z2573⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3519,(R (R Z7657 u24 24) u88 88),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4374,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5098,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2799,Z6717,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z546 91),Z3756,Z7834,(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z4524,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z5211,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2949 57),Z6907,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4076,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1527,(R Z4656 u112 112),Z1527,Z1527⟩,⟨Z2335,Z5462,Z2335,Z2335⟩,⟨Z3198,(R (R (R (R Z7114 u24 24) u52 52) u88 88) u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z7348,(R u1 Z36 1)⟩,⟨Z922,Z4254,Z922,Z922⟩,⟨Z1765,Z4996,Z1765,Z1765⟩,⟨Z2639,Z5715,Z2639,Z2639⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3578,(R (R (R (R Z7684 u24 24) u52 52) u88 88) u116 116),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1139,Z4426,Z1139,Z1139⟩,⟨(R u37 Z1961 37),Z5122,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2830,Z6755,Z2830,Z2830⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3811,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z4556,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5253,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2981 121),Z6931,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4108,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1545,Z4686,Z1545,Z1545⟩,⟨Z2380,Z5506,Z2380,Z2380⟩,⟨(R Z3233 u59 59),(R (R Z7169 u52 52) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R (R Z7394 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),Z4292,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1818,(R Z5040 u112 112),Z1818,Z1818⟩,⟨(R u101 Z2729 101),Z5752,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z463,Z3635,Z7747,Z463⟩,⟨Z1193,Z4460,Z1193,Z1193⟩,⟨(R u101 Z1999 101),Z5147,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2859,(R (R (R (R Z6825 u24 24) u52 52) u88 88) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z624,Z3861,Z624,Z624⟩,⟨(R Z1470 u25 25),Z4588,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2258 108),(R Z5296 u112 112),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),Z6995,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4138,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1570 27),Z4718,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2425,Z5592,Z2425,Z2425⟩,⟨Z3264,Z7210,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3451,(R (R Z7633 u24 24) u88 88),Z141⟩,⟨Z1003,Z4332,Z1003,Z1003⟩,⟨(R u37 Z1882 37),Z5072,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2778 u38 38),Z5816,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z499,Z3692,Z7782,Z499⟩,⟨Z1347,Z4492,Z1347,Z1347⟩,⟨(R u57 Z2076 57),Z5178,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2915 57),(R (R Z6870 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z668,Z3886,Z668,Z668⟩,⟨Z1506,Z4620,Z1506,Z1506⟩,⟨(R u37 Z2285 37),Z5403,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3178,(R (R Z7027 u52 52) u116 116),Z3178,Z3178⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4170,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1628 u24 24),Z4916,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u57 Z2490 57),Z5630,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,(R (R Z7253 u52 52) u116 116),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3315 u112 112),Z7309,(R u65 Z24 65)⟩,⟨Z905,Z4224,Z905,Z905⟩,⟨Z1726,Z4964,Z1726,Z1726⟩,⟨Z2585,(R Z5690 u112 112),Z2585,Z2585⟩⟩,⟨⟨Z298,Z3531,(R (R (R (R Z7663 u24 24) u52 52) u88 88) u116 116),Z298⟩,⟨Z1095,Z4390,Z1095,Z1095⟩,⟨(R u101 Z1933 101),Z5102,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2803,Z6725,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z555 91),Z3762,(R (R Z7843 u52 52) u116 116),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z4532,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2154 108),Z5235,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2953 57),Z6912,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4084,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1533,(R Z4662 u112 112),Z1533,Z1533⟩,⟨Z2345,Z5469,Z2345,Z2345⟩,⟨Z3202,(R (R Z7124 u52 52) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7361,(R u1 Z40 1)⟩,⟨Z927,Z4264,Z927,Z927⟩,⟨Z1788,Z5002,Z1788,Z1788⟩,⟨(R (R Z2645 u116 116) u123 123),Z5723,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z406,Z3593,(R (R Z7701 u52 52) u116 116),Z406⟩,⟨(R (R Z1143 u85 85) u88 88),Z4434,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z5127,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2839,(R (R Z6767 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u80 Z596 80),Z3824,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1424 91),(R Z4564 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2198 108),(R Z5261 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z6972 u24 24) u88 88),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨Z1549,Z4694,Z1549,Z1549⟩,⟨Z2386,Z5523,Z2386,Z2386⟩,⟨Z3240,Z7178,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,(R (R Z7504 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u91 Z964 91),Z4302,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1831,Z5048,Z1831,Z1831⟩,⟨(R u101 Z2740 101),(R Z5772 u112 112),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z473,Z3642,Z7758,Z473⟩,⟨(R (R Z1197 u85 85) u88 88),Z4468,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2028,Z5156,Z2028,Z2028⟩,⟨Z2873,(R (R Z6835 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R Z639 u5 5),Z3866,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1489,(R Z4596 u112 112),Z1489,Z1489⟩,⟨(R u108 Z2265 108),Z5305,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),Z7003,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4146,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1584 91),Z4726,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2431 u112 112),Z5596,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3268,(R (R Z7228 u24 24) u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3462,(R (R Z7640 u24 24) u88 88),(R u72 Z173 72)⟩,⟨Z1018,(R Z4344 u112 112),Z1018,Z1018⟩,⟨(R u101 Z1889 101),Z5077,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R Z5848 u112 112),Z2784,Z2784⟩⟩,⟨⟨Z507,Z3716,Z7789,Z507⟩,⟨Z1353,Z4500,Z1353,Z1353⟩,⟨(R u121 Z2100 121),Z5185,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2926 57),(R (R Z6878 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z676,Z4051,Z676,Z676⟩,⟨Z1510,Z4630,Z1510,Z1510⟩,⟨(R u101 Z2310 101),Z5434,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3182,(R (R Z7033 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4178,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z4923,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u121 Z2516 121),Z5644,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3284,(R (R Z7261 u52 52) u116 116),Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3295,Z7271,(R u1 Z9 1)⟩,⟨(R u65 Z859 65),Z4188,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1651 80),Z4929,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2537,(R Z5656 u112 112),Z2537,Z2537⟩⟩,⟨⟨Z191,Z3495,(R (R (R (R Z7648 u24 24) u52 52) u88 88) u116 116),Z191⟩,⟨(R (R Z1041 u88 88) u116 116),Z4358,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1894 101),Z5086,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2792,Z5854,Z2792,Z2792⟩⟩,⟨⟨Z512,Z3724,Z7807,Z512⟩,⟨(R Z1358 u89 89),Z4510,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2117,Z5191,Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z6892,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,Z4058,Z681,Z681⟩,⟨Z1515,Z4642,Z1515,Z1515⟩,⟨(R u101 Z2320 101),(R Z5447 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,Z7065,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,(R (R Z7337 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z911,Z4236,Z911,Z911⟩,⟨(R Z1737 u38 38),(R Z4984 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2590 u116 116),Z5700,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3568,(R (R Z7675 u24 24) u88 88),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),Z4406,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1939 101),Z5113,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2810,(R (R Z6736 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z567,Z3783,Z567,Z567⟩,⟨(R u27 Z1397 27),Z4542,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2159 108),Z5241,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2974 121),Z6922,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,(R Z4094 u112 112),Z705,Z705⟩,⟨Z1538,(R Z4670 u112 112),Z1538,Z1538⟩,⟨(R Z2354 u38 38),(R Z5490 u112 112),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3207,(R (R Z7141 u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z7372,(R u1 Z45 1)⟩,⟨Z932,Z4276,Z932,Z932⟩,⟨Z1808,(R Z5014 u112 112),Z1808,Z1808⟩,⟨(R u37 Z2708 37),(R Z5737 u112 112),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3615,(R (R Z7728 u52 52) u116 116),(R u65 Z437 65)⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R u101 Z1986 101),Z5133,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2849,(R (R Z6794 u24 24) u88 88),Z2849,Z2849⟩⟩,⟨⟨Z605,Z3835,Z605,Z605⟩,⟨(R u91 Z1429 91),Z4574,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2207,(R Z5285 u112 112),Z2207,Z2207⟩,⟨(R u108 Z3090 108),(R (R (R (R Z6978 u24 24) u52 52) u88 88) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z739,Z4126,Z739,Z739⟩,⟨(R u27 Z1554 27),Z4704,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2395,Z5572,Z2395,Z2395⟩,⟨Z3252,Z7185,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,(R (R Z7510 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),Z4312,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1855 108),Z5061,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2760,Z5787,Z2760,Z2760⟩⟩,⟨⟨Z484,Z3663,(R (R Z7763 u52 52) u116 116),Z484⟩,⟨Z1324,Z4478,Z1324,Z1324⟩,⟨(R (R Z2037 u8 8) u38 38),Z5171,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩,⟨⟨Z647,Z3876,Z647,Z647⟩,⟨(R (R Z1499 u85 85) u89 89),Z4606,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2273 108),Z5340,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3149 121),Z7011,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,⟨(R u91 Z1592 91),Z4905,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2438,Z5608,Z2438,Z2438⟩,⟨Z3273,(R (R (R (R Z7234 u24 24) u52 52) u88 88) u116 116),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3303,Z7282,(R u1 Z17 1)⟩,⟨Z884,Z4204,Z884,Z884⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4934,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2559,Z5669,Z2559,Z2559⟩⟩,⟨⟨Z247,Z3512,(R (R Z7654 u24 24) u88 88),Z247⟩,⟨(R u21 Z1053 21),Z4366,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1898 101),Z5093,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2796,Z5871,Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z3749,(R (R Z7813 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R u27 Z1374 27),Z4518,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2137,Z5203,Z2137,Z2137⟩,⟨Z2946,Z6903,Z2946,Z2946⟩⟩,⟨⟨Z691,Z4070,Z691,Z691⟩,⟨Z1519,(R Z4650 u112 112),Z1519,Z1519⟩,⟨Z2330,(R Z5457 u112 112),Z2330,Z2330⟩,⟨Z3195,(R (R Z7110 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,(R (R Z7341 u24 24) u88 88),(R u65 Z33 65)⟩,⟨Z918,Z4246,Z918,Z918⟩,⟨Z1761,Z4993,Z1761,Z1761⟩,⟨Z2594,Z5708,Z2594,Z2594⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3574,(R (R Z7680 u24 24) u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1115,Z4418,Z1115,Z1115⟩,⟨Z1958,Z5119,Z1958,Z1958⟩,⟨Z2819,Z6750,Z2819,Z2819⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3789,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),Z4550,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2163,Z5245,Z2163,Z2163⟩,⟨(R u121 Z2978 121),Z6927,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4102,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1542,Z4680,Z1542,Z1542⟩,⟨(R Z2377 u112 112),Z5503,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3211,(R (R Z7163 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R (R Z7384 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z936,(R Z4286 u112 112),Z936,Z936⟩,⟨Z1814,(R Z5037 u112 112),Z1814,Z1814⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5749,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,Z7742,(R u65 Z450 65)⟩,⟨Z1167,Z4454,Z1167,Z1167⟩,⟨(R u101 Z1996 101),(R Z5141 u112 112),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2855,(R (R Z6821 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3858,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1450,Z4582,Z1450,Z1450⟩,⟨(R u108 Z2252 108),(R Z5293 u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3105,Z6986,Z3105,Z3105⟩⟩,⟨⟨(R Z747 u16 16),Z4134,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1564 27),Z4712,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,Z5588,Z2406,Z2406⟩,⟨(R Z3260 u123 123),Z7205,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3445,Z7525,(R u65 Z127 65)⟩,⟨Z985,Z4324,Z985,Z985⟩,⟨(R u37 Z1878 37),Z5068,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2771,Z5812,Z2771,Z2771⟩⟩,⟨⟨Z495,Z3689,Z7771,Z495⟩,⟨(R Z1331 u25 25),(R Z4486 u112 112),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u72 Z2056 72),(R Z5175 u112 112),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2909 u88 88),Z6857,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z663,Z3882,Z663,Z663⟩,⟨Z1503,Z4614,Z1503,Z1503⟩,⟨(R u37 Z2278 37),Z5360,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,Z7022,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z806 80),(R Z4164 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1603,Z4913,Z1603,Z1603⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5618 u112 112),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3277,Z7242,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3312,(R (R Z7288 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z898,Z4216,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4947,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2574,Z5675,Z2574,Z2574⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3521,(R (R Z7658 u24 24) u88 88),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4378,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5099,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2800,Z6720,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z548 91),Z3758,(R (R Z7837 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),(R Z4526 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z5220,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2950 57),Z6908,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z697 u16 16),Z4078,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1528,(R Z4658 u112 112),Z1528,Z1528⟩,⟨Z2336,Z5463,Z2336,Z2336⟩,⟨Z3199,(R (R Z7115 u24 24) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z7349 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z923,Z4256,Z923,Z923⟩,⟨Z1773,Z4997,Z1773,Z1773⟩,⟨(R (R Z2641 u116 116) u123 123),Z5716,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3579,(R (R Z7685 u24 24) u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1140,Z4428,Z1140,Z1140⟩,⟨(R u37 Z1962 37),Z5123,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2831,Z6758,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z592 80),Z3813,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1421 91),Z4558,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5255,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2982 121),(R (R Z6947 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z714,Z4110,Z714,Z714⟩,⟨Z1546,Z4688,Z1546,Z1546⟩,⟨(R Z2381 u112 112),Z5507,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R Z3234 u59 59),Z7174,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R (R Z7501 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u27 Z951 27),Z4294,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1819,Z5042,Z1819,Z1819⟩,⟨(R u101 Z2732 101),Z5767,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z470,Z3637,Z7754,Z470⟩,⟨Z1194,Z4462,Z1194,Z1194⟩,⟨(R u101 Z2000 101),Z5153,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2861,(R (R Z6826 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z630,Z3862,Z630,Z630⟩,⟨Z1476,Z4590,Z1476,Z1476⟩,⟨(R u108 Z2259 108),Z5298,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3123 57),(R (R Z6997 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4140,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1571 27),Z4720,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2427,Z5593,Z2427,Z2427⟩,⟨Z3265,(R (R Z7211 u52 52) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z161,Z3454,(R (R Z7637 u24 24) u88 88),Z161⟩,⟨(R (R Z1011 u24 24) u52 52),Z4334,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u37 Z1883 37),Z5074,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2779 u38 38),Z5829,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z501,Z3694,(R (R Z7783 u52 52) u116 116),Z501⟩,⟨Z1348,Z4494,Z1348,Z1348⟩,⟨(R u57 Z2083 57),Z5180,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2917 57),Z6873,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z669,Z3891,Z669,Z669⟩,⟨Z1507,(R Z4622 u112 112),Z1507,Z1507⟩,⟨(R u37 Z2291 37),Z5431,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3179,Z7030,Z3179,Z3179⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4172,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1629 u16 16),Z4918,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u57 Z2493 57),(R Z5634 u112 112),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3281,Z7254,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3316 u112 112),(R (R Z7332 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z906,(R Z4226 u112 112),Z906,Z906⟩,⟨Z1728,Z4965,Z1728,Z1728⟩,⟨Z2586,(R Z5691 u112 112),Z2586,Z2586⟩⟩,⟨⟨Z300,Z3539,(R (R Z7664 u24 24) u88 88),Z300⟩,⟨(R u21 Z1100 21),(R Z4394 u112 112),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1934 101),Z5103,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2804,Z6726,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z557 91),Z3763,(R (R Z7844 u52 52) u116 116),(R u91 Z557 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4534,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2155 108),Z5237,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2954 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4086,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1534,(R Z4664 u112 112),Z1534,Z1534⟩,⟨Z2348,Z5472,Z2348,Z2348⟩,⟨Z3203,(R (R Z7133 u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7364,(R u1 Z41 1)⟩,⟨Z928,Z4266,Z928,Z928⟩,⟨Z1791,(R Z5005 u112 112),Z1791,Z1791⟩,⟨(R Z2646 u123 123),Z5724,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u1 Z411 1),Z3595,(R (R Z7708 u52 52) u116 116),(R u1 Z411 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4436,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5128,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2840,Z6769,Z2840,Z2840⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3825,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1425 91),Z4566,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2200 108),Z5264,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z6973 u24 24) u88 88),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z722,Z4118,Z722,Z722⟩,⟨Z1550,Z4696,Z1550,Z1550⟩,⟨Z2387,Z5526,Z2387,Z2387⟩,⟨Z3245,Z7180,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R (R Z7506 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z4304,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),Z5049,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2753,(R Z5773 u112 112),Z2753,Z2753⟩⟩,⟨⟨Z475,Z3644,(R (R Z7759 u52 52) u116 116),Z475⟩,⟨(R (R Z1198 u85 85) u88 88),Z4470,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2032 u38 38),Z5163,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6839,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z640 u5 5),Z3868,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4598,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2269 108),Z5310,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3138 121),Z7004,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4148,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1585 91),Z4728,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2432 u112 112),Z5598,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3269,(R (R Z7229 u24 24) u88 88),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3463,(R (R Z7643 u24 24) u88 88),(R u72 Z180 72)⟩,⟨Z1029,Z4346,Z1029,Z1029⟩,⟨(R u101 Z1890 101),Z5082,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2786,(R Z5849 u112 112),Z2786,Z2786⟩⟩,⟨⟨Z508,Z3718,(R (R Z7791 u52 52) u116 116),Z508⟩,⟨(R Z1354 u89 89),Z4502,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u121 Z2102 121),Z5187,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6879 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z677,Z4052,Z677,Z677⟩,⟨Z1511,Z4634,Z1511,Z1511⟩,⟨(R u101 Z2311 101),(R Z5436 u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3183,(R (R Z7041 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4180,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u80 Z1635 80),Z4924,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2519 121),Z5647,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3288,Z7264,Z3288,Z3288⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38221 ok38221)
