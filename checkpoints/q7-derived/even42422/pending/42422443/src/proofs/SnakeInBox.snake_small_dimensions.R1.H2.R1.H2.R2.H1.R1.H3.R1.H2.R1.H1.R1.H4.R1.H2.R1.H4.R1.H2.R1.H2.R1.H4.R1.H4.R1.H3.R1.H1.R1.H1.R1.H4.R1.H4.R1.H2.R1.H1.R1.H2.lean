import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s36619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 125357412712548) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 891802890870874148) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492372788973043740) (lf 8117450182627737239578) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782947) (lf 1008922874427998292) (lf 2751782947) (lf 2751782947)) (node (lf 35738222010417) (lf 13960110160) (lf 35738222010417) (lf 35738222010417)) (node (lf 13208400242012120989734) (lf 8117504231320823922724) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7674638256168252850312) (lf 107215269789760) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992677) (lf 1135006070466281524) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 7674737322161552801800) (lf 13490512009) (lf 13490512009)) (lf 2056419)) (node (node (lf 981886983818403986) (lf 900827139401121836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466515) (lf 9395658764) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 130851279847436) (lf 6107619411) (lf 6107619411)) (lf 2072821))) (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 774704907478728732) (lf 88521223381137) (lf 88521223381137)) (node (lf 95509714830349899919687708) (lf 1112503468981616688) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9298167940976408625308) (lf 7305649331493499338784) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1206988890263601156) (lf 3457381) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 31339370061861) (lf 7379454319987958022172) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953526449) (lf 6936606350433440595976) (lf 12953526449) (lf 12953526449)) (node (lf 15436677288) (lf 8117504237917893689392) (lf 15436677288) (lf 15436677288))) (node (node (lf 5704687641) (lf 878307490654584856) (lf 5704687641) (lf 5704687641)) (node (lf 131404458762415) (lf 806222407751811080) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 8781289767206029213708) (lf 1679555) (lf 1679555)) (lf 7852564533)) (node (node (lf 33537319477261) (lf 900827139937992756) (lf 33537319477261) (lf 33537319477261)) (node (lf 417815) (lf 936847138313863182) (lf 417815) (lf 417815)) (node (lf 16443482325) (lf 7674584203072756809742) (lf 16443482325) (lf 16443482325)) (lf 1148555360443678910))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 774711504548495400) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 12617932860) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101206689) (lf 7674728328156437577760) (lf 15101206689) (lf 15101206689))) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524425) (lf 7822284264148849655836) (lf 12416524425) (lf 12416524425)) (node (lf 125908377182341) (lf 6051252706886319079432) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 8117459212916736180292) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 891811141637423112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695823) (lf 87970325725196) (lf 1695823) (lf 1695823)) (lf 2023655)) (node (node (lf 121508719730829) (lf 107214866939962) (lf 121508719730829) (lf 121508719730829)) (node (lf 2023591) (lf 10335182874) (lf 2023591) (lf 2023591)) (node (lf 15101239449) (lf 8117450176030667472910) (lf 15101239449) (lf 15101239449)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044227608610) (lf 900818891184865332) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 936857586157355078) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 8117360116132747804708) (lf 15369789637) (lf 15369789637))) (node (node (lf 114909770817679) (lf 3416479) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685025453) (lf 810740299420041256) (lf 12685025453) (lf 12685025453)) (node (lf 8486466154191170060422) (lf 8781388844198808289288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792661942320) (lf 130856648556636) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12416393353) (lf 107212987891742) (lf 12416393353) (lf 12416393353)) (node (lf 97318390276241) (lf 806232303625043980) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192777) (lf 8117414146134136815628) (lf 62128917192777) (lf 62128917192777)) (lf 1144052860663316666)) (node (node (lf 88521357615247) (lf 109964249923656) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 936836688792412192) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 87971265249306) (lf 14698569883) (lf 14698569883)) (lf 3162383)))) (node (node (node (node (lf 286727) (lf 3326235) (lf 286727) (lf 286727)) (node (lf 10625612834976808796184) (lf 126456924405862) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860085) (lf 1112503468176310308) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733455517) (lf 8117459189826991996954) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 110512261177481) (lf 3473751) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766243) (lf 125353990160484) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238779502624) (lf 14764703795) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911015) (lf 8781641061171104284708) (lf 16040911015) (lf 16040911015))) (node (node (lf 221203) (lf 123158389719136) (lf 221203) (lf 221203)) (node (lf 26941189316623) (lf 1035945570093285462) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646789) (lf 114358336749576) (lf 1646789) (lf 1646789)) (lf 1859763)) (node (node (lf 18143888236557) (lf 107213927350316) (lf 18143888236557) (lf 18143888236557)) (node (lf 7852171301) (lf 1071955127001006092) (lf 7852171301) (lf 7852171301)) (node (lf 14698569875) (lf 6051252710184853962766) (lf 14698569875) (lf 14698569875)) (lf 2072765))) (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 123708011454621) (lf 900805697045331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187757) (lf 12013928496) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556802080) (lf 8781388857392947822624) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 918820095555379332) (lf 3457383) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920724719606218145800) (lf 7822194192156302082076) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 8117197971152999383048) (lf 565315) (lf 565315)) (node (lf 1630370142700265570) (lf 130853695766576) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 10182981059645553180690) (lf 1026927927625547800) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12819226767) (lf 1112477078017802248) (lf 12819226767) (lf 12819226767)) (node (lf 1794243) (lf 7231817308207136849932) (lf 1794243) (lf 1794243)) (lf 16980549845)) (node (node (lf 6241361933) (lf 1035935128759353396) (lf 6241361933) (lf 6241361933)) (node (lf 1515699) (lf 12013649934) (lf 1515699) (lf 1515699)) (node (lf 1540295949585891350) (lf 7231916388498450808846) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16980385985))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 1859747) (lf 783720902826508332) (lf 1859747) (lf 1859747)) (node (lf 139100905906333) (lf 1071960077420576828) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 7674737335355692335136) (lf 15504023779) (lf 15504023779))) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 102266259734690) (lf 954848890963263516) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670170696942895236) (lf 7305631303900850290696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 8781587035567761784900) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214797335) (lf 1008913529384468508) (lf 2214797335) (lf 2214797335)) (node (lf 11215908654132681343016) (lf 1112503466297262088) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 7674584201973245181964) (lf 7449731143) (lf 7449731143)) (lf 206716307161144)) (node (node (lf 8117414157133615939724) (lf 954870336271843392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3825639465) (lf 806234503990509600) (lf 3825639465) (lf 3825639465)) (node (lf 1008923978503880856) (lf 108861181181966) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044227608580) (lf 98965711093812) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 990900781685899334) (lf 12953575611) (lf 12953575611)) (node (lf 1876133) (lf 8117414159328276348964) (lf 1876133) (lf 1876133))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 11611185293) (lf 6862999537914772619308) (lf 11611185293) (lf 11611185293)) (node (lf 40136939708425) (lf 8117360100739585015816) (lf 40136939708425) (lf 40136939708425)) (lf 1007715)) (node (node (lf 85231410240267290920763402) (lf 878304193193394216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 797232803100295312) (lf 1112479277309526028) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1513271053890756686) (lf 8117450174931155845132) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1711436586065756252)) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 990890335050367008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555817045) (lf 8117306067439661121562) (lf 53332555817045) (lf 53332555817045)) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (node (lf 88521357631633) (lf 139651063988336) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221977645) (lf 1071946878650048548) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 114359544709146) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515811) (lf 6346382606463792283672) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 1071977669606621276) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7305793455477668479024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 13087408248) (lf 14161207443) (lf 14161207443)) (node (lf 61027123585039) (lf 135800423866400) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027399305) (lf 130851011411976) (lf 14027399305) (lf 14027399305)) (lf 8389599349)) (node (node (lf 4093878299) (lf 878307492130979886) (lf 4093878299) (lf 4093878299)) (node (lf 1098981675520925874) (lf 1112479277443743758) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5704933445) (lf 7674566188674247294990) (lf 5704933445) (lf 5704933445)) (lf 139104664395965))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454609) (lf 85771571626012) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021045) (lf 882808893070671932) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843421) (lf 96767761055776) (lf 1843421) (lf 1843421))) (node (node (lf 1171471) (lf 3441003) (lf 1171471) (lf 1171471)) (node (lf 11342766217) (lf 7822230220953321111580) (lf 11342766217) (lf 11342766217)) (node (lf 1728707) (lf 7231763262812585050120) (lf 1728707) (lf 1728707)) (node (lf 16913301708) (lf 8781532987974186729532) (lf 16913301708) (lf 16913301708))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 131404458745999) (lf 1112479277041090568) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712333) (lf 84671790792716) (lf 1712333) (lf 1712333)) (lf 16443416757)) (node (node (lf 103914654638235) (lf 1144021519816441908) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023609) (lf 738675004706947098) (lf 2023609) (lf 2023609)) (node (lf 118211661586583) (lf 8781442890692871716878) (lf 118211661586583) (lf 118211661586583)) (lf 17047486656))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 55528088969251) (lf 954857688666898476) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401632412) (lf 936856482619195460) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 55531981545509) (lf 8117504229121800667168) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12483674274) (lf 6641602572536254922782) (lf 12483674274) (lf 12483674274)) (node (lf 98531217821735768226848834) (lf 8781370829800298774536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139654017630414) (lf 8117504250012521594950) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 3825410057) (lf 107212853674012) (lf 3825410057) (lf 3825410057)) (node (lf 11216124835161333661736) (lf 9127223304) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040730831) (lf 7231916387398939181068) (lf 16040730831) (lf 16040730831)) (lf 8389615675)) (node (node (lf 18144022454287) (lf 107215269527616) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120705081) (lf 846775146974248992) (lf 8120705081) (lf 8120705081)) (node (lf 123159531028632) (lf 8781587005880947834894) (lf 123159531028632) (lf 123159531028632)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229469349) (lf 1008908580776837178) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 13288529990) (lf 12819325103) (lf 12819325103)) (node (lf 16443547845) (lf 7674728330355460833316) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773257) (lf 107212585435160) (lf 97317584773257) (lf 97317584773257)) (node (lf 1417357) (lf 8264952087519248678956) (lf 1417357) (lf 1417357)) (node (lf 13490512069) (lf 7305757404690416893960) (lf 13490512069) (lf 13490512069)) (lf 811059)) (node (node (lf 102815008792731) (lf 107213658914856) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466419) (lf 882803942651101196) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 8117459182130410602508) (lf 123709085524113) (lf 123709085524113)) (lf 14020088513050675216444)) (node (node (lf 855771900802187406) (lf 116561319755860) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685107355) (lf 1071944679626792992) (lf 12685107355) (lf 12685107355)) (node (lf 51133398294557) (lf 7674638252865355120666) (lf 51133398294557) (lf 51133398294557)) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 900803498022076440) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311901) (lf 1112496871911751728) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265136760400524181660) (lf 130852219371546) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 122891) (lf 3490145) (lf 122891) (lf 122891)) (node (lf 1384489) (lf 810731503327019032) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 16577839214) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369576617) (lf 8781532981377116962864) (lf 15369576617) (lf 15369576617))) (node (node (lf 5704491027) (lf 878288798956634136) (lf 5704491027) (lf 5704491027)) (node (lf 11879702671) (lf 135804450734131) (lf 11879702671) (lf 11879702671)) (node (lf 647179) (lf 7305550241306580729868) (lf 647179) (lf 647179)) (lf 8389566565)) (node (node (lf 51131384569883) (lf 107214061633582) (lf 51131384569883) (lf 51131384569883)) (node (lf 516153) (lf 1112492471583473678) (lf 516153) (lf 516153)) (node (lf 12544308438262509879364) (lf 6493992582353198022670) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1720444884832141374))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 774706006990356510) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557138589) (lf 990895278289027123) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 8117414157129253093408) (lf 15101304993) (lf 15101304993))) (node (node (lf 9961593105863866925062) (lf 3441009) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416524453) (lf 9297969746852769595420) (lf 12416524453) (lf 12416524453)) (node (lf 11953868501719538221060) (lf 5903651732698609958920) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 138553767592108) (lf 114361826410556) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10671562903) (lf 878296495806578716) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688749) (lf 846775145363636232) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758931085) (lf 7231844329804901122060) (lf 13758931085) (lf 13758931085)) (lf 1040503)) (node (node (lf 121508719730843) (lf 1008913531397734458) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564839) (lf 936847139119169562) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 103363622961166) (lf 15101255881) (lf 15101255881)) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 55528357437477) (lf 1144008873016803372) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592303) (lf 1112510067393658948) (lf 4362592303) (lf 4362592303)) (node (lf 1603345245796859940) (lf 8781641058972081029152) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 88520417992841) (lf 3187075) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538393350157) (lf 7379472340983537303592) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023060679) (lf 7305649318299359805448) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144045712428351662) (lf 130855172161606) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893321) (lf 900827138461597726) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783081) (lf 1071955126732570632) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714383) (lf 96766418878476) (lf 16040714383) (lf 16040714383)) (lf 16980598971)) (node (node (lf 86440483642843358226989070) (lf 963880284506996808) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953526453) (lf 882793495881351200) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 6936696432321592819738) (lf 6241869851) (lf 6241869851)) (lf 3244301))) (node (node (node (lf 9740205152083657170950) (lf 3211601) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412490009117514285188) (lf 1026926277821235264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1112519963132674118) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 7674737337554715590692) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 6493974569610265067656) (lf 107213927612460) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915728511117) (lf 9297996777246626889772) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 7674728314962298044424) (lf 14027399367) (lf 14027399367)) (lf 2007267)) (node (node (lf 120409073901723) (lf 878297596391964716) (lf 120409073901723) (lf 120409073901723)) (node (lf 417811) (lf 1112503466565697548) (lf 417811) (lf 417811)) (node (lf 1008921229322190992) (lf 114358605185036) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980598973)) (node (node (lf 35736342749213) (lf 1135024766928781398) (lf 35736342749213) (lf 35736342749213)) (node (lf 16845856923) (lf 846766893926080548) (lf 16845856923) (lf 16845856923)) (node (lf 68725718556701) (lf 8117414153830718210074) (lf 68725718556701) (lf 68725718556701)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 125357412778084) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311931) (lf 891811143516471332) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 107762474844186) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 110510650499205) (lf 3359063) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154452519) (lf 1135023663994601556) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 16577593424) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040911075) (lf 114360215797796) (lf 16040911075) (lf 16040911075))) (node (node (lf 7674638256168252833928) (lf 109964250185800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611185293) (lf 954865383637680186) (lf 11611185293) (lf 11611185293)) (node (lf 14027399365) (lf 8117459179931387346952) (lf 14027399365) (lf 14027399365)) (lf 2056403)) (node (node (lf 981886983952621714) (lf 954870334929666092) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 12013633548) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 7674539167076483022862) (lf 14430150867) (lf 14430150867)) (lf 16980549853))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893785) (lf 810733704497758236) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714816837451367415836) (lf 990888681219186736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 7674584212968361459744) (lf 1843297) (lf 1843297))) (node (node (lf 1206988891270258698) (lf 3359079) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26940786647049) (lf 6641602571436743295004) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526433) (lf 7231754255613330292744) (lf 12953526433) (lf 12953526433)) (node (lf 15302459560) (lf 114361021104176) (lf 15302459560) (lf 15302459560))) (node (node (lf 5704687645) (lf 900827138058944536) (lf 5704687645) (lf 5704687645)) (node (lf 131403519221903) (lf 693629112828510216) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 5903651734897633214476) (lf 1794253) (lf 1794253)) (lf 7852433461)) (node (node (lf 51129505521677) (lf 954870335466537012) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 936826795805245454) (lf 516135) (lf 516135)) (node (lf 16443416773) (lf 8117306060842591354894) (lf 16443416773) (lf 16443416773)) (lf 17114833121))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 837761899331797032) (lf 1351843) (lf 1351843)) (node (lf 103915996946589) (lf 12617441340) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 8117450185926272122912) (lf 6913040483) (lf 6913040483))) (node (node (lf 113811198713999) (lf 3424627) (lf 113811198713999) (lf 113811198713999)) (node (lf 6789194545579406164104) (lf 8412580074508629049372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 6493974564656153624584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856897071) (lf 108864805060676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642887) (lf 900827138327379996) (lf 14429642887) (lf 14429642887)) (node (lf 62125695672361) (lf 1112497968739041288) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465223) (lf 8781370831999322030092) (lf 5436465223) (lf 5436465223)) (lf 2023639)) (node (node (lf 846764701413228684) (lf 1135014320964337722) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2023575) (lf 1071941381091909658) (lf 2023575) (lf 2023575)) (node (lf 14295834777) (lf 107761669537806) (lf 14295834777) (lf 14295834777)) (lf 3358983))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 954862086713409588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 936857582130823238) (lf 4228243487) (lf 4228243487)) (node (lf 15369789605) (lf 96768029491236) (lf 15369789605) (lf 15369789605))) (node (node (lf 114910844559503) (lf 3441021) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686285) (lf 7084387486198430908456) (lf 11879686285) (lf 11879686285)) (node (lf 8486466157489704943750) (lf 7231916385199915925512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 202317723467824)) (node (node (lf 828750302635278472) (lf 1135014319085289502) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766673) (lf 720652914179440652) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078771784) (lf 103363488743436) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2072701)) (node (node (lf 88521357582479) (lf 109964249989192) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416524441) (lf 936847139521822752) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 7231862351899992031258) (lf 16846119067) (lf 16846119067)) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3359007) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 1135033563021803622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 990882084149420068) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 108861986488346) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 1144039659342381156) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238511067168) (lf 14765416540) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15503777959) (lf 130852890460196) (lf 15503777959) (lf 15503777959))) (node (node (lf 679955) (lf 125357412974692) (lf 679955) (lf 679955)) (node (lf 34637904994319) (lf 138546787582064) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490495625) (lf 8781587002582412951560) (lf 13490495625) (lf 13490495625)) (lf 1728691)) (node (node (lf 33537319477275) (lf 107213927415852) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337380) (lf 1112477078420455438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 6936696425724523053070) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980353213))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 106113677861009) (lf 954848892573876252) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557187741) (lf 11812134960) (lf 106115557187741) (lf 106115557187741)) (node (lf 193520556703776) (lf 7231916398394055458848) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 918828891648401540) (lf 3506535) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 6641611578635998052380) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 76974940848136) (lf 581699) (lf 581699)) (node (lf 16980418733) (lf 7305793462074738245692) (lf 16980418733) (lf 16980418733))) (node (node (lf 10182981059645553131524) (lf 1035935126880305176) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 16040583343) (lf 738665109102297096) (lf 16040583343) (lf 16040583343)) (node (lf 119860593524930) (lf 7305604284502109274124) (lf 119860593524930) (lf 119860593524930)) (lf 16980549813)) (node (node (lf 6241624093) (lf 107214464221236) (lf 6241624093) (lf 6241624093)) (node (lf 1564857) (lf 1112519959374577678) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 7674638246268285353998) (lf 14430134471) (lf 14430134471)) (lf 17047716064))) (node (node (node (lf 1006706695) (lf 3309885) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 810742500590780460) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 891820490371940420) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 8117459193125526880288) (lf 15369789603) (lf 15369789603))) (node (node (lf 927828394321764486) (lf 3375481) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11678351522) (lf 9298113862040845713436) (lf 11678351522) (lf 11678351522)) (node (lf 8412670172895966150788) (lf 7674566185375712411656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332567834702) (lf 120959433146436) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1677910025) (lf 1026927927893983260) (lf 1677910025) (lf 1677910025)) (node (lf 11216124826914795126824) (lf 990866690986631176) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302181903) (lf 8117306059743079727116) (lf 5302181903) (lf 5302181903)) (lf 2056315)) (node (node (lf 990895282651873420) (lf 1008913531800387648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8120639541) (lf 1112479278651703328) (lf 8120639541) (lf 8120639541)) (node (lf 123159665344664) (lf 8781541969884674048014) (lf 123159665344664) (lf 123159665344664)) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063587) (lf 1135006071808557108) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 1112510067527876678) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 103365099356196) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773261) (lf 3408255) (lf 97317584773261) (lf 97317584773261)) (node (lf 1417381) (lf 7084360466799689891884) (lf 1417381) (lf 1417381)) (node (lf 44535120453641) (lf 96766150443016) (lf 44535120453641) (lf 44535120453641)) (lf 1007699)) (node (node (lf 85232590831888008332066826) (lf 878307491728326696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912544912) (lf 806241099718197260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513271053890756680) (lf 107761535320076) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1711436586065756220)) (node (node (lf 7010483411371519295630) (lf 1026937276360065108) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550665754) (lf 1112510064977739808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 90170288537626) (lf 68725987057755) (lf 68725987057755)) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 138551552344184) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977629) (lf 1071955128611618852) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 8781587012478017601562) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 7379454317793767399558) (lf 3342685) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419399) (lf 6641530511643681980440) (lf 11745419399) (lf 11745419399)) (node (lf 12953575601) (lf 15972810803) (lf 12953575601) (lf 12953575601)) (node (lf 15504023753) (lf 7674728336952530599984) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161240211) (lf 138551552508028) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 135801497608240) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027399305) (lf 5903597691702104670220) (lf 14027399305) (lf 14027399305)) (lf 8121131109)) (node (node (lf 6241361947) (lf 900827139535339566) (lf 6241361947) (lf 6241361947)) (node (lf 1098979476296319140) (lf 806241099852414990) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327672045637) (lf 8117288046444081840142) (lf 64327672045637) (lf 64327672045637)) (lf 16980353213))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 1134992877669023772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399599773) (lf 1112496872717058108) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101304993) (lf 8781442900588476366880) (lf 15101304993) (lf 15101304993))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318121808009) (lf 8264952078723155656732) (lf 97318121808009) (lf 97318121808009)) (node (lf 1859779) (lf 7674485120582419595272) (lf 1859779) (lf 1859779)) (node (lf 16913301676) (lf 8117459208518689669180) (lf 16913301676) (lf 16913301676))) (node (node (lf 1677910023) (lf 1144021517937393688) (lf 1677910023) (lf 1677910023)) (node (lf 8781505959783715618958) (lf 792708304630841352) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 6051252709085342334988) (lf 14027432077) (lf 14027432077)) (lf 1135041811574325428)) (node (node (lf 121506840682651) (lf 878307492936286266) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564851) (lf 792718200235491354) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 7231970431693979353102) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16913268928))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 29140078338083) (lf 1035922481959714860) (lf 29140078338083) (lf 29140078338083)) (node (lf 9298010295745849426076) (lf 1112503470323793988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328208785445) (lf 114359947362336) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 1417261) (lf 954849990474891294) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 6493992579054663139336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139654017630382) (lf 114362497499206) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330428900450345598984) (lf 1135014318951071772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 9127780360) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 7305703363693911605260) (lf 14027448463) (lf 14027448463)) (lf 8523833403)) (node (node (lf 18144022421519) (lf 107215269593152) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825541145) (lf 1112492472791433248) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 120955809267726) (lf 1794139) (lf 1794139)) (lf 3326217))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229502117) (lf 1035930178541109306) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 16577511494) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 8117450188125295378468) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817673) (lf 107212853870620) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915728511141) (lf 810742498443296812) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 8117414143935113560072) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586)) (node (node (lf 120407194837147) (lf 107213658980392) (lf 120407194837147) (lf 120407194837147)) (node (lf 434227) (lf 1112496869495832588) (lf 434227) (lf 434227)) (node (lf 1008921229322191048) (lf 108861046964236) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1711436585662906428)) (node (node (lf 855771900802154638) (lf 1135023667417153620) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16845873339) (lf 1071944680231256096) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057749) (lf 8117360110635189665818) (lf 68725987057749) (lf 68725987057749)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1008889889079164952) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 891811144321777712) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811344028) (lf 6493992592248802672672) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 6346391615862070296604) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 5239505895649074839560) (lf 12953559217) (lf 12953559217)) (node (lf 15436906696) (lf 7674737344151785357360) (lf 15436906696) (lf 15436906696))) (node (node (lf 5704687635) (lf 878296495538143256) (lf 5704687635) (lf 5704687635)) (node (lf 16040468655) (lf 806221308240166920) (lf 16040468655) (lf 16040468655)) (node (lf 876635) (lf 7674485122781442850828) (lf 876635) (lf 876635)) (lf 8389566549)) (node (node (lf 2214830093) (lf 1135014320159031342) (lf 2214830093) (lf 2214830093)) (node (lf 974905) (lf 1112496869630050318) (lf 974905) (lf 974905)) (node (lf 14832804051) (lf 6936714440123032567822) (lf 14832804051) (lf 14832804051)) (lf 1720444884563640382))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 900806796556959774) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139101174472885) (lf 990895284127760444) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843409) (lf 103364830920736) (lf 1843409) (lf 1843409))) (node (node (lf 9961593105864873598986) (lf 3457393) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11342749833) (lf 9371756723147742019612) (lf 11342749833) (lf 11342749833)) (node (lf 11953940559313576148996) (lf 7674539163777948139528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 120958896275516) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 878297595318222876) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 1112492471180820488) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810637) (lf 7305631306099873546252) (lf 1810637) (lf 1810637)) (lf 974951)) (node (node (lf 103914654638221) (lf 1026927929907249210) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564823) (lf 936833392875012122) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 8781496933888400261134) (lf 15101255833) (lf 15101255833)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 95667176210478) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 13154803780) (lf 4362592287) (lf 4362592287)) (node (lf 1876195) (lf 130852622024736) (lf 1876195) (lf 1876195))) (node (node (lf 97316511015049) (lf 3219847) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538124849165) (lf 7379481348182792060968) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489772093634) (lf 7674584199774221926408) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856716849) (lf 120960238452816) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349897) (lf 954870333990141982) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524493969) (lf 806222408020246540) (lf 97318524493969) (lf 97318524493969)) (node (lf 1071971074416623758) (lf 8781442889593360089100) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114816731)) (node (node (lf 10551816850933027127318) (lf 1008916280780783688) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12416622761) (lf 1112496870838009888) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 7231844337501482516506) (lf 14832853203) (lf 14832853203)) (lf 3260685))) (node (node (node (lf 9740205152083657170948) (lf 3244369) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412526037914533249156) (lf 105562780860480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 990906275217506384) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219142) (lf 8117459195324550135844) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7674566190327676371080) (lf 107214061830190) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685025453) (lf 7379562415175108132908) (lf 12685025453) (lf 12685025453)) (node (lf 114912455614601) (lf 8117450172732132589576) (lf 114912455614601) (lf 114912455614601)) (lf 2007251)) (node (node (lf 837756402579759250) (lf 878300894926897196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482931) (lf 990868890009886732) (lf 1482931) (lf 1482931)) (node (lf 1008921229322158224) (lf 8781587004781436207116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980599005)) (node (node (lf 53328528793629) (lf 1026943873429831776) (lf 53328528793629) (lf 53328528793629)) (node (lf 9224227824150620029082) (lf 846775147242684452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 103364428267546) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 1135032463510175844) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504365) (lf 936838887815667748) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890978005) (lf 8781532969282489057306) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 92919001391241) (lf 3408215) (lf 92919001391241) (lf 92919001391241)) (node (lf 6912548903) (lf 123154966970464) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779568176) (lf 1071971067906097203) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504007367) (lf 8781587017975575740452) (lf 15504007367) (lf 15504007367))) (node (node (lf 1204243) (lf 116561319952468) (lf 1204243) (lf 1204243)) (node (lf 12684992653) (lf 102262635364410) (lf 12684992653) (lf 12684992653)) (node (lf 14027399365) (lf 108860778528776) (lf 14027399365) (lf 14027399365)) (lf 2056371)) (node (node (lf 1286173) (lf 1008913530458210348) (lf 1286173) (lf 1286173)) (node (lf 3825639461) (lf 9396215820) (lf 3825639461) (lf 3825639461)) (node (lf 14295916691) (lf 8117261024846317568014) (lf 14295916691) (lf 14295916691)) (lf 16980549821))) (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 837755302262030364) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714830349899516968988) (lf 990890336124108848) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555735073) (lf 8117306070738196004896) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9887652997285959254020) (lf 3408231) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31338833158153) (lf 6862963500321660567580) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953460897) (lf 7305541231908302716936) (lf 12953460897) (lf 12953460897)) (node (lf 7449960547) (lf 8781587024572645507120) (lf 7449960547) (lf 7449960547))) (node (node (lf 10182836931263069306884) (lf 954870333587488792) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11745419407) (lf 720650710592782344) (lf 11745419407) (lf 11745419407)) (node (lf 1695939) (lf 6493947545257412608012) (lf 1695939) (lf 1695939)) (lf 112434676557187076642734132)) (node (node (lf 51131384602653) (lf 1008913530995081268) (lf 51131384602653) (lf 51131384602653)) (node (lf 974887) (lf 990869989521514510) (lf 974887) (lf 974887)) (node (lf 1098999269653364932) (lf 90169483231246) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114833089))) (node (node (node (lf 13221798021) (lf 3195197) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 864783497096069160) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 16577429564) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778806307) (lf 107762877497376) (lf 6778806307) (lf 6778806307))) (node (node (lf 113811198697607) (lf 3473779) (lf 113811198697607) (lf 113811198697607)) (node (lf 12550791341) (lf 864776897878818844) (lf 12550791341) (lf 12550791341)) (node (lf 7822338331541218279556) (lf 6936696422425988169736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574767) (lf 8117504248913009967172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 954870333855924252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 936823494652878856) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 6493992581253686394892) (lf 7449747535) (lf 7449747535)) (lf 206716307161204)) (node (node (lf 990879889489084556) (lf 1144021520219095098) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9076653869361316282518) (lf 1071955127940530202) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 8781532962685419290638) (lf 15101141145) (lf 15101141145)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 1026919680751468596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 1112503470458011718) (lf 8523341871) (lf 8523341871)) (node (lf 2007269) (lf 7231970443788607258660) (lf 2007269) (lf 2007269))) (node (node (lf 88520417976457) (lf 3539325) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450157) (lf 7822257249148155150376) (lf 1450157) (lf 1450157)) (node (lf 1646665) (lf 7305703361494888349704) (lf 1646665) (lf 1646665)) (lf 1007733)) (node (node (lf 1269787) (lf 878296496611885096) (lf 1269787) (lf 1269787)) (node (lf 106114751733905) (lf 1112477078286237708) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513262256791076936) (lf 8781496932788888633356) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 68727731888189)) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 864792845361676440) (lf 1112503467907874848) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1126020867820241050) (lf 7305649328194964455450) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 13087211632) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 1112510065246175268) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218709) (lf 8781541976481743814682) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 7379382255801213173892) (lf 3195229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766215) (lf 9664659568) (lf 11342766215) (lf 11342766215)) (node (lf 11806208974138999439392) (lf 16577691740) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 131407143526599) (lf 7231970450385677025328) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812127763) (lf 126456924602470) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 135798813253640) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 120955406614536) (lf 13490495625) (lf 13490495625)) (lf 9224480056518695862450)) (node (node (lf 51129505521691) (lf 1135014320024813612) (lf 51129505521691) (lf 51129505521691)) (node (lf 846777897163571364) (lf 738668407637180430) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 7231844330904412749838) (lf 1744981) (lf 1744981)) (lf 16980549853))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 1008892088102420508) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472891) (lf 16577331248) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585320401323032608) (lf 7674638256163890004000) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 918828892453732493) (lf 3539303) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11342766245) (lf 6862999529118679597084) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 8781280757807751200776) (lf 1614019) (lf 1614019)) (node (lf 15369609389) (lf 8117450201319434911804) (lf 15369609389) (lf 15369609389))) (node (node (lf 10182981059645553180676) (lf 107212585173016) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 16040452239) (lf 806234502379896840) (lf 16040452239) (lf 16040452239)) (node (lf 14027432133) (lf 7674539165976971395084) (lf 14027432133) (lf 14027432133)) (lf 16443547861)) (node (node (lf 51131384569869) (lf 107214464286772) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515687) (lf 720660606197432346) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 8117360104038119899150) (lf 14430134423) (lf 14430134423)) (lf 17047716032))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 24741763391523) (lf 864785696119324716) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401697964) (lf 1112497972765573188) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1035953273856082082) (lf 108862389141536) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12483674284) (lf 1134992876326813724) (lf 12483674284) (lf 12483674284)) (node (lf 1630279) (lf 8117288043145546956808) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 8781641078763290329156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797321) (lf 1035935127148740636) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333678124) (lf 990890333439754248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731087) (lf 90169349013516) (lf 7449731087) (lf 7449731087)) (lf 8523849851)) (node (node (lf 990895282853224588) (lf 1026927930309902400) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362543145) (lf 792721498770374688) (lf 4362543145) (lf 4362543145)) (node (lf 117661972889752) (lf 8117504219226196017166) (lf 117661972889752) (lf 117661972889752)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 864793392700719162) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 13288128563) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 8781496945983028166692) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817677) (lf 3441023) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684992653) (lf 7379508371979579588652) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 8781442887394336833544) (lf 44535120437257) (lf 44535120437257)) (lf 1007667)) (node (node (lf 85232590957989897477251082) (lf 900827139132686376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446912512144) (lf 846775145632071692) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912858284177) (lf 8781532961585907662860) (lf 114912858284177) (lf 114912858284177)) (lf 14020088513050675216444)) (node (node (lf 720663361889681550) (lf 1035944475614822484) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11585104751532957909018) (lf 10737836064) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555816989) (lf 8781388854094412939290) (lf 53332555816989) (lf 53332555816989)) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 139651063988344) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311925) (lf 846773490995847216) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 120956614574106) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503581351) (lf 6346391613663047041048) (lf 15503581351) (lf 15503581351)) (node (lf 12953575585) (lf 15973376110) (lf 12953575585) (lf 12953575585)) (node (lf 15504023721) (lf 8117450194722365145136) (lf 15504023721) (lf 15504023721))) (node (node (lf 1946361875) (lf 139651064135806) (lf 1946361875) (lf 1946361875)) (node (lf 11879702695) (lf 135802302988339) (lf 11879702695) (lf 11879702695)) (node (lf 1646729) (lf 6493893502061884063756) (lf 1646729) (lf 1646729)) (lf 8121131093)) (node (node (lf 33537051025421) (lf 954870335063883822) (lf 33537051025421) (lf 33537051025421)) (node (lf 1098981675319574692) (lf 846754799298174990) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820741) (lf 87970459942926) (lf 6241820741) (lf 6241820741)) (lf 2089087))) (node (node (node (lf 303109) (lf 3359031) (lf 303109) (lf 303109)) (node (lf 8265006124671624773784) (lf 1144000076923781148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021021) (lf 891816085010481203) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305041) (lf 7231970441589584003104) (lf 15101305041) (lf 15101305041))) (node (node (lf 9961448981879698046982) (lf 3309935) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879653541) (lf 810733702350274588) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 8117206978352254140424) (lf 1613893) (lf 1613893)) (node (lf 15302492332) (lf 108864268189756) (lf 15302492332) (lf 15302492332))) (node (node (lf 5838675991) (lf 878288799225069596) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 806241099449761800) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 6493974566855176880140) (lf 14832738501) (lf 14832738501)) (lf 2023543)) (node (node (lf 103914386186381) (lf 900827140340645946) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466535) (lf 846761396367941658) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 7305757407988951777294) (lf 15101255893) (lf 15101255893)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 55528894275619) (lf 94567664582700) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808193998979228) (lf 990899676335603763) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1603345245797105732) (lf 8781587015776552484896) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 88520417992845) (lf 3506553) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538393350181) (lf 6420241649148895789096) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 6936714436824497684488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 120959567364166) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 88520954929289) (lf 1144021518205829148) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 16577003528) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 7674638245168773726220) (lf 16040714439) (lf 16040714439)) (lf 17114833147)) (node (node (lf 34636831121423) (lf 1135014321366990912) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639529) (lf 882793492458659872) (lf 8120639529) (lf 8120639529)) (node (lf 6241869907) (lf 8781641049076476379150) (lf 6241869907) (lf 6241869907)) (lf 3178765))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6641602578041397330052) (lf 102264246042682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 1071965570347876403) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 107763145932836) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559497) (lf 107212988088350) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390243469) (lf 9297969755648862617644) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 103363220307976) (lf 110514274869385) (lf 110514274869385)) (lf 2023669)) (node (node (lf 102814874558611) (lf 1135014319756378152) (lf 102814874558611) (lf 102814874558611)) (node (lf 483379) (lf 891811141905858572) (lf 483379) (lf 483379)) (node (lf 8265082710607389065360) (lf 8781541968785162420236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2072827)) (node (node (lf 1318945) (lf 1144030866671910996) (lf 1318945) (lf 1318945)) (node (lf 138001394393243) (lf 792723697793630244) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 96767358402586) (lf 53332555767837) (lf 53332555767837)) (lf 3293461)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 83572548304920) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570810909) (lf 936845484885434416) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811278492) (lf 6936714450018637217824) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 6641539521041959993372) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559201) (lf 6051162634893771505672) (lf 12953559201) (lf 12953559201)) (node (lf 15436906664) (lf 8117459201921619902512) (lf 15436906664) (lf 15436906664))) (node (node (lf 3557007385) (lf 878300893584719896) (lf 3557007385) (lf 3557007385)) (node (lf 97318524477583) (lf 1112466082901360648) (lf 97318524477583) (lf 97318524477583)) (node (lf 12175328519692063621130) (lf 8117206980551277395980) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8389566517)) (node (node (lf 4093911069) (lf 878304193998700596) (lf 4093911069) (lf 4093911069)) (node (lf 516147) (lf 891811142040076302) (lf 516147) (lf 516147)) (node (lf 14295916741) (lf 7231862345302922264590) (lf 14295916741) (lf 14295916741)) (lf 17114816751))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 1008893187614048286) (lf 1335331) (lf 1335331)) (node (lf 106115557073053) (lf 1112510066856788028) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101206689) (lf 8781496943784004911136) (lf 15101206689) (lf 15101206689))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416589993) (lf 7084387479601361141788) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 8117261021547782684680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856929895) (lf 8781641074365243818044) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429659287) (lf 878300893853155356) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 882803942382665736) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832738445) (lf 7674566187574735667212) (lf 14832738445) (lf 14832738445)) (lf 974935)) (node (node (lf 121506840682637) (lf 1035935129162006586) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023615) (lf 1112503467505221658) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 7305793436785970806798) (lf 14430052505) (lf 14430052505)) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 55528894341157) (lf 837768496401563700) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 16577495108) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 7231916400593078714404) (lf 15369789637) (lf 15369789637))) (node (node (lf 114908697059465) (lf 3375485) (lf 114908697059465) (lf 114908697059465)) (node (lf 1351112876781576228) (lf 7084360464600666636328) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 7896134315035445444742) (lf 8117306057544056471560) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723713616) (lf 8781641085360360095824) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805780617) (lf 1026927928028200990) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783057) (lf 806229005090111500) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 7231970430594467725324) (lf 1712209) (lf 1712209)) (lf 17114816699)) (node (node (lf 10551816850933027094542) (lf 1026930679290298440) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12416622745) (lf 891811143248035872) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 7674566195271317061658) (lf 16846135515) (lf 16846135515)) (lf 3293453))) (node (node (node (lf 84122371432583) (lf 3293521) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 1135012668878323776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1112510068198965328) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 108862657576996) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7674638247921714299016) (lf 107214464483380) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686285) (lf 9298023798844391161900) (lf 11879686285) (lf 11879686285)) (node (lf 1646791) (lf 107761266884616) (lf 1646791) (lf 1646791)) (lf 2007219)) (node (node (lf 981871590655615122) (lf 878304193461829676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532083) (lf 990868891822161932) (lf 1532083) (lf 1532083)) (node (lf 1008921229187940496) (lf 120955675049996) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980598973)) (node (node (lf 35736342749209) (lf 123158389522528) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 882803944261713956) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 8781496940485470027802) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3473689))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 1144039662764933220) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504349) (lf 936847139790258212) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766869) (lf 7674737332057157451802) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 6912598055) (lf 1135030261064368224) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568160) (lf 1112519963803762768) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 120957285662756) (lf 16040911047) (lf 16040911047))) (node (node (lf 188435) (lf 117660831580246) (lf 188435) (lf 188435)) (node (lf 1433647) (lf 900825486107148352) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 8117504215927661133832) (lf 114912455598217) (lf 114912455598217)) (lf 1859795)) (node (node (lf 2214830107) (lf 1026927928967725100) (lf 2214830107) (lf 2214830107)) (node (lf 4094074917) (lf 16577036300) (lf 4094074917) (lf 4094074917)) (node (lf 14698602707) (lf 84671925010446) (lf 14698602707) (lf 14698602707)) (lf 2072797))) (node (node (node (lf 872488965) (lf 3440943) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 864776900026302492) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557187765) (lf 11811577904) (lf 106115557187765) (lf 106115557187765)) (node (lf 193520556802128) (lf 90170691190816) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724719606218145828) (lf 7084324429206577840156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7121298999747529801888) (lf 7674476113383164837896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255299691) (lf 120958090969136) (lf 8255299691) (lf 8255299691))) (node (node (lf 10182981046451145162756) (lf 1008913529116033048) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16040452263) (lf 806232303356608520) (lf 16040452263) (lf 16040452263)) (node (lf 1794255) (lf 6936669403027247153164) (lf 1794255) (lf 1794255)) (lf 16980549861)) (node (node (lf 4093878285) (lf 1026927929504596020) (lf 4093878285) (lf 4093878285)) (node (lf 93696104730989123072213014) (lf 9529876494) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 8781388847497343172622) (lf 1761367) (lf 1761367)) (lf 17114603713))) (node (node (node (lf 882795696314450053) (lf 3244349) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1368227) (lf 1035920282936459304) (lf 1368227) (lf 1368227)) (node (lf 139100905971869) (lf 1071960072789655603) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181492323) (lf 8781532972581023940640) (lf 7181492323) (lf 7181492323))) (node (node (lf 113811198828687) (lf 3228021) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550791331) (lf 9298023790048298139676) (lf 12550791331) (lf 12550791331)) (node (lf 8412634141899923931268) (lf 7231844327605877866504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076833839) (lf 114362363281476) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1253401) (lf 963877533110681628) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 936847137911209992) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465167) (lf 7231862344203410636812) (lf 5436465167) (lf 5436465167)) (lf 1693419988264583224)) (node (node (lf 990895282853224602) (lf 900827140743299136) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362543157) (lf 738678303241830432) (lf 4362543157) (lf 4362543157)) (node (lf 123159665344712) (lf 8117459183229922230286) (lf 123159665344712) (lf 123159665344712)) (lf 3424519))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 1035926880006225972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 990900775847247923) (lf 8523341855) (lf 8523341855)) (node (lf 1876165) (lf 7305757420083579682852) (lf 1876165) (lf 1876165))) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992677) (lf 783720900679024684) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453701) (lf 7674638242969750470664) (lf 44535120453701) (lf 44535120453701)) (lf 958515)) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 32437673631771) (lf 32437673631771)) (node (lf 864788446912544936) (lf 806234502648332300) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513271052884099144) (lf 7674728317161321299980) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 68727329235005)) (node (node (lf 87421577519247) (lf 1144024269602144328) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 990879885126164512) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 7674584209669826576410) (lf 1810525) (lf 1810525)) (lf 3260687)))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516209176) (lf 138551552344176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860061) (lf 11006271524) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 8117504225823265783834) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 7379454313395251101828) (lf 3244381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503532199) (lf 138548129792120) (lf 15503532199) (lf 15503532199)) (node (lf 12953575613) (lf 1071977664975962163) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 103365904662576) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 13087408240) (lf 10403111059) (lf 10403111059)) (node (lf 61026049777679) (lf 135800021213210) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 8781641045777941495816) (lf 1712329) (lf 1712329)) (lf 2007157)) (node (node (lf 1946378253) (lf 878300895061114926) (lf 1946378253) (lf 1946378253)) (node (lf 9002857885867424759972) (lf 806234502782550030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 7305631307199385174030) (lf 51132995625029) (lf 51132995625029)) (lf 16980549821))) (node (node (node (lf 106501) (lf 3309873) (lf 106501) (lf 106501)) (node (lf 123708011454617) (lf 85771571560476) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665309) (lf 1112519961656279088) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101305041) (lf 8117360113933724549152) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828892453707908) (lf 3391851) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879653543) (lf 7084360458003596869660) (lf 11879653543) (lf 11879653543)) (node (lf 1630403) (lf 6051171642093026263048) (lf 1630403) (lf 1630403)) (node (lf 16980222125) (lf 107764756545596) (lf 16980222125) (lf 16980222125))) (node (node (lf 1237015) (lf 107212585238552) (lf 1237015) (lf 1237015)) (node (lf 131403384938639) (lf 738665113665699848) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771277) (lf 8117261023746805940236) (lf 14832771277) (lf 14832771277)) (lf 16443547829)) (node (node (lf 88521223397517) (lf 1135014320561684532) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515671) (lf 806232304564568090) (lf 1515671) (lf 1515671)) (node (lf 14430036119) (lf 96766553096206) (lf 14430036119) (lf 14430036119)) (lf 139654889996480))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 29139809902627) (lf 900814493138354220) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808194401697948) (lf 936856486645727300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 8781541979780278698016) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354318991) (lf 3424633) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12483657890) (lf 7822176178857304195102) (lf 12483657890) (lf 12483657890)) (node (lf 56630687899719) (lf 87970057289736) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773452463) (lf 130855037943876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825475609) (lf 107212853608476) (lf 3825475609) (lf 3825475609)) (node (lf 11216124835161333678120) (lf 1112510063367127048) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448519) (lf 8781388846397831544844) (lf 14027448519) (lf 14027448519)) (lf 8389615723)) (node (node (lf 1302559) (lf 1035935129564659776) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 846764694902824992) (lf 4362543129) (lf 4362543129)) (node (lf 123159665246360) (lf 114358739402766) (lf 123159665246360) (lf 123159665246360)) (lf 3260681))) (node (node (node (lf 40134925950983) (lf 3490121) (lf 40134925950983) (lf 40134925950983)) (node (lf 125905692598437) (lf 954865385248292922) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 13289021510) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 7305793448880598712356) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559501) (lf 3506559) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548461) (lf 7822230229749414133804) (lf 1548461) (lf 1548461)) (node (lf 1477220814650114056) (lf 7231970428395444469768) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 811091)) (node (node (lf 85232590957988797898440714) (lf 954870334661230632) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446778294416) (lf 1112492471449255948) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 7674737324360576057356) (lf 123709085573265) (lf 123709085573265)) (lf 1711436586065559612)) (node (node (lf 855771900802187414) (lf 116561319690324) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819341499) (lf 16577200160) (lf 12819341499) (lf 12819341499)) (node (lf 68725718605909) (lf 7231916395095520575514) (lf 68725718605909) (lf 68725718605909)) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 702645114417414168) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311917) (lf 846775148047990832) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 8781641055673546145818) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 106507) (lf 3440993) (lf 106507) (lf 106507)) (node (lf 8486285992611741450374) (lf 774702706307989528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 15972884590) (lf 12953559225) (lf 12953559225)) (node (lf 15503794345) (lf 107763951239216) (lf 15503794345) (lf 15503794345))) (node (node (lf 5704458259) (lf 878287699444989976) (lf 5704458259) (lf 5704458259)) (node (lf 12819243183) (lf 103366106472508) (lf 12819243183) (lf 12819243183)) (node (lf 745551) (lf 7231763265011608305676) (lf 745551) (lf 745551)) (lf 8121131061)) (node (node (lf 51129237069837) (lf 107214061568046) (lf 51129237069837) (lf 51129237069837)) (node (lf 466995) (lf 846775145766289422) (lf 466995) (lf 466995)) (node (lf 7852433477) (lf 8781370833098833657870) (lf 7852433477) (lf 7852433477)) (lf 14093884496544902529086))) (node (node (node (lf 565253) (lf 3408183) (lf 565253) (lf 565253)) (node (lf 8265006124671624773776) (lf 756691608480841758) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138605) (lf 891816092325429308) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890896033) (lf 7305757417884556427296) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9961593097067773902854) (lf 3375473) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101716168319113) (lf 810733702887145500) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042054213) (lf 78074452492296) (lf 55531042054213) (lf 55531042054213)) (node (lf 16913105068) (lf 8781541995173441486908) (lf 16913105068) (lf 16913105068))) (node (node (lf 5838725143) (lf 878294296783290396) (lf 5838725143) (lf 5838725143)) (node (lf 26941189365801) (lf 846751500763291656) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679557) (lf 6936696424625011425292) (lf 1679557) (lf 1679557)) (lf 991351)) (node (node (lf 121506572230797) (lf 954870335869190202) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466519) (lf 936833390257528858) (lf 1466519) (lf 1466519)) (node (lf 14430150809) (lf 8117414147233648443406) (lf 14430150809) (lf 14430150809)) (lf 3195139))) (node (node (node (lf 79187223900077411688054791) (lf 3547567) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 29140078370853) (lf 94567664648236) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592315) (lf 990899678147739716) (lf 4362592315) (lf 4362592315)) (node (lf 1603345245797105700) (lf 120957017227296) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941055082509) (lf 6641602578033813061672) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 7231862342004387381256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654017433774) (lf 8781641079862801956934) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10805780631) (lf 878300893987373086) (lf 10805780631) (lf 10805780631)) (node (lf 97318524526737) (lf 1071931485487259656) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 8117360102938608271372) (lf 13893165199) (lf 13893165199)) (lf 16980599003)) (node (node (lf 17044242358287) (lf 954873085252239432) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 882803943993278496) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 130851414065166) (lf 8255152219) (lf 8255152219)) (lf 3195149))) (node (node (node (lf 9740205152082650513412) (lf 3178833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412526040113757855906) (lf 1135009370343440442) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1071965574978715718) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 8781532974780047196196) (lf 1892455) (lf 1892455))) (node (node (lf 114910844690577) (lf 107213659177000) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879686309) (lf 7084387488397454164012) (lf 11879686309) (lf 11879686309)) (node (lf 14027399367) (lf 7305793433487435923464) (lf 14027399367) (lf 14027399367)) (lf 2056437)) (node (node (lf 120409073885339) (lf 1144021519011135528) (lf 120409073885339) (lf 120409073885339)) (node (lf 417827) (lf 936847138179645452) (lf 417827) (lf 417827)) (node (lf 941365585509941392) (lf 8117504218126684389388) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980599005)) (node (node (lf 18144022470681) (lf 117660831383638) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325083) (lf 792723702357032996) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057693) (lf 7231970438291049119770) (lf 68725987057693) (lf 68725987057693)) (lf 3326229)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 756690508969213980) (lf 123705863954577) (lf 123705863954577)) (node (lf 95507501207548606221221916) (lf 936845487502917680) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298154428528259072156) (lf 7231862355198526914592) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 1206980094170578948) (lf 3391845) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26940786663433) (lf 7084306414808068325404) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 6493884492663606050824) (lf 106115288670369) (lf 106115288670369)) (node (lf 126459139653800) (lf 108863462883376) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 5704491033) (lf 878304192119652376) (lf 5704491033) (lf 5704491033)) (node (lf 105015240155279) (lf 639585917299965960) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695949) (lf 78074720927756) (lf 1695949) (lf 1695949)) (lf 7852564565)) (node (node (lf 6241394717) (lf 878307492533633076) (lf 6241394717) (lf 6241394717)) (node (lf 417831) (lf 936826793187762190) (lf 417831) (lf 417831)) (node (lf 14832804037) (lf 7305649321597894688782) (lf 14832804037) (lf 14832804037)) (lf 17114718399))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 86871083253790) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472877) (lf 12616958003) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843361) (lf 7305793446681575456800) (lf 1843361) (lf 1843361))) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653513) (lf 9297996768450533867548) (lf 11879653513) (lf 11879653513)) (node (lf 11953940565910645915652) (lf 84671522357256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856929839) (lf 130854501072956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446959) (lf 891787497708085256) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679501) (lf 8117288045344570212364) (lf 1679501) (lf 1679501)) (lf 2089207)) (node (node (lf 121508719763613) (lf 107214866874426) (lf 121508719763613) (lf 121508719763613)) (node (lf 1368215) (lf 990876586591281178) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 7674728318260832927758) (lf 15101239497) (lf 15101239497)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 864790094165835828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 1112519962998456388) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 7674638258362913259556) (lf 15369789605) (lf 15369789605))) (node (node (lf 97317584773263) (lf 3391869) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686309) (lf 7379508369780556333096) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 90169080578056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713584) (lf 130855843250256) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12416458905) (lf 107212987826206) (lf 12416458905) (lf 12416458905)) (node (lf 106114751766697) (lf 720652909616037900) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192783) (lf 7305757406889440149516) (lf 62128917192783) (lf 62128917192783)) (lf 16846119099)) (node (node (lf 88521357615255) (lf 1035937878545055816) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526441) (lf 1112497970349654048) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 8117288053041151606810) (lf 14832853147) (lf 14832853147)) (lf 3326221))) (node (node (node (lf 110510650499207) (lf 3342673) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526040113757855876) (lf 109960827371592) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356260913) (lf 13959299123) (lf 35738356260913) (lf 35738356260913)) (node (lf 13208400238163494748198) (lf 8781541981979301953572) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7674638256168252850316) (lf 107214867136570) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915460010125) (lf 98964100481076) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 8781532959386884407304) (lf 13490512009) (lf 13490512009)) (lf 2056439)) (node (node (lf 981886983952629915) (lf 878307491996762156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466531) (lf 1112510063635562508) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8781641047976964751372) (lf 5839167571) (lf 5839167571)) (lf 139105067049149)) (node (node (lf 53328528793625) (lf 1135030264486920288) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 1112496871106445348) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 7674728324857902694426) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p36619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215c41e480391b6200a82cc3df094d3cde2e886a31e6e1a6a82bc6a30d4219243485055844a1eca829c03d057609fa7c4c4ad0a6a143401f8f88a0a312b429684c49bb3376469b8d27031a35826eccdd90312068c6fc4dd99c72065c6ec504f8f961f5e46d87d6a09b18d42b9504b896214aa824c4ad008a131a823c14d00e93be61be8ef8916708743d84891912222cc42f5045802e032a821d0431afa06646985043832a06b470a50418c82408a81fcf3b069940f619483c486631e7c19886d6a06711b481981f2a0770f84810816287f70df423983faa06f40dc0d0818b034a34ba81cc32d1ded40de81b81ad0332348a81bcd3f032a377a4bcc96512fe0cec4bc503586fa0fea819c3af094d40c6241834ca05f090c16748a791a2229a816c1a7035635da815c5491dbd40a62c1870c918323043795027803209e2805c32d2015409644688788fdf071c054407b91b61fba03cc07b000201e2811c50f0af540861dd84a6a03f0f9c20f501d82561fc646487f0a037233c44b48019002236442c488791a2221a13dc24304f5406602c80dd0195405e02c80d30199405619686d6a027016401d80d3011d40462ef900f8c621872408c84d10214036241820ca0170b4400c80d0a0130f9c1685007839e0832802ced32007151476c5001821204927ffc52f0c6e15d27fec01f0a553fee1f382ce9ff3144c2bd4ff78e521c327f2c0411fc93fd6259870c9fe70e1c2124ff185d23d227f5c1af1fd602a2422c8db10893fbe1f084a69fdb125411c4feb8a4605f27f4c52f0c6e15e27f3c01103013f7e02082431fbd212645988488fbf21343ef4f8f8b3e186228cc5190a2e3e3a7f2c2e9015d3f8e3ce86d69fc30834407c8b3101d223646d888c9fbf0ba413a4fdd80b2040a7edc32d1e913f6602c80d301953f5e256853900863f5a441c13711053f5e33784c69fab016406c80ca9fa7009c0504fd1905e21f27e7c24300453f3619180cc9f97009c03b4fc983123eb40848f86900f22cc4034fc784860b427e2c03f01211de63bc87850e193f0e1738fc1848609e224ac49509460f127dfc38106fe008a7dec2a304bd3eee34384f309bd3ee60a3820701220a641a84fb7865a0332417c895105d3ed643f88930aca145c2fe4f8380663e0a7d9c0111f6314fc0574faf8a7614aa7d6c097005e066c04f4fab83c607941e24ee3850a3b8a2b5c6250ad53ea629c80ae9f4f1d3439c86c50f2d3e961bd83dd07213e8e03a87e18fc223643e44fa19a6a065c717487590ea14727cfc85b10f13e760198f9b81423e662b28f978fbe213443f4f6981421f6403b87cd91921f32473cf6911cd3e560d18df287d70dd40b383ea9f270dd41f541eb875e0eac0f54f9191d2239a7c7c10902d53e367c080a09f171f8c42dc8db10b53e262cf84c49f0f05ac7c2cf050fa93e0e04f84b91f031f7c42688629eff21a446487e49efb1cec771483f91d220fa7bdc65b0e193de622486b49eef143c2b94f7582ba02327b9c59b0e1907c639b83cb03e13dc623c86d491071cdc38a857f0e8e3da44414f15854e0e9c78a881c9edf1cac1c94f4383b60e9c7a1880c9edb0a0c7af488191c222027b5c37b08760f643958390906b0e9c3a388351ed323a44654f5f87aa1cdc7af4f679eba0aa2411c8bd10453d9642988cf91a2233a7b1c1531ec31efc46a439586f60e527afc2a90e8e3d7641188bd11a53d6e1bd83d9072122fe1ea873706e61c5c12b81f18e8e0e2c41888cc83db07b41dd81f090ab064c69147c18f822152454c62f0c2d222644488bd11511f163e288bf0de520c647088309eb31f1441a83a69043234441048a391d2228a45dc8bd11751ff61e982a902a6208c45e87fc9eaf1cbc1c94f558a2a057404847ff89ce2d023dfc7bf0ffd3d4e1be873f0eba1c321c7c37b071d0e4e1bd83929ea31d441f4c37507d13d3e28a808e9e9b23a44414f4b994e328c2738ca49e93090c1654ae395c6049a120c241052d2b8e42f87f391661fca56ec5df02f90e361bd838c953f2a7c56e840715c5213e1d38f15109d3d1e250849307893d16181853f008202aa42ec8c910b93bd60218ef49e87234441c44df895e137a7a0c0430a7202aa17ac2f501553cfe01882d701423cf61a58f3b8fae236c4154f3981960334047808d028211dc79bc3e31df53cd618d86d48f7702843ec87bb10ba12ea799c7db1e6322cc4484f2f84921c32796c2f10d693cae01c84a90976099c794c8611037225440d4f27861a02e277fc0311dfe028604b80a09e4b00e415184e91e47013403b40b9813202e2790c31901993c7e00c80131e3b0afc0474f1b8b521bcc4428f1991c22302432c8d910c93c5e40a88db0f953c5647488349e270c1c1b44f11829a082a781c02100263c0a787c05301713c3615d808e9e1714c42a885769e131f54783c8d90fc105560aa83c49e0b23644004f038a5a131a780c53301553bfe1318efd8fb2205e46488168afb154c066457b8af6147c2be4899913622622bfc57f0b513bee3a0828f07893be623a875d07f53bde2ac80d08c2b10d430a81cc9deb14e42634ef388b608042454ef18e7e1b3c777c2950d213bb62d9813d0ba13bae053822103993ba61e3837304ba10441c54ee7857a0abc1e24b098e761cf45844ee5878e0ffc2424ee38c8619f23a2c7370e89) (ReplayFast.packedGroup 6 0x3f3c191906103ca078c7d58ee7093e0db289bc32d212544d632182850cfa1c7c899c8a510e2195a898c53b0d62412e3c6877b2056412c386512f8956449a896c53b0cca196c815861d0c321dec7b9512b85ae3c94894d04f1fa5449e0d48595118d449642d87cd21d743ac7e9512385d61ad2265c0450cea132a890c53f0076447e072911d85e202aa7ecc5591fb123a62aa88e8a237165409350e785ca0afc1b4474f85d6090c15d90e68de71d3c37986a8a23312e450c812114c1445e29b8667212944567848f0ea2270b9486c51118fae0292887c7810e19443629d87870d6113d629b84f50cea4252885c63f0f653fde257853709e6199c29584df09ba130c35886850b061d5c7fb51098c7e441e3d987b10eaa1e82882c7570e19440e23a875d0f413dee3328f7aa20343e425d483b8cae227c41d50ff8a3e1ad287ed02b0a5543ee0658061078943de81a87590d6d094e01484e921ee12e4129885f0fe604aa856c54d215943e632786b4a1ef12a402684e90f7a218c25c50f5a11612e2879c59d0b461c320adc5d902dd05560ad8154a1e3218c877c7df013d43b625c886510b143ae01984e91e3243a612c84baa1cf00f43348278a1cb19a435a50e3860e424a870c47120693cbe0bb85e10bc63cbc16750df90ce43763eb809ea1b721943e450d98a6e199c35a50d78b2a12e2861d0c321a1435615d808aa1a718fc2e850d18212064c0b550cf8ebe0fea866cf07016d432e40387e7016d43263f180b6a18f18cc30e50c58e5a1692861c8012139430634384daa17f21642ec87c6a17b131c26290bb8b3a1cb432e870ca1730c1c05c50b78a1a023285ac05f0045201608485d90132201418380b90fc6200c00690971ff708f47fd480585960b3411e83e70f7220140b75009847a4022859d08b097542c6084816aa15f0b8c7a050ad80963c9a855c7a10f59197e122865ea15318fc2e750a782ba14542e850a581e208e2851c55700ca0c1c06850a180260b2a84fc84f090d42762ca84bea13719dc34d50998352028a84bc5d920db04240b747958f2a1b2a834c027013d40562aa86870da9402e18c836ca00b012c05b465f8cbe400e341864c9f9f037c1918559019d095612a87b49f93012c05c4fbb8aae01940684f8782ba173a7c1c689052d3dde01780a09e730aec0484eed861a3c3a772c007016d3b8e27e84de91d31a1c26f48e18aae019406548df80961f5446dcf070171236602f84af1f9d23461f385592015209e01388269193016479c48c7812e3e0a462c09b1f911eee01987ba91871d0c77648c1805e3e1a45ec54320d922c62a1906883e31c5c0f843318ab20cc2457c63b1eed1e6639d8ee28cff1cec33f46818e761a0233dc73b0cf519f639d867c897312a425c44bd895212f225fc4a9097d12ee25484ba87db0dd41f645a98e7a16a22bfc73d0afd1d2639b87488e8f1cdc3a347398e721e623cdc7390f351e5e39c879689af12ac26b4169813605a20b7c09b02dd05b604d816c89a312ac26844d5895613520b5c09b02d502ee04c80ba87170dcc1c540b5813202d205bc099016d134e25584d29143115c772409f812e027a051c0970145029604b80a490af215c802489b8ab2405242bc543200521362aa8fba9087215c42146f391a21bca3e1c8d10f851ede46887b68f7b21343de4809909a20223fbc84d0fed1fae42687ea8a3b236c28e400d91b6003240ac8db1029222e44d888a90df226c437489f917a2282436c8bd10d9225647088c09073238441c487391c2237a438c8e1113d2096470882480af23a402b480b91d2202a425c89510951c9646487248f7323243dc4869919221a23e3c8d90f8d1ed646c87b48e4b231c39246f391861bca41dc8c50de51aa645886a8907322bc354451d90e614723e3c8710a390e9e41d83a68f8720e41d340578f86015a3dbc7c700ad00363db800c8f7b1ef400647b98f7200323dac7b500193c3e2a580991e1d425601f84c69f4f11947d344e3895e138a26dc4af09b51e8639f87a08b1712c42c544c5895a13121c8c37b07213bbe3a08eee8d231d043484ee98e423ba2270c4af09c1137625784dc8c9b12cc32644c3895a130a264c4ad0991131e25684c68b671d0c2d950618ab2418280cc5532031424e1758f4896131cdc5844ef5895a3bd2848c58d0c31423e03285571e413e1e04b818f02123e1c052508d85be3d22845c85b0f95422616f8278a10f0ad413c50858bbe3e3e3198f8ea1071554295502b8bba40aa7e7c03d1f9d42060ef83c49f1f14d47c7507f8a3e149c30c48b5912a22d283ec1470b95132e29a84ad0b3e132a83dc2df06323d22127c24f02493f362ac8fcca0f303c4833c51520cd41de3ac82ce846702643e587e300ea02dc0a381cf046541d632782990cee1a7a839c0eb0a7a06f4838c2e3015941b604b906c9e2b039483848279f9601d41e98f1486270e9c41c88d1104e0c4a838c53d037a41be01d80a8a0d7139c019906b0acd41b6013906c8fa721343e9506da0d241ae43c87d7013d41a62758566a0cf057404ac2bf0127024c0078094a0cb12b429a859f008a1312831c31b05953c660268fca906f0e9c3798f19106d09fe15c83c484ef09fc0098276a0c3018c19780cca0bf079c1e2502b8bb61c32802d02b2009417616083c4a0b70e1c095483d874e)) (q (ReplayFast.packedGroup 6 0x4b6e40387db014902d602580b4a5b311dc23982d0a5af168481552d58a8e02ea969c5470acd4b462b3803724e14b3e29186b0a59b1c443b548218e2e2082965c7510ed54b2646788b8a58f20fc46e52c58a2a173a961c0331f1a12e2960c5430acd4afe3a0873f0da14af601592bb809601da95cc523015e004c16752b780ce137a3ddc4a90f754ad68458f249f173e2c78752b3858609bc16752b19e0e3c3a957c011001e051226cc5b309b21742956c5510ae5433602590cd0fa94aae01d80e501194aa60d492771e6617f2953d27f09ce4a9643c92a390b6435a950c7d90fae217443c84b90aca1634311861aa53f014c26a529da5023f4a30dc61b0a4618828eec18723b94a6e2998576a53300cc91b5297811a023c14591cca52b3cc430151e78076479a949c5530ae90be60e082f901594a4618c849906d54a3e02984d2a51b425c09584090c0143462ec90d0a5170bc416752898ab23f52943c8910c0120264048892a50b12e444885fca5073e5c2b45281804e012c7e480b71f9601d42318131066e0a0c413527f89ce489293ec52307e249ee0c09279803a0b3a93bc02f24eb06a404f5273809a134a938cf9f097149be0cb926d8066027a8efc14d030e042409387ed1e0e3c148ef51e78a7e479a80bc559202d3d7e0388f5ea4d704c40ff8152a4d31d5c2954217842e02fc0f9526788ca1e5a932c00f003209f2931c50100be23a2930c4e70ac940d62349034a4bf01942ab80cca4bb1d343cb4f619ec21d1a92dc72b0eb240d41d5847121260e3a243c45b090d496638a923ca4af05c41fd52558c7e172a929c5470ace48a405c482581de02b240fc5310ae50b7615382dd104a207a843c045048619bc84352518ab21b52927c29d026a4912926d21d11610aa615488e2a49711ec3d0521f8c62487a924c0490195491e3b186b685eb010417a52458dbe22e478dc8a7110e19f437785a89067013478d438b84b60e2c1538823106521c615388710cad49063199240a487177c30c5241894a48fe3c387b290e321c440f523d8e8e3d9424250478052411a91dd2391f2e489291cc027246f068c04f5235a4461592919c15f02ae0f12918d0cd0f9148be3dc87d8a45b129411d522b894a0dba914c7eb10fd489e3e38876a193042486452258c4a1592911c7d310fd4886026919f804e467a90fc7870c2d4876434887aa04b4094301521b9f2e028290cc5d90a39485e7838828a42b3ca425d51f98e5e47e2909c4bb10c2218c40d87d304c648460048076a41f193c3b186b8a41b1d6481a4f179e2e098a905c6670a123bd288ec53f223948267948262a40b035c902520785320da2902c2e30632033400c82caa407001c0395201907a235a8ffc0530a9602da8fec5af09b93c6e2eb85d5005a13a42698075026a12e425d84d309aa164c3218f1aa3f7145404951f984e60e3a88bc50d222d47de18680ba8293052441b48c989fe155c02f84df11921372793c54d1e4d20861e587468553208415451f590be218c3f987d323e347c409351ed806e013427491eca3e713f447451f1800e01d28f7c04b006e47b682391eba116435e01b90d6a3d321cc3b551e781ce479617e80aaa3c7178c2f091e18cc219c438651df809614628eec0290096411c3e587c910063c1c28c51db83a240128ecc59f09e2131208dc11b04cd432604d84ab00a6074400690c8a3af010c29c859f0a1213128eac53b0d69474e3278efea3a30a6412f51c180b247028e7c1470121470e01f84ad0a6e42542628661238643ca3d7c7870c621eba82ec2b120b947360b081590789472e06d831921cd472625b89cca38f05c4168514b8486452a81ec325207947162d384d0a387178c29551c181b63c828dfc7cb0fae41a28dec7d920d146ee3e288dd0ed546e63188616849f093c3da519f8336467a8dbc06100c60f1282fc1e920bd467e8cf809ea36b02348da8090a19717640e890cb02d546d615f80fea36720741545083895e420a8d8c667098546be01e808d01220acc07f51ad80d20f1228cc1d10a3202da8d5c109024d46868d087e2a353014c2a581d10312469e05b8f09013d42261219088a34b012c03a51a3a2e2027a8d0c7d71f59467e3ec87cd208d467616582cf0516466e2388332a31f14fc8c7519980860bc47d451978596004c05751958076039405451938d0e1a7a8c8c53f1fc9463e17880aea0e314fc0759070a31b3e0484e518b813e46263f987daa30f1a2c270518585ae02828c1c77b0e1a4606342917f8492193212ac255025545f631987870c3945be8b78f0e812b03c404a50d5807a43528bdc315059545e63ac83faa2ef03642ac90611f563f528bac0d900b23ede2ac8fb6a2e702848b8cf81097545be3f187d7014145b6398838ea2d71cbc1ca516984ea09e43398390a2cf1e1c35b516589aa0c1c8b1c6770da944be274912ea29b1564334914ca2c30cb4168515f895a14dc295515d8bc60fe40c0515b853201da8acc2e50d69454e29b9152a2af42b43f08072a2ab007413c51538cea4122894c2d7054644a478c51518cd20ad4351514f89aa3dfc787514d8cbe44c28a5c2eb04f145262ee85df2069451e16b82a3228b3f4c8278fcaa2870c1c8a0c2e5059544fe0048efea27b0b4c05051278952449a89dc1e101a144e68158fae9f9f178438641e381be) (q (ReplayFast.packedGroup 6 0x216425d54438a9e13ec7ff5441805e027aa1ec03306f20dcc93b859528794636019918d24ed50fe1bb83730062099aa1ec1a9203b40743ec5091a68e4244936543b8952231a7d4c0431f5150e61bc8373029a04927dec37706e63ef2a1bc37706e600c412f543586ea0dcc0d08483083d462e1bc8373005e462aa19c04d25ed50c69529224a85f150c275933ea85b177c0dc861ea8570fbc1665429860a02aa2bac52f0ae9509e1868f3ea84b3e0484c5423a39a02429d7d3951f2e4eba7bac05901b23dd2a10c0210595507e1788f00a64b03a4992541d82fa506e29380caa8330c1c7e454178a6215e2a0ad04f00f1504e0258232a82314ec30c540f80ca47caa06c53123e30bdc8724ff58bbe14ac7dac4b11fe91fde31284ed005a16540a6819f1f6a1f4c3fb91f09faf14247eb51ab830e46aaa05c04d208d5026015940785464deaa02c07328070024131483b8a0a20ea903c307240d20ee337883a8b6b16d426e54018c9e130a7c7c5df03663e3a9ffc2f11e814ff607790aea7f7199c9a253f98a6e141433384c6a7ef14dc27891b0a3b314d48ec524390b2218c42e8f070fa621ec05c8077067a159a867c53d248505e60bc90cea413482425d48258a660b8c41253f58086167c99153f38a8e48929f8c1b71f662b729f7c63d0af54fb616b80a4a7d706a40d38cf2a7d30c6c84653e18ea21db238cc719259540de38c93e09bb340dc6ec53e78e623e929f2c2870d863df29f1c3d50e8d4f863a8840d0ed54f7e1eb92faa78b11849e24f51907e3d429eec3cd27b71c5c91e53d98e221d1a9ebc3d927ab1cac1c753d3856609e239cc74d0e714f461d387bf24d543368669068a79f21cc4664efd9dfa099a9e6d22f01414f2e3c5861ca37f009c02591bf00ed4f261ed872f04e20e4a8dec7b923794f1e32791a2a78b1d4c39c53c38fc6009c8884133809e01443e1410d826604329e0c54b22c94efe42487da821b04c40868517016d4ef63988f5aa7771e2435b53b98f261ada8c5d18b0249242648480229fd707840d78feb0152005c28f80caa52f11dc94b4f0181d23c029dbc3511e76028a9dac29506654ece1f183c4a76302ec90b834c9fa33f441a653af8346028a80bc32d202d4eb60e8818901761f8c3eb8803013e000c0b453ab86960f341a6503185aa40c29d4c1c127254e9e0db80aea74b160c2d953a3806246129d0c7910e1905ae0c4809e821b0434098816aa73f0194011529381c24a4a9cec2d526a14e6e0a682a300e54e6690b834aa72701049c9539785da02ba9cac6250ad14e4e17f80aea723013427590469e23067c788538f87c60b0a9c6c7770e194dee02684eb26f54e2e1df82c2a6f74dec458538987ba0e32996c14d26594e1e1e291cd0582024a9c2c05f011d4e0e1fb82c8a44f051c1074563a44e158a850c2e32141074e02781d3016d48c69188074a04f003c8135089807a42229c0c05f09bd4dfe0f28ee6a6fb151c025856726f7488c03b537989d622c49118f189e0300ec7804f3d861a3cf405153778fc64dd63eb9276a6e7043c0ef817ca6e3292c520936f87b60e329b6c1a520194dae03288e8a6d30c049a053678ce6198c3865365a50649da9b1c5451d9d4d8629186b4899300fc264535f88ce1e6a7fec3f105990fd62f183f51ff94d7625881130bc205f429581cf0a8202da9adc5310aed4126175902e907714b482446a78d4e20ea9acc669240b14fc18186b4a2cb014c783886522ca02e2850c0d70632481485080aaa40b147c902535785c614fc9aac0ab002643de16582cf062e43da9a9c53f060a02b29a8c48306a14d3e29980ef05e94d362ec818d02d54d2e0d080a4a69300b427684b8a68f00cc25c53458a12167c97e534380964a0412c8fcaa09b14bc826534184860fc416745758a9e18bc27b8574a67f013426a5091830a424299ec52f115d4cee327858d1e6d17ee25c88910bf54ce631d857aa66f19a435953358c761742877c5ff21de224a999c14704754cc607b857aa65f1c1c37c932f0a5a1692997c7070df2192426385a4a65b0a8c03c532b9f0a027a994c7890d65487e29d921ea64f04dc2bf53258a6641ba96cd2d903e5461e0349186a35b019c8d653238a721312921c1b724854c8604283e302c541f62d3907c9e6f17442e3813d1e6e1a8c1d5808502c54c7e1c382d515454c760258547246b48d403a48c39186171a98dc04d09d201d298cc2a7262f3d743a35315870e0b6c5514f999f32027a989c18924d94c46032855709b943062aa90c0a61f096412d84249ffb3ff40c0530d89da1592985c38714454c262a286db0acd4c1e0e88168a403115c900528f8a964a3a982ca171446048451553038a8e1592980c1a7013d4bfe16d80a4a5fb14d426152fb8e2a1d1a974c53d038202ba96dc73707ae04c43e14afd809648c403b4af9821200bc96d816e95ef0df41bd92e895eb2bdc57e8af507fe2be257bd2fb15ee102457552fb8806105457452f9805a42cc97bc4ed005a01d297ac03301414bce2a380b8a5e3151c7d1c04b1f4602e2977c32706560f12976c1bf25d71e2c30d52e9837e12743c5844ea5cf1974341917e906b0dd422f8834a5cb0f5c7b0cf6102a54b8e25d8f2904d14b8632d902a994b012c0298ca4a34700cc8d152df8d0e13f4350413f827e008a96ec4fd0d35) (ReplayFast.packedGroup 6 0x206c0c487dd013d2aee5958bc7176213b40c491a282d70ddc1b9803304ca2f0c40d84ed0fba2c940b58b22956b2eb47c28be695572aec55a86c5155530460d18189177d2f0e1bb837324292d5e18c82cb0032036c1bc8377006612a404b8bc31f9a423c2be836916ae321463a829909da013478c87b50f912f0e83d837101be2f0c6478c1117e2311c9ebc1a127ad323e18c82cb048e00641668559257e226c77b8ef908f6079c7738f4706cd2f0e18c8ffd28722f0c7c293b9191d50e618c942ba4a21e2424d86b328531a541b35215a42a09928e0c5530a264d6a06dc2a92396036c7b78b8c81b70aa48e580db172a069c9eb4f9f8066139c7cf92c081b74ee48e080db0552472c5ca82a9035a4f5c3a78b8ca383036c8e08c390d6a193c5f694178cd2302a06dd43d05522e9406d91c127bb0c6435b82cd085a0daa9ebc033013e1f74425837506e60b6c5f693cd88464ef632793a98ec61aca8e0c2a90a3e47049aed43d1749482601c9208a193152c864525987a2496285ec509217914660c38518a197063486550c3806e430a9a5c34727b949fe2a1927ea5f313b497c4af9831e2be278ec5131e394d0601494389f7b00ac7de5301806e4c02389c7130e8d4c8e013934aa3bf00a48ef52518646494210bc477042d427601b909c83e30dcc0f852ed85de50aa94fc53f28513fae06a8feaa4df117439c525b8a964a7a8e8c63925d90be629e82f8a10f0b7c84350e58862496a84bc193212d404629e93a8991310e49de4c6788764f5a5e0c04326452d161b88bb1161e4d9a154c2a9167f0bbc378d3b90de11fee019944c8de350f464446219f3e159a210c49906dd0aa6633853b20221bc4210943d006612a404e809901620de41bb87fb0c422f0416982eb01422cfc3ee87d50fae12bc417881b10963c1c3da887900962ccc59182a90bbe2c948418faf0366324c2a0854f061a03f45a280bb0db615a40e7834d0c4611f411b4bc198ce14ec8728bc0a3171ae4238878d230b0ccc1d682ad18030e4413b4bc18c42319c29d90110de200cc254809906f20ddc8c280a10fba1f5440d87b50096462c59546218ff6319c210803317820b4c17580a10fba206c31082d3180250fc8d7c64f22190aa61cb86ed073e1b9c1ba837706e60684a1a842317ea097c1548768a31743e4a1f518585b20b6c5fa4c67a0221bc4210943d006612a404c837906ee308c16c80a10faa1ed4029804b18ce18845a5513d8bbe420a7cfcf9f097540461729010a14b13e4a2b4b3f806612a404c837906ee2cfc600804b05b64f32808c6f12022429488cc53b22cd4296a1e84a901322d2c02581a7245d40461728bc09edf0afc3348c358a2a1a8a5e0c7fb178214ec37884210d6a43943278bed0c4230025f6c03305b6512c0504bc1884250f43108c668ff71bc4254803301320de41bb80530f6a1f5498046f18de230545e0804b0ff62cda5e0c033095202641bc83770f6a2f043ea913c8ff7108402987fa978350f461c853b006612a404c837906ee1ed43ea91850d6a2d463348bf88de350f461c8421176a14ec58a8033095202641bc837106ee0b9435a86b70c9e1c9c32d877b0e1a1bc459b804b0f7248bc3f2818526b91bc6a1e8c39084200cc37887fb986a188628086208de312a404c837906ee014c3da8859097613942738eb90c5e03d42bd4421831e1082324c0f7282d13ee2a784fb0aed1086324943d191230fc29d86f10c721082378c58d2039108693687d5287a322404c84a9245e012c5a8837906ea3c140b785d302d2073c3ee884b06e6185c3b184230842462c16c847d028e4294613464986f20dd40c7926d0faa3c140b481d117d9188632486210de21dc60cd81a7179d1bc6058943d28a25164324862100be01b42668033013a0e841bc839f06ee0dcc936901d0fba1f6440d87f1024a051c8d787710de22f3c5e380ff05b60cd43fe825e8ee349b43eb88790fba212c2a3837506e61dc425b8565040e303c61f82db083d1dc693687dd103600cc1bb8373181e49bc61f4621a87a322431081b9178118863c9853b0ee2066c80e858d0c6218823b8c7930a7640445d64649a0f2017c036943d06e21dc43fd8b0f177e14ec3198793037e188430e85a10a4e0bbc81584df0c921ae23fdc15d03621fec29d86330f26177c30e47fba87a00cc1bb837318460bbc9a083f118160b3c8c282d700261f74048881b23a11dc60fa943d00660e841cb83790dda1b9c1ba83730ff63dbc61c877118453dbe29d86330f0e29962ef81b30c391fee01983a1072e0de437686e706ea0dcc5d98bb50ee34c040d382d90fba1f6442587f1084604940a9876910e61fea378c06d00660e841cb8379073e1bc41b9926d203a1f643f8885d024a051c0a9808d01261fe43fd803d114621cc3b89119096e19fc532869514cd1dc637686e706ea0f6c1c68f6f07fa1dc4519842f14ed5166a288c7ea03b00cc1bc8373203a49b2a28d43d28a23222a2bc54f26b5515607a935aa8a711ac19954518a9e4132a27c7930d71510e0799442a89b461416b944b8fba206ca1f53b98a764ee2a23c4af0a9e14c4295527987e249e40bd4f1d81ea3c72a1ac2d9286949be16d82669f0b065c9378f85288d512618d8ffca88f0de41ba815aa45f0de41bb8033245e49b27b8cf710da14f4e01e93d2a88b)))) (q (q (ReplayFast.packedGroup 6 0x12dc2b2426586323ff20eec38106fa06020b5d08b2691015e02b82d300661bc405087dd10960aa40b5837506e60bac1778b8d172a1fec32781a708461d8c358853b26b90656273856682d706542a9826502d603847f4416b80ae0654169803301421f740ee82ef109605aa0eec39700ae0dc40ee439784ca06542a98c270c6e19221b8c057032a0bbc33981a106e107761728bcc832b2cfc3788c7f04ca1e1c02b82d3006602843eb88790952025c1bb83790faa1ed478287dd1096206c132853b0bce0aa41d086ed073e0e74373837506e60e5c0fa88a9187e108c20f876911c62374405819503ba0bac5d88fbd286e1edc1a38aa589ce4b020eec1dd02d106560d981949153069c61f439780ae0b4c01980a10fba212c132853b05d60e5c3fd87718c9e1ac2378c05705ca309a339c2e5182905ae0b582eb072d05ae02b82d3006602843ee881b1f7a2b440b580dd166d0dc602b82d3006602843ee884b0a620dd41b982e5182a108c3b18bed0d6109961328371167e50f402b82d318720bac01980a10fb21fc43ee881b06f20dcc6058fbd286e2d2c14c81a7024a03640a391fa86e3099459f8335173d099663382e500ad06562ef90c682d700cc0b540578552015c5d340db814a4efc20f406f836607848228adc80af015c03780e10aa63fa4589805700de0384298855301b619cc378864f06e209940ca8f85035a2ed20cacc39032a2efa1b8c64f0ff60de41b88377006612a404b81e10196005c02487b9245e1f640c280a102fa05ec16c85e10ebe2c549b38bf88de3076402b46738952025c60a8c2317ce06b40f09249245d09968d184e50c7a4a4a037c0570a620dc41ba8373006601bc13286f1154a193c3fd8771013e1f743ec884b10ba0e5c25f86730cc6163455a82d9286a108c588876311512ad632787fb16a12a968ea82648de301bc02b80db17da0762132c06f00ae14c42a980db0de209940ec864f23461394218c63b0ae50e5e5fc9435178d09960d68b0d179d076629886b480df015c298855301b600cc0ec864f072e1e4c03787fb04ca303c33986630862027c3ea87d91e0a217425f858d154a1e4c2988371161e22a681588a8954b16341bc837502de174c45444318c9e1fec1328c0f0cc619cc1b8843103122c4481590491f5e0fcc54ac4b126cd10c6331867306e22c3c81590491f5e0fcc2588b4484cb193c3fd87930a6200cca16858d097e218c3ef93691f5a2f1a037c7930c9e14c45fa8bcd06ee0dcc01984a9012e2f0c5d981891656027c91791a3039e1f7480c881b166601bc132439783b2193c06d8c670ff6438480e81d980ae07643c9839683b3015c0ec8ab5287a10c20ecc1d9191d10c60198c11013e1f643f88bbf1656073c80c9341169507660ec805706ea0dcc16b93a30fba206c7de8397152a2b440d18431086a111c574443186ea0dcc551843115492b4606e8b24952b2d2c06ec0dd23810e5e29886b883b3015c298944f01b6319a02bc0db163e193c6028b131fb607d458f864f01b60aa41d0839706f20e7c1ce837706e600cc254809717da1fec62384ed09ce2d4416c80a10faa1f643da87f10f6e015c40687f902a6076490a8195024907660fa816503c207645688a9526571cbc7d24fcf8bc63f3a589d3b9162531d60c7809e96272c7c3278b130ff63f6c63a90e1a42a3e14a0b4b139fb62c7c06d8371162643840df90fb8c6644b2870c0db1fb631d45f34fdb963e438432780db00662fb43fd8b5105b202843ee884b21f5311e3fd80330976218c42e87df10f6028498482d9188e3f6c5fc50e1a7724382602cc1d0ff619a460252158cd22ec25e1d42d0b1a2f0a870c0db21c22e7a87dd4350cd22f1a5f6c64f182a2fb45fac66917e9438658f80db21c22f9c32787fb287a505a870cb1f203b193c06d8c670ff6323e9b4943d1815321616790e1059531d60d881e124f1319ea1e8c2297cf2ecc7c28c2297c314eca274bc3979a066c80e4bb78a461ae25d2c5230f121ae258fc0db0d661d8c99491d5287a2c7a5cfd43d0de12c7e1ba8373006630e461182d901421f7442581a708451bc60198c3918462f9c0b5c2d9286a4efc05040db82d60aa43788b9501b62e7c29886b50c9e2fb43348b8c81b70aa40b586f1172a036c58f84ed174a193c0d391a2974b0aa40b5943d23aa2e925d6d283013d2d5e00a802104e92cae1bc837500660624995816896471cbc1c74b199f5643ea55dc44d02e21152555c7410d390fee343925082d70c641658019059a41ec1b8837316ae1aec0b580c9019a0da41b5846d0a3e4f7435b91030eb2319c81a925703c2079c5558ee70f0e2c34588416b96ae41ec18c80db01c6037c0b583fb165630145e38bf909da15140d0923b2346302c32791d487f70c64165801920f62d5c07180df02d60b3406d8abb07f60d9c58c864f17da2f3c59b84ed0336468a58cc6bb06e61ad4359851f0a761d6463380d124ae440c5558b0d179e06b45f34b0d8342068c61c4abb97c24f5c75c43fb85320c6483d80e301be05ac06d803307f6193c5f68bc309da2cda1fdcb570a8a0c6483d80e301be05ac1658019059a036c1b886b50d66147c29d875901a211cc1fd81e71dce2c345888b1909da48ea0b5c0db1ffa4ca4327849b06ce0a640b58abb180905ae1bb8373006605ac1328be1176e) (ReplayFast.packedGroup 6 0x19dc35054d385f64ca2a68c03301421f6442e94af0975533e2a28dd6a99b00cc05087d910ba12ec3ea88651e0e4b0ca5d9458a9973c1c43294ba8c8b0a043228870a993091c168439d89fa0e72a55cfc9060e52aaa63c185278d53162a58eb4a98712eca60c64f22b152fe9e39158884303dc21054bd8a021372a5dd48b293d4bb618b92eca973468c3278c34a7534ea415441fb83f6080c91854b7a6c217847bd449189220dbaa5ac7750e1952ce42c88631e0e1f4c90354b1853252aaa57c64f295b14ec8ac54ab894a0d9aa1ad1a50a8e4c0c05b81470c4650d2a54c49b0f121eca903d2bb240e3f22a53c04b2576151c90380b8a94b0c1c14c8366a9473c1c7e454a18f923c6280cc6772031527e92d928f23fe3c3c1438f7d11124c9aa4ec46f0dad526e5c78f0f1805525e250836685e70bcca4b549989360dbaa4bc49b28d152563a086a0a927073c18380baa9230c6c1b4548fa7e652367cb9298a9173c3c361925aa8fb153ca3e5489834e3312a43cee706d1521677386a2a907143c99c457789f2153c2bb529586f64a52a40c4f90ae551fe28786a2a8fb13e4826547b823e12e2a3cc0a10fae21e43ea8f070a8e517480281ff26054e9e18d86d6872f00cc0cd814d1f5a468c3ec864f0f9a1fc403c93a7072d51de43287d484830c647dd406380c60902a3ac49b06cd51ce2a3887910ee21ec3eb8f070f9a41a480281f7234951c624d836aa8df152c02991a1017151b63279192a8d704e40b15469856a0dba98cc3d5263142661dc86909f0342647c0909ca8cf217c3f9812ca8cb0064009808ca113017c27042b38566422285fd0bf21ad518e0d38eb8a463012c91854618e7e1b4a940cf070f9a4a029a1c85b10ee21ec25d8f070f9a4d0aa2fc7cb0fc64a028c9c4fd232551767e9904f234945ce3279172a8b71cfc3d854598a8e1bc2413c54d00961f543ec8f070f9a02dc05c882700e9515e327918ca56f1554190c6870f3e4adc1908ee6a8a303dc9f7544f86360d9aa26cfcf030549c69388566a89719dc92d53858a024e12a1fc7b71a0d50f62c185a4a873449c76e54378cda1cac13b524ba24e37523cfc6870d410c86190879f0da508d69258234a86b073c11a48278262118c1878826a85b0c1c16f8366a84b1294a11c7b10f6650763aa84790f41505e2aa86871e6942463eb885b2121190632080f72045505629285210af13dce2d08f72a80b00cc30b861d0b1a061456853dd8bbe06e430e53d7961e31aa9dfc2a3282a4e8a9d3c299070609da9c6c63f0f614dfe2748f18822f045c03a535da0be3eea9a0c5b30b99301e6038c0920b94bae2ef8182a5af239c3cb52b989ce13b4682439d8ba20e74351521ba4364b0279cc03301424b0c3ea87d90b1a3ce2892c677285d3f0643c887b224a3f0294ac3d90789492608f9432a45f193c351521586fa0dfc1684f0d807a3c328fac1cf118147162c690d2a187176486151c18b4a17328aad38d0b493fae8aa8feaa32f1b3c34e4809a27a202486848d1a1a2234484b5155801e004406a81e1035e507289ec5d90b2a064c2fe4fed8c7e3fb289ac85921ad44ce2a28d10a23714547ba50e1a0ba055404950d5865a1b5279cc7cd10ca3ce2771c5571dc51a9e2d392548d4b1a94353445588aa0b1422750b181b201640ae90d4a003062c0a683872001428e254886510661f1a845c88b0b5123460e788d0a0fb00b40a690d70b2a067c8fa50458a8a3aa280ec8790ad5406618386d29fd3435c2ca819f1fcf4a5442f4fdb85321a727e0c04d0a8600b443c887710f6216c43287cd269212ec99f913500ed3ef631885ca9f0b0efc0b14f838ec618c430d4f39a4e641f4a194c8f96924db263fc29f1845319e86b885d10f64c220b6c1cf02d9311e02082e91f81045e08b87b49873134c26880551847190c899867c982b21ec3e690468f8b1f144654c118ab21cfc3a0832d0db1303e01e85151e71302e236843d094d043e0878022980b18947534bf980b240e215bc5cd0cee4712155c2b705560f125fac13907892fb628a942297cf00dc25d4bcf8532473a5a4c34d039e428a5a1cb43169213a46324b4389da139c5a14b0f8aae2c3a5e6c387083d2f1e0c6802d029a042488d4bc3830e42c258ac30724bd0bb613f8b14838314f40e082ed232d2efe40d87cd28092ed676984e91a112ece005812a967f2cfc31887770f063dcc8674bb18a7a4e9a5d3c2471f052e7e8e685d0972b0ac434486a0971b06e431892ea96a3090c5a8427f855a09fa5a8c3f105ce0b22120c68904812d2e2ca85fc968b0bb41f881b524fa4ae47f380ae967f14f40db863116552cde23981ee966714f489e4791965618643c8902a9657187496b861a964b0c7c067846d06d52c7e0c7819b0352377a58cc2771ed60dba58ac01122a92c4e0a680789623148c35b4b0f8e821d0c03284e290170bdc33482b5155609dc1bd880a961b06a40d38e3895d338f40d68e5895a302947c084b8956b176465f48a98a8a3b82405c0df21fe202c18e831f1632127c15e836e9017037c06680cf06d201849bf47fb999a1edea1290d68de3486c2b346ed8a8a150c72746e78e82138a339c2fb2771192629d86b08743147c35b439f8a9249ca1cec147053201e21cbc14d208e001c09243738bb238421b8c31905990aa62ff86030a2e)) (q (ReplayFast.packedGroup 6 0x53be29b866729b553b62c691b18a6e14248d854eba39653ac66b8e711c3e10846a354eba45e094c6b584211c8953a63398e34a45f472c67e51e58f12126c3d68ddda2060dc2210c4eb2441094e850825285bb14fc8f242538842537491784e929d20bec16e8d3d1ca2025c2ca81a90f6e094c13281091bb90b76a7484e905ba41f46bb42dd89d20b72a74c4e91d7253a469e8e5105b61edaa74ceb909d200e4a6f8d77029a06741c3859528ce435aa6fc4e9244148be8e58d08884342848e58cf91c82359c04b802b009a12ac0a6819b08423b1491c87d50fb248843e687f109ca01cc14c824f001604246ff93231ace3ae416d922f1df9537629d82e522cd4c8e17d8264884310840cd814d00560b6c99183870fb21fc4800812d1bfe1634a6bc5df243d534633b94c785321a82a5fc2e11ff952e65489389154552ce1ea82a6a95f1cac1ca4f75807e142c7ba5499895a00fc7df549383c2032ca46c52703050dc61728370a5ff00c497f54898a3e459aa38c035033a0e1c0924267870e099a77ec1a7070e3bf4052545586324502a1fc85d097d50e63f98818a86f18946a05435a7921132a0cd3890125348e691819d1a4d37e60c78df8a1570f941ca86f70e5642aa9d0c03310b604629c1c19b295d4d3659193d50d654d0e7ab844ca5e30beca4c51738a4e031c0c150eba91a49fa7fcc2fb28e13b9609c81ee997b004c8a04c7b8f264f723bfc77f27412cee94180a09633331416d8cc0962f012c82347bd8b36162a39ac317270519160e88ee52699112e2ec8600873708f43da424d8c5e03d47fc41198976193c35941158066045415f81190a6203d4289857728aa3c2c12682d322e61a8a126c36921fe196c77786a0823304541268119073600cca6f82bf224e112c3228e5088970afc2258645833652e2225c74f0a8e449c16980331c4a0b6c71c94dd0c9e12ec8d18859030a2c7c783927929263ff2210c6731d710e6e29d803329ca535a1cbc2f71631093608a82bf049a41e41cb94f529710e5e83c91271b260b760cd94c68503150c930424da95a193c339811929ea468a08cd079022b04641cb8281224e0454a6c864f234606140cd93eb031e333417d839b1979045689380330952025c19a804b233e53bc1698b1729b2069c32786690976218c3e992bb234a0a6408a87bd049a39a42108e2485030464298803329ae0e5c08c85310502456432791a30ce6190439a428185a600cc2548097066a012c58b81a70896193c25d88630fa64aec8d28151022a1ef4126828105b9112e87f933c872f04641cb94d90c9e468c893819b0c82364a1cdc42109320fc49e4844a872f19cca6c864f23461904a7a4119823200cc05087d910ba12ec3278645072e52b4a1f4397873600cc08c80a10fb2217425d92c309520cd41cb46458066046405087d910ba12ec32787d710f24b0c2c6833507365334981862329de53443db8b4d169e340c27e85c70d461a6c2d585af055e3b9c3428f47062e1ecc3d882e5059a1e047a9439b82321edc6e9811929a10e5e38f80a10fb21f3432287d482330e5c19a912702320e6c75c81a723462c5c32794ad1a0d0e6e08c83970ce6449c19a8d07162e063c707818518f60b4c02b803324fa512435a94390c9e1534a7584ba8233449c1cb82d3013a0cd4875811901f62c641cd8b3b21f733cc16d8cdc9677012c58b919f16190e6e29d839b297e1cd60cd94888233449c169803309521cd408c93eb19e6231c04f91a305b616343ea87d70c9e3374783886510f21acc15a8277286e4b4c7d294bb21a613f46814119894a046258bc033095253b239ac39b0a7652fc8ac8185034e2ce459d90fa873714ec2a3805700660cd4a5f9159030a069c327839b09764c0ca7586230e6a2c5c89650eb872e0b4c04e92f101f643ac16992f10ce6151c01984a9066a52cc25d84b90c9e53a48ac818524fa2c7a978c2d309320464875c673224e531c0c2818f268632f208cc2d3006612a404b804b21d60614a1a84b9023e04648d292f10f960c1c006823d05952c6615a866916324cda1cbd127072e373429d867329e23ae21cbd12705a65064a7994f7196a364c6db839705b6368aa7bd4f5295f52bc8d154f58336069c6c554f3a832449c16984a929ca32d46db81a705b64c0446391a31b461f542c6864f056a4cdc9f4827710ca50dc6ea8fa50a8a434c92a84fd0b4e49cc6e354f1834e52faa72c2d32231506689386732832531ea7291a2a8330b4c0c2818f1b0a4d0e93e93baa1d7151c1d2d1bf20d20a643ea83671e0e50621cdc03310f221ec875885b0f9a0e6c1d284bb2576096416e50eb80664d0c43c50a38a761acc58894c70c393f062a18033012e21e443b887b0fae216c3e690eb1f8212ec25c90a30e3e163c35254ef8066028496187d910ba12ec38f87cd0faa12a4322c09728ba012c95d83d3022e094432254eda346231ca74c09f0fb21f343ea871f012e012c8df91a5022e0964a7454eb809600cc254809710c6216c3e9945f234a4aec12681150f7953a60a88644a86b012c42c886310ba3c1c3e9887b2869539e31e8511266141de83b8c84a903153ca4054e58c9e534aa71c64f29b15386a4a805d20ad537e05087d910ba12ec32794dd857e30d2a6dc2fb0d693ce62a18f38a9b314c48ac54d781421f6442e94c2a9ab) (q (ReplayFast.packedGroup 6 0xfc1da8045216a0b0c27893f709821a8a54fc66729f529ee1bf837d22c129e6466874680ff2f2403f4a6d8f421eaa522c5591dee3f7406749cd9de21a82305c033234602840c292a0839300b465c40a38a6e199c358407f957a4a2ca8c833507660ea41bf837d094e4124168830700fe2db45fd93a30faa1f5c78388790336028c61d8625039215a436d8c49065a2e5c7878fc9186e498c59c41c98a8e15145cb832d1891028e3c3853b0e0a0ecc358864f0cce30c48d184e709da30dc59c92632a4d01fe55e819d0c16150ca8c8abd09060dfc1be82d1060e0cd41d983a9094e2f5c945855d00fe548c08180ff017a0cb4a4c80a317122dc436d8fd10329028e5eb951901461f74417834d0db6325203fc60b0392546455e848306fe0df41688307175e412419a83b30752129c5eb8709076a1d8c35586af148a0cb43488a6d01461f74417884b069a0d2436d829916b2304c987869f139a01fc53c4a6da516546419a855d17121b6c53d89d1020601fc84a8b0709ce2dc2522d28b2a320cd42ae837b01fe297c53c8a4501462d9c5ad825b1e1e485c1a44a458fba1f54417884b1e0e0d24987949a8c170724a8c8abd09060dfc1be82d1060e2ebc824833507660ea42538bd7251615741bd8b751806068405187dd105e0d341a486db053231dc19680ff2a4629143558a788393546455e8483175e0dfc1be82d1066a0ecc1d484a72516157463f81c9017e182c5368a9f038654740e64a9f86fa0dec0418aae94db0df41c081850342062c0bd8b5c8c174a2ca8c83350aba0ecc1d484a7175e2af42418c7f0392040c1bf837d05a202fc25780651f7e02042ab832d20920e0435586af0a562fa40bd860b0342062c691460b86fa0dec5628aaf153e2b0c36d825b182507262ab84af06fa0deca918a5f14da238435784070a5654443058173039131fe2578baf06fe0df416883b30752129c1da837b01fe0ccca918a5f14da155435784070a5654445f4c60b03992f7663f942e97af0b4c5d74bd18c4a00dca1885950a2e4a1255ecabd17930bbc5d7c37f06fa0b3a593c3010cd2414a55ecbd12a324a2c5b08baf164e2f5c19a83b30752129c2ae91b10b3e0734a888103157a03fa593cbc917a254649458b6105b22ebc05187d910ba00cc5939127097646bc5f44b2789da139c5ee8b2697932f44a8c928b16c22f245d783350aba03fc1d983a9094e5444a1f81cc97932f44a8c833507660ea4253928b16c22ebc5e495112a5250fe3c3943eaa534a2c0e64bc9a5162d845e88baf2a320cd42ae86fd0e160dec081803f007a2f5c5e483872a522fa40e685a50b2a2ac2a94d519066a0ecc1d484a70e0a0dfc1be82d1065a549e3d087aeaa4b150c953552386fa0dec53eca5f14da102453e4b5996b20a8c609552196820a8c601528b86fe0df49454a45948a096c52f551f9e1249b2a39c4e7022907ee04e85470aba01b401384eb01f651cc903856503f641a2a8ec37d07024baa133c03504cd546e01d8ac6aa3330a4a8bc37f06fa0b941674bdd958e2f72903c0270a8e1f543ec8f070f9a481aa8ac4ed0229542e0c1817b0bbe0732a68c4d529a23f2a5d7c1850352063c5f4950b175d312e3ff8b3d09d6312a3ffc4ed0ffd42d61bf94549f3300bc7cc4ac786fe0e0425790b4957b0164a4c4083958e102455e407f80fe020c7df55138e3a4f82a88c37d06f6289451183ff144d543e1828fb0aa1b0424865550b8bbe0772a84c0a70399541e59a86db16b1541633486a2aa07199489c550188fa441aa7fc72f0e1953d623d8fbaa9d7067c6b454ad89fa1a8aa1fc6310f651ef62d587bca7073d1c88352e19e66180a924c66525c14886327869ca37b149c30f4bc18b1a2f0287dc73b267d094e85082528f7b044c3de4f39863e0d548834f2ba87e1f626efc5090d452c6617b8787266d20063c993a08df321e443d87d710b61f348349249269109963b1860284a741ec8e594eb04a609947118cdb29be3522132c5492396139c1328c9d1a6601344004265a396099487584e729be33740cd91af2345099627391cb0a9233048938e2509ce18c43c38f3905a646f2129d4eb096a094c37c826529d6472c58c8caa99730134273887910ee21ec42d88650f9a12eca1780770c9e31ee33b8fda96330134273854910030534a1892f90c9e44346be46f984ca53ac40082d322321be2400c4e729ea1be429d86731a6e0e1ca608f2a8df3139c2a48d3f21ae217443d94370ac90996a7582651002472c37c90eb09ce066c8d1864f2706534c87d46f9900200e487584e7099a02843ec885d0976193c8e5819b295a1aeca6981cd0df233cc1c382e515452006273922084cb53ac6ef82648ff714ec63d4265a396139c3fd82d316320dc413283e70ce632e466690d71002425a3fdd1cb09ce00e43fd94fd81421f6442e86498f0e12ec32786489bbf00e4a7e82db05a6013427385490956449c6ef8787237b428c9d0862310f24c326efc2d3012e38e4a2a8265047a377c58f91bca9fb139c2a48f9d0c463ce27b4c4eb009a3da416990d89ed314240138f69053253e28dec109237953ee284869ea9f3199c35154f78a121f24432942f0cee199c34d54f5847a5152a79c0d106b6032a37cc3950e5e1be2a75d11329d553c6351836114451be61ca838d07b61a7437c83ad0d21) (ReplayFast.packedGroup 6 0x1bc71d8233219e358ca6f8cf50a224134317823328fa3ad40378e3b219e358ca6f8cf50aa615446dc8ebf049a3eb2119d47d1d6a01bc71d858d267a154c2a88db91d7e08cc6b1819b29be49b467a824d8faa3c1c776824d1d1d08ce01b947d1d6a01bc71d81b7264a33d4274814d21ea4692037c1b3210a06cc297806f1ac603b417880ac80df06cc6458cf500de36e4757852f0bbe18dc30c858d187e310c11980f71d1e51f475a94c509d244ac848945f258508ce11984e509d23ffc2a78eb48467012c01b86370a5e42441198575298901be2a980e100dd322e29785df0c6e18649b994430a2205742cd8c778b66173a637c2e1289131a601f90b6989303cc28993ee85cf0b9c8174c37835a4bfa612c5951455306e23882ce982f11dc1994c1388ba4962601c0331e5602925fdc03321e212fa5eed39901712f1629f8b92973b1e1c8074b93835e465208bc029022d2e3e18292e88c97192c6424b898db63c1c43b93949707200c783864496eb1f8c433887916e9209e3ea8f07215a209a5bad48b25a52dc6055801319092db618293ba96d71b6c2a2856896cf009c0524b5d83a247fa5acd1cb022920d60988834969b07f42434b4196820b6416b8e6496833a3416d8e5c96730e8436b4af585aa2bd209dc1390276032a59acd610326349a596c0cd08ee032a1f4c75307d12c6e01c84bb10c61f4c1519211054613b49044af7832e027a0fdc02709d607ec169947895df13ac2a1923a95c318c49e54ac780fe313a531d24d285d1726032855709bd130626085c918b528662a38fc88b93545c2e447ff831e43723cfc1af20e11c2e17b82b50cd209da384c4ed258600cc7e987d910ba12ec38f87cd0faa21945ee937e8b930df426085c90e1241243cf802d09da0ea41da82c300fe0df41bd870b09fa286436d86a30d42193c34384bb16b2304c4318adf0fbe0e1c3ff8c4917121e2424e83050899286627e802d09da1a8c32784bb10c61f7c3ff8b5c8e171e7c37e870b1432169403f863f07520ed4161870b076e16cc2e5814718de0134a1992f90f92193c43291250d39286601684ed00fe14ec57b87870d621adc32782d30976218c3ef87ff14324a2c5b34a19805a12ec43187d314320e1c60b8f25186d286601684bb10c2206c13482a316b91e7e1d483b5058601fc38583b7166a2cb4a83879f14322d042a1863f15c21ecc24e85b316720b541c38a630a761ac4327860b158d298e37e870b06f616945a685cb0b2a08ac5314ae18dfa1c2c1bd87870f1216945a68b39224e16540d582d5070e2c6c5318aef014e2ac250cc3a9076a2cb401c82c3158e1ffc3ec885d28da12ea3cfc4e50f3e312a3ffcbd701411c262e4803709820df43848ae10ffe41249458baf14320b4c378921b0a8a31da5adc1bb26a52b869458ae117052c862769309245242b2570c37d06fe412402347098b9200dc2608709158e13b49458a7b16d60df45ad904926fa0a8c5b34ac7a5162c6a50ccb1b16d62dd4a038b668e130df48248033013a2f5c02380a10faa3c1c38486f109ca312c276936b11d24054590804921711c262a385430e1240541bf8307171e2e4c59087b785463cfa384c3a9076a0b0c1bd8b411836300c5b88ae10ffe4b0c09093be86ff0dfc1c084af273d17269458ac7001e009400a803d0e122e742e48a190f6d2af60ae90d29433139403f870b076e2e0c93185b3118f057485447b797ae02843eb88790fb2217425d864f0f6e231c98494cd221a31a49318c90918f443461245c9a5162e7494588c71706498c5d78bc9242a0b4c18385c8918f0ed41d984e716ea498c55e4709a51601fc1bd80d918521c245b3815d0a2a231c2738b75281e2e245e486db14d20e1c5b648c786f6298450c8121023a231a384cbd701421f74417807f01b21c2438583b717f6057428a809305323f74a07925f178a0c1c36d834a97f72f5c05087d51e0a01fc38583b717f613940ae8c8b0aae3f762d990a899173f540e788c121a2174c7d78c8a97f702843eb8879261229ec64a4b9d971e2e4c5ad93a30fb221745c1807f02ba14549318b9d09ce471425c4ac7a51601fc5fd8be922362e4c03f8b8f16b62f5c9d187d710f22b1c5ce854309ce49849618fd18c4616348534b83876a0ecc55e48c78952231c5c14bfb97920df4824854701624a2c5d79215158e0b4c1838bfb007217242738b75186e02841c381a70faa1f6478387f1017200240038efd1a4712dc09545c9816217245fdcbfb16ce526c78493008b9301fc2e48b75258632e62c68c7f82ba145486945c98072151c03f8f0f0fc61f94783885b10d221dc25c928f24c216342d3862302ba14542e44c3ba5461f8a5aed28b16d52b1629b8ac4898313045ae4c318a86458c26a4be986fa41225cbc50922a52d7629b866716b92dc6a908c1a96bb14242634ac58cce13cc26344c1979213040218b8289832b14260804516e22e3c5fd8547034e2d748344b7189822ea45b882d705b6545c60b4b71958a00942a380a116bb1f547838fc9160f0c1c90a4ac58982011401f8043004a003c58d8b2d16720b6c05087d51e0e2b14590837f06fa0b44183884d1e1e2d02562c3b50766545c55ec33324291c261be83812925130685a8abd236213041d4803f076a01141618a7b0e120ed434894fa95870edc2d94abd8752))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0a79cc80d03b53cb618f8cf5009601bc75c854702ee0bf40758a4f1c763cb40a6904723ba48c43e68dfb039e21ec91293f11d753cb60148cf4863f02c40bb806f01fa0c7c7578043020233d40258eb90a8e0bc48c78185035e06f46fd8ebb005220142558ac51d690c7e058806f02ee040474780fd19ea1c240258eb9095213b401682f11e5a39ac1518077063e1f2a796c2f100de3ae42a39191030a06bc0de8dfb100a3aea795c2a325793c5e3128029029a18620bbccf50e1205da785c4a522152c967e6806106462c94a43470980de3ae429d853f0a6e3aec6b18eaf05eb13b4893417799ea1c2474781771882311416990d91d5e00b40378eb9149e0bd475f86b50c9e12ec42c88631e0e21943e9831d1d6a01342a1942f00ee19dc14c925106d242e46dc431d89fa4ada17ac2d321b23abc0168a4f05ea0c7443c831f90b6440218ec06f1d7215149868623063a497c1b58eb5094a094a18ec6bb00de3114620831f063a441c7a384a504a63ad427e85af26210bd60378eb90a8a0b4c5278db9022a012c6b182f505ba39ac0098ef50fca450c05c4ef5805a1f3442e90e92575293e0378eb909da436475741778e123a3c67a806f1d7205dc6b18a4f09da30c68898eae949f01bc75c802701423a3c5278db905ca481a527c0270142293c618908f1d6930c63eb887900de3ae475f85450aca188c3ec87cd04a63c64252829906de3ce41b64a4f80de3ae405087d510ca3f341918559009201946188eb482ef1c2474782dd002605dca2a8db882ef33d43848e8f05ba004c0218eaf1dea01bc75c84ed05fa02b400a80b1149e13f42ad93570a5605dc1674ef585fa418a645c02728f12c6e0158f1725752c562ac8c8a8e1333d458a8eaf00de3ae42768b1b1d6a3a347358f451ac61c2437c93088e133a34735866900de3ae438482d30d693a360378eb9005a13b479287cb10b612ec327910d21ae3aea58dccf5162a3abc0378eb909da3a3436d8ebf0d0e1554368879d1dea358c7a290831cd63c2c58d8f118c9e3cb2785cc4518820b4c05686b50cca3cbc5b84ef5a5ba193c3348ef50f753a36016806f1d7213b461f8c431d1a358c7858db90a8e4b4ca2c887710f60b5c9404f0b80de3ae4276802d1d1a358c25788e10aae322c2958ebf02f2151482486f11deb0b5c7354e8d895e01bc75c8f451cd60a8c9be8db911c2155c732c2f1015614ac0098179059d2c5667a920b1629324683b86b8962b358c693806f1d72009c64880a10faa1f5c783887911623ad4279884d22a63afc73590ad05463cfc58a8db89a4f01bc75c80270db63afc648866701421f543ec88650f9a213475a804d09d650bc7e58677053253ea426c84d001e2b12648c2d305ae39ac33786b48fd7199c77a46198a8613ac91a40b3847a41da037c6d90c32358c059806f1d7630fc62185410aa615442a78db91d7e3ad404c8eed0fc61f943f5885b0f9a21a43ff8eaf1922507c67a4c91895600b427484b909763c94419858f0b261a9443a47ff80864fe230cc0b300de3aec30c8cf5004e1b642a985511b723afc85687e30fae49d236cc531115d19c628880f28c331864330d1171d5d186629880b300de3aec288863b255a3afc4578c490aa6153c71d8db91d6a4a6407bc30d222903ce31d881e816702cc74740b58aa222ba059c0f701de358c0798e3b01ea33d40718db90096467c29880f701de358c0378ebb01e638ec07a8cf524721f5478380e31b72311462084e50c323abc0598ebf0a9a3f248ed83071bf60b948ac82cb059a19c4330801307f21c342ce84c48167186475784ad09ca14c407b80ef1ac601bc75d80f31c7603d467a92390fb63cc43ea8f070346038c6dc8c45188215442b98623016a02cc8ed8dfb0a56174c2f185e10bfa47842c684c2816703dc0778d6300de3aec0798e3b01ea33d491c87db101e038c6dc80b31e2102d60258c4518823c3c05a80b91d6a074428b8dfb0bfa163484191e30985186629880f701ea33d42748eb5049b18eca4040f781e638ec0378ebb22263abc287935b1e16154c2a78ebf1b723ad41268d63034600cc04f87d51e0e219478780f7060e13a48738cf4849b479c67a84e923dd03dea458a7e81e703cc6b180f720e206bc9ab40f381e63abc0b7c0f70c7a349a079c06f1d7603dc31e857b09ca449a037c24d1c7605bc67a806f29ce3a3a037c16f19ea14441268e3b02de33d478a8d63005e510c75a80f30c6e01bc6fd852f1ffe4a4c2a88db91d7e3bb43ff87e282df32440378dfb049a38ec0768d63031e03dc74780e11b7200a43ff87e3215a3afc7328eaf24da1f54782855110ce012c084852f0c320f9c77c816f0a2e174c05c9083060e3ad436c84e9289518661268e3b192203dc74780e11b7201bc6fd802901da358c3ff87e3215a3afc7328eaf031e49b4254804b0212026c3ea87b5047a18dc29782d1060e3f2430c94c49ccb093471d86370a5e14149564d278a0a15ea648c24d208238ea645cfb7065a006400d852b019e05e4168461989f24ab22bec24320ed15d62a691f6849b09346dc85751ac600bc0378dfb235251f475a457580de37ec2be85751d5e4cf42a78eb50c3233d407493388c3313a48ee457d89ca14448ee8cf48aeb140c9fa424d8aa64cf2119c0e30af901be03793fb1d5d01be317947d1d6a) (ReplayFast.packedGroup 6 0x916331824496db14fc5b647bd8bc21ef2622c0651dc5310e17b933698830f549ec42178272085a5f1c07f17c520160c9880484ab00d412a424f806a093a61fc50320c930c631d92ac97131f8c5c1c7d7274520de2a18b891dd90e967838865293d0c7e2d3858d21da4a3a0bbc6d70da20c1c33b914e80df03bca414001874a00046b18033063e3afc0bb806f1d72498c75a854309ce2d647478837258602843dd858d0fae193c88688791d76489463f8e3a863f01bc75c80011ac605dc6228c41063e3a3c8e58b8305a60afc88b8eaf022a139427386a31d6a193c332865b095e463461843a5874a3aba5c1cb831d6a12bc0008d6302ee0c7c7478c4518820afc88b8eaf05ca30d432786650cb63e04618cebb291244e25c1c06f1d7200046b18177063e3a3c8e58db9222e3abc330c4e729990c7e0bb806f1d7200046b186db063e20dc330803309ce486a41bc0011ac605dc16b874f1cd513d62859152863f05dc330831f1cd61d3c0bb431f8002358c01981771d6a017c257806f1d721b6c2a28c4518820b5c9d186f10fae139443c831f060e0c346dc855724be3b8c06c86851c764e5475d950322190c7e0008d6300de3ae436d854527461f5c43c87d51e0e1f7441782d702ee30fc6218f3f069a4eac14c829b08fa0c7c0fa815d012603646dc8f2723ee013c22d909e863f01bc75c85690c4638ec9ca923f1d7500060bb803b000236e4069911c80030bc40378eb9063e15140bb803b23ce14fc7d88e8f0156039471d80011d7606dc6fd81d123ee1f8c401885b1786174c7c48eaf243e00dc2c690f9097d000618f817723ce3a3c0378eb90db606142a2939510f221dc446807b10b63c1c0e98f2723ee3bb40248001000e01440ea8eb5106e39ac27a8eaf0b2a049c0a38c0e906f01bc75c862502ee30fc62186610b2a42742fe81270ca619442ea85d7029e20da18fd359063d2cfe0698f44947721e45c18876863f39ac18f8ebe8d1b1454350431f82ee00ec29f831f00de3ae43468db90a8e0e94757817724c63ad401c8cf524c2188c6228c41186249fc75d910d0cb644b459f8a3b03a237ea67ac06f1d72139c2a3887910ee216c8b284bb0c9e0bc487f4a3b82ee01bc75c92630a2a3ad42738a3b014e4462618c1f500de3ae43468db90a8e0e94757853f03da30c40db81731d76420c9538eb4986305dc01d918e8d1b405c0bb43a5a22e05da18fd11f1c7505de0378eb919ea05dc18f8db9074a358c06a8e3b0d1a30c475a804d0a86349c75d8c1524493a3601582a300ed349e67a8c311d6a01343468177063e36e41d28d6301ae3a3c06a8e3b00de3ae46228c411a4e3abc7468e6b229a3afc60a93089a4f0e948eb8d6298630c7c6dc8177074a358c06a8e3b19ea01bc75c864b1d5e30c43fb8eba98eb196ca814c31895e0c7c6dc8557074a358c29f852b00ca31146208ee30d0a40aca81878d149f0bc435c468d874a358c67a806f1d7213ac2768eb51d5e192e0218ac4874b0c7c6dc8cf500de3ae46228c41074a13ac2768eb51d5e01942ab8ff6874b0e9432592771d75192e0bb8cf5004e0e9405082d3063e36e46228c410d1a192c735853b2126090c82486b901861d643c68ff520ed192e346864b10f61f3443c885b0a7633d401383a501420b4c18f8db9188a31049d18a4f1d1e3c64a2a8eb50d72008412485570f1a43f2346c64b10f2216c67a80270c9e12ec3338eae8c9714ec67a83a5004e0284169868d18623afc35b831f1b72156429d8cf5004e02841698c4518821c9c3bd8fb50a56177c325902a98631a340378eb919ea009c1d280a105a615142b286230cce1e1c8518eae8d1b33d401383a501420b4c8ea43a58d1a3aec1d28e6b0e1319a4886468d8d1a0a641d28e6b0faa21940378eb919ea1c2475a942f0cee2c4e334869c8e130e9473587d710f201bc75c831f1b721c247578c7500de3ae43ec885d19ea009c25d83a51cd60c7c6dc817701be0bdc5898e3a8d1b0e9473587d90f9a33d478c8eb50d1a3abc384c4f122a51a361d28e6b05d601bc75c83a51cd61f5c43c831f0e1236e2122c2450d1a1932384c7091d1e4c2489b8ebe8e1301bc75c87d910ba33d401384bb0c9e0c7c6dc817701be38ec3848b138c9e1f5c43c87db1e6218940d193a8874b1f6442e87cd19ea0c7c6dc8177074a0b5c74780df1c762c4c527c2d71d1e33d40138259097630c21d2c7d90f9a33d41d2804d1d6a293c7578d271c763bdc14c84f329f13bde5898cf49a4f293c7578537063e36e467a83a5009a3ad42ab80490fae21e43ee882f00de3ae40bb80df1d1e349c98482a30ace0d2c75f8517060e3bdc89d81cf118237ea527ccf5074a013475a87d710f21f6442e806f1d72009c18f8db902ee12ec3278a4f01be31d67479309281e3afa527c06f1d72027418f8db902ee33d471d810307f63afc2a2923b0e13443475d43a58fb21f3467a831f1b7205dc7e582a31d1e037c8cf8e3a863f0c7c17280b102ee01bc79680fb1d72358c67a831f149e1c242a38185044a0e92384ccf5063e293c0378eb91e5a358c01380b102ee03ec2a387091bf631d40c78fcc8e1333d418f8a4f016205dc0378f2d01f63ae46b185470e123aec0d492771f9b46fc3ea82991e0e52aa384c0b102ee01bc79680fb19ea1c242ef917c9f6f118c1e982830296)) (q (ReplayFast.packedGroup 6 0x47dc71a86b50a623ae4903827904fa0f6c906c72b0721481e01e82f5198947de29b86b49deb13b40258ef50fca4bca8f7d049212614fc8c8866908e2402c35c51df965a07ba859c02d21664aea347c3ab0665137e034868f09bd46f6183919585e20b2a8bed309184650ba8b8c0f929054596298824c9e233c4425d51638a7e0bc48304a778db629da8b0c04b25761f84793514f8a5a02d2592c559164945361e983128467515418c8019046544e694b80ca890f07e4243407d80fa040a5fac47717e943d685c824b03e123be2218739844e5422233c467264e1ce444588eea1df10dc9c450e182e202fc0f6413f828604fa805c43524191db6375876c811f023c02e805b21c1023e046808f056205527c6c76321dd3dde3278a869ecf13a408a4e8f89d24cfa6fcc0ef253537de27b84de9a5f0d8c3d94d2590aa28ba5eec3611bbd2f062df87b2963f12948054b03a3ba2f048ef469f8a0a199c34f4ae581d63d0246fc8df1fa52b4e186854d17b92b3e7bb904f26fd2b3601484ed26f92a3e2608c8094ef014c2a5830d17b929ae53583ff14ed109e02592f887bb08ac0b1428d99d206a464f4167851a0f747ab842702cd2a1e0198f8d097d2a0e25884ad0a4218742d24a818ec23ed253ac5210d6d29c69e78a2c94df31041ea8f6694871c543a24a3f806e42742ca9466946f2394a758d3890ab2c7c42a8d2f030e34fa518cd29032635a242ac19f10a928ae0c98d24944b165455448e58352066c721426b805e09aa421c46d08d63f1a21dc6a31df61a6a213c42705cd0b2601d8fb080fb03fc03e80d0851b059c21d84370d6509ae0d49277231204b20b3c28d1bee059c145826b2711059e7b581668433243c47d833d11ed059e1ee8df91bee0ee4253822b051a210c0b38a7707ba37e46fb83b9094e08ac1468a75144a0f746fc8df70772129c115828d14860f746fc8df70772129c115822f051a29c46fc83dd1bee0ee425381f50bf2406c164416790860f746fc8df70772129c5128219045623942fc871b081e1d4451688e311ba233c41f83eb02ce37e41ee8df70772129c10c822b147d0fae22f83ea82cf0b2497d83991f26059c51b48e587ba37e46fb83b9094e08ac1178a87144a210c6fc83dd1bee0ee4253822b03ea0e4438785f521ea2a3a421c3dd1bf237dc1dc84a704564f9c54183dd1bf237dc1dc84a7045e4f9c1158a81144a0f746fc8df70772129c10c828d27ce17dc5158ad31606117c0b3840f0ea23e4c42188e507221c3c5164a2b944a17dc1ee8df91bee0ee42538219051a4f9c3888a2b045617dc38893e3119a21cc5378a2d881e4f82515cacf15ca117c0b3840f0ea23a3c9f04a2587ba37e46fb83b9094e088c11593e714560f746fc8df70772129c111822f144a08ac5168763159a07d42f98a3121eb1d1480dd01b0c5128966fc8df7051a0f741dc84a70456088c9f38a330f4a43d451251259286008a87aca2b0e2a28c27e3c059019128d63629266944b289451888e714692b3638a871b15990b261ea92fa84d709ac13682c891cf1d1447393c49bef43d41468fc72711376e29f86b08333147c8de418b9bb60664721818b1c01376e7568df7031a38d20ccc1a50332376a0bdc17b223f0074168511b83563ae287ec1a7000143d61ee846b252a1bd41c850f18432410e23681ee9f4b24ec14189369bf33e941ee84a521e12cd68218b35035237e259ad043166943c628a8162a1db0a0c98c507f850652cc1ea8715262d34ee6a182531a753e967d2872f0dea0dec35184931dcd3d76317907e987b1cfc3d54bd3839a4bac0e1428d851a4e22176c5f90bee27a216fd4b30e223d743a2428d87ba11a417684a704860b7c1464b6f97a62d945bf81a516dd2f4e5e98c3d03422faa5e9c1a3035a2f4a81ac75920690bb617582eca1d31b5488150dd80525172176c46907ba0e4437a872f06f60bb486e50df8d86308a86ec21904460f741c8872f0dee40d47b58bb702f9433e2de84df0b650a361ee839102c61cbc9e94289851a0a2260bc28b017e305a85cc3e3264202149c54bc189ca2f0285bc15d23f542d69ba8878a13f154c45750918d7a4cfa847c02d22e23f4a0bbc0530a9605da830c03b01a602aa09dc55900b24184046808f165a04ec9d9439b87360b42842c31b05991dbe136876ea0cb0ff43b542898512008a232c6c508ca1d1c473879aa0c7165495450538a621ada823c28b066540be398827ca04b1564295461b8f0e186a80bd0f30d061a6a807c625204a48927ffc71710423fde8f488cc84d31ad435b86650cb652d2130c02b00e50016134800504c132163af8c848e0f1c1c38085e49f9b12bc7e646e18dc21d1a7fac7530f2d3f362a7852a9e5b1aec7774f2387720eac1614ef7804e437c92d437f81a60dfa771c0d516b62c5230cc04d0c311936342864c9d77151c04b8037013e50ec8d18ebb20d53afe20a93da9d77532c3ea4eb5803a060a370d2c90dc13abe3a8876b1d1f4b1c7c947038e021c0c2d983bf0d211dbe1ed93d48dcb1dbc3728772891312341cc84889cd708c42534e6587f20b4271dc53f1cc937ee069906e9b731b6c9bd4d6380560a8c7914b4d8a7645f2464c4092a250f3e1e78b4c86ff0dfc46442ad83ea094a031c2ad00c5349e2879334974f0c9c5d34c0b8426302a67ac2ef24f1) (q (ReplayFast.packedGroup 6 0x158462088d311760cd437152798b8616f44828907264e51ac47a4f4f802a006c7a74a15827249e245bc8b9116e233c7c88c4113323e9c50a5561882a100c4ce5499879a5262aafc4031379526622b84032931557622b84030909556e4b3841512d507ee0fa81fa9dfb00d477e506b812e41aa540c46f15014c6e016931aa5f70f8c97d539f837e4e7a870c21121c147be17491eeaab30bec9dd4df7806612ea207c54f1bed0fae20783eaa0a3154440f4c1786b6305a031c32f00c5141e283905089bf155426f555780264472419c517106542ae1d590aa9f8313a47e04827804e209a0fdc0b103f53bf616d8efc980f0aec6035057a92a415a835c54320d52f460cf8bd0a00300ac800555580420d8c16549cd896612bc4e6555391fa23e421e811d11e527ee4fd89e8aaa30a1c47d4229aaa208a411888f2aaa3008400a801b003e25241128908aa9f179c2d24a818a520ef42348a80940b27cc25b8a049dcb279c50384b713e925764ae84b712b5086e23d821b1dc927ee25b89fa9403280425b89eeaa9b269409189e8a897512c4d1811d1249552e4f781231355551e2569546886b11240108434a93b1494235949caa93148400a80a906c602baaa3ca310c66510aaa2cb3511e528c60c78a30aa87008417782ceaa8314a425883bd08de11a43b08f7a9eab005400d8f54aa7f1aac33284b3004212c4a9ecf53059d54ee29085250daa1a54358443f885a10fc16755398982313aa9bc73f0eaa3ed2a9ac5f312912d065a08d5d1aa20b546a35533895a33ec25684af1d8a13ac76055318c463e6aa55d13d235607fc86851b5802a006c8da49478a5252aa267c94d099e251aa97c6db0de154b6783886529153e8e0138fa2aa570a3c3485529921a1b0448a55278a2a040a21ac435059d548e3988394a393267c20489b292fb47244e4440d881a1004201898c881b25fc20689d4880b10144be841b138510162028409131954862908015015610f4054551d802a463a51dc62514754e5e2908015272d545e47e83ff11fd544e4808913082a23f2880c2f12201065636d8194aa23002c12f550789ce152c01984b9258649c442c833925613aee2738ebaaa071c7c14f886510f245f2955c15d0a2a4aaaa7cc9d5135e0ffc4e154eb9e123f4a946c191006e4a32a5ec04d09d200b486b885910c63c1c43287d31e1e47fc92d807700ea118c098828502a20c4a55fc05f2979020e04183ff082a2afaa73c3f105de3ad416753ef83624fbaa66c87b050152ae00f817d0866060a9f7c1e119e949ee1f882ef24f50e061c0811326cd4a1e31f822b0b9534dea55819d1a6d470e943909ca36f003c00885ab0b16149c26e50958ab20cb48db403f8a1600fc9f785372386167484a852723c20fe475a8e6497eb0f8c5fa54cb919a21cc469889f0f661dcc3b483d907fa1ba4a6586569457063c5158d56a997092c1c6421388da084c25354c587a21c4c7b2cf6528f952d6235835d296708ac7f754ab961a34dc0d58d3ea94f067c6ab4d379a6e066c0cf8d609a6f2c3469b410f80b6043a86fc28721bd526e21c8f5aa40f0d649035499868e12127a8cf51119550fea1f88c8a9270f443a4500b82e211cc805476f888a1dba7b1c3d71ec509b6136936ea913088c7f7435f87be0d7c253548784ba07c2a3ec459090951e61ec8437094d51b67f783fd03e1519e1e8848b1eca1c4aa2fd1ad09c546de8db80d0a8bb245c49e81211289512e091811f1239510e9b594431a7151261828854a887061c694543f91c650c64678820a80f232c4105401807249c29f8c03105b602829f7c537098928ee2a38a3b0ad143c609c90f0a7b3073c1968a44a7a70b6400047e18fc24aea9e7c7750d612e9e5d38beca76f120c0d093b6a7971d447ff483587ae20d2828c03f20a14f163a185cea77f4bac8124bf585162fd29d9c30117c12cee2a38b3aa73f18e49e54f779eee2d329ccd28327454df60a085b29eef49248864b2b8b1a3dda3c8c78716551dfe59587910b361dfa9bac7430b8d4dae0d3818f26b700049abc2ef27714cd63a1874109b54c961778faf25d62f8298bc54f09f2207a70ac49d0f12442a0c7c18f035238528e8c59f23a14c3e43c82d327414c062f988c8a5f704e423d8efa842b0eac1d7821502e207ba975c52718e94ba63c492dd85de1ada963c46908d60b42950c521060a4a8435b502f85e209a2336c5a50cda40ba95ec5210a4a22ba956c7750f023ed2953c6690d614a863be878f1f69484e01692129e533ca4002529b848e0c9416550599e464162880c4ed246a440294bc2f10ab20cb416582cd00320084068817924214a56151802b22c14a4e06a8b5aa51b04242ec859521ae216442f8f050fe63cc494652858a8613ac912528185060cf4a5946c9850e1b247be50cf827a433a3b6c88110e61db42cc527988da07ca93ac1b119e9499e29684c2a4c3151c05b922927e5491e43187d310b23c1ca5345ff911a491c2ff5259836e2092926c58d280140763eb901ca487017c2808090a25313ac89452358096151c01684ed248548c62c385e4a42f41dc35b52118a7e14aa1f5c75107d5481e1ef828b058547de16582cd04920fcc8794e3987e60b9a13cc2d704f219a4713427985a61acc16982d705b247543c482789c3b28bc1a28a2684f3387435982431c72) (ReplayFast.packedGroup 6 0x1e161ea945b03e208eca8c92ac886b117422b89c4847723e41a2890e840f07740f88435039907761ea81f103ba08ec10387290f0a1cac69b945c840f0f540ee8207047626240f888f317de12cc258877915c21c324c4d41517c51e6e1ea890083bb07743c481f083bb0f54294801f2a8a07748ae890111e61e6c489c8fd082600023cdc021003e005400d890903e212cc25893e70e56241438685f5191910fe59a894487ab07c47b58021003e005400d81f107aa2414394843f091a183448485e711fa07d480d8912891b12b425885a4887f07c41ea89050e522624479879b0a4200540548021087e12cc2588ae11bb21c341d4848c9bb30ec41de84a68f37148400a898901520f540f884b30962149419a87a5094a126ca8c890511e6243c3948ae10e1a1d0495f879a95c314a400f87590eee06046ec4a2b8e5254da4c4c1f107aa2414478c72911e1244e410891091e312b425886130b491a5eaa689488aff26ac12b898888cb3d342bf43d58d2e07c43d2890f122a24441ea871508ca239c47d88ff06fa4ab44878525257e12cc2578eef0f3754a464c46978b1a07c447b86970f4a4b24487952912221c543a288cb11463e443cd890b0d3207c400d87a9096214942e390cf0ba11e6e964890d03e21e9448a8f7d07461e6a34bc8f70b1a07c42588525095e23c436886970f52230a478c7a503e112361d984a685bf13a4a7f421987b20e320f8c1f1091a086447b8913121e24041e687ad12221d2446988d711761f04a4c88ff206e440a10cc52104320b7c1a9c4370d6d0b7e10c82df07b212341c6839111e2092c38788fb21da244216fc21907b20d4c23582df094d240e29086b123f21ada16fc48d043207c425984af11ee244c31f87ab1222558c77882df0d3a092c59148f183e223da246c1f111ee08640f88b4d07b21484487834311f210dc8fc86b086db148425684b10d621994aa786e4843307c447b891106da244c47e848d121e0d0c47c8219058a4f92246c36d03e223dc487834311f2086447e891308120b1447f436d83e20d4c96b952b11ee244c487891111fa559c12b836d11e212341fe94f92a261024a44846911fd123696b952b121e2444489956703e223dc47e825706da23c462088d70f8223e47a783d506a612cc2578001091a1a8448187ad12023bc4a3e88fa920714a4290801f2a4210f421488f303022b84515448d83e223dc48989111882232c7a685c50f66125c24e927886db07c447b89131882232c7c8836d14de235c3e088d311760f547af89030d26556c0009553029a1234480555b91fa244c25984b1081223fc33286df1ea654a2a95c1f111ee244c48888fd1042232c7c8836d05bd0fd62948521096612c4292801f03020fd421493190e1953fe2738ce6a9f3244c47e841d11e551aeaad8974a5bb3d44a7c51c991ee23f412d890a969b23dc4878347120108be4c4841b135507c629086b10d6e47240f883db23f107c611785210d6e0b14489956703e22d328e4c52125b943be25984b106f653fa757c4571d5d25fe4bf841512f53d46ab091c8969b3d4448041f1845e0d4c0f883df240e244c290801500361ac435b86991222023487788fd169a0ff421493e59ffe1d4447f4b4d88d6005400d808d28d614a400f84a729120b140c08b4d2a8907c6489824b25ae09bc138891111f223f420d81f0a6331cfc3d652d78a421ac291ec7530d874b5c410422f8a4a1b0c36b92c906a6244c48a88fb121e24347d388ed114e233c9f2890b0f5a1eac48887110e8e20841eb88fd11e20dec397822f14ea2a04a3c46c3922648f43d3801b0042005400f88fb121e242448886c30e22243c29286bb0daa1a5c3a2890311a6158445d86dc8d871c44964890d0d861d1446588d3114622ec9f2890b0d32240c2b086dca59312cc257952aa47b244c48088fb121e0cfc22c852512221c441e8923d0daa0a3c34b86950e8e4b2498c523d87a21c4488188ff080648f2109c529003e060c1098180aad30f5c3a355678e3a1c444d65139a2720332ab2c471209151ae290801501525484a44537d8516514a103c021002a006c00f89011212081c4784f51922223fc1e8874708ae100c7a84ebf85163c8c19949cd896212bc9be435588b20f4475f435386aa0cd448982af12221c443a288d31176273498c8695121a243c36f86c311f60d4c53a5319921e12cc257869b0d2240de35d86de939b0d5448989110e221d14466887311a622ec46588a3121e0cd434c8697121624349f286df11f61aeca94835311f240dc88188fe86db12cc25783a305060a14ab188fb121a245477786bb24b90d5648988f7066a12cc257890f1222310446588d31f2222ec1aa836d122a3e9c47d86df0d763bbca94436d91ee243c4888c4111ae1f0425984b1095e1e9c480836d29323bc447f86a10d3a3d4c2e285bf0e5e23c4482812111f90d5648988f71222310438883350042005400d801f12121ecc3d5849b094251ac47889cd1206558c98c824b06aa1a4c485825b11fa0e3c39889050be6532a1aac9130f66244419a88f706aa23ec4878c4111a622ec48686c30dbd0d5629083550d6d558e25984af05060a1447d8ef11219273648888f7066a13947af89cd050623eaa35c9130f6612942508021003e005400d890911ee243c4888c4111963d347a792791206)))) (q (q (ReplayFast.packedGroup 6 0x4f608e89c713c212cc2579519067e0d144c989811de21aac34d411d827a1e9410a813d0152008400a801b003e1e24102837b07520ecc4d094b3094e248c112811c840b04f44f389e113c6149411d820513261b5c362833d067225b44c092c90ede277c4d082871042232c4518f910cfa1ba451a4205827a08544f0878907d208141ef825a840b081409e423b827a279c4f0821504760fa41ea820487d312cc25786bb0d823bbc4ef43d587be12cc258852504b61de495f8c2e84b711ac4f180a9296a129c491821d07ae1d244ac88cb1f224d7a11dc13d13ce2784292821513261b5c3628c2f2559085610a80a8827b02a409e821586ba0f5209ec215027a264c12d823a879f0a2c350425b8a42550c16286b6847727944f184af09663bc4388846f015252cc4919569119620fc11d84a707be1a8209ec3cf13ca08544f1871108de02a409e94b3124655a4465883f0476087c253423b815214a401080150036007c10e822512b244940be83eb1df226d210fc4b1095e0ebc2d9413d842a1484237849d027a248c11d86b6827b0f3c4f2821513c6278429281390a4215cc23789db0a5212bc0a385b7027a087c4eb861702ce25b42f989a1067a0a0c74e8ea128da096c537804d25f10f3e4f2821513c6278429281390a4215cc237873f015212cc25783cf13be3bc44c985cf0456087c4b6833d05065464537806d07aa0f8e08192a11fdd0f56aaa80a8879f085409c85250a4215cc23794d5043e173a11dc021002a006c00f9479087a268408ec11d2249087e05483650a4202141158fef02060c1435b42158f5604e611d89e3042a279c10f83d107ae0f2c4e3892313421ea42e0816713ca275c09e813913b2119c4ac421f93c627844f380a9043e271c1b282310f520f7c4f287110e9a1d1c46588cd1f2221cc7d3899308d64194253421f93c627844f3847d0f5a1d2446588d7114620fc3e0821f07fa0f3c4da837d0eb20f8c1ea89a087c70f3c4da89e70a4a10444c082c50d561b5c4c989dd25921b244ef43d5896612c439583db27aa1c3413883c3077a10ea1e7c3ff080226843b78980843f1174242833f068a264c4c082c507d226d210ac23b13c6008400a801b003e1e8c3d389e5138e1c441e887471196235c41f87c10912087c1ea83af07560f6c1f189a1124610541e7811d12b2449410a81ef136a05943a884571f25087e0548021002a006c00f8227043e44944ac8419090d1226054833506c20d6c4c08993082e51f21eac23b0152122404289e313c21e9c4e383d10f46279438884b309621d1c46b87c107aa19a433282c31ea60a2c4da8993067e55721eac9e30e220f443a388d311760f52244c9e304761e9c4e383d10f46279438889230912275c3a388d311760f544f187a313ca1c443d389c707a21d1c46b87c1119a21cc465883f0c4612cc258872d1ea626d43a8840327c2115c7c983cf1011122649189c713c64f7c46988bb024226849e483d593c212cc257869b1de24b244c986bb067e1b7a11dc9e30d4627844b6823b138e1ea43d389e513ce1c44620874d119623347c888731f4e264c31d846b01520d744f2876b13ca02a411885210042005400d801f07fa52cc735809107b2040c4d0841d0d6e029c892423b92da27841a3951903e22794102d495255907c623e89e10966008400a84b10036007c3b18c4126321eb446b87c1293226d43ae8f5321de1cb44d089d7082a4d2c45f812308b6260489289590866495a0eec9f113c612dc50140a981520f540f885250f461e6c0ee86770da224441e8823b06f6081448789152a521174244848507fa4ab41d88c2f27aa0ad4a3482730d39122642988cf0f36524c488420584761e6c0f883d5040908ee05481f10f46245448881dd0cee1e6c05481f10f461174244823b138a1d4c48788fd2a521b0a244c911091223f43c1943111d91e0e3cd845d12220f440ee8677015207c43d1890f2a5223fc3cb882127b61ba44658411114623e433e82c52aa112263cd845d122223f41e883ff27b507760ee8910886b0dec395870c83bb243c486874103ba10d43cd80a903e21e8c25984b1122a23f447b845d10424d2c46984112a2e208c47c837d0eb20b1438688fb0e4e4724940443583ba10d43a0879b015207c43d184b30962149496486950dae54643bc848911fa242c47c8411290d12263cd82c52a2e000221ac79b015207c43d183d5169a08ec96489c5122a23f435d8457247908165a6876f0475077605481f10f461e6c3a0872b096612c41bd870d0eb210d43a584af03ba232c7c88915146a1e5c79688fa83bb524c3cd40a987aa240405481f1040a184c48284b309621e0c3bb81dd11fa0f1c24483ff11fe0df4805870d11ea1d0c4838883122112260f880a90f160002102c0a903e223cc3c5891303bb07c405487770f061e2c25984b106f61c341d8920c8157281c7fa89ba81530774010801f002a006c48483d503e212241ea8901040a07c400a8521015602a422482071389122647e837b0e5654dc3d8420587aa240448883d103e2208446b87c11de6228447a88ff201623cc10284130911081e1ff800083bb0f5448081dd03e21e14224800103ba1e1410381f5131227140f888ff20161aac47a890b08b6519c48849c591fe243c162833f11f526261ea945b03e20ffc956837b11f9) (q (ReplayFast.packedGroup 6 0x15cc10b811d095a12c425783b70d4616cc138807f118e312a138c11d015212bc63084e9168e02142e7422d843a1cfc3aa821f042e047425984af134e26ac25b89a31456546419f869b1de2263a10ec73f0eaa087c10e87a5133d087e25984b10869087610b811d043a28ac3d2897c843b047410b85210a4a0df437e87a30f4a15cc4e589b313a225f42b08270842f085c10f821d0f4a274210ec21702720df410f89bf0e7e1d5487789ab0a4214941ff84c1043a1e8c2b9421f842e04e4a8c873f0eaa43bc2908525043e0d1c1a287a30ae6130411686ab12f508b608e84af07660edc1be8c6109d22d1c10e83ff070e301c4b4421f845a047410f821702720df439f875521de1c9c2908525133e26cc41087a311aa15cc4e588990ac209c44e485950c4d09c625684b10b4a23c43c58941080e3ae2116c7a5042d087e10b811d02720df44e0873f0eaa43bc4d68a0d0a4214943d187a50ae627f44e9856107fe08763c48eb8842f12cc25684b104e20e0c10e87a7043e085c11689f10e5a3d4c227860f0b4908b610b821d095a12c411689f30e5a08ee31885a4845b09c410e87a7043e0ff410b822d1042233443984b3096219941b683d51ea61d444db422d93aa272441088cd10e60db210bc21f07fa09c410e87a70746085c11d89d2842f09c410e87a7043e0e8c1fe82170476283210bc271043a1e9c10f83a307fa08b410b823b904208ec4664217878e0ff4090892f042e214411dc8730475085e054838f090a266422d821712c108b6138821d0f4e087c1d180a9066a0cfc1a38345045a262c4cc8973051609bc1f58121125d0fae042938e845b1c8c1fe80a9104223342ca8121024621cc9f083eb045a246c48b8433123d08b611690f487d7259449b843312d10e8e1fe80a9141e284c4ea8a4311ae048409187c11262254c11683a3066a0d1c87a897487470f2c4ea83fd07064f6c450845b1386258c2198abb04350e3e19f947c843f0474138821d0f4e12cc258821f071e283c50989d50796000441083ff0826232c46b89c312a63d343e0875d1ea60b1492b872d1336258c4f9833f08b2122c0fe8931264e16ec4fc438f8f4e0e3c4e984150c7612bc25684b11d72139c3188eb30b2a43144f8438f8e3a0e0c054801b0a4a000420a841d1ea225043ae82c524ae089c05380d1132218ec07f80fb066a0d840368f6d28d5087e138821d0f4e087c000822f8706106c4bf422986b60b2a10fc9d5131a1044000421d84e2047429485210a4a007c2b987b3043a283c4ff8561043e127453a843d0852254c30e81812891087e23780a9096600842588eb9043e10147a9872d059627cca5a81211261087e05483632966087c12d85d0843f02a41b194b3002a006c206421d8f6611bc29285210ae609c408e80a9002a006c10e89fd045e0e3c1b194b3124e087c20e89490452102a10fc2d30706193c05484af1d720484273821f150e029c6af438f930a106c000422f87060ff410f842b279626e210fc25b0d2d087613887b307060e8c10e8a75087a253c12d954a843b0e8c506827107961d2446a87bf0f660e0c1c7821d045e000210ec11d09da11bc0548363296624b4935895f043a129c10f85ce87471ecc23785250a4215cc138811d0152005400d856107460fac75c841d0812106c4a889c113160894053875d058a0d8c1af810324ae01f404843eb8ac21ecc2948521003e127453a843d085218740c089510bee39440c38e0e874704742b087b30a420e3c1d184290d6d0e8e138811d104223342b0838f10e61ecc53a843d04b60e8c4db89450bee23221d1c123260224fa12dc52904b50e3e3d9846f0a4a14842b982710152005400d8eb9083a102420d838f06c652cc1d1840d127d0e8e25984b11ea61cb42e8438f815212cc01084b1080a3d4c39682cb130652d41a9c121123509c608e85210a4a09c41c7846f0f4e15cc1a989ab2ace26944d685610e8a233446a887311320e8c35b80a9002a006c1b194b3123a0fac49e840d844a102e053835f0122040a1f5c5f7040618b21d1ca75087a10a449e899d0bee28b21a9c521071e0d4c1ec91f914e90e3e1c783a30e7e12bc877879d14ea47e41d683db20ad0e8e138838f0e7e12c40008f5106fa1d747bd438f84e20fac4cf89ab023a26b4ab383d10e8e235c3e088cd10e6234c45d88cb11460ff425984b1071e1a544d4840b0dd21d444ce8f530e5a268c37285f9127a10cc4bd8345090a1b8c1d184e70cfd102e1fe83d4871f26b44d584b3095e259c35083471de20e3c4c743eb8e7e43bc3ae954287ab1c441e883d4871f1c441e88f650e8d09c639f89af21de1d741389543071e29d48fc83db0d410e3e39f90ef0f3a1d744e184b3095e1a441d691f9081a0002138c73f21de1d744e1872f141e284c25984af07b20fac1fe838f23f2092c138898d12ea1a8420583431de2254c4cd8c8920fe27ca1f5ca0f023a148429287a713fe15cc2b083531d710f568f48a7884b71cb4541423b8b2a1b92103c9b7096e26ea102c945096e252a09ec4b1095e230a09cc7272a6d047608e81390f6204f408e81390f6504f609e811d138e04e44ed89e113c60f44a2d84b300420054258801b003e54dc3bc87270e5627744d08821119a235c41887c11dd2260410389b5058a264c19f94c51de6104c4ac900b2249) (ReplayFast.packedGroup 6 0xf521b1c71104e61cbc9f188cd10e61dac1fe839485db2c24044820313aa27cc4988975142627e450589c307a21c54ab48135050a0dd4900428b8966022410187ad096208bc3978404845f022405582030f661eb42e286930d320f94145836305da0b14117800086c7149487442ed88ea1d7404480ab0b72080c98c80a90a4a1e8436a82ed21c21152176c37d0156171400d801f028a4bba145c2ed011202ac10187b30c461eb427293190c9e12c4257828b1d7213047bd879d10ae159443c885b17cd0bb6101808925b90a2e04485210d6e02ac10187b301520c14aac844f044e0852101c0ab0152080c112808914ea0d8c05382158152148429288af2a4d080e10182150112096c10fc08925ad085610185bf0155080e10f87a70112085421a82ed051627cc4f889e9124a251438887450406406a145c21f0112085421a82ed087e12cc25885970882254c4a88a43119a532c439894b0e5e3d4c7ad83fd0515110608f892f148624c44668873096612c438d94cb125228b43978f53123d10fe21a8215082110ee1519212886b022405482250a4214a430b84290d6d085605580a9010e085410f846f29660f84115873f0a4212c42928163115e0edc081830504d110a621e950885db0bb44f989530bea27fa176c2ed2a6a251220cc0a90a420d8c35b4401926e253c4aa8953127622dc36286de843f02ac28a821f0152022405585710a421adc1b1823105e2040a1a0c3af2041087e3d580898112143c055411d92f20d044b8834512d5022610f80890f62100422080a9044a106419a8dd9023a0ea495644198802110405482252a3208546ec92ac8827253c49b833d12751006200821f011202a429287b10f0e1e2408e83a9255a4afc6ec954906ba2dbc49d8955129e1b1464c43a98752546419a84a6880354743c3821f011202a429284010f121e043d8822b08264ab43a092bf166a32644aa894f0d822532209c37b091a2cd4a2e4401815214a400f88b302f9087e209837b043e0e461d892ac843f104c10f84450ede0dec8fc8aab2559087e055808908261064214801f002a16fc7b58521015e1cac294878907220ec41ed821f0eb21ddc0c0843f166a255449c820512a224fc2008c128853104c20c80ab0b8a16fc7b589211282047c4e444198826111c1bd8521255a1ad41d8866916450d061a083371321104e05484130832107630884490e71106605584130c2202a411386230a42106434c86b4883302ac272876316ae105c32787270eea2ebc7da8419007212bc25d885d18e653346414419981a3fa45e544178a421ad2209c0ab0b8a16fc208d44b28b9102e4cf89670676263a044c52101120cd4a8c813922b1022639f80ab0152148420580890d321ad495682d3053212bc1d483b5098231845a382c306062b3c5bb440b895e1cfc259953f0d3a3bc490a92ac86a7260c1a9897a880f4ae45da4405804254f21ccca0f13aa0d1c4ba438f8cd24f3a117c38f13aa08bc4cf438f871e26bc208898c871f105c4bf4229836a543a10ec96712de048c49b40ab8a420e3c05586b6840b24dc4a08347129d02ae0559495071e101208ec3bd07664ab2055c11d058202a40428229043a02ac10284b1095e0e64203840d0e5a0eec9a04399815612b43938787023a02a4042838f09622ebc95687432381047620580ab04520874102811d015212bc791840d0e4e1e1c1cc87b10c762d0c95683a9076a0b0a1cccf2301524164a598398881b1eb43d583df1cd5102e33480aa880f02a43d687ab1cd60ecc5404405975e4ab2114c3352a3214841c786b7255a0084054822929290e3e05586ab071d0f1e19e834713210e8e4b789c9067626521ccc48d21a50e3e10e8205015200843d687ab04620e3c963835e871f02a410e82050f5a1eac1b1838f0462148400a801b0a4a12bc350836d0122415c44d88af02010e3e1d683b91cd50db605484b30a4a12bca5a8fef0dae426210ec0ab040a1e243d687ab14ea10f405482310936123ca3c8429003e14a40c08665043a0e3c1b687110e2a27ca1c7c5290a42187c4a8939710a90db6214843d06da268c4d7899d127a290c2fc8a7086db10f400f85290a42187c214818107fa2084466887328920a2e49f894512a616549f042138e9a3ffa103c30d006645ba055c205040e1ec405592d70e5212b42588212840f4b5c3d492d70152081c11583e10d4609c41b2949d0f12129a103d3c525ae081c95642178e5212cc25684b122a9084e30685a4840f0edc25884af18ed077605483e1296611a454082130b42071a055c2051dca077408e85251402085c145897d07a2117413886bb257e1b5c05584b70e26232c4668f9110621e5c3a58753043e081c4d182c51dd2260a055c45d07a227ac52188cb1f221e5c055874b058a087c4c389a7068a10449ed428b842e08143d48525015209c436b8789296a1742138c6a325921a6a10bc69b03ba04745028711040a3b943a687ab0f5a02a435183df06ca4b2435d949d1cd60ff410b89eb0ed6238c46e88cf1f221c4c1cc925c842f2814388874d1fee290a102c2170a420814358422da0ba1a8a10ec4ad096208ea102c7a3043a1d5410b873f023a148425984b10a4a15cc116827114561de450081dd13f620842b088d51d7222641ff8413040e081492b895d040218aa138c5250a42))) (q (ReplayFast.packedGroup 6 0x16cc1dd874304e207c431f80a900361494068807d015607f44e987a90f4e0d9420692a101fd02ae044813d0c7e12b4722407d827a048c01085bb125e02242568015003602444b9807119f9008609e808902ce1e9c3d181dd0b9a09c40f886310c7e048c05480210036149403e9533023a05640b086a30156060405380fb01a2471c10d4181866a02243d387a30c6218fc0548529096612b4258801b0a4a007c17180fb01a2086c0c08f530e5e28dc49e8953128225441aa893a815702a408180ab014e0e641d185f90409058605485290036149400f83610206040405380d125f6086c36a91030301056608e816703ba173405484b3095e3bc410b83570d421a6c13783ea823b04f40b387a314e902ae04484ad095e338c74984eb1d2101f609e81670f4e07742e680a9096612bc04286a11de2062c03e9475023a087a03ec0a903ba17340428c3502c201f43978273072501f60c584af0966059c05481dd0b9a02143508ef100da04f404487a70f4618c431f8271095a05644a3807d043e039c51b81c5042624da03ec0a90a4a0cd4055807d014e08720acc18b07fa12bc2598167015207742e680850d423bc40ac813d0f4e1e8c39f827103e218fc23d91cd03e62e548e587a10e96087c1cc840b01563ffc4b940ab878e02ac4e8418b895e12cc0b380a903ba173404286a11de2022461a815900da04f43d186310c7e14a4256801f2656508439c821d042628dc0c59013030205f423a81f28427104c4a989511f4a29ba0b3c1dd0b9a02a41098085292a059c13881f12559084e138816703e2084c1e192ac842709c409e863f03e207742e681670722058a0b3c1dd0b9a09c40f8813d0c7e02a42948521004200543d6816704260d94081932121720f0c1a082ff272610ac21c8761152a09f2109c4af04e2059c0ee85cd0f5a0f8409e863f04263e1482b42138152149436b835d06f9059e3d681dd0b9a09c40f880a9002a006c04294950d42059c344949d17d9059e0548085011204f4318863f096612b42578eef0426059c767421381121eb405484ad066a039c24d81cd146e10020b3c0890f5a05640b3813d0c7e09c4256836d07fa087c76386db141a26ac5088213141d087e04484ad1d2d085e25984af1de20f3a0f8c12303ba02242568449157a2b1a09ec1dd0279048e0ee85210a4a275c176812313c61c5410b8573043e3ed40f895370eb2279c47389b4842f07744eb89e30e2a278409182ed04e21d1410f88cb1f6a3e443a582172a6e1d644f389b5146a11844c983e90f2d085e4f2812305da09c410f8fb50e9607744eb89e30e2a1d1446688730c6202a429084b104d21da43b585f907fa1ce44a141f193b6048c17689e104e2087c7da81dd13ae02242948521095a27948dc85f3042e3b12091c9e30e1e1d1417681230dfa4ab2091c8d3113e07744eb80a90a5214844f291b903e20ff411d89a10246048420d894312463bac4c0423b8e1e022439789dd0cb2092c9b786a283e302240ee89e5119a21cc38789d70eda17cc2fc89db128618fc0f8872f13ba000438c842f136907c64f281dd13ae17cc4ed88d31176278c4f080a90e66268409089231ffe1d443a689b513ce1e9c88189c70d7607c436f896d066a43d20eec08903ba08ec38787290e5a1cc44f289e313ba26841e5874711a6233444f88730cb219541c386e90ed508ee138821f06c612b42588fb52a9e08ea138c5210a4a10c211dc4ad096208ec38281dd13c20d8c0448521095a14942b982711d8a4ab410bc089095a10d476686db042e3a52138c77703ba27942948a83096612c44f187b30f56526c7a989a1287e26d210bc4190f650776290852504e217042b98089095a0f8c0ee8ac71eaa11220eec6a30e5a170425783630a5212cc25684b11f6a0f3482b83bf075a0ee488383dd042e169454187ab1ea60f940ee843d14e90776054822b003e07740738bd287cb02a4115852121e228549ee91cb03b90f761ee80a887c7148429282710b8215cc1b180a9096202142248269255a0d843d986b12a8208ac1f143cd815212cc25885250f3a10d47f18779296a1ec2138c521079a148429283e50ae6101422485cf06c6085c1b185210a4a15cc2248fb5095e12cc25887b30f5611147a982710e06111c3504449811212b42578c4b189d111e054836507be008425884af0b660efc95944058a4214941f2857306c602240548529095a0054258801b003e024496282c1057e110422395391f6a4ab41348a83080a1ecc3d58c0b014e10f43ae8bd2888f0d8c25884af04e211142d983b7042d111625884af086a2b0c7da44418a420f3221fc5250f3a1a5436844358f3a1eaa202c0a920aa096a1f2c6310a4212b425885a5079b1ca439686b086fb226c0804363895a12c437a85a505da12b42578089189a1cfc3a08743015218c4a2d87ab278a23c43c5822b099e30cc0ce8bda85db278404484ad0a4a1d0439f92bf13be279c145c6c118bd087e04484ad2a710226044821e845f150c140921d09a9080e2a181c90ac902ae19d8996811308bc0448203178202aa117c5210a4a22bc0448203263212cc25880ab0d321a4c3d987ad0b8a16e4584822f0e5e43bc7a9874b05160bb41b189d312e6283449789f7138228241e6813506ea526422b8285109d0d8e055869904060d8c4b589690806) (q (ReplayFast.packedGroup 6 0x34e413c921a865f01342758e431a7e38bc09e8279211e44a43ea87d7228a540c96142ff9a6a449c715429f804e00b469c421d853e45f210ad20b042a393410e8e3085170724552421d843a00ac125854309d601b401087cb0f921f3442d886510f650bc93985650cee169c14582ed8c9e0b7e25d8e448517391431186bb097612e42c683a51b2a08ae2ac86d10daa0cbc8cb938f0b9508769ac8e26842b482c7268215045600ac723821d1c5509ce32782718976096ea96885884773c9415192350f9242cc1d284b88457393410a822b0476096c137c6db1c61096e72684eb1c66095e8f58f248477150c2758595280108ae0158e591c5e08761518db8843700b41134215842a00b411542159c9a085410e83031c3e086c113421d8456393429f854309d6087435a422ba6b2387a113c54309d6087e2ca9270843b193c3348621043738a436d8e1a842f150c2758aa50c4249c4531887710f61c7c321828510ca1f3432b8c23073e4c6c44e813508c908569ac8e24842700542ac853b277e44c2108c2792a5d081687c862083f3174409c85ce83ef15740f9c2531c9907c62ac832305ee0ad436b81dd8f4a0d9a0d8c6cf2839062e7f58d78830303647e3417b86ee0de43da41678fe22eca0b1c7872146058616991af0c1505667c48dc2827b09e497a41398e5a40a2096c5d9118904a61fc90bc82470e1c5d98266824300b425f40ab85be3a6c2768ce4800704b400181288153014c2a590cb000646a2044c5df2821021e390838a80fb0d9482c402189d6358a00fc01f03123e5200fcfa11bc1006e1f881b102f5005600d85210042005434986b0802b008400f87b3002a282400f89cf07a2008450587110a421ac498c87ad0e8e2334439807d21de1d2c3ae955f0ed501f600a801b0b8a24ac4d481210b7e27b200fc01f0043008404392ac804302242568c5c803f148401086b1003e005400d84b3096219943498f531412282c4d489bd0ea210247ff40218a421adc3d5801f004201f200fc3d90a421adc21b8902802b02a429086b7003e148405486b104e645ac00f852101521ac413980ab21de1d2c397837b011200541fe84370886543c1fa87b32a8e02a44a8894107aa254a055c5210d620ec47ab40a9803e0dec33b8789255a0ec49ea8669082e1dbc34e4087811214842568525115e54e200fc07d003602a4290801f0d6e029c01087b3083202aa010c01b0b7e02a4113801b0b8a022401089af135a24744d1956727be23344408873010e179c3b486eb0b31021e05480a72a1210a40e283fd0866267c0b28eaf133900860548227014e00844f889f30e2e20844668873010e542421481c507fa10cc4e481651d5e26da043c5e70ee61da420a874d13921e9c4fa4021803617142948723024224c490f80a9044e006c2e280a72a1210a40e283fd086624840b28eaf123d007e03e8021003602a4478801f0b8a10741a9401f80fa23c43c487810f0e1dd401080a90a42149400f80a712f6260c09080871235007e0548529096612c400f81cd0396089410887b11ea6060a08ec225085102ae112821480fb12b4258807d082211042d2910d0f0e18c412d407d8a4212b4258852500fa1dd43c387810b4a021e457801b0152021c2e28089095a54e4a9b8fb50b7a1ec41e183b1250e058a03ec01b0152021c2e285210d6e1ecc3d58419045611bc95e8103060a52ca010c02105a6105a010c02100fa19a404487890eea0b4c25684b10a4a2f5c7bd813907624afc62f8bff27aa095c2bf86c1136101f61698a748043006c34c852105a61adc5eb89710cee0224256852502724ab4368828b12ed006e04480a9095a0054258801b0a4a12bc0ee8123027a09c431f81f100421d0c2dd85b3139a04bc03e80ab01a2059c0b08159198e46d404880e7023905660918271011204f431f8631004207742dd807d02b2234c4368525139a006c05580d102ce0584277874303e202a425680151d96370c67e91b50122039c74b88371d9e4ab4a9d4167811212b47634161811212b425784eb1d850566521874907ae2492055c1dd024609c409e863f03e200843a185bb096212bc2d9812f00fa02ac054835b023a27343188159125a249438a8a43119a21cc0b08921123207e448b80a9043e0d1448d80a72a12251c0e241618f521e9c1a0893112660ff40b0415983ba048c138813d0c7e07c401087430b7612c425785b3025e01f405580a906b604744e683d70e922334439815912b607f44e487a90f4e0d044f989f507fa1d34966415980fa04f401080ab0152273431885210e2a047c0908159126a059c4ab4159827a18fc31884b1095e048c01085b3015602a41ad807d07ae1d24466887303ba09c40f887430b7604bc08e81590a4207f44a0899f02cf4f2447786b482b31ea43d3834107fa05644a9895502c31d343b5415987fa10ac21c899d259626ba08ec089095a12bc71f8e41023a13ac4f7892d1ec64f7a055c4b1095e04f401085b3077e27342dd874304e207c431f80150036024482b831b07760ebc0549095020101f625884af027a00842d989cd0b761d0c13881f10c7e07744b080ab00fa24bc50689f101520d6c08e81f703fa25444e98341087204844d6411d8112148425684b11c8238ac36d8e47255a1ac421f8f7a815704f401085bb125e27344b084b1095e) (ReplayFast.packedGroup 6 0xdf46c5436f86de0df416a8e2905da387a1bece3d05da38d21b7cd8b05aa36221b4ce431b263964176ceed24520652102d0a1040905ce00a8fd90a7e40940b9906e840b08145b69296853f05dc6674205853e4ffc8b1829f0dda05dc6648cc71e8a081214fc17701a6333a102c2f1198214fc6618cd10db600e42738204817b005402090932092090c90280c3017a4844011875f0b124d9a139c88f0fe2000a10ac32d2aae4652109d02525d644320f8c02b009a12ac43b817b10ee09cc432873b285d07763a0946081af156406b92bf164905de0bb82151c9a13ac03f81f103ee077408a91131c8907760ee8d4083ef156492892bf0d06084a0f8c17703ba07c401582151c9a150c27581f7053e0bb41b48fd30de21f54a9693fb07210da617684eb053e04542ae806d01f60b4c16d836906de199ca744369a2260e42176c4eb27f60e6214fc55d00da03ec68982e51a8600ac275924706de193c33384bb1a7107de10a817703ba07c4726804d09d615740fb8d3b053e3f4c8a287d505322194a17867705da2a7c72342ed805653f214fc2db0ce638f20bbc29f042a07740f88e4d09d60df435d817705a60bb41c88369073e50dc08a8e44873f34fc08a8e4286d300ac2a184eb1f364c0c5b18b5f04e634fa176c54309d6494433b942f10ce21a43eb887b1fa61594a1b8d3e82ef00ac275806d0aba0e7c07d8391248e0bb4015804d09d643fc9e081770f9201dc14c919706d10e7e02684eb0646156492886d70cee50bc433886b10b61f4c03b829906ce1e9417686b286fb07740f882151c9a13ac036855d06fa03ec1c8839905ca00ac275924706de193c25d8d3916ea1f5c472906886df00ac02684eb0d660e7ca9687c900ee0a641b4836f060e1e9497987e510d250bc3608a5904b22a2a1cfc02b26f6295412c8a888733350c08a8e468723344c08a8d8c86fb07740f88215066a393402684eb0aba07dc69d8e5917e22fcc7238fc125820b7c36f864f29a622e45748e3d114e41a416d87d5228a21943cc942e83bb0df40ee438b84a2045a1bec21506f70bf488c430f813200ac2a184eb095621e443b8f0710ca54b478791ff285e49cc9bd830f0d8e0c4409b82a506f50dde04c8543095621e443b887b10b63c1c43287cd1e1e50bc41986c70f8d09ce04c802b009a150c27584ab10f221dc43d8f0710ca1f3478791ff285e49cc03b828708c604dc15287c3107a2034456867d0c8e14742ec81da83bb0a7c726821503e209cc35d81dd066a0bf429f86b50c9e391416fc02b009a150c27584bb25f2216443188650fa650bc939924f00ed09ce726821503e2077413981f10056085419a8e4d09d614fc85091590c9e0ddc6ca952d10b20b7a1bbcbf117e6391ca5e8d9686db096c86b4273805613ac2ae8e431cb214fc1298d9304e645620eec02b14c622c49bd867710f221dc14c829d054a216c1bb8a9f03b90bce17e90d883bb13ac2a18f07053219dc1b690d705fa14fc92886b71b1a3c3c179830703b90dde889837686f714743e185d91e710dde2758543116221dc4329273009a21ec3e68075026a3c1c43c885b14c61cec25590a106da0d8c29f91590c9e18845ea8d8d01323c3c36383110a3a0e9c2ea908a86db390c310853f29810d8e86b8e4683e307c410a90871c4d0bce0268f0710ca4bcc80c942e853f444c10a422f8c46058a0f8c363045e387c10a8e4d06ee34e470f8bd517b213ac036855d1c8607c4723825301f6363441382f320d206b471a41f185ee19a487f82b503e203ec6c6836d06d108be1178363042a393414f8377802a19a410a82f726c243fc7d7429f89d601b42ae8377053e094c1bcc0fb072d0dde17b866921fe0ad40f880fb022a0da4689836da32e05da0f8c1f118850a7e2758d43224e3962117c363053e0854726804d09d601fc5e58d33022a07dc71492510cee1a0ca17822f0426219c71287d710b641a42fa84b886c70d8c29f82151c9a0cbc70f8543005a0cd402684eb0aba456432792f9097621644318f0710ca1f4ca17927300ee04d4142924504a6522c6c44363842a0cd472680291c8a0d862a184eb0c4249c45528a6326f6190c38f887b050a1f3443883d326350cbe29f91f0842b38c410a93fb065e393401087cb10b644a4015821509d60d843248d3886c308541abc2f122310cbe10a8e4d065e386c1ab84cb1c550d5e70d83571a6a009c2a184eb0cd247540b182d32a610d5e1aa8e1a865f393410a832f27f61c2402684eb1c3e34cc09e82790faa1f5c8a292c32a06423a197ce4d042a482c2758029065e1b6c3c3835706064cda1abc02900fe2f2c70f8e291bb6193c32d84bb042648d46c4432f865e0d560208303176247ba197c4eb0a8622c443b886524e6013443d87cd00ea051c2d38e1f24e216347de42ff8c4249c438f8c22844f48d486b42159c9a0854113832f05fe0d4c036855d020613ac3338d350a6e14240d48a29039a3de43584353a9ee0082197ce4d042a089c86c82d30cce0134275832f228a3f4c14c87d510ca50bc33b94fa865f2e5c69942ff9a7e38bc8948b971c49089e10a8e4d09d60cbc11382ff22523502113ce4d042a0cbc27582ff1c9a08541978e4d044e0a7c7228e4d09d644d4726804d09d62194a17867725461f2c03b83431fb6193c33487bb1a65089e14f84eb044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac20b4c03b222e3b3474a8e730db610dc6e08eed061a1f8c3f48803105e40c475682f1231e2d140c28e01006a074408490c91ff605a221bd11718b200ec29f851501a601648099061253e0234158826d1d5a10c68e68483070e210c52f4203a22e21e443b82031d2e3c1c42288030076445c2a1843722c610c441b8dc2886337143228430886f445c73b883722c63672218cf0f1c0a0c1c5a282f1231e3ac4166818509060b5420dc3e71799080e43b8f071d9a3a5477691631b81052609d854301ce15740a481030406106c9ca9285195a1b6c64f441b8aba040c43d87cd08364e4464f441b883613ac655441b90f61f3420b8021194632b428486db14fd105ea058c9c840735a465484170a1213ac53f414981ce482c0a4862504064a146718b6b19fd080e073920b10f61f34101939119c5080e073841b19ae13ac101441b90f61f340108cfc840721ec3e6940b19ad052629f8e951ce63b3467d86db00420a8c3e8882f05e24e749dd8eac8277039c0a48203027654946be42b78ab24afc28a8331172a1a6c8e682b684b3193c994413b80fe10e4a928ea70a2a04ec29f84e708362a946e982590fc6219c787925b060e0cfc19c867705e21b4c35b87a515f5096601c8258883700e4218413b8ab24afc09d425990b614fc2738f10827700ec069813a84070524073841b09ce10dc6be862504b2080c64f42598072139c93f887910b612e425d864f10fe204443d87cd0d763c9412c8c9b07a215743128ca127b24db221bcc9d086e352a20dc0e70872106ca9280390d76139c2a18ce9009a502c0a687cb0f92186497c885b1e0e2194311864f0972527ca1792730b1a36b433b843f8b4e08aa20dd52508362a941408d0d0c4600e427385431e4a1f2c3e4885b1e0e219425d84b9297650bc939864f0b1a19dc2d3822b1ba5106e01c853f09ce21e4422885b0976193c35a8ddb05a60c143b1841b000110e6a928e86886314fc273887910b63c420a4c03701ce54940a44369886221e212cd27f10ee219478384e700a64984787925b06d24a3a0a4c0e704b210e427385431dc211046ab84170a2a0654938862110f221f443f871f0c9e1944422882f102210fc20b85911aae2dec5be814907a23582220c4411d4d10fe311843e8883139c2a186db0852188221fc07f24e2188499d8a7e82930b54241819d070e4e74818900d083e083c21282a10506118c3a8814888731454a9285431a963a2473084130a7e08140ca8da310fa4184809882f05a60c1414c93511cd1096601b80e72a4a096221bc1c924fd10d604d921884b3096420b841909ce502c219c7cb0863216c215c4bb0853193c20ec2f126c243fc1fa441b890606747f944199a1e1b6c67444179aae1b6c6bf44139d121b6c730425989ce150c552862110f6193c3e6841104b20c14994425984b22a9443d87cd082221f44178879108a139c2098001281633a42419031033a0e1c183841f07ce0bc4166425989ce150c310864f05a64ca412c441399ba053498d44119aae352c7928ca884b32a9443d87cd09ce150c31082592816337212cc25926f633cc16a8ce881cf039c726440d946652bc511440b87e60b3a202c3e30bc905de34a90d481cf039c0bb9117199d043e9bb8eec802b00540874401802a4c9209fc015027d0fd600a92108513005414443ef802a40921f5c0151c750fa600a8c7487cb00547df43e3802a49a21d1c0151f5d0a7e00a852a80470054011422f839a28ba108c3ef06520b32073c177053e331c108822f01ce472c6c682fb057e0e8c3f18f0f060e51d21d1c3a31ede387a1d1c7d70062027c33988e4853f039c273821116b20a7a108c0e7045e05dc66783a304210f861808669265108469ab821082c3150c0b093a110f20a0431190a28423084472243dd86024cda108c211224e150c03f8beb1c5e09e43dd92c31f3a1984327858d0c46364c1988515186a0ac45cf42118a8600cc8938e2f04223962073c0e71a810f5632783d185de4ca21e6c2bf23f508be72280e71a820a7c1e684e70a8600040d3822f1f310f3e16d8000879b073458684e700fe49b48d1943b0fae21e414086230b1a193c28a8f3714510f1e9b794188427005429d82128733193c14c8c3485db1b6c1cc40e7853e00ec073911c84b7165486b825b24e108162a382ec81cf0814073829e8167139c2a184ab154a188443c864f001a02cc35c4399861a494a102c35704090df61789166840b2db41024369a64e0c244448f7c86c71654446885b0c02483c84e42059c620e64102855d02020d8c88b83691c9a0df41d1c4e71c890df629f8e5700fe0bc435a864f06fa216484e8e4486fb14fc17886b71e0e2194787925b251e0c1c33b85a7232a0b34369824707ee1cfc3d191cd25890da61028d9486c708142ae8101222e14fc102855d020201fc1d1836906c62f7c7278e370db60bc43a78e2106df0e1c16a826915e61bec1ca43638dda14fc102807f06fa0d8c2738e4717b61b6c178874f04d20dbc70f86fb070e0e5457943638dda14fc10283631e1e3bb41838e4705e21d3c8ca836f1c5208f487c839e86c71f8c783885b10ee4c241b143698dda0da472543a38dda08146c78d931b2e363427392a503290e7e2a184e70072482431084bb067a3e2a1ccc2050aba040401d81c7231d0e4664282ce86fb) (ReplayFast.packedGroup 6 0x16468f784ce8b1306eca8744cfa416133a26acf0710ca3c3c92d83090c8e19f445386a8899f0274266847522420812209c33d257502ce04e84cd016611d2143c03b01a614fc94f87ee845747fc787925b251e118c143813703b63c6c40640b3816646440dd822a84b72164432942f005a013443187d300ee0a1497b854324e604d491a952d248908ae29f83030486485a059c0b30a7e0bf410ac0eb16b64d52059c589099e00b4026806d0a8602cc6f98de91e4a0a8c3e587c90f9a4dec42d8f0710ca21ec36d93490976135426982811c2e163432794bb0cee169c311822b1b0902ce26785890b22042404d804d005a096c6d180d5252614fc10a82f1082602ca12dc53f0b2636b406a929304b5165e17892168b2700b4219c4331e4916462c892351d4d1646016842a8b13133c016804d0b1203ac86b88630fa601dc14c82e324551626267806d096a0812138d4c104e1108e3b184228aff039488e44cfa24234345b684ce8ae3133404e80d68a571e1c61e8f76840b02742668475040a0274266852508e914a617895571921149606a8feb25260e7a267c001251a32fa1cfc53f04b70bc4aab9216840b08146e18cb704b636bc145c6db0435096e29f825b1b320bc414586b50c9e0b7a12dc02d0856218c3e98f251b4908160fa820519fa096c1b6cb6d0001096e73a841d0c9e3a5c01082a305aa1f2458d8f07047a46f4787420585e20db412d839f040a334c000825904e10e7e66f90d710b22174783886510f647fc787925b251e2a9409b8307050e465420e9245047a193c19c839e86db133c1b6821a899f00b42678aa5083a193c25d923505be398a12dc5430a4a0814669803904b5149666f90d710b22174783886510f647fc787925b251e2a9409b8307050e465420e9245047a193c16a839e8a430b54000450d8636421477c86d2847700b411d44cf805a026443c887703e2216c783886504364d2425d8f0f24b6164c86f44cb89ce13ac67d44c9853229da259c623282512160168a6326f60a8c242427b8cde143426482bb007a016413d432f865e040223ac0d7172e11d213dc27b1f8912be88b8caa891b12bc656447581ce123406b93590966549423a44b381ce013478b848d81ae4d646be430186024ca2242c02d09d6150c9bd828505fd09ee7e193e704f511d63a78ca281af035c24684748427156495f821288eb035c23a848488cf02c423341b98bbe06e2242c4b301ae12149fd8d6a8967121468f84b3090a15746c082531ab112ce06b84851a9a360422ec6db235e1172258c2ef17c106e60dc927a895f445c6b644ada7f6345a246c07f09131e1c3188c3d0911122e8869249243d122688687ab0cb649243ce8f73243d121e0db85df1739085e016821726f512161ab80d688eb02c403f84678aba1e1c3188c3d08cb156c230c3e9221909c601c84e704e211762a184e70072188222cc6671d9d115e421835e82331e4c1828b8f004a046222ad1ff1e1e073c183844fa23e060a222c2cd059e0cac19384448893472c6ac444787e23ff416780bf1d6911168e69464882f016489c4361968a0002091c03505aa048a14ac4e70072150c55294010c420e9443b42918016099a0e4c35b20ad04ee19181dc8247067409140d78276035c0e480e7222e479ca928d6a84231a3482b8291052a45020e4c13b01ae0724073821106c2327465194ef0a12199c8d890d9194207340cf85a3070e0e54a78436189d60134942887710f621943e6942f082e19dc015807705322a7c6b5421181ce549406b41c981ce482ca92821119f9035e09d80d723ce35f206bc13b1afa0cd4073807f05fa14fc0e486b50c9e035c1b084e70a86374c2238aa51a1a11140169444888f21e442d84bb00723a1a06bc2fd01ad07260e48361a4163b2a0e4c0e72142139c29f83350a8607245528dd31d0e111401c8859298507261b081c91969111678388652a5a3c3c0e9925b251e0a1c922436189ce21e443b885b088a139c7448cdd2a5a00b41b04445807210aa101c1cf17f105261c38002827704ec101814888870cb416541778ab205da101c0e70406445c6b591171d2e2db488b84311cea189429f800109060b541c382f10d6a1adc332839508732bc43d48aea886f0bc42ff4431a22e3b2a101c54300fe10c41a982031aa2327c8d880a309d6529c2c68763201d080e31284390a1214dc33391b1098e009421b8203163a11069e79016886f10dc64e44399946080c6a343539ad232a46a583531aad10c69058ecb0c4a10c472e8ce3005610de0a686188863482c218820319f910c666b821189d6013460a928484074a14911802082d31b6ca0441498276150c073807f0292445c28a81691aa22dcc6b48d6d0c4a20dc36d85691a2e21e443e8059100621144178a3704060bbc108929b239a10c416682cf060e0074009824928ca024414c8c1720ba0d3c0a2847d0b5a1de4a1a932888630f9c1f890971a51080e6a88d6d0db6351c6ae8b4109060e1c9ce9031083e0a6418383e72992415a0b4d1170a8612ac073807f0aba14fc10181690862397460c91631b52014c01a82f1100a09a421b8dee8863150c312853f222e12ac2ae8b6b18be39dc2188dc500a600d4178880504d2381421bc5e10ab60a7a218d11718be00ec29f851501a601648099061253e0234158826d0862)) (q (ReplayFast.packedGroup 6 0x1f7421a87d90fe2206c26683d709820364073853b18ba443424591670c9e16341778123000103660ae93c518b6056406c90b705320b041588f3f1f5606021ebd3a30fae21e45b582d70a8600c4a9784e50faa3c1c77686db225213341eb80e7275e3b2a1ebc15d03ea188c6e180d921a64b145468a1d0b0616cc1eb85a5025e1c3c7b04181860e060229ec169021e10d42e544c987723c8c82b44af816610d4767448d8eea1eb221ac169021e02cc21a91170a860b5c018952f09ca4e8c3eb887916d61b6c31193a30fba20bc16b86670d460a64791950106a110d60b4810f0166445c21a426584ca1ac221ad1291a21043e73a816901663a2c9fd86db0a86133408780e7086a445c0178cdd088318940d18bac886b1b6c0cd88bc821f043c7ba802f19be1b6c2a184eb117a54bc16c81a926d64fbc734410f8db610d488b8cdd021e32ba21ac435117a06a46d1416983ae4fec0b443538bb6185a0b4c16903af016c6b5416982d212bc26680d70166075a1a3d3cf21e5075e02d81d70db6502429e41d780b6150c24684eb0042199c28487c910ca426c99f4169895e02cc02d81691afe347477691170fca32a43e6802082d312bc26680d703ea02cc02d835300b6075c69081691935075e28484c100b6014c0eb82ed09d62c748d885370cce167413482d309921a8a0ebc05b03ae123219fc05b1a3d08362a1802121b649ca059c4410ae202cc1068e97067e0d1c03f8212868f45d41a39129167a084a1a3cbfd04250cfe0ac85c4841b110474b80b30ae211042e68543099a370c76580590bf2039c0d186251cea00c49d182d7175a1f6c407832d2072073c9b6820d00020cfc1a382ef0bee2b522fccc5b18ba16f22fbc1772651173674b8e750b9744a467e45c5996244a46ce448785320d1c9138090888302cc22084c10a1246c429b86670146131c00990031b5e30b42ac83e321e5110688b8571088244a4260848688831304284844109d6013433390d90b7f1a8c1698299228915c6059805b0ae235aa2dec0d922ee0b0485b45b980b635622b8c50900b613048d885370cce028c2d1859d098e004c8018d1f170e44141f7453d9eea32aa257c05b1a9910c60098090816702cc06dc4c1091102ce06d84310165036e06d80b3222e3a5a06dc0b3095e445c29e93a30faa3c1c2a1805301720c1c3ed880f10ca0b5c01885150162016c2ae84cd0986039c07f862503464ebc19f820f028e519416582d105de0f9c000838701b514f605991171ce9130e0ae851521a642a42c185a709ae19dc862869a8737176457c810907ce0e6a22ac5e308a912ce11e82d0895f02cc02d8d6b06a701b425740b3898202cc1a98ce3090f1424259435381660d4c68644419662335c29b8667088246c21a9c55d00b602c407e80b306a6121c27284c119fa12ce29b86670146130c263801320062d543ba90f2890f42d402986bb00b6150c9128cdf27461f543ec822b0f9a16e40b2819701461e2428481cb14510d4e05984c100b6328c3338537163a121a09bd2e721e646c2059c05301321aec2a184ab09d60d4c01380b3030a41a48df8ef7117a469c3ea87d90e760a14783886502f61f3405c927300ea118c19e8137229902ce1a9802709d6157402d80b101fa1aec2a184cd096614f474a90d905a602ca29ec4eb00a644a421a8e7321b20b4c8a28fd309ab0cf488a44b3804e13ac0298543099a2bbc07384b309aa159431194130fae2bdc04f822b035a1f240008075093a4cca26acaef004e13ac02980990a8612ac43c887710f607c43eb8f0702f61f345fb929c8967133457780e7004e13ac0298543086a12cc2b2862328261f5c57b8fd304560d0ca5044b390f221ec3eb87cd1fa60d0c7e54435804e13ac2a1937911621bc443b833725610d4e02d8d5900b60d4c02d86bb099a035c0fa81d70966351a0ebc4eb00a6150c2558f2b00560a8c3e587c915fa3c1c432822b01724cfc93981d7086a0c2432384d50cfa1bac84588aa8967130402d8b690a6e199c243c0a3279e1e04973870d0b3a46c2059cfd319163e6c3eb84b301cd016e02d809d099a02cc78a8570816702cc27384eb19fa13949fa805a8167016c29e8487016516ee95a84b88b7333f47468e7480bb090c849904902ea0fdc011805d0665016e04e84cd08ea016c8c885b7835e47ba267c113030510360ae8598840b0e1c206405b813a1334102847509ca133c955815d00b6166686993a52151133e267820509d6139c67e44cf840a13943f54205816602742668475035e41c4059809d099a11d47f584cf040a16645e28cb48b330814059809d099a11d47f584cf1b5a16dc01a80210f96216c2cc842b1b81133e267809d099a11d43cf80b28b6f0814059809d099a11d47f58da48b330274266859908e9081604e84cd08ea02cc0d79071040911561fc84548b231f24115cf0710ca08aa102c0b3035e46642c880b3035e16dc036918f004a004c8ca83071e1e1f943e68f2b040a164c73945b78b223a9c03682048b2302cc2c88599808606bc8c745918a7e02cc0d78b930b2200dc2c9d18f083a004c327919509760c1c7c54591840a33ea2b8d35901ad02ce05991ef0ae102ce05981bd0a7a0bc48c78013042b4ee490b40b3a41602cc10a8eca85bb0b7400982fd21ed08562c882fd0a7e0274266821508e9) (q (ReplayFast.packedGroup 6 0xc400f83350a8613340c084eb03f6039c06c82d305b60adc17f85670aca1294189831f032e0a64a274197a37e3c640cb8590863f3854758431389d6025c2a184ab16ea1f5c04f85ed0a3a1afc35e8f0f1efe4cfa17fc4eb00a600c404b8543095621dc0f8886502f643ec18742b785b613340fd80e71c2a3ab20c0c01f041a01fc0188ecb03020b4c19a951919fa133415f90790a2a525407392370faa3c1c787830722820b341b380190026091c15b41818062150c26680a10faa1f5c78388791e1e0c1c0c080e7244a139419a951905ca450416680190026091c67e82bf292a0d9c15bc46917d90a9606f929100010a36889801e841b007c889820c85031d8c970423b894a44220f1cc1103c5083603f801f04760832132c2bf05ca0c6c8a0908506ce00640098469174d08ee11d8aef1d9508ee9178dc2841b007c26680e7041a0b6c169823b019b037c1b89455063200641b580cd019212641d081e122f108ee70a8db2841b133407381810a8613ac01880a10faa219499f867704761334073818109d601348a28299041a13ac2a1803101421f544329273009a1f643e68075026a4cfc39d8677012e12ac0bd9145054a0a647cd86f1016619e42c085a9110a222c44388d5112e1d2431485d70bd617a444a838924421c9211dcf350ab2370a106cdc501be2c7a0cac3e923a901fe0bb807f099a06542448466832b05dc03f801f0aba12249fd910d08b2094c6e14181a0f233f20bbd241003d04e61c381a7000503660298031012e150c25580a10de243748a287d52a5a0a9414e8f0710ca05ec78791ff24b6118c098873b0625008612d90d6803f008400f85b8816712ac0c0401f803e0084731401f81b2007c01080b3099a039c8758161084233a206cc0b30042007c0b080d905b6385400040d989ce150c06c912719d1036697a87d910ba37dc32787d510ca2b3c63d933e803f008405980d90a2a0584273805b02720b4c16d800126521e2432786b72346061493e801e8273139c2a18f9d25864bd4311858d0faa1f642e3886510ba169c6fb84d10c9e426a06cc0b309ce385463f80010b1a0b6c961402180b603646a680b301b204e40bb84cd01ae016c0108cab09ce08ea010c1950042139c13290d709ce00e413284bb0c9e12e42c6863f0982016c2a1841116fe347465487c90662083443282ff087d099602d88630fa63c94655402189ce016c6568d7f23d600820cac4c100b612246c04177827202cc26680d901ae00e40bb84e702ba18fc63f831f258905de27384c10072016c6c0819510f2216c0bb419580b60a04311815d0a2a4f142de8d1e82ef32e425c413980b602cc06c84e70a86065443d87cd00721b6c938813908ba165420841398166036426680d70db600e42a184e7197249c206cc0b301b20a3421a813904ca198209cc0b301b204e421a84af05b20b4c266817721d6039c1eb8e15056e366a1ebce151cd905de05980d902720a3421a84e7095e0b641698da319ba3a241eb8559090a0cb40bb833906861b543498ada895f337c10ed2f50fae21e43ec87cd0faa219427392c30f761c7c10e937e886b02cc09c9129051a133421a80e721d6343221ac0b309ce0b5c3308139051a036489384e727460b5c961858d0faa219489484c11a1e32d41988559169e139c2a190d505ff19dc34484d124661a9a15bc559065a226c22182cd1df2006489d413981b202cc27384cd051a0bfc15b82d305b2099409c80e721d63a246d18e69065a3ff46f481892346193c1eb426585b20b4c27380332a0e3aec13283391e1e1f8c783885b10ee37dc140864f0bea0f5a09cc0b301b20a3417f84c109ce057428a843502720a0443c885b238a4d1a09cc51502ba47140ae85150c464f142608033012e139c2a184ab287612e42f688590f8e219485392c50b4e134c26880550cee191c33e869b114a196c09c874b107110d67448c0d0b7a368a1ebd3291cd10ade05980d9051a150c27384c11f3a4b0c97a86610f7616343ea864f10ca0ada17fc54309ce0b5c33093a31f3a4b0c2c687bb0c9e1f5443284c1056f0bfc26680e70c4a150c77082b71ba50bfe27392c30a863f447ce428d81660586273878702c109962738543154a21dc78388651e1e496c18482fe81b3150c05984e70066025c36d81952a5e41ac7cf927105a60b5c16c826500ae0a341eb871f09ce150c255821b0b1e17d42f88b2f01b10f5e37c8cdc851b3e7c3278be10df23352132c5430166139c01986db24e241ac2668cb902d3066c07340d98d4a158a059c0d90b7203640598ea902d203641eb843504ca39846698509095d099606c83d7086a05a40598031099a0a3407385372362199c29e858d0346189491b87db1e620992146c509006230a42a184cd0a6e46c4333859d051a1324351869b051e19dc3a0923304d242a416985a7014251dc268428d8a7a46c42c686670a6e142402d854309d60a3404f87dd0fb622d479886a30d361ac414786770ec60b0c30186010946158428d8795271914f628485370cce33a4275804d0b7e1ad2257c04d09d6150c93b87d50fb221943e694d0886b445c0b444238ff600021ebd3fb02d106063e38865212105a606c8e9682b30f9c211410f83362eb206cc53d02d2043c9d187d710f212bc5b5862305ae150c018952f09ca1b6c3ea8f071dda) (ReplayFast.packedGroup 6 0x14dc051915f07c646c438390f285bb062c00f8295007615fc1438dce852b007c6bc418b850a007c14a818b05ba3fac6d58da1196600d49058dbf0b2a13a42dd42dd803e0b746c88cb323da0bb69058dbe85bb14fc00f855907de4afc2f085e3054a482c62782b79ef61072153c01f241639c2152c01f054a38b466582571c450a9600f91ed1a11062e00f8d1b03160a9212bc4e904ad0a9600f8ca7020634f48f68d670a6e028c3c48b14852b007c6e7801f1af205ce0698172850b007c9ac8d7884db00c48d4421d95ee48dc6f040a9803e388c0548de68437007c75141f7803e2d74708416b8a7e41c407581af05b905a60dd907082c31624080929e826b0b2c35a823d23a502ce07f81cd143e09b45114075a3c60a7a031c4e92519016e6c894ab1b05008629f9060803f007c5cb805b00c613ac2a187d510ca008499f804d0fb21f347e582990439016e031802120d243f402d801f0cd212c2031c21b19fa058402dc05b00c63b2c010816b1d76007c0d383010001018e010805b00c606a4275802120d222f403a84d5237d018e02d80b1043600840318cfb099604540108ebb0066086c00f8ce921260c1c8b782d905da33ca031c05b043633f40108ebb26d606b400f93690001016e00f805b00c602cc83d8dc0816700840b4805b066a06a403ac021004e01342758097003e092c2a19069117a1f543ec88650f9a49cc99f8fcb00ea0a141e98135054e20744518f4d0b521bbc2ea80b30cf905a6187806380b60cd4010801f0496018c14a947302d2037c0fb92f5056a0b4c91542958042007c12581f724d9018e152805b0436007c83d8cb480b7086c010801f0a860adc02d80631d2a37047568cfb09960b64013952f226e3b32031c0210352008403184eb0a8641a402687d90f9a3f2c14c87d510ca4cfc10ec6771626007a031c30f00b7016c15b90fd0041016e010926d056e007c125805b052a087202dc2a50982008493687d510ca41ac27391a328761c7c2c6821b003e092c02d8543099a33a465a8b4f19e6106436d82d900c60cc4189923324aa169c61c43138aba039c08181cd0906288451394791fde4c12187c21b19f90bb600f802105bf4da49b542b787c2007a10ec21d03ed0a96273912700410a56010926d0fb21f3483584e7003e092c0268fcb068607da0b4c4cd02d105860b0802084e3068c0d08ebc842f1ddc8dc416b8cd2007a010c295004101de2ed9366804300840fa84cd08e9008610b816b04e21304010801f099a039c02d866905d6424c87f8307064e0cac95f8f0f24661f9443480771ad50a2e28a840c84e3007c02d874f195505ae02d8d1f004244dc00f4077805a01342758543267e49cc33b85a70d3a495414c858d02d601da0ebc4030c01008602d802103ae0a546bf425b85d647520ebc02103ae016c690801f04b61d3c1388cac84b700840eb805b1a42356c10b8d6d09ce086c1138cac84371d3c00f4021803e19a4010853b22b2075c010853b003e19a41759093209212c48c5402183ae096c010821b04e3007c15a84eb0cd2150c84983071e1e1a743f2867710d24cfa10dc021003e0ad40eb825b09d6085c334805b0a86345c68e869d0cee09c499f402183ae096c02684eb00b6085c14582ed1aae3544010821a8517016c68b8d1d0516345212dc05b042e007c2ae84cd0e9e328c6548c9b04b6007c849830718763c3a0ebc05b03ae3602138d2a310cd075e26680e703ae09c210bcb97003d075e00f880b0496016c0eb82170db635620ebc01f172e075a138c4cd01ce09c414ac709003d09c600f90b100b632b4654805b003e202c64f84cd0aba096c984887910b62e5c86b8ca284b713948a98f4a84570bbc7fe41f185aa097a0cbc1e1251105de31f922c81af18c430d407fa7de378a00fc05b00fe35340cb802b009a13ac266807f01ae007c19a805b056e05dc0f88d81052a0b7c12d84a526920e943e4807705320b94a2741f180b62e145c0802b009a13ac35d82a51afa0ddc552952d094a08ec785938d0f9211e403b827105321abc1b34177856e02640cb802b009a13ac266807f01ae07d400f805b0a8605dc6b58d7d170e0c3c6c081f10aca188c28484a51e164e343b1879d06261f2c3e4888d10ca08ac93981930bb2169c300858d0b8d0c4e28483352a3201d41898076861f016c5c28b81005601342758543061e159ca9687c90cce456c6ef4313828e0a6486990bb1bbd05de266807f02ee035a17fc5dd053d0ade266807f01ae007c19f80cd85ca0332152c53b04e10a3618d90e6832f007c266807f01ae016c83c8caa80ff01fc0cb94df003e01fc2738115099a039c19a828d032e07dc97a82d3019907de27385430faa1f6443287cd10ba4cfc9bf9433268e37dc14283d30c861c7c4384197851a007c03f84e7022a2d6419a95190aba13340cb80e704a643ac67081f719b90a3603f828d29be0a3400f855d00fe139c08a90eb16b2343415683352a32084c688428d80fe13340738197051a4fc400f807f09ce045497a82d305490a36273804d012e12ac3ea87d90f9a21749bf9347071637da0cbc07f09ce449c00f8b592482343203fc197084201fc73a911719bd083632e81fa832f065c00f84cd01ce01fc83c8f6919bd07ee0df877e832f01fc73a41818e7a135a06cc6950d6501fe146820d00fe)))) (q (q (ReplayFast.packedGroup 6 0x1f6210dd43902550816177840a83ef16541c38155aa2204aa059c5e3296d02a629f82f1073e06bc056405b87f23dea006c0a916da02a400682f3003e02cc0aa8ec7003e016c76d91ed1ca5016e00680a923ce016a0aac0a9001a41c40d781c0815300349f480a9052904d69de86028153003409a8c6f026a02a400682fb21b2007c0aa821b06460beca154155840a0032054c155001a04d43398221015200c410e87d51e0e007c0fb8e528443007c7288e8104da383a0aace15026b0a540069113003e04d40aa800d066a5464102821b06360b948a081dd0032091c81c905f057a525a10dcdbf1ece32ca102c3352a32080e15f8515292a099209ac01f02aa04d400680b11d720cd4a8c86bb06360b940ee826501f652441b583df269a080c16d8e82840729545258a570e2e0f2c3704135801a444c09a41e98cce14dc8d88509098e004400990030e5243cc3ac944c826b007c75c81a70162003400f81351ce20454274907919b504d600682e50636450400e80530a96007c75c803105b64bfc8d387d5039e219409a851f0a463cd49e0817d0cee139426b84a50b4e0dac11090a8826b0b9418d94b1026905560e0800c812b055404a41c186360b9428690851df24e9c59c90ff206a50a20ddc24305d641dc35940d98ab20cb417786d50f1203620cbc32d03824a5a0a9c305277104de1d983a8826314ec3588b2b0c2d041e15d9504801b0034059c01f1902122204bcb830f95018e150833b0f86015620f842510821d441f6400d803e3b6c00f8ea300aa003403192770faa3c1c7878307005e06a402980b1013a025c00f84ab016603f4083813104960b5c1cd8dff21b2028c17787631d72072c1024131805e014c04b84ab212639c46f390d905a60e6a083c055001a02cc03192770faa3c1c7878b0703521f643f887cd0fba212c40d802f012e041c09882d7003e3c1c7878b07060e014c22a822b1d720e1c09b80a325ce46c43b190f3084a18fc23e945a826f0e1c00f84ab19f20a8c7468073000a097c27281470016434c2c68254826349dc3ea8f071e1e0c1c00f909308aa39c46048136820f003402a8063035249dc3ea8f071e1e02c404e801f1d8e436416982eb02623a0a059c01f00aa003403192770faa3c1c78780b103520c1c432802f00a6152c04e80970956445c8498e7105ae0e6c6ff822b098602ca031c21b003e015400692770faa3c1c78783070fb63cc43ec87f10a96014c0d4918d0fbe165402b80970d7612ac08380630ca2194c12a810b02122eec1b981bb10e9018e00f806282630bbc0594107803e015400692770faa3c1c787830b060e1f643f887dd1096206c019854b00a606a48d381cf224e13a42ca918d012e12ac0b2813103ea018c16b82550016041c93a8eb902720e1c12f82a10676054c212841f0ff21d4441f83ec8263015400692770faa3c1c7878307035202c404e801f02620b5c11580b381fe3ae40e68387145e288419e80b28263003402a801f24ee1f547838f0f060e018e8498e8280ab007c751800d24ee1f6c79881a9003e04c402a80631b7e360c05185d903171d8c0cb4063801a49dc3ed8f310faa3c140d4801f0ab207a403140558262015400f8dcf001a49dc3ed8f31035215640c5820303d2078493b87d90f9a00bc00f84cd19f201341518e8d00e613940a3903900c21662101c55924ee1f6c79881a903d2007c89b8e708317156400692770fb63cc43ec87cd005e007c0c5820319f23904026939a840706a40f4c0a322be1d8c2e98197a9da18020c5c01f1d8e2e5c741413180aa003489384e900b7007c684405580aa016a031c8d11bfd016e00f91171d8d0156036800d24ee1f6c79887d90fe21f5400f8057231a1d3c74182d700c6016c02a855903163f541b991f5177101562ca8f05005e06a404b84ab1746360c2ec8109118244f484b82550256049c098845f00aa0e149e8418b8ab24afc2de405b80c649dc3ed8f310fb21fc43ea8f05005e007c0c5859500b5062e00f802f24ee1f5478287d90fe21f6c79882d706e6062c6f082031181062e2ca94ab1c21018e8c6864f224e007c0c58063032e373a0ddc6f30c01062e53d8ba080c7139404e8dcf065a156495f8a4503ce07a4116400d801a007c76d400d801a062c14a8063003e0bc486c8ec680c71aec00f8063183e3074a5e8ce680c714fc9ac801f054a018c12b8cbb0bb2064c1424063854e007c03182dd03763ae2153c0530a96007c18782571976543466542a5803e0a9c0d782a505bb00dc00f8cdb09d2164a153c01f061e0a9612b8d088317003414a803b0afe007c01d818b054e445c029854b054a37fca868e40854f0614a87911a854b007c29f8373050b0bc42ca86b70d6a1d8c32791c28317445c00f8ec7003e3a8c00f9359178a00ec1148eb91d06165420e864f213a218442f881b0fe6048c729417385de0fc4222400d803e00347508d771b9a4d64740920b006a3b140b98d0709d210ca0b9c17322420a1a006c01f050a062c16e8301054a0bb429f801f09560a9c01a920b19f237fc749804d01360424151800d0f9601cc0a68ee31c81003601a800d047a0bc422142a5803e0a946d58da104ae32ca152c53f1dc60a92031ccdb00c6379a187c01f1c4647b466d430185ba062c142801f1a362de46aa8b771a92329c2ac82571ace) (q (ReplayFast.packedGroup 6 0x1e948cb8203057209fc2d8945e864701d4175933684630894118861c8643370c72281d11c050c7e02f828b09fe0c0218ec42d20910c6e99a830086273014718430fa6d20712180d1ad23fa0f12179c5ab0b9d0bb62d8814485bb387451042b7a05a3ae2153c2eb04ed020e0418aad1572100c55742a5a26e01d214ac03315a10a2e3a186e684cb123488787ac84432bfc58584091609082e53e8a6b0806105452e42038f661e7488741c184860bac13e40db9f9e05f2050d3e900eb01d406d822080eb01d40e081530141065e229845107b23d5a050c0a100ea07041bd8b330a7e420c1018075032e070603a8b6d00ea4a2c10540db81b60702101c5dd0a7e0bc41c88b71002604040de918e838301d45b681c1001a080c73e420b851609920e0c07516da080c0e0800d014234120e0c20b0406070403a920b001a01d46e4802b0a7e3a7c8808ec2838300341018ed5038201d4006820305e60a543cf80e6852b1fdc761428b8a7e420c2f085e30aaa4afc15b4203840601d4132c53f2106099400c859684cb155434386d109c61d6c91842139e823ea40d7810084174a5c03a420380ea14fc84185e30aaa4afc26085e11ef6107403a40ab8c4a333a03ac0ab00ea3a0a055c075001a02ac76941ed834e4442055c075014202ac5bb85550d0e4afca0b8d5523e613f400c90c103da16ac75c869b040a3dea0f6c5550d0e3dc436892bf202a47cc27e91ad218216ac96f869b1ef6481c1ed875b0eaa1d7484186ad15e902aea0780ab00ea0284a0b80fd03da0b5c75141ed8aaa1a1c7b892bf001a2f2417784fd0d0e294c35d88e9235a531c52081ed07b6228c525940714ad02ae2aa80750142082c10180ab2a320a8c5a342038416503c050941701fa01d475c85550d0e405400680ab04065462105c0751d721a1c80a884d01420034a07941701fa3a8c10182990546341c67c81ad2326193c8d184e50d41080e9f887dd105e0b6c18386bb064e0d2c1a486dd1172229c0f68a4714a60b0c1ed82c514ce0ffc53941ed8d0219ec11f86431dfd07a682780a483174f4c731407581b601d2055d2bf08c1025e89f914480eb028404b8cdf012e00340558e7b1a96009c0c58da300ea398480a884d060e39cc50c84ed0fc61f9478387d70f9a21dc7e992bb06864b4a03ac00d1cf6545403a8e728317025c055800d281e39ea055c0971a9a02ac04b81ec8157025c17a884d1ce9025e05080971a1a07a404b80ab0982062c101820b0426405442683071d2a2e2450c42138aaa139499a83208417080c02591470516155426092bf0639080e80a830704c9062e04b80ab0316503c109418b83d2025c05584ed0316080c6d6820b228d0a2e4268e94842721346e0418b87f6545204bc097040607a405580a1031632dc2a39015060e33ac9d187d51e0e082c05c409783d2080c055818b202a2134183821309da025c132ca191dea53aa109cdc326ee286204bc213012e36ba109cdaf1d1a082e02491f283d307a4101d40f015507a6055818b03d2347c025884d202a0c1c6b592f309da1f943e68e8d1ab107a60508caa83bb004c262418ba82e02aa03ac5370aaa1304aac8537257e4e9c172908522b201d477c40ab8156003476a40ab81420a2c0ee82f5014202ac14581e90ab2003474f93a30fb63cc4761915f0ba606a40c541e9806213040ee81e909da078c0738625246e068c3ed87d723463cc443c82e504c907a62ac84c1001a078c073862503463b0c8af80a30ba63e320eec00d1a0902ae00680ab1ae63b54050800d1a0a0bd400680a11a0a37249d187db1e621f5478384c10a8e40147e481cf060e077476180a323621d8c0f48e0b0b1a4dac22540ab814200340558d7283173b0c0c580a281570034101820b1d3a02ac893420b880e0452101c00d1d3e00348898ec28143498c1109263014207b60068e7c81b3407494c40a18142458c93180d88197477c06540d981420a54073828b098200340f680d904263b5206cd3a30fb6203c02c85590c4a068c1968bf90daa073c1058203028e036417787890d66110c349843083db07b40504295a2ea0282146d0071f75080e312936d000107b600691cb1d3d05ce1c38a3e8143498c050414185ae2cea050c221001a39f42608489014214fc0a082f10d6e107433291e7001a2db40738e9f05e23b54000862505aa120c1ca8387087102860068dc9001a050473e800d09821454145820301fe028417780e70982003474f82d725d2147c95f817303da28e40e88e0a8143039c260820309120f3c88b8ec31d3e3b5401880a10fb6203c3ec87f10fba206c31281a300021454241820f028e024c14c81f6851700346b9428583fa2a42136c3ad094d099632793a8826b165409a918c82834484931814084af42744488b4a84ab0f3c6cd82d91b31050611080db028208860068ed28283003473e800d222e088470a8d731d860f3c0a08eb325ea1f643f887dd103600cc63f858d150e193c61a829902ab0e1c0d38154828335cc7618dc9079e3a7c97a87d90fe21f7440d882f0066015c63f858d25862a1c3278c35053205040008b3503ed050661a82990a2a0574854863f051605040978c7f0b0607d40b285a50f02442c967847d26e60d441a482250ac20c241858a1b147a2a140ed92db10190886078828c82cf0e1c9f88efd02ce) (ReplayFast.packedGroup 6 0x19941ae85e10b56162c88383950b822a4a221d3591ce910d62a293951c890ad615a8d6a86f3377413242b599fa0de415a855d077210d422180fb1cea00049f887d51e0e0b6c6e186bb14320c1c17282cd14aa440c3628a5888871aec21fc4a51e164e34a0e910308730b941664435877203341db85450d765464722923b09ca4c442e486850d16007c1da84338b5616bc1b88f47077b440c13243b98aba0ef21bcccfd003e1574a8c83b906f2151421a81f5247248ec07d87d509ca3c1c2198a19060e3fe2219c2fb173636f424d87891ff24bc4157c3a10f5a11e41578432886b157470a80fb25da2f6c07382fb0f123fe497884fd07420c54219c2bd06010fbe183822a877b003476743b986f21aec8f243799d9e007ca0b8ec2856b35ac2ae907b056a07d41bc42b5803e0ad41dc8cf6856b06a400f90690faa3c1c1dc80e71b7a286425282b528590ee627e9150875713948a8438197920bbc11583f1059e007412382490666514c1de83ab08ee539ca2685230f1e4d0c35c4257821200dc2ec818d04ae427486181ff15c50aae28a8c3520ae1aac1d683b9094e1eca0edc53f05e2107435b864f0ec63f9c25f408b80b2115c1f7808a83af00cc7c0839903ed056e027800708fe04cc40681db0bb2075c0ad40158486412401e83f9002a0e04155914a80bb464401e805d038d10c600f8d72885b007c6b84421896e00121dfc387034e04920d9c53b0c6602260d980890f7a299489685a123050ede00f8ec285bb3c242ba42358c9e2fea111c2ef2339088688786b0843755949da41bb8076546c82e938482bb12041508348811b4484046414380624fb209fc547299d023688b808c8127165482d408d811a13fc00681570446057431f93c50a761e1c88587ab08161e84382875b20ba08c4049412f8352069c756408f8376452a046c08d098200340ae81f500da18fc28a90a921a6385409f93c50b0616cc2c6815f025e0eec1df916d220e415c23e8299044614ec3c3910d0a5609a43d5864f030a0894169910328ca023c1688025060e050c10d8d510002059c72e421b843635b46ae8d470db60e1c1108b0115321c44972421b814a3cec1a44143980612fc430882f069200046a98d4509ce0e1c16e408d82ba003431f84210a761e1c61e8a65046a3ae428a813f2152434c885840b0f561ac42c1858d0f42193c32d85b30e0a1d6c38183b7028609a4118868d030a02341698299004a10b46018dff043639c2216cd2d0436352211ac53b0c7e4e7c24e81bf0bba08d43d74421801a088e31f815d0a2a434c11186f70e5210662058a6c882b0e1c79443e58e82138210bd519042d0ede3188790876b2c3c626406b876e0ed403583e4827f00f40ae8c0f0a2a006409f44118c7e0e7209fc5d1027e173a206c5950bf5102e3d9846f0f5504fe2c1813e8813012c151852115a5085e279821688070b647e94401838a34921ffc3ad0665085e29a821683631ecc0d887b087f70e1c74043ef90865222187c30f039909ce139860285130a24161421b870e042410d800482bf0ebc0af8fdc87b71f8c03d88150245059e0d3816687af0a6415343d38b0a19b21e5d19d1fbd055e27e81570b5e42a21e4c3871cf90ece24a910b271a441c0d894f48753007c74f43a5852251c21cdc3611c050dfe01d837e84fb09f4765431f89fa4cd455f93810b561a2c34287790f66123c24b831e872339d42768cde842f18c49a2859f23b21974335821726ea46dc386438ba86e35f21c4d03100010e1673f83871d6d0dde2a691da864700b42768620821b0b6c086413583464a647998134863b0bc415cc1b70bbe14ec16480ad1f66040456e80c107e90a965878c7885174a0c09e4285a89a0074732427f89da3e7211fc2d9047d09f62768d0c84ef193c84e423fa07e4bd2086c387034e4fc43ec87f10faa3c1478387dd103600e408481250256043425b80051dfa08fc3fe4141806205020cac2e5032902ce059927a84471744a1e8f86840713f4145830083bf16ac26d41bba1260446ab2904681b7147c35840a1954e0a1454d400d854a003203ac111246609fa006c075001a080c05080db065a197c3348323063a090c82481bb06ee0bac9638759257e4d843d287810da21c3413b82b91df6129c0ef93732936088c13e85ad255d09de1758f5b04ed0dee587935c842b14ec10a40878792021a05ed28b017907062a2952e8137026c0e0427184e22ba2176c06705d902a65ad80a886ef147c89142178bba085a1acc53b17390cfe1ac937c867b00dca55433b8a76412a198d21523ed0b7601c92e2854f0b649db425b8e6e20d20e0c4a9217d05165e4840081b701d43a780750cd2096c03a904906460cc403a9359014203f406d82b9241a0034101832d00ea0ae4849866905d643fc95f92ef0cbe1e043ba870d26c2090c83b93590382499400882a70d9e1a6c2d6858b0b863a7c0a2900b03be34dc16e42a780ea4d64101800d271a073469b82dd1d3d036e19187750f020cc403a865f0cd24d640068203065a2aac34e870d054e4394089824305d6424c60086b50d9e0ebc9c6861525b2036a198c3e100e909169b58244865b1304630432b81ce3922193ceb3224e3aaa13fc5ad028909166b881931a5504fe09f85b2840701d41918be90aaa1a1c7b886d1257e19a480a82450f46))) (q (ReplayFast.packedGroup 6 0xb6416b80011d1612c41d18e3900ed09c606c84ed235e423a11dc0d900b600b42769309038221e416981778f0e4e8206cc05b09da157400680d902ee08dc9258239805a13b42a3823925a62b3443b8337294508e619c83430fc23f2211bc55d001a13b47e9802d0faa3c1c3ec87cd1bae51642098a1882ef00b427693091642070443c82d905ae1f5c8348177046e48e470a813c846f0b7c6d1417789da449c6db40d9813a016c19a855d046e08e40bb810311c2073c11d827900ca13b491c862501b2068c3ed83451fc108ee27683d5211d08e611b805b005a13b42a286db03820c8c1698258846f027402d833509da15740068177020623840e7823704e241a48d1943b0fb21f6c3eb864f0b1a1f3440788790472188c1ce4239a61a22a4000936d1cb508de01684ed27a607020bbc05b09da05dc2ae912700c905de01684ed02d3151436d9309064649c40b4887a82c704340b186732a3202b402d8163021a054c655855d02ee139411b80fb05f6126c3c492f11ff24c64157423782ee139498885ab0b922c3c2ae800d0d0a126c1bc4177822a00cc2ae800d02ee343494c8f9702d505de2ae800d199a05ac43c87d7264608720a9ce15021905462cd8150821b054c02d8d0d015a016c0868177199e11540edc625006e072e2ca81da82ef016c686810d02c6016c0568ccf19561894172813482d702ac8998564821b04340a9d4dd02c504360b1816b02c60434a8c81770aba003417284a50c7e516c1b58315062e48cc0a99081047105dea8c8163021a0b9431f81cb094a48ac0bb945b06d62fd411b410d8aba058c086800d094a3c2c11d938d283a0fdc21c410d80b632fc02d8cab00b602b40b180df04fe13940fa9151196e00040868cde84ff0454655417ba4da1f6c7988bfb277a18020b1c05b19d5054629d878704d218c404dc2d30261016e04d835700b615740069045013602b40b18d58813702b402d827f01360c4c276802d0aba003482283692619026e04d805b1d4d052e06a929305c5026e0fa827f00b602b401684ed09521574006904505e636bc04c804b0136435c42c88631e0e05ec3e9900525e6469495d828308c605440a58c2b1e85026e025904509da3aa486b859525a2026c42c86bf11b50bce00f80d525263a7c171c557057b0fac470427f80b6356402d80ad05ea3a9a0b4c7cd0b1a193c20841638f0e13b40b18623261a4c3c13f413fa1263a2a02dd4dd00b501960068ee080b7016c850806482532f4472d4065888a019402d80ad025204fc01684ed057a13b48388169035e00049468d86857b0da49128d948253019402d80ad025202b401684ed2a320af41b493f2857b0bf429f80e7005a151c27690d710c621743e9887b17de469498684fd04d2051c31182f284fb2f44714412981d600b427682e3248e435a032cdd3015a016c139806509da14fc01691590c9e12ec213885910ba3c1c43d9005261a07fc72b40658a8e15146ea405b8aba003409480ad2a32019417a805b04f9085e69b8bac80b703342ab801f27ae09041b882e5253611cc27e830126220ebc15e86a30b56016c0f74065825202b4a8c8d7d042e360427681950a8a00b42768b0f00ca155c62284fd0d161a1498894370b5e16ac986887910b612ec32786a31e8e5214a79847b04c9085e066812882a70eb41d7863f270504a605684ed022a360405684ed02a6045400f8d19085a13b4094819597a2039a094c02d09da129417292a30251054e05684ed022a02b42768d7d087e054c5e88d1282a702b46be843f0a8a00b42769437261a21e443d885b0f9a12ec95d864f053252b2094c04b0f961f8c95d94a525e502f605e8f44815b02b40948e96815b02b4094801f042e3a7a056c129015a3a9a094c129222633f2094c0ad032a054c22e83b70252007c8508dc8825354648eb801f18d6010c29c82e3210a2b940738b030252382222ed41702a70654850819502a60eae90583b682a70654056864b08ba3b3c0a981b70bbe0d620a9d0730642370c2a290050fc61f9403d87cd02a639141d58b1682a7391473a81531c064004000445d8c963b2a0cac445032909f600f8ed4832b02b4a8c911304fa35ac22e801f076a009c0ca910d1632122c318864f1cde1634a5481671d55065622e801f076a155c0ca445d803e3b041da8433988a13f4345868508664c4213ed113015a1174767827d26ae3b2a13ec27d29ba370213ecd6b08be537413e445f800253747218c5718aa0684645906905b6209a22ec0ad2226490476543e58e860f921a3c66727ee13c429b93cf0d361d0434290f2815b02b41a383a888b311e4132415782ae12521a3c347015a3a5a1a3c0ad0cce4fdc8c086670a6e5464616834688af007c68244558356067c662445383a204b2228c66717b9112e881820a845f34dc11740178192033c00b948c888b157400640ada22602b2221c01f1b910ee60068dca856b00346cb40ad99fa0ad4056827382d205aa056c2b521423914a8c82b5077202b46e1804b0a8a543470140ada14239142218dc3168a1aec05681850c4a007c0a68ec30a7e0bf462e8001070e09a435b81130bc216ac3b1858b0b1a09ca056c2fd1f62004c29f80ad005618940cf814d263a13942229141062a0722222c2fd1f62004c29f80ad1f66092c62e8001070e10748a0873504d2) (q (ReplayFast.packedGroup 6 0x36403b80ab037a043419a853f0982157400682f1231e004c167919508e20ccc8a483c1036641dc86340d981b201da055c05b1a1a01dc0a58153066a016c2ae811f1c2a02ac0808b6b26a621e40c281b5111a2ad45a5414b82a61b6c03b805b023e052c055800116d621f4417855d066a04047a2805b2aae46541838ccf2062337a0a5c07702a6047c63384e5066a14fc2ae800d05e2056c1f28163035e46440a5416385e2319c29f91ef02971b6c26084b500020dbc1c8411f823e139498885ab161e01dc29f84c1205d047e0a58bd1023d052e0a5807682b70bc4034415380ee016c0a98d0d02b6067c0ed415b80b6333a08fc05b0aba003466692a502d501de2ae800d00b6344402d8cab00ee4d5c03b816300020b6497a87d710f22dac311811e80ef016c65581630db6151403b805b006634342208cce823313f408c931080ef157400680770263016c688407780b632ac03b8633023f130407ec787221a4464332865b05a630f4815813081ab4da41c04069803201a4167919b059501de70a805b195600042ae8163066a047c07e86db0a8a00cc02d93eb175a188c03b87db1e621f547828f070fba20bc02b80d509ca07d416c815b196a0c3479e823f0532296c350847d0361056e16c86db196e0c34793857516a6165411f93ab02b5047e02d81630db6151401993eb175a035427285c92622188c260855d001a04662d78b0f0d160eca06ac05b0a8a058c36d930910f21f5c96880770b2a32a203bd3eb24d9016e02d81190489016e03b805b01aa151436d83230c9e14ec3c38a4e80ef046403b843081ab046402d811f01aa007c276855d001a05a40ca8ed682d3151436d83230c9e4814276930910f61f34073801f02d24cb473d41698fee039a06ac11f0232016c06a81690232016c00f84ed0aba00346e582271dad05a602d8119023e035400f802d09da151436d8b2124e216546e340d5803e13b42ae800d25263fac06a81691dae3adc9468e0c82d3151436d83230c9e14fc294411f823201dc02d801f005a13b42ae800d1aea35c42a286db043d046608f9357047204640b4811f00b60cd401684ed0aba05dc080823b0976193c29d82f12aae293c15c90768477157400692351bad05de11c811f037a130431c852a823305a408f805b09da1574006817704724a4c808811910c61f4c72d932d1d1508e60b48077046d05de0bb8557161e047c094c4c107d204a20bbc11f0aae05dc111d04921260e8c238914882ef01dc0b4855d001a359408f805b09da353c15182d5235e484a0b0cb49041104a62ab8b0f0a760bc435c91810675047e03b805b02ee0b4c0948239023e2db401684ed0aba0034690923504b212ea08fc239025205dc169807700b60cd401684ed0aba00342a286db26122c84191927110f61f3411d8d1d02c2004c0208da30546097403c811f09fa088c1678aa1085e2b7a11cc12902ee01dc02d855d001a08e41388dd505be35fa138c55d001a016c1388077066a09fc13e82af9e8a46442db810084e30a8c16a82711b760ce4566427d89da089c6d342719dea0b546dd423985a601dc02d8335005a13b42ae800d0a8a1b6c590832324e2193c2ca8db71a3a0b546d18243233a311a094c55d04e2019413882391c2a04a2138c05b0db61514191864f07a208e6587817700ee016c2ae800d02d208e46bf8ebd05aa02f4744423982d22c3c0bb805b047202f4276855d001a036413e82d50fee38f211cc0770aba003411c87f71a8505a602d81690a8a1b6c214832282d3157402d833502d2040c27686db09fa29fa0bbc17700ee016c01684ed0aba003413882af1baa0af46bf42df89da00b415ed23508550abe02d82af083a00b4276855d001a193c33484bb246a10ec6d342af80ee016c13fc4ed0aba00341138d2084e305dc03b805b0a8a1b6c59083230c9e08ec20e8d1c8477016c27686db005a151410f417780ee016c2ae800d02ee08ec1388d7f060a13b42ae800d0f124ca41ee864f08763a22138c27102ee04a6276855d001a04a2138ce15047705dc11d82558aba019211dc05b04aa08ec0bb84ed0aba003472d856b0c4a21f443f882f102200042418c8e84ab08ec0bb855700ee15740068d8104aa157c28b802d09da0bc41fa8b110ec6103212ac55d001a10a401684ed0976217443d92251cb508ee0bb823980ee052c11bc55d001a36020bbc17700b60bbc2a286db04b20c8a0bbc00109da016c984887d105e151436d83230c9e01dc2ae8169083a0cd4081925f060e0d2c1a682a3090634cc1758a5482d313b4016816900b503662ab80d5057901de02d801f09da1574006807701b205dc11d8dcb246a46bc6fb4177803e13b42ae800d02ee08e48938dc682ef007c01684ed038208da06cc07700b6007c2ae800d01b2095416c817726ae3ada0bbc2d309da4c240bb887884ab01dc02d802d09da0704122c01f0aba003476c40d980ee016c00f84ed0aba003406c8237a24e3b5a06cc09d003e00b427684b52612070443c82d905ae1f5c8348185064e091467a936903c2066c710407780b613b42ae800d01b201dc11d823705b208e46dd81b909624dac9e34237846e08ee19a802d09da157400685450db64c2459081c1064621e4169864f27421e343c982551e9255948c2407781b2016c260855d001a2c3c2ab823b04e2) (ReplayFast.packedGroup 6 0x3407f8d7d147634c411d8381000105a600f854700b63b546b98a3b272a00ec705887d045220bc1c4412f80b6013c0ca80ab025e02440fa83131ab200ec01c8ea7147637d41148001034a072a048c12f0156013c2a3805b1a9a00ec0b4830d0122017c27f8e870c4a28ec9ca8deb10fa21fc114882f1022000424181a5069e2f3c107409182d20c3402d803b0156013c00f85471cf6189451d93951bca21f443b887f045220bc78388111cce3c9c24181a500920d3c1078299028e02442728bd082d30654731412f8156065402780ad02c604bc0a98ecb0c4a05a2055c195009e016c0d8822f015607040a084e50752017c10b40ab836208bc0ca804f1cc60c3403b80ab1bd606e4000422f8362065402780ad02c6050474b41b1809e151c02d81b1061a08bc11f803b171e000424182d520624ec44158829105e01ec783887d1e4e15a400381ff28e108fe027822f032a07d4058855d00b603fc28a935b0477016c1fe8387078e29a2117c3571a9906c60ca83571ab105a61868547015a15a443e8ecb105e28ec818839a828305049d182d70fba1f544178f0702d106560ca804f03ea53740d88227042106c60278195036200e4a6e805b23ce07d42a38211071615a443c885b043f016c15f805f02620b9427f83e509821574006868d186a08e4342864f239a2fb425f83cd002616348a082cf236e0d741de41bd837a539a108c05b0a2a0afc2ae800d042106c6a6e8195009e151c0d8803308823a1a0d8c05b23ce35320cac04f0a8e02b408c816300621104a6e8eca823302b402d91e71ad5013e2ae800d0232013c0ca826f1cb506560ca81190362039c10f822780b60afc346868b0a021a8c32d864f00be0f9404e84c10aba0034172823917da473400983cd22820b3c1ae910304ca1eb48db87890b1a34dc5fd41b1823202b4722404f8232065402781b1013a089c058855d01fe003420080d5045d089e073805b00be140410bc3e502a31304886848b249205420e0c03325a6516443c82d310020f3a0d8c195009e04642a381c1044e016c073805f09ca0f9402d82bf01ce00cc02f868d0d16016c15f868d013a13042ae800d05ca08e48e68bed079a004c8a082cf06ba440c0d887ad0c461e2410b4131848e04c211cc493062e0d9a113c195009e087e26082158c6203f2027c119032a007c2ae800d015a016c0368e471c3e2f645ea8031042a38ac13c9427061a4e8ca2c829b05421f743ea882f1e0e0d342ba8f2708b6013c1d3886f09dd08562a380ad29ba390c06cc0d926c9076e0d38124838302c408a41bd839e0fbc96a41958aba003408c8e5b00b606cc8f38195023209ba0ddc05b23ce14fc01d805f0a020f942608b8f0f0e443424586310b361ecc896840b04d20d0405381ba832b04640ca81b306ae389c2ae800d1cb638c418680b10a7e4ba471880e7036b000416a805b0076463c178853f00be13fc1f284c10aba00341348ae70b562afc8448527276a11c423b84cf038d06ce08c8d40832b046402d91e71a81063e08c80e6824b0e1c0198003024a12dc0058efc82ef02b46e1416b815a3b0a0b4c30d0aea08041a64167a31a3b820b1c0ad1ce9054e0568e968297023471841318d160c5414b412f815a35aa094c59504ad01fe03f8d9c8233016c2ae808d01e2016c2ae9067011902b688b805a813f08141f98331048e514c226407f870e36ca02dc07f08ae016c04f807f0755027e04f8b970aba003400f807f1db201fc04f805b015a007c6b9801f1cfa009c33386db0aba003442b853705464e8c16b87b727321f740e083070c4620bc2728351098e11f400982d122061ec204fc05b076e01fe260807f068e016c67e4097976e185a03fc07f013e025a086c3ff22d1025e02d80ad066a1574157805b015a192c29f92e91cea025c2ae800d1b861024767409f80fe130404f40d98c4a391204fc55707ea2c3c29f82f109fa4c442c3826880ff016c056807f09820d1c06c8d6b05de44642ae800d066a02c406a8ecf004e012c79387e30fae063c04f40d99ad6157400680d91d9e012c79387e30fae53947e940d99d9e009c0258f270fc61f5c09440978aba003406c407f8aba003408684c100fe13cc562866727ee003c009918107ca0814879407f80b6370c02d8d6b161e155c0a2805b015a009c04b811910f21f5c04f812f00fd046602d811880ff009c03f8fd281b31b6c7674097804e4d8c177809701b2159c43c87d7013e04bc03fc2d71ce648dc57b807f04f104be9b48a30812f1b6c994864f0cd239dc15182d7012d04362ae800d021a130402d812f095a016c9fd80270a7636cc5cd878709164434953858d0c9e059c6ce412f89822c3c08fc55708c10436260834700b635ac086805b004e047c094c12f013d047e02d87d710f20466767805b015a2dac6e1805b1d9613942e4862300b602b436d8119086904360868b970cce460402d80ad023e347c2798ac5001e0f9409493f6823f13cc562800f07ca4fdc012811f0382375c094c0a30e5214dc2ab931122be0f8c2c18fcf0bc9047e19a82d70315043602d80ad1ad6009c9e980d983823b3a055c483047d01de98981d105b9016e03b801f00b6341203bc0770aba0034098407781564d5c055807701b215740868335023e040417895570572085208fc557161e02ac094807681b3))))) (q (q (q (ReplayFast.packedGroup 6 0x13042ae800d1f76073c0b3812d0c9e38641bd82c1186903c6032824481b302540328254815b016c2ae804f23960234032800d1cb5013e032804f0aba00346eb40ab80ca1574006805b01b202ac1bf8d80815702b4055801f00b603648e5851503ea01942ae800d1aea00ec29f8b3f01a641846fd929f01160f1c1c28eb70906297a06cc09500ca013c2ae800d1a42007c08983b8815b0194027855d001a016c06c8d21056a479c046409580ca157400680ad01ce025400f80f081cf01940da40ad812a1574032804f001a02b40738dc4812b157403284c1001a025400f82a5023e02542ae800d00ca007c08740958aba016c04a8335011a0194027800d1a42007c0dd83b8812b01942ae800d012a02ac00f812f01e30a940a840e797560542055c0650aba003402d80e7239602aa073c065009e1574006805b1a42479c6d8409580ca013c2ae800d015a016c6e291cb1d31019608881190db6016c28a80f1012a151426080ad00ca00cc07384410282155c2e493110b5616bc3a78e8705ae4e8c9cc87dd0fb6188c417880f063e066c0008483054e058414c8147186a431426c41418222019401981190a8a1b6c0738441003e016c28a80f1012a01642ae800d0e9e39ec16b93a327321f74417814114aa4a6c82b8081010a3ee454b41418222019401981190a8a1b6c073844101e2007c02d874f1cf64e64311855d012a472c046800d05de0aac1eb8eb281cf019408881190db6016c078855d012a472c04685450982039c13c813d0516155c3ee87d90c46395c40d87f10e9e0c7c7138135800204c60d681d680cb044408c86db01e2157402d8095239602342a280ad00ca3b2a08cc05b012a472c3a78e630262044408c80f11d4e068c94c87d90fe21f7440d855d011a0c4c09a82d305de06f2098c05b0aba02548e5814a8233016c04a91cb02a503c604a811900b6145402c83e501e2054408841198222007c0788c7302a103c60568095003e0ed4260811f02d502560bb81110a8a013c04a8169006603c436d84411ba503c60278daf02d2044404a817702810256027805b0aba046402d818f00be013c15f82e50262365402d82bf0a02017c1f284c101e2124404a417780b61d3c0888545009e130409786db02d236949cc862301f905a60278176825f013ca6e8dae823302346ca411182220464097811380b6145402f83e50aba479c0468112825f016c08c81110aba479c04681ba8233016c0889163009e110a088c12f0db6016c28a84310a8a046419a81110b9219dc2ae808d071602b42b4887d116a21fc408887910b622340d98d6b170a35f45c0874f033e165484e8d4d1696180c32986510a36175c2ea88950d961b34475830724de0a320b1c05b0a2a13045969386825f016c22481108233016c28a84c10862017c1f2811f0223013c68f410f80b6458c6ba40d98aba016c8e5808d001a458c6a140aba2c6356a027c05b0e9e013a02ed049212601741218091885e044413a4065815a0362027c55d001a016c0278091192602ac08c80650bce18940d1810f25321f743ec87db0fae206c3f88f3110f205a47458c9702ce0b5c83181d70ca6194415485d70baa46ea032c091023206d42ae800d0396019208cc04f03ea04642f3812f02c6016c02f84ff07ca044a0b1c55d001a007c0488ed8823315740068091009e007c0fa80b100b6046402f84ff07ca058c0898d7e82c702c4027801f012204640fa81bb025f024411b41198aba13040068ed718f21192055c091009e1574006805b023202ac2f3810f291e139415f86a30c9e059a087c55d001a02440d840ab823202ac019810e815702442ae800d015a537476640918122013c2a380b10aba003402d86db025e065405581a302c64a643ee87d50fb2398c40d8f071e0a1fc43228df507020f3c0dec1d7000102ae09780ab01221b6c753419581221b6c09780ab009e007c0fa8e9f1ab230b4089c53f00b600ec27f805f09820bc48c7841d25d209a4332865b0b56461c270869517da071c1fb8113059a11dca26416381221b6c0a9812f809e04bc0558119028308440fa8226825f046405680ab00b6479c02781f50a8e130428a82bf292a058c018812f034648dc3ea8f071e0a19147018c3505ca199432d8fcf037a00040e6916b262904be05680ab1d95046602d91e70232353401c810f80b60afc61a865b0d1a1454a4a85470982157400682e50472084402f868b043e2fb48e688590022004c1e68f0722820b3c183835d220602ec13287ad039e0bb43c490ab078902ae05587870c6230f40a880910db653740a940ab86ae024436d94dd1ab102460278547032a02440a0820f021e05a49cc80aa821f013c0488141041e151c0e0810f025e15a443c887d10ee21144178f0703a6095451d805b007615740068c93192e3864114800105aa40c49ce81a506120c2c1c38062841f157400686251dc107060ca809102d10506048855d001a05040e081cb993205420e0c091036b157400681b1815a3b3a0b4c55d001a3aa20a0c091009e04bc12281f5037504be0488236821f0244055c55d001a3a2a048c195009e151c0558091005e110408781411d0d043e0fa8313021d02460558195009e0244097830d02d206c429f92e9061a07d405881b48363016c02780ab012204bc186816909fe06540fa80b10aba) (ReplayFast.packedGroup 6 0xc540a380710752349a0eec54d24ee1f547838fc9060e3c143ec804b005e02646fa91651d3e12ac08b41598cce207c78180db02b20b420d3c0930c823a9a08bc109212e40243dc40938c8214bc31e82830a1e003c0498f8f0b3e30fc97e936b26ea193c08b8ea9192a3a2c16b82a316ce1f7440d8005070e083400041178c7a143c049859f26ea4bf461f86410a5e05bca8c8e630cba07ec0008315028e349a049c0930c820a0c74b816f1d9d024e31e93170c8218f400780931d3e12a402580990a9613a402390e300d6398c93691bf2876045c8d140938506003c0b781a70a9644ac27480931d15069e1418ed882df003c0b7804b1e4e1f8c3eb936b288105be0b78335050602c406a416f801e012c79387e30fae100c00041178faa1f6412887cd022d024e8718047805e3f247d187e30fae216ca3d926c801f024c6248047012605bc0fb81dd001e000401781a719d60b6405287d51e0e3bb4682400f8126003c023c1dd0126011c1418cff0c82338c8b281ec83bb011c67e809305e6024c141883b0a0651440ee80b1013d07763a083b107820b0c34f409f97920bbc2ce81dd013e43cc8f0917f04920d1204fc2ef0b461df4102809f048e1a3c1c941dd85de14dc165833103b907de1418d10808f011c3208093876608da035d36b00d3069c2114047808e0ecc6754047808e424c14180b100d6086c1758069081e0d9a035c1f7076601ac1038d0480d70b640238001076607dc9b4936b04223412023c1f7061a0ecc2a6802f013a011c08e82a927461f543ec8f070fe202e4003863f1c2a03f400082b70126054a023c63d076612d404e804703ee0c342a6802f01624c5c0358369040e4bd466c87d50fb23c1c3f880b9000e385407e93eb19e2024c6814369850602c416c82d719aa336406a8368876741e41c84369a6d60846a8f8eec83ef0ecc0fb907918920da20fbc3b3050602c41088ced0c7a07da1d9c283066a0ecc0468210876731246884149800230dc8c48148855b174c7c68b1083e707cc14540798472085c156817e805714fc15280bd05e2044c16a82a300f21f2c3e88815105e00ac1a4823d23790086182802084c7040c1ce402b80560a8c87c826287570a8c01587cd102e500c74643a98b1a05521d3c34904be0c1c259439d800207342418a272076285a1cdd29902790e46624808c871703e499c43898b66057c9c543858c5e14bc1c280f90af10e16288904c850700341c2850f05050e1631d800c870347fc78791a51f6e4aea1bfd0c50ba10de6058917086e704240c39306811f023c11c436f89ee14cc61841e985ae07a4130400fa7f2003c28282f30a9e16d498b436b81aa4daa022c0b100890da6046814a86cf023411b435d89f21a1c34d435184f2072a14fc5df053d0d3e70b91a91dad0d36202829e86971fc48d5434783a23862048d0492126090c048810c868b306c9da426d949a09b4524418d831a068c13a408f83a206ca022c0450cea023a1a1c30d04f2237a19ec31500010cee7e78fcc85730b941b3405b80b6144c15c40a981da02a20f6ccf719de00bc77682d903d90ce601e810d85d641248498243233a11c408643378cd2448a0fbc11509ca4cc2031c33700c5022e21e808a81670bbc0594075878601d20d5c1ab03ed055616d815482bb0b540ae418b879e062a02dc0f500b50c9e123917a8647196c3264283a0a20032031c28300c507de01b81f683f34f140fc4155805e055201fd215007d0c7e2ca833c82930adc0a48000862b0b6c9f887dd0fb2206c3f88139249a0a4614883088627069c08a8125a7e24624092430980620efa0f6c1ed0fc50c062a8800c85f7053417c426da8a611ac13642f98056012c151915685eb03bc92c82f9073d0bce282866724cd0bb61d1924922610b8e46c82dfa0920fdc00a42dd8546046215ec54f09f237e215cc03b057e538478e401f803e0fea15bc01f056d0ad600f8372855f007ca3142a9803e2d1a153c01f17790a9600f8c7c8543007c5bb4297803e35ea146c01f18c50a2e00f8e5484ff007c653427d803e34f213ac01f1a5909c600f8c8684df007c6414265803e2f9212ec01f1d25096600f8ea484af007c7504255803e3082122c01f1aed08fe00f8eda8477007c6bc4239803e394a11bc01f1a1108be00f8c50845b007c7634229803e3902113c01f18a5087e00f8ec8842f007c76f4211803e342a107c01f1db9075e00f8ea28397007c71641c1803e39420dec01f1bfd06ee00f8e12836b007c6f341b3803e38420d8c01f1c1d06b600f8cba832b007c703418f803e37c20bfc01f1da505de00f8d0082d7007c73c4169803e35ba0b3c01f1da1058e00f8e9a82c3007c6324153803e341a0a8c01f1995052e00f8ce68283007c738412f803e3a0a08fc01f1cbd047600f8cda8233007c7114113803e3a02088c01f1a91043e00f8e8481e3007c60440e7803e359a06cc01f1aa902b600f8b788157007c6e84095803e373a032c78720a5016e29984fa809f0f9c1838438803f013c078855700b60164032855d001a02ac056801f054a14542e4868b262216bc0b1810f017e16ac34280e701b24a643eb88790fb63cc431281a3012a13040b39063227a193c15485d31c321d8c35982c502fe08b408e8458821f03c402d8515009e172434580ab015a039c06c809500ca)) (q (ReplayFast.packedGroup 6 0x3b62022c3351f5a1f5478390ad1dda01dc02282d700a901167d687d51e0e01dc77690ad066a011402ac283016239f47059369021a00f468240459f5a1f54783857503aa01dc7768f27061a0cd43ee8283033602c402b8e0b01aa006e125884b105e31c4000815d09060f240998054802b003c0178045002a056404482d7003601c40cd80a50faa3c1c776817e80e308a4103832a8037005404482d7010e0564007809d01620cd407f8071008a0a0c01780a102a208a404984ff0fba1f543ec881b1e0e1fc4793801b0012001c06a82af00020f1c13383871a462982050c01502b2022416b802f033602943ea8f071e4e002400d87dd103620bc186833500e20a0c05880d50002120c133823707320d22044c12f010f003c00a8045010e1f8c3eb8089012704f41144089a342021e121801502b201c47938eed0092006c043832d02ee058401e82df0045021e00d8071151e09bc17182368037056400a8575001e023a00ac283042e005400d405f8ff617045c6404f828e07e200dc00f0471005603880871f5a1f743ec881b0fe20054000801b047e463432781d7046e0acc09782db0261006ea6e81d6802b005400d81d70ce608fa00dc453036500560388237002a017c27f83e52a320a0c0eb82e525da0fc41678013003500560438fad0faa3c1ca8c802f009e028400a81632352022478740159f5a1f54783854d00e20054049810902d50286027951900e20a0c05880a11f5a1f54783854d00e2003c017809d05ca0c9c00a811d01e205ac8d48f0f23fe06d418381cf057e03ec8a083f70032004c5f64015a12641241218307062e0f9c05c8f0f275a01240bb8161032a00f400a80228143052c19c811e809f075c043824b1f5a1f74425819b2a32003c04e80b1009e000416d838701420c4c05b82e5021d02de05880871f5a546402780010626053c1c382db0a9a1f5478381d30fba206c02b8071005e47fc05b80bb051a002402883111eb246cc12f410f839e07f480f80fb859e0074a8540a18336003c04e80b103860b94551838d271207ac1ec80a0809f3eb43ea8f051e0e153407d8109032a07441b9804f017504269768fad0faa3c1c0388283005e02c48d48f0f022a06b4153830709ca32f400d40fb9f5a1f54783809384560c1c787817e8113063c1838b51023d01c603881d7009602243ea8f0705063c9c10b408980e2003c7e98fad06a101c60388087808a08b2038c00f013a02c403680fb0506021c145854d072e0464172807126ae07040d48595219a05ec0e785d30bb2539c6f04071822a000418982db070e01c49b8408781620454007809d00da03ec141814d1f5a1f543ec8f070fe2021c00081db0111021e7d687d51e0e02c4007809d00da03ec1418087011302242a68fc9060e424c0974089872e043a043c3fd029a012c0178fad0fb21f3403982990faa3c1c78285190fe2066c058811509520cd4007809d00da03ec1418099053a093c043808905a6024c2a681bb0372463410740939e263f22043c4b7010e000a044c00b0fb221743ee881b02360482022c045222e08da022c283001e00bc0259113008a02240cd814d0126043c12c82a303d1024e007911301120534022804b0a6e0a0c0588093023e4fec12b8453233e063c27280d50679024e007911301120534022804b1e4e0be43f187d724ee4fec089408985060a2c0e5854d0685011688982830089011e0a68537233e13948a9810f062a53bc000401b85c20c9c15f91cd2486415a007c01b01120004a7780930112000400d816f001e012c08480471e4e1f8c3eb9277172e045a084c00f02de092c04980890002006c2848283009602c48d8836b02123c9c16b93c28213095404f4089811205bc007804b1e4e3c2420140898036024c04493f10fba1f6440d87f10a1246c4333858d0d460a640aa4089a226011e5cb811e803705bc2a68093001e011c0d49277219a1f743ea81cf10963c1c78290ad1f920c1c044825d21c645041728439028208f41f39097037a006c00082db070e4f3477e4089808e003c93b87d910ba435c049806d080e011c007918d0c9e49dc3ec885d21ae13940b7854d0faa3c1c7e48307215a546404982830212075c172843907ee0c9c87f91030636127c9c640478126011c0d381fb047e024c29d8633151e09bc0448109895205bc2a68093001e012c017809926d606cc93681090faa3c1c3da90ad1f9208f48a181d683f7024c007806d080d011e049822d02de1534049800f01620454023830d03ad069e049822c82df024c0acc283042d045e8e881128127069c0b780930c7a0a0c287800f103e150408b8fc90fc61f5c93b8ee0822f045c0d3816f01260a0c7704117860e003c93b87dd1096143c31e881f0a8206a486681cf262e14c40d3816f05060cdc0fd81171bda38340ac912b03b2199c7024117a4ee1f5478287d9009600bc04c811709563b620acc2ef05a614c419b93171bda38346fe912b070e056470241fb8a620cdc31e881f0a4e4c5c820844f220607ec0be80111db23a2c9fc912b1d9d07ee112938c83db1bdc38083f90509069e32081a703bb0a0c75441a78c82069c8b28e9e834f003c2a681a724ee1f547838fc9060e06a486681cf0a1e07d432081dd003600040b28c2718561f643f887cd0fba206c017838109d23a5c296883b1cc6) (q (ReplayFast.packedGroup 6 0x3546b98eed0fc6216c050850f0bce02c488b8d6b04ee018a06ad1650075028601d850f00a6003c6ac806b072232ac85687e510d21f8c42d803b0c7a153498b8d73014235ac01684e9010a3a3c83a91608177143c40f866921fd02e628787cb10ce4c6c0a380b7872242a469385a70b06135c1c494d48143014c01d80939076140c8b283910cce51fc179808f8d361674147815f058502263d98419206607b201fc3f7058e00fa035c00f1b01014e00782831b02153401d800f00d6014c02a9165194a003c6a0950d1a61014e01d86bb22ca0b9419380530a1e0724a41406b8c8200ee007803b0475014631f9424809312949c6403b807609cc024808f02b215340288de121a2201c3f3806b200a0542035d1e700750146024808f007605640d990d1100e1f9c1bb91e7046d01265a280010472012401d91e7046e00ec0d2822d0a7e05348f89159025e193c0b94049a22600ee0eb8089050602c401d806b025d00ee0ac830d01260224000828301620b5401d81010092120c178826c809300ec16a815902a242b415187e300f6205490581ab045100ee11c82d502b200ec3fa87ed10363c1c7938009014100ee01a83870906069401d82d502b20c342a680b71026206440b8f071e0a203c424882d1e4e15d40e98645084a107c818815d06920124003805103aa1d941ba83ed025621042ca85f30f86121c285822e816f0b5405b800b014102de01a83870906069416a853f02b204ac05080091e4e1f8c42284250bde17cc21b40a18852099a049c09300960d9a04fd1910a7e0bc498f8099a95e45ac35c409383ae0bc404c853f2416024a04cc1af2322075c0ac8f270fc6205403d808d0112000405882f104260d9c097822d05aa0a8c0d540898112385411c4093856a05641b381b3045a42b40c983630fc502265a281f502b2075c04785750fc6200c0fa808f056a2f0c0d94087885e0f2a042c4e9097502061818f45232201047f89049012210bc1ad8fde80bb0bc4164803b23ce017203bc1bd0b2a145459382bb0cd20e0c81391cf000501ae020810c80a70b94166832707ee143ca41863b22ca441c1b29056807f008c1498332803714c497440158346511c17282ac801f00548b28283001e006c72d801b00a6003c72b801b00d600542a6803f0096003c01780b1035249dc8d387d51e0e3f241838077281a536488984392282387c327832107e208f477e8e3480ef538c8c6406b807e01b404440698a620cda029c00f0162027401f806d29ba03e400a80458a1e18bc2bd403f8036003c6678015007e1444141800f013a02c402285310d621e1c0314045802a144415f86a2807f00fc327801b002a003c04e80b105060114333808500a638cc7238e5904f201da029c64f0506199c0428015001e02740588069010238bc317806b00a62fea034c015001e00bc04e8e431c5618bc77682790fc61f5c052806928850216007918d24ee391c07b8e2a810309e41034077950e014e2c68070807f003c726801b8036444c00d801500aa00fa022c055002900fe0228cfd007e006c0228077002a053401791a900a6152c255819b001e027404c8ecb1c0648dc86687d50fb2073c78387cd0fe23c3c0398307297e073404288af0a4e0202042c523010305f48468105049e39d203bc0150a1e006c022814d002a19cca6c864f22a2066c0178077014a1f743ec80011cea206c3f883a480ef000416d8e7480ab03d42889338807f0114761401b808a006c761801b010201540228053005e00fc91b87d51e0e3c9c74b403f810a3a5200dc01b00a602042a6807700aa066c0178089010e48dc8d387d5039e3c1c7938f0f185a0c1c01f4087810a3a9a00dc081005e021c91b801b0faa3a7c78390ad1a09021e02a8ed480370054283828300ee02042818165033600bc05892370fba1f5474f8c6d18e63c1c18685751e4e075441d809f1cfa062c00d408185063b640178081246e1f5478380770506011400a8f0f23fe0c1c0e785311d9e140c41d8c991d16021c01f8315029a3442044c015001e02741bc4081850601547704077850601540178077069e01dc141802f246e114c3ea8e0d1e0e0d1c8ff4077805e01dc91b84530faa3c1c6fa8eed1c1501de02a80450336005401780771be638247008eed0a061f8c8a987d727da37a203bc055005e46a476a40558506011403b8081010a0054007809d016201547614085861a51ba040c081008a3b3a040c015001e0274058805480ef011400a800f013a02c474b80559f1245c2022c01500aa18bc022951901f9018ea41947f01f21a6c1588081010a1a449978d2680ab01147d687d51e0e005402a94df1e1e0c1c0318ea71a1a03d42888f1f2281018e8c6864f1f5a1f547838f0f060e00bc8d494df002a1f643f887dd1036536467590e31bea08ac7318001031604c202ac045002a3b548c6864f29b23a7a022c283008a018c2ca8ee105063eb43ea8f07008a015418387dd109600bc76c91a923fe073c0cd80771c32120c0434077a1263a2c70c82d70bbe021c20d844e80e3487c293838480c701540228283005e3b648d482831f5a066c185830719261f544328f070a96014c8ff81d300e20d1c03b8063010f08ac00040638fb21fc43ee884b10360e1c031815480ef0c1c09f40718e76060202ac0451f5a1f5478382831e1e) (ReplayFast.packedGroup 6 0x2263a7812e805f445c017874f028100be03891cb011a01dc157809900020b6488b8229005e02943ed880f0fb21fc43ee884b103620bc241806d04960e1c212841f07ce02240218767074e0a6414d8c350c9e45ac1488123156e17cc12d900c811301dc0008099222e01c48e5808d0452120c16c82af005e02943ee884b1f06109203bd117045a026c03680430352022404c807105de01dc1158cf5017e309203bc071239602341cd87d90fe2445c2ca8aa905ae06d401e8076813702243c98b8d03320a9c0a240898132025c03891cb011a01b40b28089012a026c021853b0f26187c0cc85d301424c4c3ea8f050f2641b41f382e705de065c25840a180e2472c04682650289026e04d827905de289204dc39b0faa1f643ed8f050fe23cc418f409980e2472c0eb4097a2c601c204ad11704590246045820a811302249b5827c81134dac0c3827480cf0874018812e808f472c2f38237214207d483d82e5029a067c0238067264600040e6808902d205ac1c382db29710226033831928aa0dc41fb8247066a5464587824106f6079c77384a10571019e85081f5008e51541238371066a546404480910aae0904239806703dd02460b4812d0329011e00691cb046e07d4026825323da087c0238296811300340fa81cf048201e2043c3ab0fb10206014808680e3003c04a406b833e061c0d84069801e445c6e1405d8f0e149c04d83a080b7003c6d740438086011406e823e808b003c6e94043801e054c298909f196900b60ce8387155e029c575400f805a010c007803b8a660df2016c03b005a3434007941f008500ee141805b008a00ec17d805d001e010c0168ea701de4ce202ec50f0085016e0168ee0808b003c0218045015200b41418e58808b003c021802d008a02a40378e2e808b00ec94a84e5066a02c401686bb0086003c29982f1251602a45f587ff03b2390c35b865b0cca13a4725833b01e9003e022802d001e35f2022c043008a012e31790230f0e34bc88c4045808614c4022863d0096016c0df87930c3a149c99e405b8096016c0218045189218f4141803b005a003c6bf8ca9252a0bbc016800f262e07646b8866709d235a2025c05b00860114624863d050600ec125802d001e01746bf8ca90a9a012c17c9295215a051c27287e5262e21a405b8d7080bb016c0218045189218f4141803b0496003c9fd931700d632ac94a805d16820b542748d5e80bb010c31e800f18924c5c6528f270fd220bc01d82a3061a0d2423e87872215016e0078d5880a7026456b4045808a0a0c021802d001e02c40298d3f16ca2d84317878722ca0e1429383a106b2070c81180f90f66022419f82aa80a7003c6ac80450002003c0168d7d00a6010c01d80b122ca44340388d730c9e16341ed8eec80a7003c1418d80808b006c021c043001e08ea021c357005a08fa01fd16b295e376a01dc04500760a0c016800f0162014c12282a1015a14ec175803f00b6010c33486b880b70bac33191d48087088c175878d0ef615f438687bd0ab500fe12182eb0a7602b41508793040a00fc318804280a70a0c058805301020002029c3551e8a010414180b107fa014c075810c80a70a0c7a280b1065e3d14072805c808b01a401d40439ee60d4c7b99367012d00fe33193b2807704bc0078d4d00761ffc0168e8705063a2c01f804501da389a01fd41f0c5e337c73a8e63215a1f9498b87cd1cfa13a458b403b805a00ec17a86411c4900ee07785330aee20949fe91e7005a337c73a8e871cfa06dc27491dd1bd500b601d805300de00ec029853322ca18ec02d8043283e00b485687e50f9a1ffc28782f12516107419b90530cb61dd40fc814705f239f498d8e74805b014c01d863b005a0c0c05d402d80b6010c016803b22ca341477687e310b6014c3ff8cfd050607d413b803e810f0534093405b8076014c299805b049a3a7a02dc02d0076014c02d8e97290603a48f68cea80b7014c3ff803a808700ec0298043010e03bc85780a08087010c1418ea900a600ec048828300b63442048c283005a014c01d808723da0af476c408783ba010e0488087005a47b402182a30506014c0508fd71d15010e0168091010e012c8f68029029a0a0c01d80530a6601cc3e48f0723fe3c3c0e7830701aa326464a8043014103561418347005902861418ece81230a0c06a8ed8810f02840fb404f81224642016c053005a02a401d4043808607b485e402d805a00ec029948301de38c201fc50f0c7603cca3f90ff1e460c141af9106805b021c01d80f10142014c29982f12516107435b86650cb600fc3f1885b005900fe186803b00a614cc78790ad16520cec664402d8c9e014c01d87ff01424594016909d198d00b632d864f00a600ec3ff803f0a1e03c40168e1f05f218ec3ba804e805b00fc078803b005a0214090858d1c42349c0a382f881eb14cc2a7815b09ba16ac1a64087866a00ec02987ff007e143c07880a1050614cc2f380b11c4e3914667929509d239342a7815b09ba0bc4a2385ab0d6e1d5c2f2403f80a60ba412182cb010e090c01d80530a663f941748041269e0a0c05882cf02ea00fa043c03b00a614cc7f2934f01620a0c2f381c704860ba404382e681e30a0c72d40a180a6507c01d4067875e0eec033820280a70a0c029803b01620284287838b00a6003c6ac806b0076)))) (q (q (ReplayFast.packedGroup 6 0x27c88c81c6800700147f58239241600147f5853f0046003c1b6800b003a095c24182a5241600147f5822d0a7e02f4015802f0226007c03f800305aa1082017c033004600ba019c2dd039500ae00e800f000a3fac1b681c104ae0534015402f82260a8c12b401da1420012007c005214200147f5831c800b003c00280dc801f0014007853f0169003e00680aa800b01c4037800f00b600cc038853300762d14945800505e20764332865b066e1adc8b5801d006a0a8c01782d501ea3f3c19d83f501ae47b407781b70ef63dcc7ae403581d60cec04c91ed00ca0222017cb4515ae290401780eb070e03d2017cb45251614cc7e7833b07ea15b456c84e901320e1c06b401d85e201c4299833703b2199401d8b45006e4a2c01786bb1d7e467482c82cd003a004caab9103051202bc1d88f2f0f6215bc1fa403380762d1401b928b001e001402d82f100e214cc05f803303b2199432d833722d60cec01a809b01420a8c1c384e900a61a64576403b80e2006c17880710a6600ec2f38037242e004c0e380ae8077011401d8070806f02a40384035817e0b5404d400f85e200bc053400585e200bc03880050ffe02da002c03500b60bc403880a90ffe03a40ec864f003603b415180d5001e0b5403f8004806b0bc435d8041009d00c601a82a3029a480c040402f9e0201c2010c63d2901004629680a48013002c000823700e200840048237005e1634038800b000208ec1f881b90086068c5e4822b05de0b3c00e801322e6445c116943b17f61394327807704de105a004c00b000200249ab8042801308ec0c68009046e00bc2c68037056a00c400885fc806307d444987df00cd004611b802f0b1a06cc097803102861f643f88010806f002411b802f0b1a01c48e5818f023e176401880f71f59002611b84f5001208ec11b800b000200dc9b5802f09ea08b42c68235276500de038805900be303a008c12d03fe46aa005c237001600443a7803680732c3c0b0403780e2472c08f802f0b1a025c08881a105b2167c11691af18050026121803d00e20164004802e802301c4005812f007a01640178011048600261758008802309ec038400b846e01c48b1819d03ea00441fe80390386002c1c3803907fa07d40e180710a760a7c06080c300e207d47c4822d0a760ff401c81c3005e184c30491cb006e00342c6844f07ce440c035841f108e212c3f888170fba49b406c8771024501ae23e87ae807301c41fe824b005e548c02c91cb070e0d6429386070bbe18145598039155e020c1008179153900e60fa83412086032c0688a9d296a07fc5494011808608dc038801101a6025411d8071239600dc61b87d90fe21f7440d8130802308dc0fa8039002208ea01cc09503ea12d429f8022802308dc021802f0b1a30dc3ec87f100e2472c01b801104960ff40e68039045a0a5427283c7261500e6017858d00e201646348147027100460d081a50489002e008800b00e1004613f82a927f60854116400b870e092c1fe802f0b420e548e580370bbe0d640058010806f0ff41e782d501b1004601785df06b2184c02c80c914960b140c1820b0022022a005c02f0c26177c1d180c702e20b3416880130121001e0a6803700164fc48cf87d9000e1fc4184400b829a0e1c01c8169263600343e5829700f62054129947101b2002c15181f0806f13a40928168804701c4011803722c601ac1168595046e41f42728407161e4c44547812f0b5601cc0eb82fd04d101ce001836080d74d6401bc023006e08ec035822d033e49b43ee87d910361fc4039918d0c9e165461a8299057604bc03b8155000101ce89384e5231a193c547826f00b21654786812f186a016414c82c10562055482f80012836539a035c5e7033e08dc0a681d725d2098a01bc22d239608dc0a685950bce08ec8c6826b0c9e0e0ca6d870b029204ba011c1b30bce008c11b822d00d600bc2c68073006e176493680f7918a4aa43ec81ff069501ce2f38023046e01c4143823a804717642f3806b045a008c0948bc70c9e1fcc3f887db111e48e430087631bb608ea011c595045900261e9802280070e1c0ce803505aa0a8c0a6807f0006097c3f980090f9e01ca03fc14d1032206c3f987d128e2001c130400f801e01fa07ac00f173103c60078ba881df003c6db40ed801e3672075c00f172103a60078d8c81cb003c68f40dd801e375a055c00f0155035e0078db481ab003c6d940bf801e362a05bc00f196102ce0078dc88163003c6ca40a7801e32da052c00f1b8502860078d8e8137003c6c44099801e367a044c00f1b45015e0078da48067003c5c5402f812e00bc0198071239602340e680710066025c8e5808d005e535c0e14033a6ae445c116802f012e00cc03891cb011a0c3c097403380e2472c04c802f012e00cc16b808d038a015c036804300ee0bbc2ca8a5080ef01c41778ba5088d015e019806d28ae010a019c097047500be0198071012e445c01780e72396023413e806d05de02b41509329223202cc3278043025209d2019c097005e01c48e5808d04fa445c073809900da00040ce848301ae010c2ca8ac10e9e04441c38219156100be044824b013201dc00082d9005e00cc15780a50fb221743f887dd1036015c03680d700860e1c0d58595213a04ac55886530ca2042ca578acb15921d9439b87c51881) (q (ReplayFast.packedGroup 5 0xac3fd80030a76446490f8787221a0d640008a6505a60bdc2c6859f0c9e06141168c03053e09f40888557000d003e00283350016546400a800f001a10cc005800d0022005600283352a32037c0f0804903c601448818016802300140f98047000a083c1298166801f001401c8253027609c2005c233000b00140388011016a002a002c00501ca003c01080b3002a44bc015401580e2002c2a88670801f003c03884f70016154499a80f1256d003e005807109ee154499a801501e2008c931800f0715008e005836f00e1003e038855109ee1a1c0ef84df001e18f47b8923306fe0d72010c00f0089002e00a800f008a029400280e5004246343278071001e01140058c490a2200148b28062804301c402a800a802b003c0228015222e002a00ad14f00e1003e9fd800f009601c2007c0a5002a003c00280e500e218dc02e933c801f00ac038862f001d00560388511000a0394297863500ba15ca005c00501ca0374015801500e21524287800b004202c4a28805b0046029441d82f30146015c2c68763274606a4970402380e2143c2a480210162514402d863d099a44ac02b80bb05a6008a010c0710a1e002c01392370faa1f6443287cd10ba0094052937f1d1e41d4042400b8c46002c40f4015816601c498b8623214a14c4015800501ca009c01080f900e214c40108015016100be1d683df20ad00ae0158236805b4f3c110402b8a1e03cc2a980a6804b068c9fc82f3004a16340518281246d006e2e982cb059a00641f3816d01a1002e00d800b0aa60014072802b28a2139408a8505014900ae0058553000a039400d854f0a82016c01182d305b20e843c480008047001407280b31892029c0268fd30fae143c04980a5159e02e414c95048037002c2a785530c46001407280b3003601540538f672046029422890d8803702c400280e500b6143ca4180f9020e01a402b929905ae1f743ec881b0fe2006c09a400f800a01b407c90228017003c00181d70bce002c007851f047608e40d1800900da040c0a692e90739002e00780710016000c015802301b100ae28f8003015a0a8417590932536030c19480c7018a48cc7f6807504d1008e0388557000605a408880710006003c0468557003e039c007808d046e13a41518e1500020b5486b886110be206c3f981aa8017003c046823700e2155c28f817f03ae0cdc00f800b025d007e28491b10cce023c351400f80e2155c18080cd00f1002e895822c8007000c1b683fd000a458c17890a123de00fc00781d7073e04bc241800b05460b540fa83fd070e00b403e8ad6801f0014292836d07fa001485082f10006072c6f081190322) (ReplayFast.packedGroup 4 0x196c8b58019008a04dc007801b05d90066000844b0f59003e0178045008e04dc007803308d211b41688019007500763188787004e0004006853b08161eac0058787000600dc272853b0a4e0e8406d861d0c2e028c169864f0cd206142c6802b003a50145b3808702810076014803701ce044425e82a30829005e3c387ab247e102c001800d0a76106400587050bba007400b861d046200fc0e1403d80da00f2012c06d004900ae28a802a80970ecc0154049813a0522003c3b3000d00fe37f81ec806b00d4a644039839e00fa011c0232905005600a86d8804f14bc00fc015115d004601382d70022050a002c0390009001e003801e808f001c1a04045800e3762021cc45000901067dd8004807f2384002403d800e040a01dc0c9000900de00381d6806b0c940024033800e129a012c0070585008e070800480430794002401d8182001200dc5570009005e0618004802b154c00240118fba2efc3ec400fa07a0012003c005019a004411c800700220562003c005002200542ab800f000e005c3ea8f050366062418c82e5008e006c1d1823e802f3eb40074015800a004435d8078801f001400a800f01c6410200ac00f002300140718553000e0c6479080cf0032018459b82d0801f007411d400b85fe1e82003c005001e18c42ef800b2396))) (q (ReplayFast.packedGroup 3 0x822004c009009608e2000c015000608ec005801500060064007803709060004004801d029a0f8408982a307aa004200ec00f002a002491c87d90fe21f340018019006e120c000801d00620f84097401d802a16342ca91b1045900660058015001e066c0cf8244801f0064011800f000608ea007c019003611f4006c00d009618fc8839423004201040078007972e001a00dc00b047d006600a8238802f000c13e4005800a089c89780ac801f08b4897817e80174d5c013801d0a7600343c3800f0c72102c91f87ab0832128c881800b071e006c01a804b004a415a007c00f0c62005a007c787001a007429d86b10cd2) (q (ReplayFast.packedGroup 2 0x160028239000214243338b970012006c00680070d361a8c251868b0049001600085090cce14dc26380132362167400182a1015a005c0168323000d0006001823b045a000400d8003001200148978a8f02fe0034021868b02ad0006000822d003606a493687db101e000c004803d225e08e40bf814d0072) (ReplayFast.packedGroup 1 0x6007c00040038a620006001823b00160024002801b029a000429b91b10b1a2e5c09792e90091)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36619 : (runProg 6 (evenMask 217) (s36619,get4 s36619 0) p36619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h74 h85 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,(R Z4680 u120 120),Z787,Z787⟩,⟨Z1502,Z6365,Z1502,Z1502⟩,⟨(R Z2354 u38 38),Z7356,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z179,Z3708,Z179,Z179⟩,⟨(R u27 Z938 27),(R Z4869 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1617,(R (R Z6610 u47 47) u111 111),Z1617,Z1617⟩,⟨(R Z2619 u52 52),Z7540,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z404,(R Z4008 u8 8),Z404,Z404⟩,⟨(R u118 Z1139 118),(R Z5648 u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u116 Z1854 116),Z6848,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z669 u69 69),Z4332,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6081 u47 47) u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2076 57),(R (R Z7029 u47 47) u111 111),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R u118 Z3195 118) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z814,(R Z4753 u8 8),Z814,Z814⟩,⟨Z1523,Z6464,Z1523,Z1523⟩,⟨Z2381,Z7402,Z2381,Z2381⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3780,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1000,Z5078,Z1000,Z1000⟩,⟨(R u128 Z1650 128),Z6720,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7661,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z475 10),Z4080,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1183,Z5958,Z1183,Z1183⟩,⟨(R u101 Z1890 101),Z6899,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z685,Z4432,Z685,Z685⟩,⟨(R u27 Z1369 27),Z6138,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2155 108),Z7087,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z859 65),(R Z4784 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,(R (R Z6514 u47 47) u111 111),Z1542,Z1542⟩,⟨(R u128 Z2481 128),Z7445,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,⟨(R u116 Z1035 116),Z5139,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1758,Z6779,Z1758,Z1758⟩,⟨Z2811,Z7735,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z5994,Z1212,Z1212⟩,⟨Z1958,(R (R Z6941 u47 47) u111 111),Z1958,Z1958⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z717,(R Z4504 u124 124),Z717,Z717⟩,⟨(R u91 Z1391 91),(R (R Z6273 u47 47) u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2262 108),Z7131,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z905,(R Z4828 u8 8),Z905,Z905⟩,⟨(R u27 Z1566 27),Z6570,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u118 Z2573 118),Z7506,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z388,Z3875,Z388,Z388⟩,⟨(R u85 Z1123 85),(R Z5348 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1815,Z6804,Z1815,Z1815⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7835 u47 47) u111 111),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4244 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1239,Z6042,Z1239,Z1239⟩,⟨Z2028,Z6986,Z2028,Z2028⟩,(R Z3155 u117 117)⟩,⟨⟨Z752,(R Z4576 u120 120),Z752,Z752⟩,⟨(R u91 Z1426 91),Z6317,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),(R (R Z7302 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3449,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z798 u8 8),(R Z4700 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1507,Z6372,Z1507,Z1507⟩,⟨Z2362,Z7364,Z2362,Z2362⟩⟩,⟨⟨Z186,Z3721,Z186,Z186⟩,⟨(R u91 Z964 91),(R (R Z4890 u8 8) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1630 u64 64),(R (R Z6653 u47 47) u111 111),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2627 116),Z7555,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4024 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1154,(R Z5829 u124 124),Z1154,Z1154⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6858 u47 47) u111 111),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2943 121)⟩,⟨⟨Z673,(R Z4356 u120 120),Z673,Z673⟩,⟨(R u10 Z1327 10),Z6094,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u121 Z2109 121),Z7068,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u128 (R u118 Z3199 118) 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3545,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z819,(R Z4758 u8 8),Z819,Z819⟩,⟨Z1528,(R (R Z6474 u47 47) u111 111),Z1528,Z1528⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7409,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),Z3789,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1014 u52 52),Z5093,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6725,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2722 u21 21) u54 54),(R (R Z7680 u47 47) u111 111),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R u10 Z482 10),Z4100,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1188 85),Z5972,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1898 101),Z6922,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z689 10),Z4452,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1378 91),(R (R Z6150 u47 47) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7108,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4799 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1546,Z6526,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z7453,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5162 u124 124),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1762,Z6784,Z1762,Z1762⟩,⟨Z2824,Z7746,Z2824,Z2824⟩⟩,⟨⟨(R u10 Z566 10),Z4164,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R Z1222 u8 8),Z6000,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1970 37),Z6951,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z721,Z4520,Z721,Z721⟩,⟨(R u27 Z1396 27),Z6294,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2271 108),(R (R Z7140 u47 47) u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z909,(R (R Z4834 u8 8) u120 120),Z909,Z909⟩,⟨(R u91 Z1580 91),Z6578,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7516,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R u85 Z1127 85),Z5431,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1822,Z6823,Z1822,Z1822⟩,(R u57 Z2923 57)⟩,⟨⟨Z639,Z4268,Z639,Z639⟩,⟨(R Z1250 u120 120),Z6048,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6995,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z764,Z4596,Z764,Z764⟩,⟨(R Z1469 u21 21),Z6326,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2330,Z7314,Z2330,Z2330⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z805,(R Z4720 u120 120),Z805,Z805⟩,⟨Z1511,Z6393,Z1511,Z1511⟩,⟨Z2371,(R (R Z7372 u47 47) u111 111),Z2371,Z2371⟩⟩,⟨⟨Z191,Z3746,Z191,Z191⟩,⟨(R u91 Z977 91),Z4906,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,Z6666,Z1640,Z1640⟩,⟨Z2646,Z7643,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4040 u8 8) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1168,Z5894,Z1168,Z1168⟩,⟨(R u108 Z1862 108),(R (R Z6876 u47 47) u111 111),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z677 10),Z4380,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1356 u74 74),Z6116,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u10 Z2126 10),Z7074,(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z823,(R (R Z4765 u8 8) u124 124),Z823,Z823⟩,⟨Z1533,Z6494,Z1533,Z1533⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7429 u47 47) u111 111),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z300,Z3805,Z300,Z300⟩,⟨(R u116 Z1025 116),Z5118,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6738,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7695,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1194,Z5976,Z1194,Z1194⟩,⟨(R u118 (R u101 Z1934 101) 118),(R (R Z6927 u47 47) u111 111),(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u121 Z2982 121)⟩,⟨⟨Z700,Z4468,Z700,Z700⟩,⟨(R u91 Z1382 91),Z6237,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2211,Z7116,Z2211,Z2211⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z887,(R Z4804 u8 8),Z887,Z887⟩,⟨Z1550,Z6539,Z1550,Z1550⟩,⟨Z2551,Z7462,Z2551,Z2551⟩⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5209,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1786,Z6791,Z1786,Z1786⟩,⟨(R (R Z2853 u117 117) u120 120),Z7770,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4180 u124 124),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1227 u8 8),(R (R Z6009 u47 47) u111 111),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1987 101),Z6972,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z726,(R Z4540 u120 120),Z726,Z726⟩,⟨(R u27 Z1401 27),Z6306,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7150,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨Z924,(R Z4842 u8 8),Z924,Z924⟩,⟨(R u91 Z1590 91),(R (R Z6583 u47 47) u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u118 Z2584 118),Z7523,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z396,(R Z3976 u8 8),Z396,Z396⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5436,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u108 Z1846 108),Z6830,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2927 57)⟩,⟨⟨Z647,(R Z4300 u120 120),Z647,Z647⟩,⟨Z1254,Z6062,Z1254,Z1254⟩,⟨Z2055,Z7003,Z2055,Z2055⟩,(R Z3183 u54 54)⟩,⟨⟨(R Z774 u111 111),(R Z4612 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u85 Z1481 85),Z6341,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2336,Z7335,Z2336,Z2336⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,(R Z4741 u8 8),Z809,Z809⟩,⟨Z1516,Z6456,Z1516,Z1516⟩,⟨Z2377,(R (R Z7390 u47 47) u111 111),Z2377,Z2377⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3762,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z989,(R Z4987 u120 120),Z989,Z989⟩,⟨Z1646,(R (R Z6684 u47 47) u111 111),Z1646,Z1646⟩,⟨(R u116 Z2689 116),Z7650,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u10 Z466 10),Z4056,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 Z1177 85),Z5930,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1881 37),Z6892,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z681,(R Z4412 u124 124),Z681,Z681⟩,⟨(R u27 Z1363 27),Z6128,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2138 u44 44),Z7083,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z828,(R Z4769 u8 8),Z828,Z828⟩,⟨Z1538,Z6509,Z1538,Z1538⟩,⟨(R u128 Z2477 128),Z7438,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z323 u8 8),Z3828,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u116 Z1030 116),Z5125,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1734 u38 38),Z6764,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u118 (R Z2804 u117 117) 118),(R (R Z7707 u47 47) u111 111),(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R u91 Z544 91),Z4132,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1205,Z5986,Z1205,Z1205⟩,⟨(R u101 Z1938 101),Z6936,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z707,Z4488,Z707,Z707⟩,⟨(R u91 Z1387 91),Z6262,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),(R (R Z7123 u47 47) u111 111),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z896,(R Z4812 u8 8),Z896,Z896⟩,⟨(R u27 Z1558 27),Z6548,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2567 u52 52) u54 54),Z7477,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z384,Z3866,Z384,Z384⟩,⟨Z1109,Z5317,Z1109,Z1109⟩,⟨Z1799,Z6797,Z1799,Z1799⟩,⟨(R Z2858 u117 117),(R (R Z7789 u47 47) u111 111),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u108 Z600 108),Z4216,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1232,Z6022,Z1232,Z1232⟩,⟨(R u101 Z2000 101),(R (R Z6977 u47 47) u111 111),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z745,Z4560,Z745,Z745⟩,⟨(R u91 Z1421 91),Z6311,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),Z7296,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3375⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3690,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z932,(R Z4853 u8 8),Z932,Z932⟩,⟨(R u91 Z1597 91),Z6596,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z7531,Z2606,Z2606⟩⟩,⟨⟨Z400,(R Z3992 u8 8),Z400,Z400⟩,⟨Z1135,Z5452,Z1135,Z1135⟩,⟨(R u116 Z1850 116),Z6840,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2932 121)⟩,⟨⟨Z660,Z4316,Z660,Z660⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6072,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2061 u120 120),(R (R Z7011 u47 47) u111 111),(R Z2061 u120 120),(R Z2061 u120 120)⟩,(R u128 Z3188 128)⟩,⟨⟨Z780,Z4644,Z780,Z780⟩,⟨(R u85 Z1493 85),Z6357,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2348,Z7347,Z2348,Z2348⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,(R Z4684 u124 124),Z790,Z790⟩,⟨Z1504,Z6366,Z1504,Z1504⟩,⟨(R Z2355 u38 38),(R (R Z7357 u47 47) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z180,Z3716,Z180,Z180⟩,⟨(R u27 Z941 27),(R Z4874 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,(R (R Z6612 u47 47) u111 111),Z1620,Z1620⟩,⟨(R u116 Z2621 116),(R (R Z7541 u47 47) u111 111),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z405,(R Z4012 u8 8),Z405,Z405⟩,⟨(R u118 Z1140 118),(R Z5677 u124 124),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u108 Z1855 108),Z6850,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z670 u69 69),Z4336,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1307,(R (R Z6082 u47 47) u111 111),Z1307,Z1307⟩,⟨(R u121 Z2093 121),Z7060,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z815,(R Z4755 u8 8),Z815,Z815⟩,⟨Z1525,Z6469,Z1525,Z1525⟩,⟨Z2435,Z7403,Z2435,Z2435⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3784,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1001,Z5089,Z1001,Z1001⟩,⟨(R u128 Z1651 128),Z6721,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R Z7662 u47 47) u111 111),(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z478 10),Z4084,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1184,Z5965,Z1184,Z1184⟩,⟨(R u101 Z1891 101),Z6917,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z686,Z4436,Z686,Z686⟩,⟨(R u27 Z1371 27),Z6139,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2157 108),Z7089,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4787 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1543,(R (R Z6515 u47 47) u111 111),Z1543,Z1543⟩,⟨(R u57 Z2490 57),Z7447,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z336,Z3837,Z336,Z336⟩,⟨Z1036,Z5142,Z1036,Z1036⟩,⟨Z1759,Z6781,Z1759,Z1759⟩,⟨Z2813,(R (R Z7736 u47 47) u111 111),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z558 91),Z4152,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1214,Z5996,Z1214,Z1214⟩,⟨(R u37 Z1959 37),Z6944,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z718 u74 74),Z4508,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1392 91),Z6285,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2264 108),(R (R Z7132 u47 47) u111 111),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z906,(R Z4829 u8 8),Z906,Z906⟩,⟨(R u27 Z1570 27),Z6571,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u118 Z2574 118),(R (R Z7507 u47 47) u111 111),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z389,Z3876,Z389,Z389⟩,⟨(R u85 Z1124 85),Z5352,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1817,Z6819,Z1817,Z1817⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z612 u74 74),Z4248,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1241,Z6043,Z1241,Z1241⟩,⟨(R Z2032 u38 38),(R (R Z6987 u47 47) u111 111),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3158⟩,⟨⟨Z755,(R Z4580 u124 124),Z755,Z755⟩,⟨(R u91 Z1428 91),Z6318,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z7310,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),Z4704,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,Z6377,Z1508,Z1508⟩,⟨Z2365,(R (R Z7365 u47 47) u111 111),Z2365,Z2365⟩⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,⟨(R u91 Z967 91),(R Z4893 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1631 u64 64),(R (R Z6654 u47 47) u111 111),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2630 116),(R (R Z7559 u47 47) u111 111),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4028 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1156,(R (R Z5869 u120 120) u124 124),Z1156,Z1156⟩,⟨(R u108 Z1859 108),Z6861,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z674,(R Z4360 u124 124),Z674,Z674⟩,⟨Z1329,Z6112,Z1329,Z1329⟩,⟨Z2112,Z7071,Z2112,Z2112⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z820,(R Z4759 u8 8),Z820,Z820⟩,⟨Z1529,(R (R Z6475 u47 47) u111 111),Z1529,Z1529⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7424,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z3791,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1018,Z5102,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6726 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u118 Z2797 118),Z7688,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u10 Z484 10),Z4104,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1189 85),Z5973,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6923,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z690 10),(R Z4456 u120 120),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1379 91),Z6164,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z7110,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3603,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R Z4800 u8 8),Z883,Z883⟩,⟨Z1547,Z6534,Z1547,Z1547⟩,⟨(R u121 Z2523 121),Z7455,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z348 u69 69),Z3858,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5163,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1763,Z6785,Z1763,Z1763⟩,⟨Z2827,(R (R Z7754 u47 47) u111 111),Z2827,Z2827⟩⟩,⟨⟨(R u10 Z567 10),Z4168,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1224 u8 8),Z6005,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1971 37),Z6953,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3105⟩,⟨⟨(R Z722 u74 74),Z4528,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1398 27),Z6296,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7143,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3352⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨Z911,(R Z4836 u8 8),Z911,Z911⟩,⟨(R u91 Z1584 91),Z6580,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2581 116),(R (R Z7517 u47 47) u111 111),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z393,Z3882,Z393,Z393⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5432,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1825,(R (R Z6824 u47 47) u111 111),Z1825,Z1825⟩,(R u57 Z2924 57)⟩,⟨⟨Z640,Z4272,Z640,Z640⟩,⟨(R Z1251 u120 120),Z6054,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6996 u47 47) u111 111),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z771,Z4600,Z771,Z771⟩,⟨Z1470,Z6328,Z1470,Z1470⟩,⟨Z2332,(R (R Z7315 u47 47) u111 111),Z2332,Z2332⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z806,(R Z4724 u124 124),Z806,Z806⟩,⟨Z1512,Z6394,Z1512,Z1512⟩,⟨Z2374,Z7375,Z2374,Z2374⟩⟩,⟨⟨Z192,Z3749,Z192,Z192⟩,⟨(R u91 Z979 91),Z4908,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1641 128),(R (R Z6681 u47 47) u111 111),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2676 116),Z7644,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4044 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),Z5906,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 Z1863 116),Z6886,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z678 10),Z4384,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1357 u74 74),Z6122,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2134,Z7076,Z2134,Z2134⟩,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z825,(R Z4766 u8 8),Z825,Z825⟩,⟨Z1534,Z6496,Z1534,Z1534⟩,⟨(R u108 Z2474 108),Z7432,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨Z1027,Z5120,Z1027,Z1027⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6740,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7699,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u27 Z520 27),Z4120,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1199,Z5981,Z1199,Z1199⟩,⟨(R u101 Z1935 101),Z6932,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R Z2998 u124 124)⟩,⟨⟨Z701,Z4472,Z701,Z701⟩,⟨(R u91 Z1383 91),Z6245,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2222 u111 111),Z7118,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z888,(R Z4808 u8 8),Z888,Z888⟩,⟨Z1551,Z6540,Z1551,Z1551⟩,⟨Z2561,(R (R Z7463 u47 47) u111 111),Z2561,Z2561⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨Z1095,(R Z5282 u124 124),Z1095,Z1095⟩,⟨Z1787,Z6794,Z1787,Z1787⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R Z7771 u47 47) u111 111),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R Z590 u44 44),Z4184,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1228,(R (R Z6011 u47 47) u111 111),Z1228,Z1228⟩,⟨(R u101 Z1988 101),Z6973,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z729,(R Z4544 u124 124),Z729,Z729⟩,⟨(R u27 Z1402 27),Z6308,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R (R Z7158 u47 47) u111 111),Z2276,Z2276⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z927,(R Z4844 u8 8),Z927,Z927⟩,⟨(R u91 Z1591 91),(R (R Z6584 u47 47) u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u118 Z2585 118),Z7525,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z397,(R Z3980 u8 8),Z397,Z397⟩,⟨Z1132,(R Z5439 u120 120),Z1132,Z1132⟩,⟨(R u116 Z1847 116),Z6833,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2929 57)⟩,⟨⟨Z648,(R Z4304 u124 124),Z648,Z648⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6064,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2058 u120 120),(R (R Z7004 u47 47) u111 111),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R Z775 u111 111),Z4616,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u85 Z1482 85),Z6343,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2341,Z7337,Z2341,Z2341⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z810,(R Z4744 u8 8),Z810,Z810⟩,⟨Z1518,Z6458,Z1518,Z1518⟩,⟨Z2378,Z7399,Z2378,Z2378⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3763,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z990,Z5058,Z990,Z990⟩,⟨(R u128 Z1647 128),Z6713,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7652,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z469 10),Z4064,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u85 Z1178 85),Z5954,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1885 37),Z6893,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z682 10),Z4416,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1366 27),Z6132,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u108 Z2144 108),Z7084,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z829,(R Z4774 u8 8),Z829,Z829⟩,⟨Z1539,Z6510,Z1539,Z1539⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7439 u47 47) u111 111),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R Z324 u8 8),Z3829,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1031 116),Z5126,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1735 u38 38),Z6771,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,(R (R Z7718 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z4136,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z5988,Z1206,Z1206⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6937,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z711,Z4492,Z711,Z711⟩,⟨(R u91 Z1388 91),Z6263,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),Z7126,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,(R (R Z4822 u8 8) u120 120),Z898,Z898⟩,⟨(R u27 Z1559 27),(R (R Z6550 u47 47) u111 111),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u118 (R u116 Z2568 116) 118),(R (R Z7481 u47 47) u111 111),(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨Z385,Z3868,Z385,Z385⟩,⟨Z1112,Z5330,Z1112,Z1112⟩,⟨Z1812,Z6798,Z1812,Z1812⟩,⟨Z2869,(R (R Z7803 u47 47) u111 111),Z2869,Z2869⟩⟩,⟨⟨Z608,Z4220,Z608,Z608⟩,⟨Z1233,Z6030,Z1233,Z1233⟩,⟨(R Z2009 u111 111),Z6980,(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z747 u47 47),Z4564,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1422 91),Z6312,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z7297,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3376⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3691,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z933,(R (R Z4855 u8 8) u120 120),Z933,Z933⟩,⟨(R u91 Z1598 91),Z6607,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2615 u52 52),Z7533,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z401,(R Z3996 u8 8),Z401,Z401⟩,⟨(R u118 Z1136 118),Z5454,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1851,Z6842,Z1851,Z1851⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z665 u69 69),Z4320,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6077,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2062 u120 120),Z7014,(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R u118 Z3192 118)⟩,⟨⟨Z781,Z4652,Z781,Z781⟩,⟨Z1496,Z6358,Z1496,Z1496⟩,⟨(R Z2350 u38 38),(R (R Z7348 u47 47) u111 111),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z793,Z4688,Z793,Z793⟩,⟨Z1505,Z6369,Z1505,Z1505⟩,⟨Z2356,Z7360,Z2356,Z2356⟩⟩,⟨⟨Z184,Z3718,Z184,Z184⟩,⟨(R u27 Z945 27),(R (R Z4886 u8 8) u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1628 u64 64),Z6621,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2623 116),Z7544,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z406,(R Z4016 u8 8),Z406,Z406⟩,⟨(R u118 Z1141 118),(R (R Z5702 u120 120) u124 124),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u116 Z1856 116),(R (R Z6851 u47 47) u111 111),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2941 121)⟩,⟨⟨Z671,Z4344,Z671,Z671⟩,⟨(R u10 Z1321 10),(R (R Z6083 u47 47) u111 111),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u121 Z2100 121),Z7062,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨Z817,(R Z4756 u8 8),Z817,Z817⟩,⟨Z1526,Z6470,Z1526,Z1526⟩,⟨Z2450,Z7405,Z2450,Z2450⟩⟩,⟨⟨(R Z272 u38 38),Z3786,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1003,Z5090,Z1003,Z1003⟩,⟨(R u128 Z1652 128),Z6722,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u37 Z2712 37),Z7665,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u10 Z480 10),Z4088,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1186 85),Z5969,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1894 101),Z6920,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2972⟩,⟨⟨Z687,Z4444,Z687,Z687⟩,⟨(R u27 Z1375 27),Z6145,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2168 u74 74),(R (R Z7090 u47 47) u111 111),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z866 65),(R Z4788 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,(R (R Z6516 u47 47) u111 111),Z1544,Z1544⟩,⟨(R u57 Z2497 57),(R (R Z7448 u47 47) u111 111),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z345,Z3839,Z345,Z345⟩,⟨(R u85 Z1070 85),(R Z5144 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1760,Z6782,Z1760,Z1760⟩,⟨Z2815,Z7742,Z2815,Z2815⟩⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,⟨Z1216,Z5997,Z1216,Z1216⟩,⟨(R u37 Z1961 37),Z6947,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z719 u74 74),Z4512,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1393 91),Z6286,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z7135,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z907,(R Z4832 u8 8),Z907,Z907⟩,⟨(R u27 Z1571 27),Z6572,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7512,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨Z390,Z3879,Z390,Z390⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5354,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1818,Z6820,Z1818,Z1818⟩,(R u57 Z2915 57)⟩,⟨⟨Z618,Z4256,Z618,Z618⟩,⟨Z1244,Z6044,Z1244,Z1244⟩,⟨(R (R Z2033 u8 8) u38 38),Z6990,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3168⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R Z1446 u124 124),Z6320,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2325 u111 111),Z7311,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z801 u8 8),(R (R Z4712 u120 120) u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z6380,Z1509,Z1509⟩,⟨Z2367,Z7368,Z2367,Z2367⟩⟩,⟨⟨Z189,Z3743,Z189,Z189⟩,⟨(R u91 Z970 91),(R (R (R Z4898 u8 8) u120 120) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1632 u64 64),(R (R Z6656 u47 47) u111 111),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2632,Z7633,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z417 1),(R Z4032 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,Z5874,Z1158,Z1158⟩,⟨(R u116 Z1860 116),(R (R Z6869 u47 47) u111 111),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2945 121)⟩,⟨⟨Z675,Z4364,Z675,Z675⟩,⟨(R Z1354 u74 74),Z6113,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2117,Z7072,Z2117,Z2117⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z821,(R Z4761 u8 8),Z821,Z821⟩,⟨Z1530,(R (R Z6476 u47 47) u111 111),Z1530,Z1530⟩,⟨(R (R Z2461 u44 44) u64 64),Z7426,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z297 u69 69),Z3792,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1019 116),Z5115,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6729,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u118 Z2798 118),Z7691,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4108 u120 120),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1190 85),Z5974,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1932 101),Z6924,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z691,(R Z4460 u124 124),Z691,Z691⟩,⟨(R u91 Z1380 91),Z6233,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),Z7112,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z884,(R Z4802 u8 8),Z884,Z884⟩,⟨Z1548,Z6536,Z1548,Z1548⟩,⟨(R Z2537 u117 117),(R (R Z7456 u47 47) u111 111),(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨(R Z349 u69 69),Z3859,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5190 u124 124),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1765,Z6787,Z1765,Z1765⟩,⟨Z2829,Z7757,Z2829,Z2829⟩⟩,⟨⟨(R u10 Z576 10),Z4172,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1225 u8 8),Z6006,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1974 37),(R (R Z6954 u47 47) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z723 u74 74),Z4532,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1399 27),Z6301,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7146,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z920,(R Z4838 u8 8),Z920,Z920⟩,⟨(R u91 Z1585 91),(R (R Z6581 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2582 116),Z7520,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z394,Z3883,Z394,Z394⟩,⟨(R u85 Z1129 85),Z5433,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1831,Z6827,Z1831,Z1831⟩,(R u57 Z2925 57)⟩,⟨⟨Z642,Z4276,Z642,Z642⟩,⟨(R Z1252 u120 120),Z6058,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2044,Z6999,Z2044,Z2044⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z772 u111 111),Z4604,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1473 u21 21),(R (R Z6329 u47 47) u111 111),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2333,Z7318,Z2333,Z2333⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z807,(R Z4728 u124 124),Z807,Z807⟩,⟨Z1513,Z6449,Z1513,Z1513⟩,⟨Z2375,(R (R Z7383 u47 47) u111 111),Z2375,Z2375⟩⟩,⟨⟨Z193,Z3756,Z193,Z193⟩,⟨(R u91 Z980 91),Z4922,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1642 128),(R (R Z6682 u47 47) u111 111),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2677 116),Z7646,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u10 Z460 10),(R Z4048 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 Z1175 85),Z5910,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6889,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z679,Z4388,Z679,Z679⟩,⟨(R Z1358 u74 74),Z6125,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u10 Z2135 10),(R (R Z7077 u47 47) u111 111),(R u10 Z2135 10),(R u10 Z2135 10)⟩,Z3211⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3572,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z826,(R Z4767 u8 8),Z826,Z826⟩,⟨Z1536,Z6497,Z1536,Z1536⟩,⟨(R u128 Z2475 128),Z7434,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z321 u8 8),Z3824,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u116 Z1028 116),(R Z5123 u120 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R Z7700 u47 47) u111 111),(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4124,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,Z5982,Z1201,Z1201⟩,⟨(R u101 Z1936 101),Z6934,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2999⟩,⟨⟨Z705,Z4476,Z705,Z705⟩,⟨(R u91 Z1384 91),Z6249,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z7119,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z892,(R (R Z4809 u8 8) u120 120),Z892,Z892⟩,⟨Z1552,Z6545,Z1552,Z1552⟩,⟨(R (R Z2562 u52 52) u54 54),Z7466,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z381,Z3863,Z381,Z381⟩,⟨Z1106,Z5313,Z1106,Z1106⟩,⟨Z1788,Z6795,Z1788,Z1788⟩,⟨(R (R Z2855 u117 117) u120 120),(R (R Z7782 u47 47) u111 111),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨Z596,Z4188,Z596,Z596⟩,⟨Z1229,(R (R Z6012 u47 47) u111 111),Z1229,Z1229⟩,⟨(R u101 Z1996 101),Z6974,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z732,Z4548,Z732,Z732⟩,⟨(R u27 Z1403 27),Z6309,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2281 37),Z7161,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3670,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z930,(R (R Z4846 u8 8) u124 124),Z930,Z930⟩,⟨(R u91 Z1592 91),Z6593,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u118 Z2586 118),(R (R Z7526 u47 47) u111 111),(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z398,(R Z3984 u8 8),Z398,Z398⟩,⟨Z1133,Z5441,Z1133,Z1133⟩,⟨Z1848,(R (R Z6834 u47 47) u111 111),Z1848,Z1848⟩,(R u121 Z2930 121)⟩,⟨⟨Z650,Z4308,Z650,Z650⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6066,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2059,Z7007,Z2059,Z2059⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨Z777,Z4620,Z777,Z777⟩,⟨Z1483,Z6353,Z1483,Z1483⟩,⟨Z2342,(R (R Z7338 u47 47) u111 111),Z2342,Z2342⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z4747 u8 8) u120 120),Z811,Z811⟩,⟨Z1519,Z6461,Z1519,Z1519⟩,⟨Z2379,Z7400,Z2379,Z2379⟩⟩,⟨⟨Z247,Z3775,Z247,Z247⟩,⟨Z992,Z5060,Z992,Z992⟩,⟨(R u128 Z1648 128),Z6717,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7654,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z471 10),Z4072,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1180,Z5956,Z1180,Z1180⟩,⟨(R (R u37 Z1888 37) u38 38),Z6895,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z683 10),Z4424,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1367 27),Z6134,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2145 108),Z7085,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z830,(R Z4777 u8 8),Z830,Z830⟩,⟨Z1540,Z6512,Z1540,Z1540⟩,⟨(R u108 Z2479 108),Z7442,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨(R u116 Z1033 116),Z5127,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1736,Z6773,Z1736,Z1736⟩,⟨Z2807,Z7721,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z548 91),Z4140,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1208,Z5990,Z1208,Z1208⟩,⟨(R u101 Z1940 101),Z6938,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z712,Z4496,Z712,Z712⟩,⟨(R u91 Z1389 91),Z6264,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z7128,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z901,(R Z4826 u8 8),Z901,Z901⟩,⟨(R u27 Z1560 27),(R (R Z6552 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),Z7502,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,⟨(R (R Z1117 u21 21) u54 54),Z5341,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1813,Z6800,Z1813,Z1813⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),Z7806,(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z609 108),Z4232,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1235,Z6038,Z1235,Z1235⟩,⟨Z2011,Z6982,Z2011,Z2011⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z749 u47 47),Z4568,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1423 91),Z6314,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z7299,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3378⟩⟩,⟨⟨⟨Z172,Z3694,Z172,Z172⟩,⟨Z934,(R Z4857 u8 8),Z934,Z934⟩,⟨Z1606,Z6608,Z1606,Z1606⟩,⟨(R Z2616 u52 52),(R (R Z7534 u47 47) u111 111),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z402,(R Z4000 u8 8),Z402,Z402⟩,⟨(R u118 Z1137 118),Z5462,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6843 u47 47) u111 111),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z666 u69 69),Z4324,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6079,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2063 u120 120),(R (R Z7022 u47 47) u111 111),(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R u118 Z3193 118)⟩,⟨⟨Z783,(R Z4664 u124 124),Z783,Z783⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z7351,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z796,Z4692,Z796,Z796⟩,⟨Z1506,Z6370,Z1506,Z1506⟩,⟨Z2361,Z7362,Z2361,Z2361⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨(R u27 Z954 27),(R Z4887 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1629 u64 64),Z6624,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2626 116),(R (R Z7552 u47 47) u111 111),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4020 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1148,(R Z5713 u120 120),Z1148,Z1148⟩,⟨Z1857,Z6857,Z1857,Z1857⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z672 10),Z4348,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u10 Z1324 10),(R (R Z6084 u47 47) u111 111),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u121 Z2102 121),(R (R Z7063 u47 47) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u128 (R u118 Z3198 118) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z818,(R Z4757 u8 8),Z818,Z818⟩,⟨Z1527,(R (R Z6473 u47 47) u111 111),Z1527,Z1527⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7406 u47 47) u111 111),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z287,Z3787,Z287,Z287⟩,⟨(R Z1011 u52 52),Z5091,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1653,Z6723,Z1653,Z1653⟩,⟨(R u37 Z2714 37),(R (R Z7673 u47 47) u111 111),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z481 10),Z4096,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1187 85),Z5970,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1895 101),Z6921,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z688 10),Z4448,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1377 27),(R (R Z6149 u47 47) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z7093,Z2170,Z2170⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3601,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4794 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1545,Z6525,Z1545,Z1545⟩,⟨(R u57 Z2499 57),Z7451,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z346,Z3845,Z346,Z346⟩,⟨(R u85 Z1079 85),Z5146,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1761,Z6783,Z1761,Z1761⟩,⟨Z2819,(R (R Z7743 u47 47) u111 111),Z2819,Z2819⟩⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,⟨Z1219,Z5998,Z1219,Z1219⟩,⟨(R u37 Z1962 37),Z6949,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z720 u74 74),Z4516,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1395 27),Z6293,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7139,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,(R Z4833 u8 8),Z908,Z908⟩,⟨(R u27 Z1572 27),Z6577,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7513,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,⟨(R u85 Z1126 85),(R Z5427 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1819,Z6821,Z1819,Z1819⟩,(R u57 Z2918 57)⟩,⟨⟨Z621,Z4264,Z621,Z621⟩,⟨(R Z1249 u120 120),Z6046,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6993,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3177⟩,⟨⟨Z761,Z4588,Z761,Z761⟩,⟨Z1447,Z6325,Z1447,Z1447⟩,⟨Z2329,Z7312,Z2329,Z2329⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z803 u8 8),(R Z4716 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1510,(R (R Z6381 u47 47) u111 111),Z1510,Z1510⟩,⟨Z2368,Z7371,Z2368,Z2368⟩⟩,⟨⟨Z190,Z3745,Z190,Z190⟩,⟨(R u91 Z971 91),(R (R Z4901 u8 8) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1636 128),Z6665,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2639,(R (R Z7638 u47 47) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4036 u8 8) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1167,Z5890,Z1167,Z1167⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6872,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2946⟩,⟨⟨(R u10 Z676 10),Z4372,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1355,Z6114,Z1355,Z1355⟩,⟨Z2122,Z7073,Z2122,Z2122⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3550,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z822,(R (R Z4764 u8 8) u120 120),Z822,Z822⟩,⟨Z1532,Z6488,Z1532,Z1532⟩,⟨(R u108 Z2472 108),Z7428,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3803,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1022 116),Z5116,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6734,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 Z2799 118),(R (R Z7692 u47 47) u111 111),(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z512,(R Z4112 u124 124),Z512,Z512⟩,⟨Z1193,Z5975,Z1193,Z1193⟩,⟨(R u101 Z1933 101),Z6926,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z699,Z4464,Z699,Z699⟩,⟨(R u91 Z1381 91),Z6234,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2205 108),(R (R Z7113 u47 47) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z885,(R Z4803 u8 8),Z885,Z885⟩,⟨Z1549,Z6538,Z1549,Z1549⟩,⟨Z2541,Z7459,Z2541,Z2541⟩⟩,⟨⟨(R Z350 u69 69),Z3860,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5199,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1773,(R (R Z6788 u47 47) u111 111),Z1773,Z1773⟩,⟨Z2850,(R (R Z7761 u47 47) u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z577 10),(R Z4176 u120 120),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R Z1226 u8 8),Z6008,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1985 101),Z6957,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u27 Z1400 27),Z6305,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R Z7147 u47 47) u111 111),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3355⟩⟩,⟨⟨⟨Z151,Z3658,Z151,Z151⟩,⟨Z922,(R Z4840 u8 8),Z922,Z922⟩,⟨(R u91 Z1586 91),(R (R Z6582 u47 47) u111 111),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2583 116),Z7522,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z395,Z3885,Z395,Z395⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5434,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6829,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2926 57)⟩,⟨⟨Z643,Z4280,Z643,Z643⟩,⟨(R Z1253 u120 120),Z6060,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2046,Z7001,Z2046,Z2046⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z773 u111 111),(R Z4608 u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u85 Z1475 85),(R (R Z6332 u47 47) u111 111),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2335,Z7333,Z2335,Z2335⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z4733 u8 8),Z808,Z808⟩,⟨Z1515,Z6450,Z1515,Z1515⟩,⟨Z2376,Z7386,Z2376,Z2376⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3760,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z985,(R Z4962 u120 120),Z985,Z985⟩,⟨(R u128 Z1645 128),(R (R Z6683 u47 47) u111 111),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2683 116),(R (R Z7647 u47 47) u111 111),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u10 Z463 10),Z4052,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1176 85),Z5911,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1879 37),Z6891,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z680,(R Z4408 u120 120),Z680,Z680⟩,⟨(R u27 Z1362 27),Z6126,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u10 Z2137 10),Z7080,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3574,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z827,(R Z4768 u8 8),Z827,Z827⟩,⟨Z1537,Z6498,Z1537,Z1537⟩,⟨Z2476,Z7435,Z2476,Z2476⟩⟩,⟨⟨(R Z322 u8 8),Z3826,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1029,(R Z5124 u124 124),Z1029,Z1029⟩,⟨Z1726,(R (R Z6743 u47 47) u111 111),Z1726,Z1726⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7703,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4128,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1202,Z5985,Z1202,Z1202⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6935,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z706,Z4480,Z706,Z706⟩,⟨(R u91 Z1385 91),Z6261,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2253 108),Z7122,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3319⟩⟩,⟨⟨⟨Z113,Z3620,Z113,Z113⟩,⟨Z894,(R (R Z4810 u8 8) u124 124),Z894,Z894⟩,⟨(R u27 Z1554 27),Z6547,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R Z7474 u47 47) u111 111),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨Z1107,Z5314,Z1107,Z1107⟩,⟨Z1791,Z6796,Z1791,Z1791⟩,⟨(R (R Z2856 u117 117) u120 120),Z7785,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z4204,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1230,Z6021,Z1230,Z1230⟩,⟨(R u101 Z1997 101),Z6976,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z735,Z4556,Z735,Z735⟩,⟨(R u27 Z1404 27),Z6310,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),(R (R Z7165 u47 47) u111 111),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3689,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z931,(R Z4847 u8 8),Z931,Z931⟩,⟨(R u91 Z1596 91),Z6594,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,Z7529,Z2594,Z2594⟩⟩,⟨⟨Z399,(R Z3988 u8 8),Z399,Z399⟩,⟨(R u118 Z1134 118),Z5443,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u108 Z1849 108),Z6839,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z654,Z4312,Z654,Z654⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6070,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2060 u120 120),Z7010,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u128 Z3187 128)⟩,⟨⟨Z778,(R Z4640 u124 124),Z778,Z778⟩,⟨(R u85 Z1487 85),Z6355,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2345,Z7343,Z2345,Z2345⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,(R Z4752 u8 8),Z812,Z812⟩,⟨Z1521,Z6463,Z1521,Z1521⟩,⟨Z2380,Z7401,Z2380,Z2380⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3776,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z995,Z5077,Z995,Z995⟩,⟨Z1649,Z6719,Z1649,Z1649⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7655 u47 47) u111 111),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u10 Z472 10),Z4076,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1182,Z5957,Z1182,Z1182⟩,⟨(R u101 Z1889 101),(R (R Z6896 u47 47) u111 111),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u10 Z684 10),Z4428,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1368 27),Z6137,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2154 108),Z7086,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z833 1),(R (R Z4781 u8 8) u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1541,(R (R Z6513 u47 47) u111 111),Z1541,Z1541⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7444,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨(R u116 Z1034 116),Z5136,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1737 u38 38),(R (R Z6774 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2810,(R (R Z7725 u47 47) u111 111),Z2810,Z2810⟩⟩,⟨⟨(R u91 Z554 91),Z4144,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1210,Z5993,Z1210,Z1210⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6940,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z713,(R Z4500 u120 120),Z713,Z713⟩,⟨(R u91 Z1390 91),Z6269,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),Z7129,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z904,(R Z4827 u8 8),Z904,Z904⟩,⟨(R u27 Z1565 27),Z6564,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),Z7504,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R u85 Z1122 85),Z5342,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1814,(R (R Z6801 u47 47) u111 111),Z1814,Z1814⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R Z7810 u47 47) u111 111),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4240 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1238,Z6041,Z1238,Z1238⟩,⟨Z2019,Z6983,Z2019,Z2019⟩,(R u121 Z3150 121)⟩,⟨⟨Z751,Z4572,Z751,Z751⟩,⟨(R u91 Z1425 91),Z6316,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),Z7301,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3380⟩⟩,⟨⟨⟨Z174,Z3696,Z174,Z174⟩,⟨Z935,(R (R Z4864 u8 8) u120 120),Z935,Z935⟩,⟨Z1608,(R (R Z6609 u47 47) u111 111),Z1608,Z1608⟩,⟨(R Z2618 u52 52),Z7537,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z403,(R Z4004 u8 8),Z403,Z403⟩,⟨Z1138,(R (R Z5647 u120 120) u124 124),Z1138,Z1138⟩,⟨(R u108 Z1853 108),Z6846,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z668 u69 69),Z4328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6080,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),Z7025,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3194⟩,⟨⟨Z784,Z4668,Z784,Z784⟩,⟨Z1501,Z6364,Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z7354,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36619 ok36619)
