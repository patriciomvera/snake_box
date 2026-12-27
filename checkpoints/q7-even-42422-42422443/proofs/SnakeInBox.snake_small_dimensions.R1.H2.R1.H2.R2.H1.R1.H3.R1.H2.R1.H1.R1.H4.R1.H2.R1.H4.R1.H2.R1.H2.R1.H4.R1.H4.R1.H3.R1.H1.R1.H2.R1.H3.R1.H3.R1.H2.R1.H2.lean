import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s24373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138555109113976) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 1112503467505221658) (lf 97318121824393) (lf 97318121824393)) (node (lf 761869) (lf 7305703368091958116372) (lf 761869) (lf 761869)) (lf 16980599003)) (node (node (lf 1204243) (lf 8265105201110486532124) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1112511167039520838) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 7305676353091263610912) (lf 1810525) (lf 1810525)) (lf 9482770506747171700960)) (node (node (lf 32437673615379) (lf 8855301945472603127860) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639513) (lf 9445525674049088651272) (lf 8120639513) (lf 8120639513)) (node (lf 1013431976714698912) (lf 9445732855025110859812) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 10551960982613777399830) (lf 806241099449761800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 8781388846397831544844) (lf 12953575599) (lf 12953575599)) (node (lf 16175194289) (lf 9445723861019995635772) (lf 16175194289) (lf 16175194289)) (lf 95667712540696))) (node (node (node (lf 2483101701) (lf 6862999526919656341528) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 1112492473059868708) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 8781587009179482718228) (lf 1744981) (lf 1744981)) (lf 141304224719069)) (node (node (lf 83418980840616371454885892) (lf 9298239963929923944478) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 1071977669606621276) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826911) (lf 8781496943784004911136) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 18143888236557) (lf 8265105220901695832128) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 9445669789237164769288) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143526599) (lf 8191291210914331230250) (lf 131407143526599) (lf 131407143526599)) (lf 3293521)) (node (node (lf 53330676293657) (lf 806234502648332300) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744817) (lf 8781442889593360089100) (lf 141300197744817) (lf 141300197744817)) (node (lf 958563) (lf 8191345275000580702288) (lf 958563) (lf 958563)) (lf 95668115193886))) (node (node (node (lf 2617319431) (lf 9150548914451132366872) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 990890335721455658) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568553951382) (lf 738675007189975066) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099734106334)) (node (node (lf 10671562903) (lf 9371954888128416448552) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 9445363544462503018504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144037465621446814) (lf 9445723845626832846880) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3195163)) (node (node (lf 51129237020685) (lf 8855446071655795523656) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 7674512144379207122956) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442795) (lf 8117459201921619902512) (lf 15772442795) (lf 15772442795)) (lf 3277151)) (node (node (lf 2885984291) (lf 990868890009886732) (lf 2885984291) (lf 2885984291)) (node (lf 14228717700) (lf 8117504218126684389388) (lf 14228717700) (lf 14228717700)) (lf 8389599349) (lf 131952938975276))) (node (node (node (lf 92919001325703) (lf 6862999529118679597084) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 936852081955274803) (lf 12684992653) (lf 12684992653)) (node (lf 53332287234073) (lf 8781541976481743814682) (lf 53332287234073) (lf 53332287234073)) (lf 70926889590897)) (node (node (lf 48932092846089) (lf 9150593961442522431532) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 7305649318299359805448) (lf 1564851) (lf 1564851)) (node (lf 70925010313297) (lf 7674737337554715590692) (lf 70925010313297) (lf 70925010313297)) (lf 3375401)) (node (node (lf 103914654638221) (lf 9372063005305799114848) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472885) (lf 6936696424625011425292) (lf 139101174472885) (lf 139101174472885)) (node (lf 1648386740367253550) (lf 891816086218522684) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3408249)) (node (node (lf 810742502000967812) (lf 846775146168942612) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 7674539170375017906196) (lf 44535120453641) (lf 44535120453641)) (lf 974935) (lf 131954281152576)))) (node (node (node (node (lf 286727) (lf 6641530511643681980440) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 1112479278651703328) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353737) (lf 8781442893991406600212) (lf 132506252353737) (lf 132506252353737)) (lf 17114816699)) (node (node (lf 10134659219) (lf 9371954881531346681884) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 990906279244038224) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709890977949) (lf 9445498665645463912480) (lf 123709890977949) (lf 123709890977949)) (lf 9482761497348356702400)) (node (node (lf 87421711769747) (lf 8855446060660679245876) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 8117414143935113560072) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 7305757423382114566186) (lf 15772475619) (lf 15772475619)) (lf 3277117)) (node (node (lf 122606352326811) (lf 936847137911209992) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 7674611223571009454092) (lf 12819325087) (lf 12819325087)) (node (lf 141303419363537) (lf 8117504250012521594950) (lf 141303419363537) (lf 141303419363537)) (lf 109961363914776))) (node (node (node (lf 9463472261) (lf 8855247886883911794712) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 1112503468176310308) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510330785941) (lf 9445732846229017837588) (lf 121510330785941) (lf 121510330785941)) (lf 16980549821)) (node (node (lf 86321931657349) (lf 7084333443002902364200) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080969475564863656) (lf 5682227753418909384712) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 69825364418591) (lf 8781541979780278698016) (lf 69825364418591) (lf 69825364418591)) (lf 3195149)) (node (node (lf 33537051025429) (lf 9150593972437638709312) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 8191345235418162102280) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16174882985) (lf 1153014971685863466) (lf 16174882985) (lf 16174882985)) (lf 3178841)) (node (node (lf 10625756967207516209176) (lf 806241099718197260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728433) (lf 846753701665669132) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007251) (lf 9445732879214366670928) (lf 2007251) (lf 2007251)) (lf 139648580960286))) (node (node (node (lf 1237127) (lf 9150593950447406153752) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 891811144321777712) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287348821) (lf 6936768489915630878746) (lf 53332287348821) (lf 53332287348821)) (lf 9408965512754617893054)) (node (node (lf 14429642899) (lf 6862999537914772619308) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 8117233999950018412552) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690051153) (lf 7674611236765148987428) (lf 53332690051153) (lf 53332690051153)) (lf 3326235)) (node (node (lf 88521223397517) (lf 9371954912317672259668) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 8781316788803793485836) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980517037) (lf 8117504237917893689392) (lf 16980517037) (lf 16980517037)) (lf 3424613)) (node (node (lf 15235113123) (lf 999897532962947084) (lf 15235113123) (lf 15235113123)) (node (lf 1468229559387750471) (lf 990868890010189836) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 8389566517) (lf 102266661453876))) (node (node (node (lf 900812293645844612) (lf 7084387479601361141788) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637904994347) (lf 103366106218556) (lf 34637904994347) (lf 34637904994347)) (node (lf 103972048137830297584074776) (lf 8781587012478017601562) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 70926889525313)) (node (node (lf 88520954912905) (lf 9298276000423524368428) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 8191093033839028895752) (lf 1564823) (lf 1564823)) (node (lf 53332287299617) (lf 9445624768634053771300) (lf 53332287299617) (lf 53332287299617)) (lf 3244331)) (node (node (lf 121506572181645) (lf 9372063014101892137072) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 8117288045344570212364) (lf 139100905971869) (lf 139100905971869)) (node (lf 1080995317913796782) (lf 9445624781828193304636) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3219847)) (node (node (lf 15503532199) (lf 98416223518740) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 7674566191972782178324) (lf 1646791) (lf 1646791)) (lf 2023639) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 7822122132363240767512) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1112497970349654048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16107962577) (lf 8117414150532183326740) (lf 16107962577) (lf 16107962577)) (lf 70926889361469)) (node (node (lf 7748434236364146507923) (lf 9298275991627431346204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 1112519963803762768) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218709) (lf 792721501253402656) (lf 139103322218709) (lf 139103322218709)) (lf 3260675)) (node (node (lf 120409073901723) (lf 9298023806540972556346) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 7674737322161552801800) (lf 12416524441) (lf 12416524441)) (node (lf 195719848542244) (lf 8191201138921783656490) (lf 195719848542244) (lf 195719848542244)) (lf 3211591)) (node (node (lf 10671579287) (lf 1071955126732570632) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 8781415867995595816972) (lf 17114325151) (lf 17114325151)) (node (lf 1974449) (lf 1071965570348023878) (lf 1974449) (lf 1974449)) (lf 131951596797976))) (node (node (node (lf 10000375941) (lf 8265006119719660945432) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1112511164757819428) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206549) (lf 6493974574551758274586) (lf 134705007206549) (lf 134705007206549)) (lf 70927023726687)) (node (node (lf 6641530511650192507012) (lf 7084387486198430908456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417811) (lf 6493884492663606050824) (lf 417811) (lf 417811)) (node (lf 123710025195735) (lf 8191291205416773091360) (lf 123710025195735) (lf 123710025195735)) (lf 3391763)) (node (node (lf 51131384569883) (lf 9298239982621621616704) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 9445804897225986129928) (lf 35738222026805) (lf 35738222026805)) (node (lf 136355549610152) (lf 7305757426680649449520) (lf 136355549610152) (lf 136355549610152)) (lf 3178845)) (node (node (lf 123705863954585) (lf 891811141905858572) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 9445579719443640451084) (lf 141300197695649) (lf 141300197695649)) (node (lf 2023603) (lf 1153042459476590680) (lf 2023603) (lf 2023603)) (lf 102265856147496))) (node (node (node (lf 1122313) (lf 6420223628153316507676) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 98418102566960) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 9445525683944693301274) (lf 66526963769431) (lf 66526963769431)) (lf 70927023841377)) (node (node (lf 7895918115861830975622) (lf 7084387488397454164012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 6272613635771236352008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010329689) (lf 7674638258362913259556) (lf 70925010329689) (lf 70925010329689)) (lf 3244321)) (node (node (lf 103914386186389) (lf 9298167937122211463254) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899919622172) (lf 6936669403027247153164) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16913350828) (lf 990888681219489840) (lf 16913350828) (lf 16913350828)) (lf 3285391)) (node (node (lf 55528357437477) (lf 1153019920293822476) (lf 55528357437477) (lf 55528357437477)) (node (lf 118210990497927) (lf 8191345237617185357836) (lf 118210990497927) (lf 118210990497927)) (lf 16712114389) (lf 136351522422836))) (node (node (node (lf 11543879812) (lf 9150422815860589019164) (lf 11543879812) (lf 11543879812)) (node (lf 11879702699) (lf 999902483382517820) (lf 11879702699) (lf 11879702699)) (node (lf 16846135515) (lf 1071941381092212762) (lf 16846135515) (lf 16846135515)) (lf 70926084087873)) (node (node (lf 6789122479188201341064) (lf 7822284274044454305838) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023575) (lf 765686709349597192) (lf 2023575) (lf 2023575)) (node (lf 141302345490653) (lf 8781587017975575740452) (lf 141302345490653) (lf 141302345490653)) (lf 3178801)) (node (node (lf 8117288054694580748428) (lf 1112466082901360648) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9298023808194401697948) (lf 6272631652368769122316) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70926084202577) (lf 8781587031169715273788) (lf 70926084202577) (lf 70926084202577)) (lf 3441021)) (node (node (lf 15503581351) (lf 1112477079225761818) (lf 15503581351) (lf 15503581351)) (node (lf 1712329) (lf 7305649324896429572116) (lf 1712329) (lf 1712329)) (lf 13872496543863466033208) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 8264916047727113371672) (lf 1335443) (lf 1335443)) (node (lf 1342104577880981547) (lf 1112519960582537248) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14698586323) (lf 8781541973183208931348) (lf 14698586323) (lf 14698586323)) (lf 17249050875)) (node (node (lf 83417800140907063963435012) (lf 8855247890182446678046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126824) (lf 120952453791795) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1135030266232520916) (lf 7674692299359418548256) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3383707)) (node (node (lf 981886983818403986) (lf 9372026955618059157562) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 936823495189987336) (lf 1531963) (lf 1531963)) (node (lf 16040911075) (lf 8117459198623085019178) (lf 16040911075) (lf 16040911075)) (lf 3342663)) (node (node (lf 14966841503) (lf 720652909616037900) (lf 14966841503) (lf 14966841503)) (node (lf 70922862567457) (lf 7674638245168773726220) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248952529) (lf 990906273405534288) (lf 17248952529) (lf 17248952529)) (lf 94568469331996))) (node (node (node (lf 1220741) (lf 9150485864056349065240) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 1112497971020742698) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721031) (lf 8117288053041151606810) (lf 52232775721031) (lf 52232775721031)) (lf 141304358985919)) (node (node (lf 2080579607) (lf 9150449844055423057960) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 630578720528236552) (lf 1466515) (lf 1466515)) (node (lf 122610245099679) (lf 999887084515426336) (lf 122610245099679) (lf 122610245099679)) (lf 3277077)) (node (node (lf 33537319477261) (lf 9372081002112122585152) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 6272559594774731063308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925291) (lf 8191201142220318539824) (lf 1925291) (lf 1925291)) (lf 3293533)) (node (node (lf 1008911880453079196) (lf 936825696293617676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595480224) (lf 8191246158425383026700) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1859795) (lf 98967589650476))) (node (node (node (lf 9740205152082650513412) (lf 6862963500321660567580) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686285) (lf 1153019922709741616) (lf 11879686285) (lf 11879686285)) (node (lf 66526426882073) (lf 8191201130125690634266) (lf 66526426882073) (lf 66526426882073)) (lf 70927023808577)) (node (node (lf 48930482233365) (lf 9298023798844391161900) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564857) (lf 7674566185375712411656) (lf 1564857) (lf 1564857)) (node (lf 70925010329633) (lf 846766895805202468) (lf 70925010329633) (lf 70925010329633)) (lf 3195173)) (node (node (lf 121508719730843) (lf 9150666047623862812768) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 9445426597056309575692) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129856897071) (lf 8781641067768174051376) (lf 62129856897071) (lf 62129856897071)) (lf 3441009)) (node (node (lf 6641602578041397330052) (lf 1112477078823108628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 9445732841830971326476) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16443416757) (lf 123157785346106))) (node (node (node (lf 1294470) (lf 9150449837458353291292) (lf 1294470) (lf 1294470)) (node (lf 16040468655) (lf 1153057306910392380) (lf 16040468655) (lf 16040468655)) (node (lf 14967070875) (lf 7674584212968361459744) (lf 14967070875) (lf 14967070875)) (lf 141304224751841)) (node (node (lf 828750302635278472) (lf 9372026949020989390894) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 792708307113869320) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490593) (lf 1153011673150980132) (lf 141302345490593) (lf 141302345490593)) (lf 3391797)) (node (node (lf 8117414157133615890572) (lf 1112477078017802248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592287) (lf 7674584201973245181964) (lf 4362592287) (lf 4362592287)) (node (lf 1657395039200477232) (lf 1071960072789884988) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 85772107743256)) (node (node (lf 31338833158153) (lf 846775146571595802) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925339) (lf 9445471637450629873684) (lf 1925339) (lf 1925339)) (lf 1153058410315284664) (lf 139653010145376))))) (node (node (node (node (node (lf 155653) (lf 139654620758136) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 1071955127940530202) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 16980598971)) (node (node (lf 1543675923) (lf 8855446047466539712540) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 1071965574978715718) (lf 16040583343) (lf 16040583343)) (node (lf 68725718556701) (lf 7674611234566125731872) (lf 68725718556701) (lf 68725718556701)) (lf 9482770506747171700928)) (node (node (lf 1270031589472165906) (lf 9371810779537410097204) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953526453) (lf 7305757404690416893960) (lf 12953526453) (lf 12953526453)) (node (lf 9445746397716005126304) (lf 7305703380186586021930) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424567)) (node (node (lf 88521357615255) (lf 846775145363636232) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575583) (lf 9445471633052583362572) (lf 12953575583) (lf 12953575583)) (node (lf 17248952559) (lf 9445732868219250393148) (lf 17248952559) (lf 17248952559)) (lf 98966247473176))) (node (node (node (lf 1409392645) (lf 7084360455804573614104) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438178) (lf 1112497970618089508) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51133264076821) (lf 9445669795834234535956) (lf 51133264076821) (lf 51133264076821)) (lf 17249050845)) (node (node (lf 83418980840616371656237060) (lf 6420241649148895789096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026328744) (lf 1112519964609069148) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 69825498701911) (lf 9445579730438756728864) (lf 69825498701911) (lf 69825498701911)) (lf 3293449)) (node (node (lf 33537319477275) (lf 9150548936441364922432) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 990866690986934280) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870067985174806694) (lf 8781587021274110623786) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342673)) (node (node (lf 10625612834976808796184) (lf 1112479277309526028) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744801) (lf 9445525676248111906828) (lf 141300197744801) (lf 141300197744801)) (node (lf 1007715) (lf 8781641085360360095824) (lf 1007715) (lf 1007715)) (lf 98966650126366))) (node (node (node (lf 4764803079) (lf 9371909843336049639448) (lf 4764803079) (lf 4764803079)) (node (lf 11879686315) (lf 1071955129014272042) (lf 11879686315) (lf 11879686315)) (node (lf 1108003719927611542) (lf 8117306067439661121562) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099734106302)) (node (node (lf 10268893319) (lf 7084333445201925619756) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 5903624711100845686792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144036915530088606) (lf 9445732852826087604256) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244315)) (node (node (lf 51131384569877) (lf 9150593976835685220424) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 666609716570521612) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846250155) (lf 8781541988576371720240) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 11476967587) (lf 990890333708189708) (lf 11476967587) (lf 11476967587)) (node (lf 1638532) (lf 8191291194421656813580) (lf 1638532) (lf 1638532)) (lf 8121131093) (lf 139649520484396))) (node (node (node (lf 92919001325701) (lf 7084360458003596869660) (lf 92919001325701) (lf 92919001325701)) (node (lf 6936768500368374268044) (lf 936852088599216188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769369) (lf 936833390794637338) (lf 66526963769369) (lf 66526963769369)) (lf 70926889590881)) (node (node (lf 84628054252200188107210772) (lf 9371954890327439704108) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466535) (lf 7674584199774221926408) (lf 1466535) (lf 1466535)) (node (lf 53332555735073) (lf 891802892078989348) (lf 53332555735073) (lf 53332555735073)) (lf 3408169)) (node (node (lf 121506840682637) (lf 9372081019704308629600) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557073053) (lf 7305631306099873546252) (lf 106115557073053) (lf 106115557073053)) (node (lf 140203907735787) (lf 8117459208518689669180) (lf 140203907735787) (lf 140203907735787)) (lf 3424633)) (node (node (lf 810742502202318980) (lf 891811142442729492) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 48933166964745) (lf 8117261028144852451348) (lf 48933166964745) (lf 48933166964745)) (lf 2040055) (lf 136352327729216)))) (node (node (node (node (lf 286739) (lf 6862891440528599253016) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 806241101060374560) (lf 101716705222793) (lf 101716705222793)) (node (lf 131956429430984) (lf 9445525680646158417940) (lf 131956429430984) (lf 131956429430984)) (lf 16846250171)) (node (node (lf 10403094675) (lf 9150666010240467468316) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 1112510068198965328) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053766869) (lf 6936768493214165762080) (lf 139103053766869) (lf 139103053766869)) (lf 3162371)) (node (node (lf 120407194837147) (lf 9150593965840568942644) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 8191201120230085984264) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 7674692304856976687146) (lf 15504007331) (lf 15504007331)) (lf 3309885)) (node (node (lf 10805829783) (lf 1112503466297262088) (lf 10805829783) (lf 10805829783)) (node (lf 17114325179) (lf 765688908372852748) (lf 17114325179) (lf 17114325179)) (node (lf 141303419363505) (lf 8191291226307494019142) (lf 141303419363505) (lf 141303419363505)) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 9297969744653746339864) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 98417297260580) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 9445804903823055896596) (lf 14295916693) (lf 14295916693)) (lf 16980353213)) (node (node (lf 99516339658901) (lf 9297942731852075089960) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 5903588682303826657288) (lf 434227) (lf 434227)) (node (lf 1576329145255452758) (lf 9445624766435030515744) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3244301)) (node (node (lf 51129237069845) (lf 9298167925027583557696) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 8781641045777941495816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711753897) (lf 8191345254109859774506) (lf 16711753897) (lf 16711753897)) (lf 3211609)) (node (node (lf 88521357631641) (lf 1112485874379390988) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197728417) (lf 8117414146134136815628) (lf 141300197728417) (lf 141300197728417)) (node (lf 2007219) (lf 9445804936808404729936) (lf 2007219) (lf 2007219)) (lf 94569274638376))) (node (node (node (lf 1368199) (lf 9371954879332323426328) (lf 1368199) (lf 1368199)) (node (lf 12684992683) (lf 1112497971423395888) (lf 12684992683) (lf 12684992683)) (node (lf 66526426882133) (lf 7674638252865355120666) (lf 66526426882133) (lf 66526426882133)) (lf 2105473)) (node (node (lf 10671546503) (lf 7084360466799689891884) (lf 10671546503) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 5903651732698609958920) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 70925010329693) (lf 8117333094534983532580) (lf 70925010329693) (lf 70925010329693)) (lf 3440927)) (node (node (lf 103914654638235) (lf 9372026969911710318676) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538661785629) (lf 9445399575458545303564) (lf 33538661785629) (lf 33538661785629)) (node (lf 16913400042) (lf 8191291214212866113584) (lf 16913400042) (lf 16913400042)) (lf 3457381)) (node (node (lf 8338730055520019054755) (lf 1112511163147206668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468220762355195910) (lf 999876089399148556) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7852564565) (lf 105565196386356))) (node (node (node (lf 1155085) (lf 7379535384781250838556) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 135802303217724) (lf 61026184060971) (lf 61026184060971)) (node (lf 103972048137830297449857048) (lf 9445669799132769419290) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 70926621089889)) (node (node (lf 101715631349909) (lf 9372062976718496792620) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023615) (lf 9445471630853560107016) (lf 2023615) (lf 2023615)) (node (lf 70925010280481) (lf 936838888352776228) (lf 70925010280481) (lf 70925010280481)) (lf 3260715)) (node (node (lf 121508719730837) (lf 9372081028500401651824) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 8191075021639542636556) (lf 139100905906333) (lf 139100905906333)) (node (lf 1144046262788374702) (lf 936852082492309564) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3375485)) (node (node (lf 11745419427) (lf 990890334245060628) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 8117288049742616723476) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 123159664394326)))) (node (node (node (node (lf 1335429) (lf 8264843990133075312664) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 936847139521822752) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8191201126827155750932) (lf 5839167571) (lf 5839167571)) (lf 14020102025499227619420)) (node (node (lf 1220629) (lf 9372062967922403770396) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 1153035862406725683) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709890928797) (lf 8117360113933724549152) (lf 123709890928797) (lf 123709890928797)) (lf 3293443)) (node (node (lf 837756402579759250) (lf 9298059835337991585850) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 8117459179931387346952) (lf 16711622825) (lf 16711622825)) (node (lf 195720855199780) (lf 8781496949281563050026) (lf 195720855199780) (lf 195720855199780)) (lf 3227975)) (node (node (lf 12819095707) (lf 806225706555179020) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 9445498654650347634700) (lf 1581121) (lf 1581121)) (node (lf 17248952529) (lf 8191345269503022563398) (lf 17248952529) (lf 17248952529)) (lf 136349643374616))) (node (node (node (lf 11074117765) (lf 9298023787849274884120) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 806241101731463210) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416725) (lf 7305631313796454940698) (lf 16443416725) (lf 16443416725)) (lf 69826438225983)) (node (node (lf 7822122132367603810436) (lf 7822284270745919422504) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482931) (lf 6936606350433440595976) (lf 1482931) (lf 1482931)) (node (lf 123710025162911) (lf 8781587015776552484896) (lf 123710025162911) (lf 123710025162911)) (lf 3178773)) (node (node (lf 18143888187405) (lf 9372026958916594040896) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026797) (lf 5682263784414951669772) (lf 35738222026797) (lf 35738222026797)) (node (lf 1958123) (lf 7674692308155511570480) (lf 1958123) (lf 1958123)) (lf 3195229)) (node (node (lf 123708011454623) (lf 1112497969007476748) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 7674737324360576057356) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056419) (lf 1153043558988234840) (lf 2056419) (lf 2056419)) (lf 105564391079976))) (node (node (node (lf 22541666164743) (lf 7084306414808068325404) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879686309) (lf 990890336124108848) (lf 11879686309) (lf 11879686309)) (node (lf 53332287348761) (lf 7674692296060883664922) (lf 53332287348761) (lf 53332287348761)) (lf 70927023841345)) (node (node (lf 1253401) (lf 8265006130714777223212) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 6493974564656153624584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690018337) (lf 8117360116132747804708) (lf 53332690018337) (lf 53332690018337)) (lf 3277089)) (node (node (lf 121506572230805) (lf 9371954913417183887446) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714816837451367415836) (lf 7674539165976971395084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16913399980) (lf 1071953475720118320) (lf 16913399980) (lf 16913399980)) (lf 3309935)) (node (node (lf 55528894308389) (lf 1153057303689166860) (lf 55528894308389) (lf 55528894308389)) (node (lf 126458200129735) (lf 8781641047976964751372) (lf 126458200129735) (lf 126458200129735)) (lf 16712114357) (lf 138550545711156))) (node (node (node (lf 11544002701) (lf 7896071240443822080028) (lf 11544002701) (lf 11544002701)) (node (lf 131403519221931) (lf 1112511166368432188) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832853147) (lf 1153006175592841242) (lf 14832853147) (lf 14832853147)) (lf 141304359002337)) (node (node (lf 720660063086346376) (lf 8265006131814288850990) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361316282518) (lf 8117333079141820743688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025212065) (lf 9445669804630327558180) (lf 123710025212065) (lf 123710025212065)) (lf 3211569)) (node (node (lf 8117414157133615939732) (lf 806225706286743560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298023808194401632412) (lf 6493992581253686394892) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70926084202545) (lf 9445669817824467091516) (lf 70926084202545) (lf 70926084202545)) (lf 3539325)) (node (node (lf 1384489) (lf 806234503587856410) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 7674584206371291693076) (lf 14027399305) (lf 14027399305)) (lf 13872528070710259286072) (lf 131956428636256)))) (node (node (node (node (lf 89070240841860) (lf 8855211858086892765208) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342104577746755618) (lf 806237802793877540) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14295916691) (lf 936830092259754004) (lf 14295916691) (lf 14295916691)) (lf 16980599005)) (node (node (lf 83418980732527781374738436) (lf 8265006123018195828766) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678124) (lf 120954265763928) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008927827197329564) (lf 846764696781946912) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178761)) (node (node (lf 981886983952621714) (lf 9372080998813587701818) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638710399019) (lf 8117504215927661133832) (lf 34638710399019) (lf 34638710399019)) (node (lf 15504007367) (lf 8781541985277836836906) (lf 15504007367) (lf 15504007367)) (lf 3178833)) (node (node (lf 8191210140627843104918) (lf 806232303625043980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862469153) (lf 792710506137124876) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248952497) (lf 999913472794493008) (lf 17248952497) (lf 17248952497)) (lf 98966515908636))) (node (node (node (lf 1351813) (lf 8265096191712208519192) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 936842186350551082) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 8191075029336124031002) (lf 48934106488855) (lf 48934106488855)) (lf 141304358887647)) (node (node (lf 5838675991) (lf 9298023796645367906344) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 8117197971152999383048) (lf 1482805) (lf 1482805)) (node (lf 1144037465621479638) (lf 1153009474127724576) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293461)) (node (node (lf 51129505521677) (lf 8265105225299742343240) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 6493920523659648335884) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943843) (lf 9445579739234849751088) (lf 16040943843) (lf 16040943843)) (lf 3162463)) (node (node (lf 1008911880453079192) (lf 1112503466565697548) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933327044768) (lf 8781541968785162420236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1859763) (lf 102266124582956))) (node (node (node (lf 79791760605869319544422404) (lf 7084324429206577840156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 1153057306105086000) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769429) (lf 9445579727140221845530) (lf 66526963769429) (lf 66526963769429)) (lf 70927023743073)) (node (node (lf 48929945329673) (lf 9371810775139363586092) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515687) (lf 8117288043145546956808) (lf 1515687) (lf 1515687)) (node (lf 53332555800657) (lf 8117414159328276348964) (lf 53332555800657) (lf 53332555800657)) (lf 3227941)) (node (node (lf 88521223348365) (lf 9298240000213807661152) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021045) (lf 6051252709085342334988) (lf 139100906021045) (lf 139100906021045)) (node (lf 69826572574767) (lf 9445723854422925869104) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)) (node (node (lf 810742502202319010) (lf 806234503185203220) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 126458200121478) (lf 9445804899425009385484) (lf 126458200121478) (lf 126458200121478)) (lf 991351) (lf 138550948364346))) (node (node (node (lf 1425542) (lf 9298023790048298139676) (lf 1425542) (lf 1425542)) (node (lf 11745452199) (lf 936857586157355078) (lf 11745452199) (lf 11745452199)) (node (lf 14698569883) (lf 738678305724858400) (lf 14698569883) (lf 14698569883)) (lf 141304224751809)) (node (node (lf 828750302635262088) (lf 7084387492795500675124) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120705081) (lf 8117360100739585015816) (lf 8120705081) (lf 8120705081)) (node (lf 123709890896033) (lf 8191345250811324891172) (lf 123709890896033) (lf 123709890896033)) (lf 3473717)) (node (node (lf 1302559) (lf 806234502379896840) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 738667310608580620) (lf 8523341871) (lf 8523341871)) (node (lf 1974511) (lf 1153024867290513468) (lf 1974511) (lf 1974511)) (lf 86871619387416)) (node (node (lf 31339370061833) (lf 891811142845382682) (lf 31339370061833) (lf 31339370061833)) (node (lf 1917146) (lf 7674611227969055965204) (lf 1917146) (lf 1917146)) (lf 8523849851) (lf 136355548954736))))) (node (node (node (node (node (lf 286725) (lf 139654889193596) (lf 286725) (lf 286725)) (node (lf 11879653541) (lf 1112519960179884058) (lf 11879653541) (lf 11879653541)) (node (lf 7584096337) (lf 792714904183635988) (lf 7584096337) (lf 7584096337)) (lf 17114816747)) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 114361222496336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12839492374438441811996) (lf 765699903489130528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9482770506746634698944)) (node (node (lf 1270046982769180699) (lf 7896107282434980642868) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416622761) (lf 7674692286165279014920) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564843680) (lf 7674638261661448142890) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178813)) (node (node (lf 10805829787) (lf 891811141637423112) (lf 10805829787) (lf 10805829787)) (node (lf 17114341567) (lf 6936741460621285212172) (lf 17114341567) (lf 17114341567)) (node (lf 16175194321) (lf 9445804925813288452156) (lf 16175194321) (lf 16175194321)) (lf 102264782405656))) (node (node (node (lf 2483134469) (lf 8264952076524132401176) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064430763) (lf 936838887815667748) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 102762974726248130400632852) (lf 990873288056700948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249050813)) (node (node (lf 86321931657363) (lf 6641602578033813061672) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880044) (lf 1153057309192093790) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332690001951) (lf 7674737335355692335136) (lf 53332690001951) (lf 53332690001951)) (lf 3326217)) (node (node (lf 51129505521691) (lf 1008911876358930496) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001260044443) (lf 1071931485487562760) (lf 138001260044443) (lf 138001260044443)) (node (lf 16175128777) (lf 9445669807928862441514) (lf 16175128777) (lf 16175128777)) (lf 3391829)) (node (node (lf 10625756950164884652056) (lf 806237801183264780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171361) (lf 7305757406889440149516) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056437) (lf 9445723872015111913552) (lf 2056437) (lf 2056437)) (lf 117658348077086))) (node (node (node (lf 1122439) (lf 1008889886126374936) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 846775148047990832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553853078) (lf 7674611231267590848538) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445881521099733975230)) (node (node (lf 14429659287) (lf 8264925065921484406828) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 6051198663690790535176) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 9445804910420125663264) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 51131384569869) (lf 9371954905720602493000) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 8117234002149041668108) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175161517) (lf 9445624775231123537968) (lf 16175161517) (lf 16175161517)) (lf 3342687)) (node (node (lf 15235063971) (lf 990868891822161932) (lf 15235063971) (lf 15235063971)) (node (lf 1736836) (lf 8781587004781436207116) (lf 1736836) (lf 1736836)) (lf 8121131061) (lf 105564793733166))) (node (node (node (lf 756688309476966532) (lf 7379508363183486566428) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 936852084572684348) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 8117504225823265783834) (lf 66526426767385) (lf 66526426767385)) (lf 70926889590849)) (node (node (lf 88520954929301) (lf 9150666019036560490540) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 738665111585325064) (lf 1466519) (lf 1466519)) (node (lf 70925010313249) (lf 8117459195324550135844) (lf 70925010313249) (lf 70925010313249)) (lf 3162411)) (node (node (lf 121508719763613) (lf 1144046255204073572) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472877) (lf 7674566187574735667212) (lf 139101174472877) (lf 139101174472877)) (node (lf 140203907735727) (lf 8191246184813662093372) (lf 140203907735727) (lf 140203907735727)) (lf 3449251)) (node (node (lf 3154452519) (lf 936847138716516372) (lf 3154452519) (lf 3154452519)) (node (lf 48933703852041) (lf 6051252713483388846100) (lf 48933703852041) (lf 48933703852041)) (lf 2089207) (lf 138551351017536)))) (node (node (node (node (lf 1161947396767268868) (lf 7084252369413516525592) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 12416589993) (lf 1112485875721568288) (lf 12416589993) (lf 12416589993)) (node (lf 15034097864) (lf 7674692292762348781588) (lf 15034097864) (lf 15034097864)) (lf 16846119099)) (node (node (lf 10403111059) (lf 9298239962830412316700) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 1112511167710609488) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733455517) (lf 7305703374689027883040) (lf 121510733455517) (lf 121510733455517)) (lf 3195139)) (node (node (lf 102814874558611) (lf 9371954894725486215220) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 8781496930589865377800) (lf 12953526425) (lf 12953526425)) (node (lf 128658297348258) (lf 846770194340085802) (lf 128658297348258) (lf 128658297348258)) (lf 3350935)) (node (node (lf 12819112095) (lf 98415418212360) (lf 12819112095) (lf 12819112095)) (node (lf 12819226783) (lf 8117333081340843999244) (lf 12819226783) (lf 12819226783)) (node (lf 2105585) (lf 8781587036667273412678) (lf 2105585) (lf 2105585)) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 7084387477402337886232) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 135800692604964) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 6051252716781923729434) (lf 16443482325) (lf 16443482325)) (lf 9445872513900345000124)) (node (node (lf 117108525703317) (lf 9371729708147047514152) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 6051162634893771505672) (lf 483379) (lf 483379)) (node (lf 1576312652513853470) (lf 936836689329520672) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3260685)) (node (node (lf 33537051025421) (lf 9371954901322555981888) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 8781650052977196253192) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136355549855944) (lf 8781641064469639168042) (lf 136355549855944) (lf 136355549855944)) (lf 3227993)) (node (node (lf 106113677910173) (lf 846775145632071692) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 8191201122429109239820) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023651) (lf 999920069864292440) (lf 2023651) (lf 2023651)) (lf 95668786282536))) (node (node (node (lf 1630343) (lf 9372026936926361485336) (lf 1630343) (lf 1630343)) (node (lf 11611234445) (lf 936847140595564592) (lf 11611234445) (lf 11611234445)) (node (lf 48934106603545) (lf 792718202718519322) (lf 48934106603545) (lf 48934106603545)) (lf 70927023841401)) (node (node (lf 14429708439) (lf 8264952087519248678956) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 7674539163777948139528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690051105) (lf 8781415881189735350308) (lf 53332690051105) (lf 53332690051105)) (lf 3178785)) (node (node (lf 121506840682651) (lf 8855446079352376918102) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810909) (lf 5903651734897633214476) (lf 68723570810909) (lf 68723570810909)) (node (lf 16108044460) (lf 8781587024572645507120) (lf 16108044460) (lf 16108044460)) (lf 3211631)) (node (node (lf 1351717) (lf 1071955127001006092) (lf 1351717) (lf 1351717)) (node (lf 1468229558448218118) (lf 1071933684510818316) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7852564533) (lf 123157382692916))) (node (node (node (lf 1206988891270258692) (lf 7822257242551085383708) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026049810471) (lf 990895284127760444) (lf 61026049810471) (lf 61026049810471)) (node (lf 14967087323) (lf 990876586591584282) (lf 14967087323) (lf 14967087323)) (lf 70926621089857)) (node (node (lf 101715094446217) (lf 9372080991117006307372) (lf 101715094446217) (lf 101715094446217)) (node (lf 1368215) (lf 7305676339897124077576) (lf 1368215) (lf 1368215)) (node (lf 70925010214945) (lf 8117504231320823922724) (lf 70925010214945) (lf 70925010214945)) (lf 3309867)) (node (node (lf 121508719730829) (lf 9372081032898448162936) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 8781370831999322030092) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1144046262788341934) (lf 8117504244514963456060) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3391869)) (node (node (lf 15503515811) (lf 1071955127537877012) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 6272631656766815633428) (lf 14027399367) (lf 14027399367)) (lf 13872528070710259515480) (lf 14362116182)))) (node (node (node (node (lf 1204359) (lf 6346436649659320827928) (lf 1204359) (lf 1204359)) (node (lf 10994520702001000833058) (lf 1112503467907874848) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5839151123) (lf 9445579723841686962196) (lf 5839151123) (lf 5839151123)) (lf 14020102025499227422780)) (node (node (lf 46731190542357) (lf 9372080982320913285148) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681343016) (lf 1153035865829670992) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218653) (lf 8191147090228696973344) (lf 139103322218653) (lf 139103322218653)) (lf 3318163)) (node (node (lf 981871590655615122) (lf 9371954898024021098554) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 8781541966586139164680) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 7674737340853250474026) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 14966579355) (lf 806229005090111500) (lf 14966579355) (lf 14966579355)) (node (lf 35738221944865) (lf 6936768482219049484300) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248952497) (lf 8781641079862801956934) (lf 17248952497) (lf 17248952497)) (lf 138548666662936))) (node (node (node (lf 1155205) (lf 7896107267041817853976) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 846775147645337642) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364884) (lf 7674566195271317061658) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 115457138711704186634747966)) (node (node (lf 7822230218758660702340) (lf 7896071247040891846696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 7305541231908302716936) (lf 1532083) (lf 1532083)) (node (lf 140202833862815) (lf 9445669802431304302624) (lf 140202833862815) (lf 140202833862815)) (lf 3195157)) (node (node (lf 33537319477269) (lf 9298276011418640646208) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 5903624713299868942348) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925347) (lf 846773492874969136) (lf 1925347) (lf 1925347)) (lf 3244381)) (node (node (lf 123708011454621) (lf 936825693676134412) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 891789697939456012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056403) (lf 9445732885811436437596) (lf 2056403) (lf 2056403)) (lf 131952670539816))) (node (node (node (lf 9740061028098481635332) (lf 8855193845887406506012) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 1112510066051481648) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882121) (lf 846761398247063578) (lf 66526426882121) (lf 66526426882121)) (lf 70927023808625)) (node (node (lf 18143619768329) (lf 8855301941074556616748) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123072213014) (lf 6936696422425988169736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329681) (lf 7305757420083579682852) (lf 70925010329681) (lf 70925010329681)) (lf 3293473)) (node (node (lf 103914386186381) (lf 9372026971011221946454) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 693631314334793740) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1957999) (lf 1153018270220746800) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 55528894341157) (lf 806229005626982420) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661167575174) (lf 9445723834631716569100) (lf 117661167575174) (lf 117661167575174)) (lf 16980549845) (lf 139650057355316))) (node (node (node (lf 94568470126724) (lf 8265006121918684200988) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 1071960077420576828) (lf 11879702695) (lf 11879702695)) (node (lf 14967070931) (lf 8191345245313766752282) (lf 14967070931) (lf 14967070931)) (lf 141304359002305)) (node (node (lf 828750302635278484) (lf 8855301942174068244526) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 6936768480020026228744) (lf 1515577) (lf 1515577)) (node (lf 141302345490641) (lf 990882084149723172) (lf 141302345490641) (lf 141302345490641)) (lf 3260721)) (node (node (lf 8117414157133615939724) (lf 806229004821676040) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298010295745849426076) (lf 6936714439023520940044) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856716849) (lf 990895278289256508) (lf 62129856716849) (lf 62129856716849)) (lf 3359103)) (node (node (lf 22542605918217) (lf 1112479278249050138) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646729) (lf 8117306064141126238228) (lf 1646729) (lf 1646729)) (lf 17249018101) (lf 136354475212896)))) (node (node (node (node (lf 872488965) (lf 9371720692151699734552) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 806241101328810020) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698602707) (lf 8117504222524730900500) (lf 14698602707) (lf 14698602707)) (lf 16980598973)) (node (node (lf 83418980840616371656237074) (lf 8855446048566051340318) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333661736) (lf 135804450734168) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1135030266232520860) (lf 8117414157129253093408) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3211529)) (node (node (lf 1286173) (lf 8265042170506912530496) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 8191291192222633558024) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040911047) (lf 936842186887659562) (lf 16040911047) (lf 16040911047)) (lf 3211601)) (node (node (lf 1318945) (lf 720652914179440652) (lf 1318945) (lf 1318945)) (node (lf 141300197744829) (lf 8117360102938608271372) (lf 141300197744829) (lf 141300197744829)) (node (lf 16174948529) (lf 1071971067906162768) (lf 16174948529) (lf 16174948529)) (lf 102265050841116))) (node (node (node (lf 1105927) (lf 8265105198911463276568) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 936847140192911402) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511432038939215151126) (lf 8781370839695903424538) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358887615)) (node (node (lf 5838659603) (lf 7896107275837910876200) (lf 5838659603) (lf 5838659603)) (node (lf 33538930286629) (lf 8190984947447971807240) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008928926708973726) (lf 8191345248612301635616) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3408153)) (node (node (lf 51131384602653) (lf 963880278131654728) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 6936642381429482881036) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846282987) (lf 7674737344151785357360) (lf 16846282987) (lf 16846282987)) (lf 3211615)) (node (node (lf 1008911880453062808) (lf 98415686647820) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602263833815416992) (lf 9445624755439914237964) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1728691) (lf 105564659515436))) (node (node (node (lf 9740205152083657170950) (lf 7084333436405832597532) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12684992677) (lf 891816092325429308) (lf 12684992677) (lf 12684992677)) (node (lf 66526426865689) (lf 7674737332057157451802) (lf 66526426865689) (lf 66526426865689)) (lf 70927023743041)) (node (node (lf 31338296188937) (lf 1008900881242652716) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515671) (lf 8781370829800298774536) (lf 1515671) (lf 1515671)) (node (lf 70925010313305) (lf 8191201135623248773156) (lf 70925010313305) (lf 70925010313305)) (lf 3260709)) (node (node (lf 103914654638229) (lf 9372026976508780085344) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399599773) (lf 6272613637970259607564) (lf 103916399599773) (lf 103916399599773)) (node (lf 69826438291503) (lf 9445732861622180626480) (lf 69826438291503) (lf 69826438291503)) (lf 3252619)) (node (node (lf 774711505958748292) (lf 806237801720135700) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 5903651739295679725588) (lf 1646665) (lf 1646665)) (lf 1040503) (lf 123158187999296))) (node (node (node (lf 1425566) (lf 9298059818845317169180) (lf 1425566) (lf 1425566)) (node (lf 12819226795) (lf 1112503470458011718) (lf 12819226795) (lf 12819226795)) (node (lf 16846119067) (lf 8117306070738196004896) (lf 16846119067) (lf 16846119067)) (lf 141303956119745)) (node (node (lf 1269787) (lf 7379535397975390371892) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 8191147077034557440008) (lf 3825541145) (lf 3825541145)) (node (lf 141302345474209) (lf 8781641061171104284708) (lf 141302345474209) (lf 141302345474209)) (lf 3522869)) (node (node (lf 52229017165851) (lf 1112479277041090568) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341855) (lf 8117306059743079727116) (lf 8523341855) (lf 8523341855)) (node (lf 17248952559) (lf 8191345264005464424508) (lf 17248952559) (lf 17248952559)) (lf 92369177608216)) (node (node (lf 10920724719606218145828) (lf 1112497969947000858) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 761937) (lf 8117333085738890510356) (lf 761937) (lf 761937)) (lf 17114833147) (lf 138554572243056))))) (node (node (node (node (node (lf 155655) (lf 6346382606463792283672) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 806234503990509600) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756680) (lf 8117360107336654782484) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17114816731)) (node (node (lf 82814444134824463330082835) (lf 9298167905236374257692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 135803645395024) (lf 1450033) (lf 1450033)) (node (lf 139103322218715) (lf 8117333092335960277024) (lf 139103322218715) (lf 139103322218715)) (lf 9482770504547611443392)) (node (node (lf 1270046982634954770) (lf 9298059832039456702516) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12416622745) (lf 846751502642413576) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214430625952) (lf 8117360119431282688042) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195197)) (node (node (lf 105014166282395) (lf 1112497968739041288) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 7305676342096147333132) (lf 12819325103) (lf 12819325103)) (node (lf 16175194289) (lf 936857580050448454) (lf 16175194289) (lf 16175194289)) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 810731502521712664) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578930204834) (lf 936847139790258212) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14832804051) (lf 8781641052375011262484) (lf 14832804051) (lf 14832804051)) (lf 16980549853)) (node (node (lf 117108525670547) (lf 8264916056523206393896) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880040) (lf 5460866824533992112136) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825498701855) (lf 8117459193125526880288) (lf 69825498701855) (lf 69825498701855)) (lf 3178765)) (node (node (lf 15944730714125) (lf 8855446067257749012544) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010609527555859234970) (lf 1152996279988191240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503794345) (lf 990885382684606506) (lf 15503794345) (lf 15503794345)) (lf 3408215)) (node (node (lf 10625756967207516225564) (lf 1112482575844458508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557105825) (lf 7674692288364302270476) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007267) (lf 8781650092559614853200) (lf 2007267) (lf 2007267)) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 8855446045267516456984) (lf 13355786375) (lf 13355786375)) (node (lf 11611234469) (lf 1112492473865175088) (lf 11611234469) (lf 11611234469)) (node (lf 9076798001593970114710) (lf 8117333089037425393690) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881518900173848766)) (node (node (lf 10671546515) (lf 9371729710346070769708) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 7674512142180183867400) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690051161) (lf 7305676355290286866468) (lf 53332690051161) (lf 53332690051161)) (lf 3293467)) (node (node (lf 88521223397525) (lf 8855446078252865290324) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311925) (lf 8191020978444014092300) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980467885) (lf 936845485422542896) (lf 16980467885) (lf 16980467885)) (lf 3391845)) (node (node (lf 11476983971) (lf 1112510063635562508) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9445669791436188024844) (lf 1630279) (lf 1630279)) (lf 8389566565) (lf 131953073193006))) (node (node (node (lf 900803497552822404) (lf 9371756723147742019612) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189349415) (lf 1112503469786923068) (lf 26941189349415) (lf 26941189349415)) (node (lf 103971162662587912732344344) (lf 8191291202118238208026) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 70926889525345)) (node (node (lf 84122774184073) (lf 9372026947921477763116) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 8117306057544056471560) (lf 1564839) (lf 1564839)) (node (lf 70925010280529) (lf 8781541981979301953572) (lf 70925010280529) (lf 70925010280529)) (lf 3195179)) (node (node (lf 103914386137229) (lf 9298276037806919712880) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 720652912099065868) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144046262788374758) (lf 8781541995173441486908) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3187075)) (node (node (lf 11745435815) (lf 1112503467102568468) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 6493974571253223391252) (lf 14027399367) (lf 14027399367)) (lf 2023655) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 7379400274593406222360) (lf 1106053) (lf 1106053)) (node (lf 11879653513) (lf 846775146974248992) (lf 11879653513) (lf 11879653513)) (node (lf 16107839688) (lf 846758099712180244) (lf 16107839688) (lf 16107839688)) (lf 2072701)) (node (node (lf 14161240211) (lf 9372026939125384740892) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 1071971072536854608) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103053766813) (lf 7674638256163890004000) (lf 139103053766813) (lf 139103053766813)) (lf 3227907)) (node (node (lf 120409073885339) (lf 9372026952319524274228) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 9445579717244617195528) (lf 16711688377) (lf 16711688377)) (node (lf 195720855199842) (lf 8117414162626811232298) (lf 195720855199842) (lf 195720855199842)) (lf 3162439)) (node (node (lf 14966595743) (lf 990890333439754248) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 8191120057635816423436) (lf 17114325167) (lf 17114325167)) (node (lf 1974481) (lf 9445669823322025230406) (lf 1974481) (lf 1974481)) (lf 126454038577176))) (node (node (node (lf 1122437) (lf 7896071238244798824472) (lf 1122437) (lf 1122437)) (node (lf 33538393350187) (lf 990890335318802468) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832803989) (lf 6272613645666841002010) (lf 14832803989) (lf 14832803989)) (lf 2089087)) (node (node (lf 117110136348821) (lf 7084360464600666636328) (lf 117110136348821) (lf 117110136348821)) (node (lf 417827) (lf 6272523563778688778248) (lf 417827) (lf 417827)) (node (lf 1576329145255452702) (lf 8117504229121800667168) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3293453)) (node (node (lf 51129237069837) (lf 9150666030031676768320) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 9445732839631948070920) (lf 1548349) (lf 1548349)) (node (lf 136355549855912) (lf 9445804915917683802154) (lf 136355549855912) (lf 136355549855912)) (lf 3277145)) (node (node (lf 123705863954589) (lf 1112492471449255948) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695665) (lf 8781496932788888633356) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023635) (lf 1071977664975962200) (lf 2023635) (lf 2023635)) (lf 98967321215016))) (node (node (node (lf 13355901063) (lf 8855148809891132719132) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511141) (lf 1112503468981616688) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 8117360110635189665818) (lf 53332287348809) (lf 53332287348809)) (lf 70927023841393)) (node (node (lf 14429642887) (lf 9371756731943835041836) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 8117261021547782684680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690018385) (lf 7305703376888051138596) (lf 53332690018385) (lf 53332690018385)) (lf 3211553)) (node (node (lf 86322065875085) (lf 9150593984532266614870) (lf 86322065875085) (lf 86322065875085)) (node (lf 95507501207548606221221916) (lf 6051225687487578062860) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 138554573144236) (lf 9445669811227397324848) (lf 138554573144236) (lf 138554573144236)) (lf 3260783)) (node (node (lf 29139809902627) (lf 1112519959240359948) (lf 29139809902627) (lf 29139809902627)) (node (lf 127008023060679) (lf 1152998479011446796) (lf 127008023060679) (lf 127008023060679)) (lf 16980582645) (lf 131953475846196))) (node (node (node (lf 10470137988) (lf 8264979100320919928860) (lf 10470137988) (lf 10470137988)) (node (lf 61027123585067) (lf 1112510066856788028) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832853203) (lf 999883785980543002) (lf 14832853203) (lf 14832853203)) (lf 70926620958785)) (node (node (lf 101715631349897) (lf 7084360467899201519662) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 7674611221371986198536) (lf 2023591) (lf 2023591)) (node (lf 123710025212113) (lf 8191291207615796346916) (lf 123710025212113) (lf 123710025212113)) (lf 3326251)) (node (node (lf 6936696433977169445004) (lf 806221308240166920) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298023808194401697964) (lf 9445453618654073847820) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1974385) (lf 8191291220809935880252) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 11745419399) (lf 806232304564568090) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 6493992585651732906004) (lf 13490512009) (lf 13490512009)) (lf 13872528070710259515448) (lf 131955757547606)))) (node (node (node (node (lf 1335431) (lf 6641602569237720039448) (lf 1335431) (lf 1335431)) (node (lf 1342097980676988962) (lf 990890335050367008) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14430150867) (lf 7674737328758622568468) (lf 14430150867) (lf 14430150867)) (lf 14020102025498824769596)) (node (node (lf 46732801155093) (lf 8264925058224903012382) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191848) (lf 1153057308252569680) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 139103053717661) (lf 9445525687243228184608) (lf 139103053717661) (lf 139103053717661)) (lf 3547567)) (node (node (lf 981886983952629915) (lf 9298239979323086733370) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 9445624753240890982408) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 61029808136231) (lf 891806190613872682) (lf 61029808136231) (lf 61029808136231)) (lf 3293511)) (node (node (lf 14966579351) (lf 1112473779751305228) (lf 14966579351) (lf 14966579351)) (node (lf 70922862567473) (lf 7305703363693911605260) (lf 70922862567473) (lf 70922862567473)) (node (lf 16174948529) (lf 9445732873716808532038) (lf 16174948529) (lf 16174948529)) (lf 139648178307096))) (node (node (node (lf 11074183301) (lf 8265042148516679974936) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 891811143919124522) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 720660608680460314) (lf 1761367) (lf 1761367)) (lf 141304358985951)) (node (node (lf 7822230220957683957892) (lf 8265006128515753967656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 7674476113383164837896) (lf 1466531) (lf 1466531)) (node (lf 140202699612375) (lf 990879885126467616) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 51129505521685) (lf 9372062987713613070400) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 6051198665889813790732) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056427) (lf 8117414165925346115632) (lf 2056427) (lf 2056427)) (lf 3277149)) (node (node (lf 123708011454617) (lf 936847138179645452) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545776) (lf 8117459182130410602508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056371) (lf 9445804944504986124382) (lf 2056371) (lf 2056371)) (lf 139649252048936))) (node (node (node (lf 9740205143286557491204) (lf 6641602571436743295004) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685025453) (lf 999897535378866224) (lf 12685025453) (lf 12685025453)) (node (lf 48934106505241) (lf 8117414153830718210074) (lf 48934106505241) (lf 48934106505241)) (lf 70927023808609)) (node (node (lf 18143619751945) (lf 9150449846254446313516) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 7305631303900850290696) (lf 1515699) (lf 1515699)) (node (lf 53332689952801) (lf 7674692301558441803812) (lf 53332689952801) (lf 53332689952801)) (lf 3326241)) (node (node (lf 121506572230797) (lf 1144037459110953056) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 8117261023746805940236) (lf 106115557187757) (lf 106115557187757)) (node (lf 69826572574823) (lf 8191345257408394657840) (lf 69826572574823) (lf 69826572574823)) (lf 3408241)) (node (node (lf 88253503491431971867082756) (lf 806232304161914900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126457260597382) (lf 8781650055176219508748) (lf 126457260597382) (lf 126457260597382)) (lf 16980549813) (lf 105565599039546))) (node (node (node (lf 11678236806) (lf 8855301932278463594524) (lf 11678236806) (lf 11678236806)) (node (lf 12819243183) (lf 1153024870713393212) (lf 12819243183) (lf 12819243183)) (node (lf 16846151899) (lf 7305649331493499338784) (lf 16846151899) (lf 16846151899)) (lf 141304358772929)) (node (node (lf 828746454143238280) (lf 9371954891426951331886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 7674638242969750470664) (lf 4362543157) (lf 4362543157)) (node (lf 123710025113761) (lf 1071946878650351652) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 8117414155484147122316) (lf 806232303356608520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808193998979228) (lf 7305649320498383061004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70926083956785) (lf 999902477678215228) (lf 70926083956785) (lf 70926083956785)) (lf 3383707)) (node (node (lf 26940786647049) (lf 806241100657721370) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 8781388850795878055956) (lf 14027399305) (lf 14027399305)) (lf 17249018041) (lf 138553498501216)))) (node (node (node (node (lf 1409359877) (lf 6641611576436974796824) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 846775147242684452) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430134419) (lf 8191291198819703324692) (lf 14430134419) (lf 14430134419)) (lf 17249050869)) (node (node (lf 83418980840614172431630340) (lf 9150666011339979096094) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 999920075568562268) (lf 106114751783085) (lf 106114751783085)) (node (lf 1135028616763703452) (lf 8191201133424225517600) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3227913)) (node (node (lf 18143888236565) (lf 7896161332227578953792) (lf 18143888236565) (lf 18143888236565)) (node (lf 67624059232299) (lf 8781587002582412951560) (lf 67624059232299) (lf 67624059232299)) (node (lf 15503777959) (lf 8117504234619358806058) (lf 15503777959) (lf 15503777959)) (lf 3244369)) (node (node (lf 18144022470681) (lf 1112477078286237708) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 8191147079233580695564) (lf 106115691323553) (lf 106115691323553)) (node (lf 1007733) (lf 1153035862406791248) (lf 1007733) (lf 1007733)) (lf 105563585773596))) (node (node (node (lf 1543577607) (lf 8855401009271242670104) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 1112503468578963498) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951430) (lf 7674584209669826576410) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204578824415)) (node (node (lf 10268893331) (lf 8855446054063609479208) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 8781280757807751200776) (lf 33538661720085) (lf 33538661720085)) (node (lf 1144037465621479582) (lf 8781641058972081029152) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162395)) (node (node (lf 33537050976269) (lf 9150548940839411433544) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 7305577262904345001996) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040943787) (lf 891809489148756016) (lf 16040943787) (lf 16040943787)) (lf 3244383)) (node (node (lf 1335331) (lf 135799081992204) (lf 1335331) (lf 1335331)) (node (lf 1736904) (lf 936825694213242892) (lf 1736904) (lf 1736904)) (lf 9224480056518695862450) (lf 123156845821996))) (node (node (node (lf 9740205152083657170948) (lf 8855220867485170778140) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11611185293) (lf 1112497972228702268) (lf 11611185293) (lf 11611185293)) (node (lf 66526963769417) (lf 8117459189826991996954) (lf 66526963769417) (lf 66526963769417)) (lf 70927023611969)) (node (node (lf 48930482233353) (lf 8855446056262632734764) (lf 48930482233353) (lf 48930482233353)) (node (lf 2023609) (lf 6493992579054663139336) (lf 2023609) (lf 2023609)) (node (lf 53332555800609) (lf 8781496945983028166692) (lf 53332555800609) (lf 53332555800609)) (lf 3309861)) (node (node (lf 121506840682645) (lf 9298276029010826690656) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021037) (lf 6493974566855176880140) (lf 139100906021037) (lf 139100906021037)) (node (lf 1648379043718676526) (lf 7674737350748855124028) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3375481)) (node (node (lf 810740302977712260) (lf 806241100255068180) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933703852103) (lf 6936669407425293664276) (lf 48933703852103) (lf 48933703852103)) (lf 974951) (lf 126456722931776))) (node (node (node (lf 11678236806) (lf 8265096193911231774748) (lf 11678236806) (lf 11678236806)) (node (lf 16040452267) (lf 990900781685899334) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 8191093047033168429088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303419248833)) (node (node (lf 32437539397651) (lf 8265006135112823734324) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120639529) (lf 8781442887394336833544) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564942032) (lf 8781650068370359042084) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031)) (node (node (lf 52231030448159) (lf 806237800914829320) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953575611) (lf 8191093036038052151308) (lf 12953575611) (lf 12953575611)) (node (lf 16175194321) (lf 8781641074365243818044) (lf 16175194321) (lf 16175194321)) (lf 94568200896536)) (node (node (lf 11342766245) (lf 936847139119169562) (lf 11342766245) (lf 11342766245)) (node (lf 663565) (lf 6936768486617095995412) (lf 663565) (lf 663565)) (lf 16980599019) (lf 139654083887216))))))
set_option maxRecDepth 524288 in
private def p24373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214083455f8abe1d4c38b476f811604523b6c62f086e13023b4c039085e0f123b3c27900f503ae28e856881cb039407582f28ecb1464286475d84f201f23adc03d009a357c70d83e307951d46026807e8e97036c6b5420b809a3872100c20104160bca3a4c04d00f10bf600e82fc8e8f01146df45f3824e2faa2f8c5e51bb110f62f0843c8bb7176c2f945ef8bb617ba160c5db0be10aae15582c08e870ad4722470d8eca1d22377c70d0ddd1b2638686c88d1b1da434646d98ed21b6239dc75b0e95021e3b780868e5f1dbc3b6472d8ede1d1a385c7430e151c4e3a8872e8d1f1d7434747018eba1cb2358c75d0e251a2e3b3868a8d231d9c39d42d58e020b52043c6b1010d0036348800c8d1b1a3400646938d260032347c68f00191a2e345800c8eef052403745dd8bc61dda1bdc37b0bb9191620f86448c831794320432d856a0cb2324c5e50c91190e2f2864286530ad419446478bca191a048c2b901210b3e15982ce9b77179c6dd45238bce148a17bc5cd05ed072e15b81ca887f17a421f44478bd2111a220c5e9088111162f484449173091c45c474f8ac212bc3a787418ea21d0274dc03b085a0f12743c4711d0d3a660c288b503720054046839f075a01dc74bc27505e51d4e3a187529c4f18c42b04e1b886e10e46b7870388da13cc70d41cf839e026217ece2700ae0bf43814e95803e036c02b4e9382c63a46014806e9d1f015c352c70d0d493a360218e269d17037c26f81a89cff010c73f41e384120bca0edc1e30026076a744c04b050201ea743c46f0b7d398e74381391cc53a1e5b2812d18693a1634a86c69d070afc6784e61863a1f62360c7690d811b4e73086d28beb17d43444e7b88f2065473d4e818d3a1aa63b486a89cff037c1f180569cfb00ec1e14dbd856a36f273dc1151cf3005403c4e778c0e17ea13ec27d05e539d61868e5d01f139ce022802b00c918f631e82830ad539c61868e5d01e10cae15a8389065539be06f80568b1313d42c44dfd8bd237f2736c2b50655110e2f484428d7f1afc04d87670d6539ae2fb82f29cd314fc2b54e6798d60c746924e65802e0772439c45910e5398e0918b529cc31d443504e138182384a72fc09b0d6b1a7402fc7690d69017602f800100b916661f885989cbb0ba41da4e5b8046007c55a46b78eba1ada72cc823067a20b22ccc5990815395e0d18e558d7e1d9c3664e53808a01ea703c46d1c0d394639186d78e1a1b5a727c18f1c4939361ca81a68e4b005c03f46bd8d7a1c92725c0850131392627d840c9c4b13e47124e478baa16fa722c6030651382618e83508e0f1da438346e580b6382437240e981d2019a6f1c2451bc51c263a887089c87005c03d4e418ea21b4a71fc6e50ece1bc2399c7690e6538f600780789c7711b425f4e39811622d271bc04500f138d629f82289c67022c718c479022938be0b1806e9c5b1bdc3904e2b8bd2179425d4e298576077a713c01d00b11b163a886c49c4b18ec25f43b1838607721d1c3a307620bca711c2b9056e006a710ce2109b613a465e4e219b5a138c65c4e1f81de019a70ec51d07d20f5a37bc7430ded386e0c784bc9c33386470d84cf09b636d270dce191b4a131c6d44e1989a2139c26e8da09c2f00e421783c09c2b14e41fd4e1380d2019c18880f49c23062c0c682f29c1f00bc1e146ff87f212f22b1c56307f5191606484408c6b17941c586fe8bf7179432245dd8bf61774327855b0c6916262c484109c1b05940ae84349c1710ac2df4e098ece1a6a703c4f3093917e62f185f88d3f1d7434f46758cea0ee26e5c5e31b951dde18a8dca8eeb1ddc3ba4e0585d20eea701c1b5077138061ff8d4e9bff1b6c3534dfd882e110a6fdc401174537e62008d5a9bef16d43164dc3871e15a2381c1fd05aa370c37046cb85aa1c0c36546fd82862d5a34bc6970df90b0e15582c29beb17942fe86409be70acc1b083030bae0b3a3b1c7650ec50b4e15982d28ec30acc18182ce8df31be43b04bdf82562d32097cbdf025e30426f8c5d70c591af63b786bc8df31dbc37c46ff8c12191234cc6990dfe0b526f7c13b17b92fae097812117d50b3615982cc85a30acc16841d183a207f245cc5390386088a35cc7510d7122d6239811485970acc16548b3856a180c196444b8bd2031420b8440864f0ad419343bd917222d422588b281f716942da843481e703ec16e80f287730ef416c83b89bdb24b44ae866d12c1259e49789670ca625a26f5c1631bd300d40374de782b60eba056c0ad075f00c403743a1875e0e841794de584be378e01980709bc30b9c1db4ddf806205a40374ddd806a0f0a381c7650e05376e01a80709bb3376417486469bb3179422085b50c811bce35487690de536fe03c807b00d2019c066838d062236fa39bc7670dc9094612880708ddb1d4439b46958d2a1bb26ebc53307f537562cb84108dbf1d0c36f4dd388ea16fa373c7690dcd374623c83fa8b0b16142074dcf808601626e6c26b042d372e2e785f89b93004c6e3c24d00e1083e10780688e1f1d9c3874dc58db21da434e4dc38eee1bfa6e0c6e50ece1a9a054c3910bfa02a236dc7670d7d12d63ae86da8153179425a86730c89029605280a9003536fe2f381e905e536f61c58609065536ee0f8852285ef0bdc15581d506860b026dcc20d04060bca2f6c5db0bd9) (q (ReplayFast.packedGroup 6 0x11cc7a583fa9d3f39fc02184391d3d3d667918e7c9eab0464792c60b06513c8e1f48f251ad62e9c582801d001a32646af8e7f0d3a1aa4779811d024204cc6298c0d08e6022c3b7842f007206440598f23016d3bce00e806d1e9608ac11d8ef29e4b2e9c66b8f551abe0f746b58b05001a3d6423983fb1eb630340a98f249eb7335c01d800d1932037c00e81331e961aac34f86b71cde001c752cea501353d667938ba7001a32646298121160a35ac06f801d010a1d6c210809b0d661adc36d86ab1e923d2c6b78f5788da0fea7aac00d19322c146b580df003a39fc34e803b0d52017c3b483c5181a108409980a300da3d2c15d822b1ea7076c7a8c5290a993d3e0068c9902f606540d284cd1add3d36373821a9e970074761806c9e9305f408141cf839e1a2a7a3c04900960bca7a2c08b0ede127c08c81930e853d0e12981da9e830e2c30483289e7f39540d24f3d802e077a79dc63b0a0d3ce607987789e6f021404d4f3581e61e22799c08102353cc63138431093d3cbe2998dd09e4b022c792876e9e5b07242864f2b81ae1de2794c0231e4f1da46064f2587d600e421780b3016e0304791c30701f13c8606b8056873f079c142400d801a37a41cf4f1f806a01d278ec223002601d2349c6950d253c6e12f803300e93c6639b82169e2f09640394f158ba60c242fc439f873e383c1fa839e9e273c341fd4f119d12384471b4f0f89fa1272101cf0d038a080a786c5371e1714d42df4f098c46153a783c47307f53be621c83ca873f2e9c5828ef91da2298c533839f1e0701341eb851b077e109c2168e870b7e14dc1fd4e1b8af614cc781439f9abe0e7c70d40eb8a6615ec0754f058032077277cc3e91df13c0e3b28efa9e0314e412182229dff11ec2df4ef99df22e9a77ec75d04f23a240c6818b1c2236e41d682a69df7152c31382029bb306146ec4e43845608d47218d0a9df32c146af83dd1c3735ac70d8ed09def049c7594e478832391a747c58d0c59386e021801d0ed2386c60683cb01b63a3c38c476184a61d8276cc53304a63b6277ac53904863af2779cebd1a653bc634a86ba9ddf1cf42564eed88ee16fa775c27f00f500360068ebb87ea383a75ac6230a95370601281c100da37046e6415b810a1a2c353806c801b00340ad8d0b0e9709346ed415b801a379466b8ebb0382056c6af804d0e9201ec0bd82651d6a1b1c34a821682b700346f28cd703822c140ad8c0d003e0524629808500861a2c34d8de519ae007c0508d331bba07dc1ee874b00b53ba618282ce821f0c142ec82ce814309646ed400d960a3aec08e8a6314ce2e9c00e810f001a14e412182471a66335c0fb806d0d5e1bdc0508d5f009a01ec13282990ade3b9e1f483fb07ae0f541df854b0a36105c723c6011c8d028675d811d003a01b4355869f03ee0e7c746400d821e00346858ba701423b8e1318edf80763b261f483c28143013403d82651d7604741298cd70e9207040bd8185042e314c37586c50206021476f400d814235c46858533021e2e9c1fd84011ada123400682630eb700ec1e2400d821e2e9c129827919ae070400640a19a16357c0878b05174e007475d811d0eb634cc131826b007601b41e183c50d5e1aac1ee84210d2a1a7c35b8e8d042e07cc00581bf03be0aec05780a118191d6e5d3810f04a6335c0e08ebb160a357c021801d080200346b6826502be053410b8c0d18a61ba4042868e801b2c146af8043003a04742008d6d02be05346068c53010a1a3400687110d8a040c0bd80770eb635aa758c5fd0c9106b61c586090c91043e5828ba7003a3aec08e81ad1a1614e47648cd71d623b8c69981f700da1abc37b804d07f6043c13282991dcb15bc2a6410f844a01fc087832a9dc73ac40d68d0b1dab0134138807a9d6306b46858ec919ae2c145d3801d1d7604746af80431daa34cc0fb806d0d561a7c02c839f87c635aa0d6c1ad174d080e74383fa835b3ac466b81c1160a007475d811d035a34cc03686af0d2a373476b8d70835b298c5338591035a08341018e1100f201f4024827705e506b615482a3073e06b41d682751dc301e402482f29d6300ec1e183e91d613b7e606815f1da13b7620b84409d6300ec1e183dd078a2c1400e8ebb023a357c021806d0d561a7c746805703e6076c0578eb09db714cc76cc5810a993aee75d822b1bb53b5e299857b0a991d862c882050aa60aa40ed86270ec13aee5d3822b1d76335c11a823b1a1634cc76ac5391c8709c472182229d773aec5d34ec980760f1429c81c31d9607840ee83051d913b4e0e182269d773b441158ec31d753b462008d6c9d9f0e1c7364ecd895a1d0438a4ecb8aa217541e24ec9815e0b3a763c5d50c593b162368e149d87298c53385390a6e14d4685823519ae00ec74d85bf1d83109c1e24ebf8e1e1a6a75ec5910a993aee01d8eb98aa2125c1e24e9d806202da20dc41b012138962c18e250c763a7275bc0850256040a195c60d06553ad608e814902b6314c6068eb3810a040a758c74b18193abe0e082169d5b0084345869b00b23aae1ee83c29d53108c6b54ea7804e0284752c4210789112e1e0806708960f52751c223044a06fc18c868f0d86041a750c1bf063208a274fc69b0e1e0f2a74ec3f90acd391632486828ecb07143b24dd9828e1dba6dfc27706512fae01c83c48e2f) (ReplayFast.packedGroup 6 0xd45378a6d04b23af41e285370a6a3d9e2198e0a9d3f00d40508a45148e34d45ff8d37003e3a7c1e28d391e2710b4213846d1e253d3e2c8803504b23db2756c00d01fa06741ee83fd07fe3d9c5ca8ba5170a2ea45d58ead01e613a406f8e7f1d3e1a7c5d6871f080e1e347a784f116a22ec47978571175d03f607e800d07fa3da27b7c1631e2d3da67b48f6e9ee31da469b4f6f806a322c64e82590b223db603a83c51ed7125c2a94f69806a02847178d3681fb003407e8f6787fa0ffc3b48baa8edf051c0c4876e9ecb3d7c7b1c5e30a5d3d862c88f5f8aa615342ff8f0a81fb03f464c8ab29eb30b643a140fd801a03f41ff8ba49d8300ec74d8ec09c53063c03c40fd801a03f46b7c3ff172903f61ee80fc8ec3188c27e849d07f2152a07ec00d1ade03f471480431d5a00341fe83ff17562ea45b08b3d08e6036c3b0805716ea1a7434d81c10e1e1a341e58081087204540c48bac9c5335bc1fe83ff17563d3c5a8409f9c52027a7aac5370a6a3d4e21684270b7d03f66b780fd1ea60ff41ff8b61029a2eaa7a9c3ff16a103f607e817707fe3d3e0218ead17522cf404280db0ec2015c5ba869d1e4b07043464ead803a007c59e4e3381b6026a6b7c3ff170935b61fe8d629ad71a943914d5f810e0b52685c6230931335e358871e99330ffc0064c53831e1d72582c4f10939299e7aa83fa87d714cc2b54201884e11020c0c1951c650036100800d023a37a2080ce85020d0036100800d1bd102b6194860b07f50036056810104020604018800d07d62c12006c00d1932060410080ad1ad6037c0808d6f02d235b42668d0b1bb502b60808d6f1abe08040c0814f18a6003464c817d02d235b4266803114ce01146b58439095a1cf439f86c10d62040c00383cb07ba0f04056806694cf357c5828201020235bc0068c991bca335c0108d6b14c70f8c74f410194ce298c08081810402303471b81971ca601140188ead05e603b41fa80669d5b01140f581e7014a39ca699c19700f104065828201030205a46b6800d193235ac06f84df02023ab4685c20104be3d3c66b4101840206040b48d6d001a32645338a63006235ac26f8b0501be053c6298d5f00863c946858ead0456096412f8d3319ae00840e081009d5b376c100410183ee39fc756869d0d421b9c720821b020206927a7c021040206040a78c53001a326412c87491a6605ec0fb81a50d9e1b44360869f02063d2600380549e4b093429c854307f60f0c76584750b7e15340e485250a193bbe219842b015e3c347a9454388ee150c1fd4ed183ee2052754c47707f5390e31d85669ae338dc1c68e52981b066471b4a658016085a530c15700dd182617c85ee8897026c0038056871702147a4421f8c120e2c3214181981a08040068c99006a087c6b681811d5201bc0b987471ade13341f58d5f1c1e003464c83dd1ad6036421c84671c6e1ca40bd869109590fae02283eb08951d1e0ca8e368d970964038443b82f606920c0c201030237721bcc417086906061f48b05040206046ee42fb832a11e403c807d07f6005413b8f25023506061ee8d5f0086003464c8c0d01ae007c10f8d6d14c22994790869d0d361a8402f870f1c821c4c7218d710e8e0f2c1e685171ad6108c26f8e8b08d610ec04d81a506f20bec04286cb0301390e0068c9907ba303400f8d5f00863c843508e410d3a1ccc06b821f1ada080401a8e431e9e1d746998f2f1ade13340d4839b1ae614cc2be83c51d87152c210860f0909390e0068c9907ba303400f8f210d3a017c06b821f1ada314c0428ea901351d1e1ee801f001a390c64c4047808e0fac1ea874707ad087e1008ddd07d2087c1008035001a011471b83f51c253a963608eee9c27384c033421f9abe080401a8c0d001a3264582801f01ae3a94629815708e601d41fd8d6b1cfe1a847208f59116a045c00a821f0c163d7c03f4ea5960a003464c8d5f181a035c00f8201006a02146b58e7f0d3a017c7524e439d3e35aa5d3c1571bd108065d3800d193208040998c0d0276390a100cba704021004721c7691ad9203e17980ed1ce508067688ec3101e2e9c5318a67005e10046b68e4308e60fec70a85331a1635c47b082011b8234ca7b0c3f5101d0806022807900d206440c982009da330347688c529c873b0c5d382350476342c69985391c853b465d38ed1010a2e9c7618025101e003464c8a6314ce00bc6b580d9078a1084216842701363c3435983fb0db611b47a48d6e9d2f01e474b807a9ebf0e1c1944f5d837e3732761cec319ad10a62148f0c9e53070c12381dc84fb09ec13e4f27832e06641794e97871a3a5a761cba71d863b42791c41f08853b0e5d3800d19323b0c0998f269d872e9c794880f1d3600b45318a671d863c8c23983fb1d833b047864ec3901e00b45d3806d04563b0c1e2855109160fea791c7691e453d2e132807a9e471aac35b8c53101e35ac016800d1932303406c80851d493bce0a9808b0231203e5d38ed11e46003464c8b051ad6037c5d38e17181a04cc4078d5f1de611cc1fd8f4b0d5a39043a48f59801a32640bd8195034a134c6b74ef39e462e9c0068c991c2e30340998f5919ae2c146b580df003a314c0428ef30d561adc04d8f5b88420efa407cba7001a32647918e17181a04cc0798b051ad6037c00e83e31cfe203c34e816f0d52))) (q (ReplayFast.packedGroup 6 0x5947034fcd81ce39ca7e3c6310f853e6616481da9eef08dc7e643739bea0dca19fc22f1f8d0cd619f83349b8308c46e042ab85f20aaa2e0c6610b81150600e8f988563094c75e40878562021a231c54108c53cb61ad8f7685830be41604ed382561c5a402c199071e01fa166c36105991d9629c8ed28c8b150479640c5818a37f229dc53b0ec90abe2f48644855b0ab4157821a8fcf200c3f3866510093fce345869b00b13fc615682af046e086a7f7c473029a12727f6c39b05353fa63158e0e9f130c8c7c481129b87370c2b3449b89e6126a7f1c3e51d2938e60a98e389fb71cdc10d4f3787c23bda707c47302b2127a6c2c18908f2052c08a4d7384c201c2587c4d3087212b2074c02b01d106ae1c6828481db03b458781ab1ae60fde1fb8e0e862b0c542fc420f805e0fd410741ab83563f6a6c1c0d9034906ae0d580ed07ea2c3a0d5c0ed03562c3a6c0c24d00e912d625a86e89af73a0402e4d69890e0fea69dc5390a99328e08f838a98b7097c2a84c15829e06025d8c53f044929de08f8f368b3b167420746f987e239f2076cfe9001a03b437c476f88f21dba076c0ed1fc629dc6b480430ed23052076ca771ad23fa40068fe300861a6c3878f871dee10dc28a80ed19462ec46c08d7b1df21c0c6c14bb19fd23f82076c69f0e3e1a6c34883fd1b0203b46c285331e0e316c1fe8d811eae360c26b817d080e12bc2b7862f0acd03b634f871f07fa36046bd80ed1a760ffc7a78bb09fd33fa45d88feb806a3f927f4c4011b023fa46c18feb0e321a947f18a771ad2010c1f88e17182b305474a8d7a9fd729dc6b48fe300863be46bd4fe9880236047f3c4ef1eeb0fc47ba4fe587e20f0a7f1ca771ad20f8c6bd4a7794ee36047ef8fe187fa00327efc3e71f3d3f76300862c94f314e41114a7794f229dc781c3e91e053f6e1ff8bb09fb30fa41df432b82220caa7ebc05d1b8b37140eb46f987fa360231ac417087d06c60228e37005e0fcc20681b100cd17be11d806c835729dc53c80291d22011471b8e5300ce06ac06045c986be08741c3874285570aac37c85c88b8b022c08943738c8e18d41c283728b8317042f742ab8b8a0aaa166c3030bae0b3233dc67b061e372a7eac38f0c8d3f4e39b82189fa3007422f4fcf8612174c1664fcd825a0c7403683531f971c243564fc987fa2f22709c62b0a9d0f4606783d11bf903b62748575080d03061c6806700d2030470980ed03ce0bca379c29b0de601b27e3c31d1f463a147be4fc59c5a0a6a7e1c16d1f693f060ab80749f7f07046e64fbb88e605647dd4fbd83ee08ec14e4fbb8646045a7dcc1c104353ede0a783ae9f6b00cc7da425b8066096c0384a678326022c5334fb584b601d21a8c39706a13ece04286c1020d3ec627b840c9d67047c7594307860e0b2a7d7c01102313eb618e821a9f5710e43f54e65801e39922afc55f1ded1d5637787549f53016c35a80989f4f00a403843518c220d427d2c6c70d2a086a7d1c31d0262041a0c1c1571d210236046818302293e8618282ca82a305440c04f3d84ba14e479e474f80f201ec0bd82650e9d3e7e2c7840e9f3b18ac2a84ed3848e3b4a7cdc25f1dad01ce13080729d9b0f8c02184391d9a0f2a7ccc13900d93cf60e18323044d3bde02183cc9d3b13bc2064d0b873613ac0d4494381be1e221d1c0790376012402583a2927f0f9c1e0493b8baa10d242bc4e907ca037c42b84069227063c3a449018c4a154a41bc46d09e2342a259c4b3106d23ee15f8900884b00d41e2441388261092468ce95119735ac20348c98aee101a42cc2bf1011215e6b5805c909301341ea484180863be241cc00f1e7920d600883c48ee704fc310c23f00d90d2e0b18072869305b403a433f86920d2c19f88fa868b0d1419a88570662216a19ac345066a0cec465434590b223241a288d08beb277c15f8a1c81a303445cb40c38c4217d205fc0c3017e006a34bc15f085e00e405b446585660ae474e44638a323cb2230c4b50d85117e354806c88a3008c22844598192006a0e4c2b703923a1a22bc3f90b0614642b4445580863a52228cef7024e1b14356806c889f113c22a8457106e114441c445788b2114c4a14455889e24ec41a8463127d113e2278455107a117c420445588ca11844a7444f889e115422b88488c130ffc5cb434d869a0cec48945c98b8a1822161c5c9069a0b0c30b86970ee53e5e2f385e50acd3e561fc80750026089a068cb9f08722e6a065c011001e0342060c0cb0182019a7c9c0290d950e2608c8389022909560b6825500e53e460a688b4808f00bc0234f8f806a0f027c6c539044d3e2e0c280789f1300641134f8780860f2a7c2c479022d3e0e00d8e2303d60bca300c5ff0c020fea7c0c00f002e07827bfc283031a01f27bec26b04313dee27d8410858317141604f79809a01ea7bbc5d70c0639b445982d9070e22e416645638ac6190a2fec5fd0bf50fb61f683be9eeb163c20542418482376a7b9c5810ad13db6301822687230e4432442518066094225dc6ff09760e44321438987121d0a7b4c18f03753bf62c38efc9d33053474c4f2188da12f2396c3f90a991b8e39686e281fb003407e8af507fe2acc1fe8f4f16113ab62158f0c9d3f00c40b480749ac7007c79040fd9d5a03f41ee800d07fa3a7c6988f4f1ac53a7e74f8f711bbe) (q (ReplayFast.packedGroup 6 0x2adc1e486bd88022c6a18fc31b063e1af21e4c727041e2b641e4873f84ae40421e4c20f158e2c640998025001a08fc77a8aef07922c7423690971f723abc18c831d04ca407456643c981b2134c21c873f159a11cc1e486b311ba001c1e587110e2a1b9c3a08fb9161e0c640bd8f3287931cdc387869107923aba393c20f15b22b1c09983dd158e2b644c4898b01e62c6406c8591077e404c2168427001a0b4c78682bf1012125c2a5468f89da15c420346338872210431887150e8212aa21ec085063a1a3c3748fb885ab08cc7d64087882a021c39382d5087a18cc266903ea17702f46af50b988f2065408a50b78f720c1c3bf50b5971621045c741fd85fe07f2859c5d705a542c61ff8bbaa15f3c347ce50ad8632337a855c1b1018112b62568ca2a15300bc7114ffb84863fea853c3fd17a142961fe8b68a1473a1438b50a18dce3aba840c5952101427e0228f8a895b12b43a2c6c90e89427615f8ba8a13710046c45099880232ba84bc6950d5e01b2060c02f07e6030246ec027026a425a453c8cd114e074c46e5097857e0262107c045041d3e96094831d038208cc7d2871687930f242ae84aa9f07134c39fc43902fa12b4091873d0e7e1b043588f8302053c061388f00934b269c4d282f2a12b2e1c1198ba4a1272e341198baa9f9b2e24119800c895f1b0439e84ae9c8b269411989ac9bef049c62b40b5892602d22fbc5a91bed0c5e2fb831705a616942eb8e44825f04bc096814517c5203e7e6880ea12314dc321508f823604540a58328a0cf18ac833508789ae421a846c133211704ec60e5089a0420032812c6b10dd13dde15f8f769db7094c76d4f83800e3be20f7cf8303de0bca029c1d7000e014c04c4f6d8c4613f48034edb8b2208148128ffe8233076c782872d0231088e7b68222854716442a9854d1db60aa415185350cf636ec297508789da36ca0dec5dd0cf606f2842c0ed09da135464f400b820e002c10d40b78db2075a044c02b011202dc15c82f29f5b07047d6508384ae154c3148f5e893711b40af849aa01f403c80983290e8614dc2a550818c4613f4342490184ae240283fc3f9093d41f60e38228a0f70994757507999da08d468f48bf917e230432e88b6a023164480850778c6212aa813d0270019417615c905c83b30acc15b81d8a0eb07cc15450739b9617e42e8849e854f0e841534cbb997610e46614e6984e639a233cc6791e2941c63878f86a0df05140968c64940b280c50282f2a0db146c322456d89f612721adc5e50ad904661ad8118a0d713dc2084f99849e3e62834c5e30bca1a1a833c47302b21272060c0451ca6030471b4f4582a611cc7a2502f82a640ba832c49106e1027e00581bf013d38960c78e24a0c70c747e9402d808a00b4788506182a6060210ec387043a0a1266fc14d08e6337a467c2bf119d417e1cd81a8a0bb0acc05a46bd8c261cbc16a441388e6046a071c0e30d7a104a82dc04d07ae41667bc81f10355414e8298776a0af036c095809aa0ab0c747be476d898a1db2829c00f1f15414618e879ca073110c2614fbb8bd217942604207830a3eea077c1851f2100b601680ef040d392e09180d7057e392a7fec397196939560918ffd1caa40e27dac1671f6937366e68e3f0535413e36981a89caf05f472b8ca2a09b037c06b8c1aa09703647d75049870a191a823c3fb0c160cb2822c6450b7d410e0918ffd863a3ff2820c1c50a1940fe0bf84ae960b09ac81643b188da2c12155c033048a0ec214dc26b045e0a6a073c2e905da0a12059c39b0555022601580e7011202ca7f6c5771fd940f621c84aca077006c044827ca07305f47264e2189ae388281bc387050940b6117902ca06b13a42034e4d8246393273cc1951cf2046a819c26b0ac13c760b682491e39069e1cd84d9034d0aee15d80a283ff0ff458941e383fe078a818c157205f11cc24f4faf826a06a235fc0d71946047c04286be9f2b08bc091831d1efa3a147fe44ad82fa12b2191c249064605547ca8faf00e940b61ca831d05363f4c378502b8c6224ca0d5c74903563de2533c47314cd3bce2398ef2a05339fc6cc5027827204fc5f44def84ee01f41c182a48be717cc6f78133028230e26f7c5f31bde2f8a812c1db1be60aa2782c0111e09408e7fc8119011e3c32810c237047e3322045c179011605d2699c0491a65407e6768eaf1a3d40760ca807f002a046a1bbc3a706ed406e1fc854e9d2f012c74b501984ee01f280ac04d0e92062c74b4d138bce17a402683da99bf061408b427584a616441028a3b03b60acc13a4ccd9a26337c11b8ccc831b09dc0c680769a2708fc11a8d1284eb405413a82771dc2405e1d6820d0551405603d807d054601240c68db8a027095c808c62b0aa5403e29c82430a9940362f383daa017095c7095009964a15c459350078a960fe424c500599d608d468e500383e60172800c0d71ac6001c04c4fff8b22154a7fec17d02093fee29c827104490dd615982b506e93fe615c82b502313fde03c81911d2d3fd60ca80789dff05340c28e791169081e10380649d9f11f477f40e9808a03a2111c2271d9e088a796c1e11e5a15427c4c5391f1138e61fc855094cf38e40a98a669ec7063c03e42c5858a076a045c08b02353b867088ee09477179c7b144b5896a075a512ca25147608d41564e078c56) (ReplayFast.packedGroup 6 0x3c22f0c2e105ae15e41da8a451416277c09a85e102ae27dc17282b3063a28cc31b87cd0f9606843c184b301e118de19c85f5066209143de45e1856a0acc3ce879b06621e7a2bcca0b05ae0b942bc816d1bbe145c4ef8e9113ee2604078811f1e5515e62bc85c782ce0eba2bcca0b14a6138c2bc84db856e0ae401a84da8af3277c50582d705ca260407880d70f19157607c80b080eb098403a455987fa294a28bc4731ff1143e1ff89a889b7011400d44b3808a42a21b4c257040a3ffc156c36903b509b67af86270aa5085e259884883b3033422040d594ca026a05ec6311039020e06a80bd07fe021c05e80830ed2426205ec08716ca020c3b490a4810f020c05e808681bb083c55c4087810e020c06e83ff0ed2083c80840dd841e021c55b86bd0ed2020a043c08701ab020c05ec0310d95021e06a83ff01aa020c107803907c2010c04983c7050e164477a8769078a0f0c215843303b2021c07e8257120202f401080dd0e361c7c387869f1e6e39fc02c8515137a07cc7b240dd87fa1a3c5ea40bd9346268484140878562021c1fe8b8c810f00841f081c10466021c1fe8bc909d239fc203869d0d361b9c38782170ab23cda043c3e100861c7438d871f0dce1a3438786910d3e086c10b82ad1e6e3e1c73f8057063a09b42ef80bd1792037404342b187fa2df20ecc59104a6081415881d9097728ec78643cd804239fa18dc2331d5d0bf673f869d0d361a7c373870f0e3e3abc79b8559080d035604180d51dea1da45c481f98802347a06ac08305fa07e414380d504ae00e402185550b221cfc75e83c31202154c396860107ba141c18d823509b61cdc3878eaf1f0e0f3421b85590aba12ec6fa88e689b7007434d840120510c6e5148a2704dd035601c82130126003484485410d5e1a545128eab01a907e604189bb136e07e4137c0390b220f14215908283f3020c17e8b79038200844db89b9136a26ec01c82130086024c0068fcd0ed20f0c1e28bc107ba1644210842b086604f45df8f0d01be137c2a5860f090a1ce439887350d2a1c3c345869f1d5e3ee47c3805b04da09bc18e80bd082a07e46af42fd850e073418d83c905fa136c006431b84a626ec4db875b085610cc7b040d5846e1504355869f0d4e1c3c3578695003a010c17e8f87079a3a3402b81c11d5e3ee42f0851703f20354345826f063a10546af42fd8086007411b85410d5e1a9c35586950e1e1a7c7f88ef700ae177c28b80d505fa09bc18d821889b708147cc41d9840a076221ec1c10879020e050808285771d6c15d8f42880b065403f43c987ba39f215dc42105750bee23c81950979020e76d820f01060bec5f98c7915c62de400f813319d639fc34e84010d5233b477a806d0e7e422218fc40119d90bee10782fb07fe2ab217dc20f07c203cc1ff8b3716b62dec06b801f09d239fc531869f16fe1c7c1fe868f16fa1cbc5c1408387920bec10780f3080a020c1ff8b3516ce036c2c88ef516ba08cc5b0873f12022da45b7850709b6211a041c20f01e60ffc59a8b6701b6164404182571202206c2b88b6e81072cd406d8591078e15545b08f33057e020c0bc8b6902862022041c0db0042164415f88290ae22dbc41388171dea2d740e08999133a010c24086231056152c2e385350a1e1c4436c86e70d1a075c7dc808303ea07e418f450f905215c45b7899f13360f840218f371df215645b5881f09e20a7c0618636880b0f84010840507fe15e434f871f0a1d1c3631185528a1f0f8434783fd0e1a143a397c4f10f19143e11585911dea154c28786232125143e0768233172510161f0802107fe15e434e869b0d3e1b9c387871f1e6e143c202868f07fa1c3639f8bd50b47166c480450f96863bd42748b390a1e101a202c0d707c200841ff85790d3e1c7c34783fd041e03cc1e38555080a05e45d58bd5026a0afc2cd85a2880b0ffc01083e10af21a74373869f0e3e1a6c3878f3701ae1a3c1e385550b223bd47998405080e1c342ac8eaf1725101620284e9213a20a2386cf3707c2101c2ac8eaf216a2e1427882bf104915e60218e7f1ac62d0a287c5591d5d0bee2bc8b65213215e41e48be9195a036c10780f316ca0f1c2aa82870e7e164477a800d204e3ccc15f8809104e20a40b7850f196a1c3417d8cb08e1b155425084390c621344282884b0be220f2257c17d095e328a309c5391d4515e61e4820f01e641342bc861316822efc5e0813709be1c3412b85910aa6240428388130e4f2064422836903aa2092386cb41178204dc1e38555001a05e415f85910b45184e010904d041e03cc84686130e1a095c6cc85911dea240480285071b3e139440c470d9cfe1a7420086a91dea41e40364613a11a41340bc87788b473ccc40445798792413410780f3078e1554143872716822efc77a85910e7e3ccc0068135057e20a4404882702de143c5e384eb104a0bec282450f8902192c311857910561d643ab85c70e1a1cbc28785a30c251c9e39f904d0042010c0069027047e1504355869f0d6e015c73f83dd18360afc7ad80a28c6f3a1c27884990d0a109c31b85be87930f24393901c95b70ff456d501d841e404e1ff901187fa2aea423c571108d1c9e393873f041e2a9c5558ab901b203cc1e3855515660afc2c887831e673f3c16982cb060a14bc2d382db0a451c9e1ff83c9841e)))) (q (q (ReplayFast.packedGroup 6 0xb5c17284db05c6269431b81a1005609ac4e685330ad618bc31d89c90336135c0be84af109e05ac4c942f98162178417082d705ca1d6426d80b105c62694015857d139a09ac31b879b034217d417c84e913790be617c846d09e223142a283fa85f3265417082e51392066c0be87a085870b8416b82e50eb2136c05882e3134a18dc0d0802b050e0ad4159811d0f7a1204315851706e226541dd811f076227240cd84d702fa1f2c161857d0cfe273413588968587192c44c889d11420b0c33e82f9113d1f2e01587590f7a18ac058856f0aea1e8c4e647bd8162178231bc75901621ef431586368f7b1ef43ac802b050e0b8417184db0af60a123dec2e30eb2136c015828705c20a143d1c5330a951e7671684068eb300ac0d087a3072a0a1c3ce82e105ae0ed43ac85490fc200ac2bb80b107fe274431185e08f4702c43d1479d81621e743d1c3ff13591e7601581a10f360a1c17082d7076a0e543de479b816200ac115825b0f361e74118823d14691e7617182e105ae0b944d2822f13591e6e115825b016200ac17182e105ae0b941ff89a5045a1cd44d047858c4a152a39ac03b04ba085a26dc24b04b70adc15a8f8c834302c40d041679bca35cc50f40b18162096c05882610f0a00ac14380b1006a0b8c16b8f1f06921cd40b384db04220ff417282d701e2285c4f5898f01ae3b423c2c0b1006a00ac11583490e6a08b41fe850f14811cd6058803506920ff4517472f87c2358a287c5390e5d02c626d850f07fa00ac14382e305ae0acc39882110e6a285c4bb8a07016207dc4eb877b857e1eba39ac02b0a1e1cc416b82e3050e08441fe82e1076a0e543d9873503ee263c16b82e5056602c40788973057e263406c88228a1f0ff435e802b050e0b8c16b82e5141e29b439880b1143e01144c1821101e2143c0fb877c8eb30ad415987578f961f5c19e87e48e6b00ac1ca873105ae0b944bd80f91456037c3c3472f856e0ad43974731806a097c10b472f849a089a058c42f01611af601a8e228a1f260c06b89e086eb05ac1ba436f8c4a0dba10bc2b7056607820efc2b7056a090c7c640b5856e0acc0ef402b805602d405081a187fe266a05ac02b041e02d40d08563041e0b9416b82b70572143c026801b007203c439787310e6a1af427483e9042e01e239cc3ff13411cd606b80df13d11cc61ff89c88e5f0f9435ec3ff1379143e28786bd07c21cba287c50f0072083c16b82e507fe03e482e842f0bc1143e287872f87fe26c2287c6bd00860ffc4c98d630d361c3c28746bd841e158a1bac62b06e918de1ff85e187fa270a0d0c02b016a068415dc2bb0ecd16c615a82b312ea25fc4bd89830ab30afc18e87c883430ad42ac808907fa068454f4559856e0ae42d8817b0ab2013401a801a8ab30904107840305ae0b9415a85590bc2021c4fd8a370d7a03c44f180d70f0a0c7452e82550c6d1af66ef863787fa29fa2f0c4030ab20b8c17082d705ca281454183e10bc2377c1fe8aa08bc3156454180430482290c10782d705ca0ad407889ed01ae358c3c2869d063a1b0453a8eb704aa17822d8c0790577003c36540b58056100c17082e5094202d40cd83fd0b621d743a485e11bbe0aec0be8a03010e27ea2f0caa1010e29fa15dc7490ab2083c16b82e501e21dec06b82ba8b630b8417284a10336083c2d8856302fa135c1ff874913623b344de45b187fe26522b1c3ff12dd15661078991010e261215dc9ed010e278a05ac02b05760ff405a450f880626c40438f37139a1454232c2790a663dca15dc20f056a0ae477984730a2e046c08e815702b205ec15d83ff041e25bc1f289bc8577135c1d783ff12de26b400f80d7034a1b3c368805f0d3e400402e82bf03e60aec4d043af87fe264a05ac02b041e0ffc4e180b51f6e27aa05ac98f09ae128420182d705ca024c06b80f10a021e32015c02b09662602015c0b513be00ac52b8a0b075e0f9452843af8a1e035c00f82b7057200d400d803d00ae1a743608ca307fa27dc5308a528343055c28b40b5816a388c018850e816b013401585590b7a0b942238a4914ae282c17082b51de627dc0cd817d14a210e43d240b182d21192015c02b0ab1022623c8e788057068450582e105ae0acc15c84f10776296452885630112034c06c89df005602d40584089875e068450582d705ca0ad42f080f51de627dc31b8a450732048c04485b102d2143a2d8c87b067a21a2044c2e305c20b5c2d882b3092a1244044463785c60b8416b85b1056a0acc0b590650111178615a82b30bc22914315837102da143a2b1c2d7034213c42d585f914a2296417083bb08da282c2db82e5130203e406f87870f26196433687970ac61e422f0c2b505660e6472c882d10660cec24a880c875f0ebc52c82e105ae0eec0d08403056617822fac1590a2d17863e582b30b6e16ac17082d70bf2141428387d108da196433687d50ac61f3a1d7c1a10ab2282c16b82e5056a0acc2788a51075e3bcc4ef80f50af303643c143af94ae282c17082e5056627dc0cd817d0f4506862878a0b056a15e452281a11bbe00c452984e3075e01c40a7824d13ee398451941a18af2291417082d7076a282c15a82b30342294c27187d90f9a0cc43ee41a185c20b5c2bc83b5148a282c15b82e5056a0acc15c85e10f921f643eb85f5034200cc3c2801b008a) (q (ReplayFast.packedGroup 6 0x12f426084770ac90c1630a859f0c2d0bce159830505e521161c78eb0908319744b1483d87c610e4482441b8942386420d479b8f42259c3cd89329067010c1f08ff2905b0ff46ba482b804207dc6e747a18c5e1e82043c19d010d1afe00f86be90530674710482784963e22411cd132029207e1168fbe816b00ec05a481d896642aa023c4b3008d17061298ffe85ff0bfc2e040c981923c8a40dc02b1425073e01381ce9013007c7d447d984ba3e72225c01f08951f5623887d18c0a0fea3e6c3e310811f2e1f88fb08f8741ec03e47bd830a1d223dcc0451c3e3c423dac3f51bb9013e75d804e8f6700840fb8058877700d4764404f809e00343d983bb014234e2038c24d0a7201c41fd80130656089a1ddc04f001a0eec3d9c3ff1759088e111855087772c2c1dd81f71bca33721ddc7b3193e37a408e8ddb006a013c0068b0b1aee13a406f83e500ba1a8434f8e410e3e06a4203828f1bca09347648d6519ba0eec68847b3809e00346f583fd1af91ec612f854c8f5f159c6e18e76809f013c7f58bac8c170e6c076404f809e10046be459d87e21672284c3e71c91013e0278c9f085f13ec7ba43c19dd614fc13f801707f601f41958e34840310bc01c893e809f013c060c3f11c2d013e0278bad1bd20fc420684931f1d013e0278c59033a01ac0b78d771826047c0ce8a7314e203640608f38809f3bfc64f8d7704022c2c06f804f1aca0f8c1f88e171e69080623983fb14e629c401783f31eaa0f02027c3e710921424007804f040224fa284c2af08e60fec1f38a7314e20f5c28487af0236182c3d885bf085a0fb23d8c4171fb11ebe0668441082e0fb23d6c02f07ce0f0a2b2c565071e190a3d5c79b12ce1e8e3cd87a28f431eac4b3879b0f411eae32a865d0c9e24d23d1c66912d91e6e33686590f351e8632a864d12611e6e332896a8f170b942de84408f0b134c6c1477b87c6010c4208ebf1d291d660ab8f168e73188c787408b81163e121a4c26106911bd67aa83fa8ddf3fd40ca8089009640dc03e46c983123e421d4c3a90d0919fe0ca84be8c6f141c1dc87dc8bc300a46b945b18afe10422b1c2611bb50de6196860d208d0d3e00e806c868b0c747e98705069d0d0e0e1903a866b17441bc4333868a0cd41a188610666218a1a1c343067221a22acc5590ac624a432e89608ac7196c33889368ab319b4335865512590b2601b82c903c113265d58b3d02562d4220dc41b1b6213246cf44cb8c9a1f9220dc4cb09aa36621e8ce191b66366c2708dac818f14d428640a7818e0424053841a871b01ec1c680788777010c010822d00b2428434e43b1807607721d7c4e520bd0dc62e885f886df1ed43d9828f0f59002e36486ef00150db601d82050169085e02683d68343094c10281da82cf05840394107829a145a058c5331ead018e10b806307fe0adc15c801b007a12cc01580b10342414c39881670a1e37a46f389f312f6286c08e89db063a021408386c30d3e3f8c51541a181620adc15c801b009a12cc01585ab05ae16f4172896f136226843ad8e7d07a226f40d08993086a03dc06d87030f1610e44e441a180560acc15c836e81630b5c25982e3039a084415b82b90036013401e802b056606844b789b113520f8401081f700b21ebc34e837105c60b8416b82e5057e26b405884db132a0ebc4d241a185ae0b8c0e6821100560ad415990530a1e35cc6f381a1077607dc1d887af0f620db452e43b187c20ec21ddc5b112e506865228a3313be06844fb43b180420ad415987af0f62016434e836d13c228d44fc83af810a3c921b6c2bf13ba0c744ea42c3886a109210bc06307fe00ac1d7821703be028415b82b90036013401e85ab05c60b8416b85bd05ca0ad415989a5078a0b0c72283a71c1a0db21d7c21703be028415b82b90036013401e82e305c20b5c172822b07fe2694161c9bd1362083c4b783e100560acc15c82c31d2a0dc64c9836f8d2e1782161c69d0d361b9c3878eaf1df209947b189c8842f028410b82530e71085e05082170e71014e004805280c700bc01a80630ac502c615a82b9030a052c089406380c600d401c83ae80c700ec017803505c60b5c15b82b307fe26840318f0109b608444d489ad03ee1dea031c00f006a0ffc01d89a1016200bc17182e105ae0b944d28063139a1d9c10889a903ee0dbc7a582c286df26841598263135a0afc45242c3806a14cc01d89a103ee070478c86f1053215bc2bb878513a1018e4d080b100560b0c03142f99c7e0a62161c55505c20b5c17282e3134a26847c58995034226b412b8211050a26a40fb826b0f59068615a82b30ab1018e4d08e290b6e1554170864913920ad415980630f721f0c4d482bf0c6226b44e883a706dd02c601582e305c20b5c17282b5056608ac12d89a51c8a08b44d483a706da05942f0409780760782031c28705c60b5c0e681f704221eaa030c06300c2006a015c3ff0eb202c401580970ade15dc2ba89d1139a18943d1409781621784015828701620b8416b82f9077606844e8839b05860b943ac84db05c6269431b879b056a0acc31585f506e226540b58993012e09ac4e685330762395c7ab89c887630b8417280d712de011403f8f570335025e1cd84ed1fda23bc47986f509263904478809703510be631b82f90f8e02c43ac87bd0bea265417c82c305c2) (ReplayFast.packedGroup 6 0x2ec28284ff033a120407143098ba20c52168c5d306120b42067c0cf08b116ae4808df50a9d15261178f7c8a2f3c6c3ad8f55092e316a039c16d00e513d60188d8086db13441b642b584e21d420efc25b041e0ad40ef436d87c618ca15ac0971149077e12d806303be0db4513840f1312007451e823509ea01b4200811d1512145c3b482b513fd13d651e836d144e103c2d589ff09ea15222d5c36d144e103c11a86af0d2a41ec4c485ab10361aac34f840f003a3de453d8e7f150916ae20782b3057210045448697056913d608384f4856b27941b68a2713120b5c17282b505663bd439f8a3d001a2a1407b82bf063a036c410454989ea00ac4c4881b05ae0b9415a82b31de617d407889e5001a035c15f878289ef018c27ac4011511110e0318988881f018c05089b707e2018c05089b7012e103a205c631095d096e3f8825b0df2287212dc4b304b61fc215bc7a10f5624e212dc3f104b6292415b878b10910ade1f882e3039a0b5c10880970b560b5c20584f50bf214c212dca5107e20b5c4c0809705ca0f8c12d8a57081613dc50580f91285096e17285bd078e110c528898107c60fc417181cd05ae0844159883d087222f40e9893c812f164404b858f0fe1025e2a4822b04b6018c04b822d0b1e28f204bc063012e163c51340978a9208ac15b82b3012d15262c88548910f13cc0c78e3a90e30134437c8490a4a0f6a2dbc063151d15262c785490a52152417182d7096639f4108454980c61fc42a484b3131207dc05a8a268a9316342bd85b705c60b8416b864300c62a3c5268a950a920a1451e826b10e2228c513825d076e21bc006454980c62a5452682e105ae0ad415984db04b60edc0068549072e22bc458833d117521c62bd856f05c60b84109826b103e0a1445188ad0e6e152437888ab0ca60a5a437c397115121b603189b6909f018c4ff47f180c629323e9c7d306621f6a3d4d07f1c251e963278892824b17cc0928b57168a047c5b44125824a2f7c59a4125826e0494599466385de3a5a328d08b17d112a633186511125129e0e285be894b00340a1813117c1128e25484a50f52128c3d244a5894a129c3f843d188360f423d6c6571129132644288870c9a222222dc5090cc2193444743e790da21c422d886e825f0f9c264812f028237da264c3e709911e9e566831d15dd1bf60418ad68c2f2db40418b6289531fe43f584a90f4d17f62f185e50d01142644688910caa2252209c179082605ba1f3c3e70a122ccc0988b448a1304a437e43e7827e04ba1c5c04b00f506c602580788293007c2119056808f011c64581b115ea0e2c02783e71bd637a46f38d37023a05245ff8c49003e021469a80db0846026c35986db0e1e3adc3e6817b0e9234c21f3cb95193234d40238c8b126234dc2848d3103622bd41c5804f0bfa24c47b8438b927e00340238c8b07fa34dc6f58d6e840310dc42741b183622e541fb8c988363011c6458e931a6e06c47f040479a6a0e2c5ca820107ba259c69b8e1717fe04cc06c83e71a6206740238af501e60f943bc800d081a124c1f643e78402291c52283df07c60f9c006420187162e5464c838b172a291c522893f009e0804698861707cf42ac57a420192ce34dc0ce820107ce2ffc3d680d91e6924fe4b38fe71a6d1d1636d86cd0f090e2e4b38d371bbe37a401a8bff02ae31241c58fe7009e05f465186c10e7a2c3c69883e7127e124c206438b801a13a44b38d371bd2055c6248ddf17fe036401a896d008e34c44b9804f07161d1481e4973806a259c69b8a47148a11b41fd896f9eaa0f124b6c9671a6e0674079878d09260f124b3c3fd001a10047f58b948a7b14f41fd49358e02119a1c5c029174e01bc6ef8c49023a0e2c5ff493188022e522fec77b17fd15ae6e185fc815314cc13c807d0ad602a42a5427384e62ec2482c1a90d9e1ccc24249018c0a1902477c58d11dd23ce08e8d808b0b0fc42c244458e92111403c48f1997632aa477c54d1e1a187c2a948c580420152452c3f1081d228682186c70d2a3eb244fc433084922762dc85b308fd111606784448a17014407c41ed83da142c0e5489985ce0b64108489784923c7a3bbc42b08663d7a25fc4f7031e34cc03e8411097a12fc22143f380723b22060c0c117463fac1f98c0b1a9e0ff43b48d5a8c2f007453140c187fe353c6fc83f30182302a1f9c89707e6185c3bb88991c92356a30bcd4f0c2e1ddc6ee48998eee10046ee8ba2909f3a9475b477787ba2c0400f83f311322e8c01a8d55109e353c1f387771a8a37ac62880431ab6021474a84230d3a017c82b484f91322e8c6f483f302c6213a44cc3f11c010fce1f988a107e2353a1f9c3f3112f226444f43f3960222846a78093112e325c5d1813307e6035c4528d5d113a356c6aa80f309a61de43c68493077d229674e81791e710fce1f9889e9143225c30b43f3913a356c7f38d5d11420fcc1f38b011aaa1dec6a248a19aba22641df8c97112e2e8c58080d7113a356c099809308421afc0798c5102b21de244fc8971c022e8a44ecdfb112f3fac44b489994b629648554897912e3aec58048979a9e35544278a5914b60eec6a2877b1aba21ee236886987f621867aa8424909f0ff46ad484799ae101a30bc3ff1745185606c8a768b3f0a0c03f4565820a3a1410a44bf8b6a11d42b284be897b))) (q (q (ReplayFast.packedGroup 6 0x3ad4478409391da20e4015809307fe267c5ad875b0ed23d5459a8b670ef63d5c5b54789943218cc662409391da20e401a893f0692024c43d825f1e361d6c73e8e9b0a2e125c16f8553059e1e2243dc02b1412259c43d8c7e92cf24fc3bd8c7a92871c5c7428730927f24fc12f85171d3e276249fc76917c924f61ff8b5e91db23b449cc3fd07fe2da2476c8ed107224e4299857b1dae152c130842507fa324c65b821d0d361c3c79b87cd0c02145465e893d1d8d23b64768938927b18ec2b348ed9f3623b249cc83912720ff41f08cbf192632dc10e857505f21a7c643871f049a14e4203854d09ce1634660493987fa379463e48ed87fa31f241cc8ed014220e2475c5331df520e647688390a6615ec2a584251bae122c4754839907231dc6468ca90aea0be46408539049a3c7c2128551092e23aa498c5190acd23b61ff8b62907320e4475c3fd194d20e650883ff0a2e2d8a30bc40307fe185a37ec20f0dfa2b7217cc26b03ee08b417c45c9829a127a0e2c1dd03b607142ec85be8b8b061403e883908f60fe482989b7137606142c688ef0a96172403c874911d62eca0a3c1470b8923ae82981851c6e2adc2398bc108f22f0c00a8113028e2d045df872987c6131c21c842301b61ca241cd053030a38dc55b847917862f1c3de8bb311d6061403e847d08f20a0c2fd827f030a1d74829847b07f226dc4dd857b0ace3b5c2a5851900f216fc02485d70c52098c0f1883891d72f141b68bbe91d32adc3bd8bbe8d2f14e411440a38d2e2c1a04ec6530cb22002001c0a300060272473cf450c5640ba3e8ce770fa217ea10ec3e1105507c60f8821c85a30b7472e415d9f9e057416848e582aa01d2470c3fd19c90dfe16f82eb07690d66301837f06b20ca23d1cccd170208cc5c845e58bc6179434145118a6e1442398c22f20a9145e3988516868719743d1431784ba0d0a0ecc41d03b1014e16c831680030004029443d846610f23d1c56f0f4523660108e4a91af0fe481141d185220742083c1071d311026204850686bb0d747a048bd87020a1245dc2db1bc122c60f48522915f176416945ed838207dc41945c38b8617b229ec4770a7920a64148d99099a366a456c2dd1c0904ae5a98b4102562f02455c4731bad1ca623390710e5122a60a581891f09228e720904a912f225c45188e30caa2382452c0ed047a0302451c65b0cd623aa44bc8e511ce195c46f488d84c614e42a54393872615bc149836e8cff11e433f438387060e0403e430b86160a841da482d88da12723dbcf4700fd1ea618783708ec3181c1fd45678a6615ec2b3470d8086036c02d4619872e08bc6e645a18b1a1c32288c58d0c32152a195c5110b42144a155c32b055518762998f971d0e375a2d8d07f0a95164e12e85528adb09ac713442f8c5610ba27dc25d215d129e226907e885f384c22687a885931874314875b0856129c164440d92b2256c33289268283103409381411d760ffc56643f78b1a1d820a0c141085e049c20683f7159d1036099812701ea04fc08e882d111a225c62a84fb0c56381c2b683f908e237546378c4d0fb23dec2068c410b62164c29481f718e2190463986310f6d225e44683ff024e318a44ac5390496384a1e9c5e90bce0f4a446c82d07fe049c09f888d112a312c39f800c912b20b4217c133024e10bc07a488d905a04cc09380f5085e20b41ff8133024e03d409f811d001a381c633877b18ba013403d82871c0e18ac41e888d07f611bc2a5857b10e2039c220488d940227fc7aa907e907b092c29c8f9c905b0ffc099812701ea05046328c6d0b1e3f7c8358c5f0ef631d2413cf550a95005e1df842d07f23a1c28d850d002e0f5a410c62508b316342a9432b8656236432688d68657196432988e8855723b446d866511d5091612281c308b20aaa164c25d059109ee0b68896838f071c13d8a78844b093429c827f14f2089400b807f065638520fec5d7059d076625c81d883cb079414681fc815702ac18347f181de061400a80768f57052c413478b810a052234bc69710591e2629481da8d2f1a5c1ff83bb17511a5e1ff8ba9006a100c5358a691ac2010c1f08e2f19361a5c6bc8083008e145c66c84250ed200840fb8421181e016406b869d00be1b9c53b881f18aa34341268fc08d2f0ffc5d485330af6375c212848b0a9518ce7aa8eb48ba7107425b847e8b0b0e3414243439e7a0d0a22ccee903c111361fc8f3108510d0e29c8765038600ec79640f581ea30b437c8c3506862d344f889ef08b10d0e07a8c2d0df2113207ac0f5187a0d0c2c28c348b2f175420c843486870d0c07a8c3d0a6615ec2a5842507fa375c2458c3881eb174c61880f503ee165a2fcc58d1e110be617c881e81eb03d42cb45f3849a3e9a07ac0f50bf230cc2c785d3186227c44f78feb1fb23b241f98b4d001e3b9c29c8f55185e17cc6e045f981ea01447f283f100722f7461b80f307c6036c3c445f58c0211fa07ac0210ba630c461a80f518660f84021805907fa1a7434d8c390dce1c3c40f8c37185e3be47628c3a81eb30d41dd8342817f02fc07a44598a2e11622e9c5d301422d322e9c59d0899165e75d8aca8153165c0548dd48b7b1d4c713445987fa30e2226c3ff18690d0e1ff8b4c862b00e429c8ecb07860f142a685510856149430e904481c700dc1a140bb889a) (ReplayFast.packedGroup 6 0x3d541bf85e48a7f024c01584030d1e21a412c82610772234c7ab853f0a0a3aec5758ae515be2ba4212839b087223ce31a892091a73aec4be886090d300ac7d3886915ca0f7c479486988da3e9c4be8868894f151c253468f812600ac1f0804311a63d3c3b488f3045624e43478d0119f21dec5fc468f8d1e1c8438f86f70d3e358c5f78bed04d63fb249ccbf719fe1dec67b48f3806a0d2478f8fc11d7221845108a31145a3e0c4fa48d380a200ac236883307f6096401588d18a8a1094440cf5505be0bbc1088a3a907300d475c8f1e906711b41fd8f1f084a3d542498e2a8e7b009c21e472b84d6207c3aa8e268e0f1ecc2ba88ca8db325b43d946d589da135c6db46758aea0be231dcd6b0d1d02de3d9869f0e3e101c4648021018203b42ba81f70f6608e46978c2b0d3a070415f80b68a7f13b426b8d0088cf0c0c16544578a7e150c4b3431b87be40d215ec27906b509a617d817284cf109444f8e0a82ab0ff475d81550126100c0508b7d17922aec0108e7f0d361c3c79b8515010611945e9419f8c02259a0aac3fd02aa14cc049819f16fa2e745e4857b1d762aec010821d03ee298c34d885717a21c3c2bb8f3712722f520cfcebb0a66024c2bd854b1dae183c2128ddd12f208ac13083dd0daa099c0cf8afb1a0e011c01081c11cfe298c34e8d570dce3cbc10d831d189d067e04985330af6152c30789791dae08ac1308ddd07ba099c2748425084200ac2018269072a0af479785010c6a115c18d869d0d9e1cac39e821d20962ca45648439161e053c233819f11010c6e0e0839509d21b64373831b0436099431d8b290872248433a83ea8c770e54274802101be08740fb86a103ae390419d81a888af2bcc69584158042298a15ec3950c1e0af40e084150d3a087456788eb063a3f6c38244158baa1b9c18d82651bae18041f5841908fe18ec31642bd872a13a45798c4701be0874091904e84d317545378b091a1e08746eb869d0c0210643738eaf0c5a16fc132845684cf2a6c6a88a991646349c0518021043a07dc0e083950d3a1a8c34d88330db21c1c37b870f03ae23ac14a8f87057e0af41348267082a42ea36ac09308062b9c6698cf51996336c06f84e9072a1b546218f2f0a0233ec393c6351f551b5609188eb03521c2c36a415581260ff40aa46158b1a152a18ac24b06290f36210842317d62a9a14dc2bf08460a6a17ec2bf00050a6e06c800282ab05545be8b9d108e2f2475d8abb03ee215a0aacebb080600d421283c308420f744bb84e90536171c130807510420554079850705fa0f34203856f10f6154c06f8726879b1c7438f805f0d3e0f345648acf004e185217ecae710722fd402188d0853713a41ee88f311a625e414d8d071ab22bec023823300420bf214dc4e9053640d443d8575004207dc10e80df1afe34b434e86a1072a08e40e086d90dce39040d481d70676086a14dc71d0e421c7c37386f70d3e25cc10e8395165621ec14d8af292f314e4126854c91a713a41ee856f0b1a102420383b90e3a1c7c373869f11a60f3457d48d3843a2cac584881f072a08e4579824d11a523ce2748cfd15ce334c41c8cdb01be40d41ca87210e461bdc36b829b035223cc66549779aa233d46d78b230aea087417c869f1a4e1c7c29c824d0d1e15342c68db092eb146406349739afe207c687460b872a182a4b6cd6b1191259e7cb8dd307f524fe11c82bf0c220d52185c31d06161f5a49cc5151c8523ae0918e0890f72cac2ba8afa908f2e742ba8bd2907333f42ba8cd28a9f090c2a746fd8c56152a2d3cf3b09850716129875b084e3d542a8861b0389024e1ff8092859309741648550812705b40498ebb155507262bd85331bae23ac39685a70a3214340e482628acb10b4212424987be133c4238ef882db024c0b6840305761bf20b6c02b02da21ec0c180351ae605b443d88f110f609246ed822b1bd2047471b817b1ca6099407a8de507fa327463e831d03821592124c16d1bb6092441c487b82da024c01589790ad621ea0c1c1831ae238dc058819b05e215aa478ce371bae042c748416d8e9600d46f4811d11e2377c530816d01ea3aec49c493d80be3a9a49cc09315a62b745688ac315aa1cc418e90a291e33aec43d48ed87fa32fa43dc09315b520e61fe8c868f133d542fec58d1d69092612483c08ad714cc2bd80b111d614642a58eb50ad6159a1adc5e706b5024e01580930f1217f430bc5330b2211947cb851911d517f604985fd0c2d1e2649c85fd8142024e4768839012624f4506802b0ed232442128be71eaa1dec7ab8c948127024c476883907c20ffc10e869d0d3e1b9c38f85fd0f122db4299887b0ade15dc75a8b6e90f714cc203887b12ce2dba43dc4e716cd1e2640f8b5d0ed23b1459a8b670ef62daa2fec83907c2024c10e869b0e1e3e1c47685fd0ade15d42bb87890a6602c443d45fd91da00d41a4883907c2024c10e869b0e1e3e1c34f871f0d461bdc0fb84070bfa14cc058893f11e2259e2be8eb491e302c4478493f8c96421411c8397053917f60498839043a1a7c38f83e1080e1314476869b0e1e3e1c35186f70d3a1b9c0fb893f103e259c0158425084e10b44b686230b1a144475a85fd1e1525b64788ec51911259e26a84e7190a3b1465c493f806a0d246508239053a0e5c3c4ccc5005610942c6878890f7)) (q (ReplayFast.packedGroup 6 0x404401e83e103ee0874351869b0dee1c3c77b85150ad2099414c857707fa2f52034c0690b063894727851907f211dc03189670c3e152a034c03d214d019e01e84030942138c27f841b0af6019c2bb8bcf15820f7c21c84c280cf128401e83c700ce2ae455d8439079a253431a894680cf0f84465821c80c300bc1fa8045213e38dc25987b901d2062c744806700d23bac2d685af0122072c03044e38b0600f403185331dae152c1fd8f970c7a144430f862504c609fc23185bf083211ec1e28e6d00261a5a261c21d09833afc7c3446b807a0ac2230c03d20210c6e1fe8b9c80cb0f746ee403d80ca2e9c01e40c98d9213cc0c48f8501923d04260406580d60f1c01e9053013d00f601e819d00d60f1c0aa8251007a0674032403d807a0f1c122cdeb01250406274831b1ca202da032c03d00ca00ce01a8f1b04be3ae4299803280cb0f1c080806b00c905861ca822f11d504066f5803d80d60f1c04f8ebb006a1b2c01a83fd048a00f45f18c4f159e058462b84bd188e04046f28c42820308bc00f81c108d500f61fe874b08c2130c01a83fd048a058401e803502c204046f28cdb02520c742718fb30d39138e0218fe319e9040600f8043010a17b4271403d810a2bec5848129063a3794573803d1656040440f403d857e009c18e8dd71efe0c9c21e87c9007a0b4c71485a90b4a11fa271c43d008d130e01a8245180e2b240b08c11063a08bc6f28bf5038208747a6869c897b00d412685391d960f144bc855101f63a3a230c035048a2ff46838af3010a0584687812908c23794665446188c208720b0c16100e911ae0fb821d057e3712230c2bf127a1a72178c0271e4905ce0148d7302e601ba167c46103ad09166ef82448447093429c8dc90445091603583c71bce027a0cfc54b113e01fe29e819f0c5a146472140339d363f0c0198769048a00ac28b825f05e20b7c17582ef1f8220cc167828503363e0403f409f87fa055404f8f9b005614ec156c9c70a6615ec3ad83fb1c8e152a04fc3fd013d065e75d8abc81673aec55f409f82aa02cc6f2840317a62f4404188471d762aec021824917910016002809e81670554059809307fa065a134c13d072a3a2a0cbc02b0806271c5e98083108e3aec3ad8abb00862f2418d871b0e3e1c3c34f8f370e5e14545a2842b08663c3427140b384d2024c0cb83df04a21ed43ad84211e36378c08e83fd09d20734595887b15e62bec203871d0e3e1c8c02f86e70e021b5c1568ac901b202dc001846b016606a2156cfb5182a2c243988ace832f024c3ad842104a20f7c274825f1e36047425e84070ade15342a9872d0a6e14d40cb83fd09d9065e2ea802b080616fc1338417098606540cb819902e6078c15644c38dfe130c339850689db29542ba8aa2897b037c1ef84e908061c6c38f87230e1e1a7c38086d71f0e3cdc02e846b034a10dc28a81f30bd605ec732852f00fe163428384bc89c7410477683fa84d3024c36c84ed09c61314015875b153a36c412f8f1b11de2084215841704d11b6636c8ebb07fa2c8a36cc09304a2378c1fe804307c235446d78d270aea101c38e871f0dce1a7c3978c251f6a30546ba873118d919d63078c5a8c2b14143c6415582aa019430a802b039314cc2bd86171f2e1bf40e4461580ca055404986150cea220436c48a381b224d2440c4031102228c0418b9f082a3aec55848a387be13a42ba90350e3a1c7c39186e70d3e1b5c40f821d1d762abc3b48aa7107a02dc55948819d762f5c20a8abe8db3024c0aa80650cea185403286d907c221a675d8ab88db301942018bcd01062e6c0498bcd17963aec26b8ab900861c1a33ac6150cea11b40158ec507f61b6431dcebb08da0fec1ef802b080621a40418ab113561da47aa8043167620dc7f1863b018121a627489cf17422afc3b48f550e7e010c5a48837175e3f8c5ed839911461a8236ccebb07be13a436c8575206a1c7438f86e70d3e207c10e8aae8db3273c55f8f5500861b6441b8bda8ceb100c5e68ebb1d8a020c55c8b8b0cea2e6a30ac02b08062e040418b730aea18545bf8b7b0492010c75d8aac8c2b2e042ba8ec516e209ac5bd861506362cdc38f869f1d762ab40218fe28c2b3b145b8846d07f6268c8308b4f205a2dd4315816b089a127a032c15500ca00ac05f453f8a663ad205fc5330af63e5c2b5406582aa1d2c03240b7872a412a032c53f016e168412c80bf174e0194434434584d60d1205fc623005602fc30a46d589ae395205bc0930806376c12c8261077202dc03285050c161f7427490868c17182c0608399008d02de05b8ddb04b209841dc809308061b5427483df1102141446988b70182011c4688afc916f09842ba860b123a249c29485650ed2249445b82d303a623fa469cb31165a2c34468c399087223cc212488180563d5c05fc25911a101960148c0d1bbe01147298285073e0b6c0f580bf00c91b565929009164e2bc40518af90382186205bc0931bb6096413083b90042010c1f0805108062204282876901e61b5427480df14c602dc418804f0732030236ac05101461b5446980c1180a13b41cc80d71061234e2ba870705f213b469446d58daa02dc6a9488184b2014401584251eae17962a288808a7f179429f48699c6e394c6b880e703351a3e16d81ee8bcb1634311802b0b42096413084250a96) (ReplayFast.packedGroup 6 0x13c74d815f00d20674015803d139e2e84064876909f62d245e68101175d0a663158592849310c4214421d89221d6a0afc533013e01a4027803d049215bc2a58ed9033a034429987d90772182c0158dd7016235a4247815f043a135c43a4249813e02c43b48248843b087429987d9024626bc70d4249809e027c299803d0fb23b64034819d0056057c26b821d0492101c1f083df10d109260be871d0e461b0436b8ca31676393459e421d9bae11cc4cb8e1a82bf272c70d409f878e01a40ce809e81a315f429f406981a2013c74d806900c614ec2bd861c81a301a4027853b007a018c1fe82ac8193109c3ad406980c60f1c049803d00d20f8402180c901a2273c5e6821d17ae11b438183fb086e3e1c38c86a51fc62d240af844d0935087601e829881a303241e3809300d2013c13a80b907c2018c01e8e9b0eb61da40688155043a101c2ba857113561e24060421d884e018c26284e70316063c23681f507f63eec785418b93961e245ec4155979626fc78940d180860f8401e871b0e3e1c3c34f8f87086e1c0c5e58fe3168d02e6027804307c200f43ad876901ba02e4068857517361dec59d40d1809e1d6c031803d0492101c4df84d51eaa062a05cc4a107c2018c1e387210e361d4c3878f870f9a03444df85751eaa17f405c40c9807a028c1e3809300d205540278275007a0324027827500860f84031803d0eb603741fe89c7173a2f245c68bd104d6063c2af81f50a2a07447b38b451d2a1a8c34d869f0ea61c3c38f85611f0e1db420341f58a6e3aa20e8c5352081055602783c7012609d40348043007a0ff47e488470491037673e803b0386091c29c8f5103b903261fe884680d30f1c0498ebb00d102e65e7856d171501a6064804f007a0f1c55f8275156215d406e8069157a381c762888715662abc05c862f155215843aa873080d300f40278275156203742ba83c70792128455c8439099e101c03487210b7a2b0206ec26504d622e4557406989fa163403486351299032675d84608187107421f40b99c0e0534064406184e2090c309404f8172013c03083c707fe055401e82b118a62e0470380c2817300f402783ff16fe0ac401e804f07fe03745bd877b0ed22cda051c3fd17a5013e0278061078e0ffc0aa803d014602e40e5810788da314c7b1888707f609dc84840a3809e0374010804307c2018414383c707fe05540ef803d01463bd41fe8bc9138e2e340c78f63036234cc13282771b723b8415183ad04563abc37486950d3e1ac439080571f0e034c22981bb080e13e42b88bd481c313e41d140a3809e0374010804300a20f1c1ff815500c200f427985911c0e1da40e58ef5014611ac4e98b4b01da2e4c083843d16b1028e4df80a316862e2c083843d16a901662398389092220d2027c0dd078e0ffc0aa8061007a013c853803d00b202e61fe828703be271c77e8bd280b3008402183e1007a0f1c77a8fc90ef61f34124843907fa133c38887150e3227044e28b8d168a1b9c3a086a51d9a2fac255805700b202e431a855b06fa03840fa86990fda3abc37081d0809f03740308287078e0ffc0aa81df007a013c30b821d05332f343bd87691691013e1e383ff02aa01842c880dd007a072c14c8bd90ed21cfc2b88b47009e2f2c15f80db0f9e0c1c3c84299807a01440e585910042010c3b4873f1dea0a643bd82490ae22d2a14cc555179e2d0c0518b8b0c6215c421e87ff16aa3f543f841cb89fa072a10ec28703be272c77e8bd6818716445bd846d09e6030c2358b8281872dd42c8862307ee0ecc2d08e1501861a140af814d06ba2dc41698b4f063a1f243eb83470fb503760308287078e0ffc0aa81df007a083c4b885911dfa037480883c7043a1c0c7148d331bfa003c1e2421d807a2afc1e38abd0872133c10e8ac10c6215c414c446b89ce15c43f944499d762b1220dc2771a6636e2059c58701650f3615f813f0005072e2c8828703be0ecc7b685fd20d23d52059c27906b63bf2034c58d1ed9018601e83c700c201a41ff815501660c6a074cebf00b102ce01e8b7317423aec55883e100862e6c3b480b31676092406d8fe3173e1a7434d869f1c0e017c387871f008e3e1c20382bf0892139c00180c1023a0fda059c25b0ade15c406085a11eda17942fe406987fe01a2048c1850f5501a60488069078e055403080e9039602ca14cc7ef0be21ffa10ec4fd0c461fac31a843f08de12620e5c575078e055401e81cb1d7608740cb8ec51c0e2abc1318ab30382168430c8ac0843b00f42ba83df0872133c203871d0e361b9c348881f155e14e483b85fd1581072e2ba83df007a010c38384c305f2092427384370e062f645c785390bf902ce07483df007a02cc261843708721c0c5eb40e9807a03a40e5805110d1072e2ba803d15720f84021870709860be421b870317162f2c29c84d5031717f45e740e9807a2f32048c06900c200f404883df07fa211c5e989c3138e3aec55d80430e0e087417c824909ce1a6c5c68bd117aa1c3c29c858d0a223bdc1fd854b0a2a11d430f9044812300f47e44069878e0554030803d170215d403483df07fa2df475d8aad008609245bf87690e062cdc21b84c11d2901a601e8b7a80c30ffc01e806107fa019c5ce4061807a0184033c063039101861e3815500c200f4235806700d214cc2bd8ed70456))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5c07c828703be09e423283eb0a3218fc01c83c6829300c40df80f882030a1c0ef80b281f300b4080802b001a03e45bc8b411712009c10782c9156d03e6018802d020204bc0a4815b02ee00ac0068581211203e435586b704f2083c1f58dbd20a233245fd8c8311b22bba0adcc5300590526018812f02ee00b4080828703be1604015853304f23e5c1f58efd0c5e36f40a48bc316822f045b284cd095d0526015800d20a207e2080c581048609cc6de8e6881f301b41a7802500461122018c02d050e077c30b402d80623794018802b061603e4016830b0a663d5c0a4402d80560c2c018802d01f314ec2bd89b7137614cc1b5402d861600ac0a4802d11562d4a016c02b06162d040a4802d16ca2f0c5cc817d1946047c36d86cd01a2069a016c30b00562f0c4db89bb006214cc0168ebb156e03e4140857b0a762efc3e684c70e223b34399817b0a961d6c0808f670c1e180c210800d028e121407fc13116a503e6185802b17861da4016c30b00562d04474830b005626dc4dd802d006300ac299803102b615ec07f85c701f2096c0cb819f1a95065e0158ebb01f22bdc6a38cd1004203fc018815b14c6379c64740f98062056c07f8ebb005608546f3807f8b8e00342bd85330a96227c0cb807f0c7a0b9416b8a851036262407c83b501be0e543c342158062056c07f8fb70062056c0dfc57b0a66152c5f58dd7085617d207fcebb006215ec140815b061600ac29989bb17322de455b89b7008600845df83e30f661a7434d87330dce1c3c3e68bc31dae152c6e8822b17d6183c5a98421086601fc1d783150c4a14644ba8b89178e15a40df84dd04ca1a3424280ff042900c6455803083070b4c2ec8627093d00c60158031144e28a42b5403183060c2c1be8deb00e610740b48031017e0ae415982e505ae157220ec02b083a28044ff856a883b00ac0c1841d001a10a40218431004210f44f289e70ad510c651e8a3f0ad510a64c589890ad51076185837d04ff14cc13f8f1d0449060e185837d00523a4c0228e2303050df601589b70391069e0d38bc686ab05040968be086173aec18543539bfe410a185c35304b601ac1be81cd03920c2a1a9c37d08020a04015835304760094299857b0ed2152c2fe8ac70c1e18ac590800d027e0e5c15f806d1f960d521a9c04306fa08ec0e68401050201ac01585330af60d4c76b854b0c56189c30d800d04c6118c7ab841d0f661a7434d86a90e1e0d3c09f8f87183610e460f441d87ba0f8c1df842707910df6015837d15c6100414089891316386a1bec40105020d4c021806b005614cc2bd8ed70a9618ac313837d144e33ac5f982630ef6118c22b8cee86fb14cc2bd854b0c56003430d86271dae08ac0648e7d0a760f741e48407027e0df474a440793ce27942df43c9950e2a142df435388021da41404327830a051a185c4010503056c0158d4906a62f0401585c7001a3e6c6768a890af614cc6f38caf072a0a0458d854b113e366403f84151b410a062e382251a3e379c0068a8b151223c47298d711f4e319419382810616203a1a9c02b15162a246a4815b0af614cc75d8b1b06a6347c13f85690a320d7e01c854b06be0f121a9c02b15162a242bd853306a633b429d836b8a961d6c1afc6011ecd0d4e118804300562a2c544857b0a6600e42a583c5078618041ee8f670f66146434e85690dce41ea0adc57b0a6600ac203854b0c1e3aec58d8ed70456052460e80231a92375c1e48ced03ee056c68f827f0496003409f82bf00da1abc36f870b03ae3a841a9415b880e00ac2bd85330a96375c1e48ced0c023aec58d80431dae08ac60e8a8b1512052403582130382098c1b5862506be18a40ad847b022624c42df415b804600ac632814102b5101e200814887c30f7441543af8a7a259a0a4c57b0a6600ac0a483af178105260a4857b0a660ebe6eb82ad884a10641d741499d760ab41f0802b17322d045bc8ab716a607dc5df808501b605241f186b500b90ab61f08ebb080e0ab42bd85331bae11ec1d7c54b12761092156c53300560ab42e283fa855b00ac55b804316f2009c5cc81f70af614cc5b2813701ae01543508e41075e2f1c76b854b0c4a0ab2203c02b16822fcc563905300423cbc5f48c1f14c6306a1f0c57b0a660f7e1fd854b0793165c3ad43c79ece0f121e0c23b046233221c4c3e31d190df6740834e86bb04ec63c42ef89ba139465642c9808610f2158c4cd1ca90a8e151800c855b0f0413142a38c163ff464741c589be037c4184197884a152c2ea8fdc82273cbc2fd81930b3e0054089418b845e08e4664415f9a3e08bc6a44155819213ea080c53304ba153205cce9b050e077c0648253040a164425d8ebc813f07bc3db4069827604cc613402b87fe00aa027c75b086610ac78682c8807b161403d402b809e00ec0af809f00d20674015803d080602e404189cf040a071205cc15f013e01a40ce802b009e00f405c81010aea15c44d580c10f121d6a080c9cf17421d6c2bb8f550bfa2f6a05cc101013e01a40ce804f007a39f43ad876907ba108475d80f302aa062c26b80b9080e2ae4553871f0872228a0c5c19d0056100c0cb8bcb0316037c274864b0c29055602780dd013e1da4034819d01e600f43ad815f00561284236815507f618ec7aa82eb05de269c4b8828504d6037c3c04101813e) (q (ReplayFast.packedGroup 6 0xab40dac2b11d7600ac33d83ff179a2afc5dd83e507d206d221ec02d087911264808df50a950ab63fc864f0fed06fe0df88411255069e01580a1005a069c21b8553051b124414641a78c9600b42d58069034e3af415682b0885328ec7aa42ad8056028403185e31eaa0a367ec90b0834f00ac050864b1dea3af429b85531d8e18b41458fd90b9e069c44b4069851a01a4325802d04ae16ac26a84290a0a0ab2214c28d00d2192c28182bb89aa1fca146c0690c9600b412b84d5051a0aec31884ff085110f605080a285770284016828d01470ffc05140698e7e15c4016806900560eec15bc3fd1b2901a615d864b0a0600b412b85ab0ae2095c26a802b07be154c15b806917a62eec09b83f3169101a6034813b07e6365215bc2b706ce19ec05843df87be2db215dc571005a067414682ba886f192c27f42bb805a23b432584d509fe192c01682570b560e9c15b42ad84ae18ac80d864b09320ab43d482ba8863192c44180b110fe0c244094339922a0ce4486442f9b4615cc6a444298c9616ac4ae441f8b56238a20ec9010ec21902206c0d71f5d0fae0158d4286eb095c1ba43438c9616ac1a188cc87bf100465f436f850e09ac1b78fd5126622ec143821304d622f447c439388022f12000c2bf046610f418e81290e2e1b1c00086c286ef07041be436f91f2412447a434385963f3c181855885bf0534239818310cd0a36325862b2016059412b83a706ee240478a807e85171d6c2a685ff1d8d03462ac80d1051619bc32f8968851703442ac89330cae24ba0fec14b022d06d64a0891d0cba25120adc2df02b607f47c040b1816219ac32d889282c70dbc0b183930519058e3f0828b0f8d02fe0b18f1a815b12640da849e80cf094c2a94031832e02b2016c20b005a0d0c2bd85331f2e02fc033853b00610ac61ef82b10ff6195c3ff43df8ff21fd432a87f2875f0cbc3d1437586ea0eba067c011019d06fe33481be85df1384177404f8e6a013a1e3c4730b910dae1f1836a85db0b8c17643af82d610ba00bc3e9002d0df62b9861886d7007c386431589b60c52176c2ed0cc50d7e2f5845a86ab244c25f428d851a1f121a6cf151b9608240ed434380c629ea1a0c09319490cf60c79038866f0cdc0238ba50462342219bc337045e08f45c34337972e08dc68140cf883e033a194c3ff06a9033e0678446863f0ffc5e742ad92b20ab44ad428385060c7c334866d10010c7e3f186610fc90c2e338866b0fc50b960c28114859f1fec3ff864d0ff90aee4ae895b0ca6249a15bc7dd0fe619743fc42b18cd6196c40142ad8c9a257207fc0ff00190a0e3fe87fb0cca1f8213fc40117310896406887310f1067e0cf834d11fa0d044834215842a21dc42a828b10bd085610a828f051a214a10ac851052621720e4c40d0392257c336892a839319a43338661125106fe32786671259067e43e886b067a219204ec7e7013a132c3f1418b899212a43d6889082b717a480641458eae1f4c19b83470f91044e0e1824703c103ae075800c81ff03fc5e08143168103fe0a2813f183903ae83780ff178103462ac8ded12b2196449340b1910a1954444407f8f420adc3cd83430cc224da033c0b1005a082c0338a7d14f615aa033c06700fe098476b407f81620034105802d1b123aec5888ce10042019c15d82251a7a034468a81f7038203ac62e831d00fe305c15f82cf1da501fe058800d041600b46c480eb18ba019c1128d15057634f475d8de7194a0ac403f8d8a81d7019c6eb857b0a66044a068c18b04663412058c06701d601cc016806701d6034415d806304fe02c40ad819f1bd615ac0498a5f0daa28e20cfc0eb11560344031802d13fa15aa0adc0eb01a2018c0168a4b0ad502c607580d10162018c0168a810ad5034607580b11bae03440ad40eb805a03ac0e488e0832f1834194416d8c5216fa075c0670ac603aa0adc5330af614743d7410b872e15dc0ad40eb81d6019c6eb80630a6615ec0cf82ac81d703ac75d802d03fe019c0318dd7021622746eb85330af60ab47cb835e821700b407580670576089410a8dd70a66414c0b681bf03ee042c1ca83fd1b26135c6ee83dd02b615bc089cfb70559042e0168d6c81d701346eb82e500ce018c6eb847d044a14cc075857b0a3a0a0c2a585670652042c0898dd7021615f4299861f032d000636f86b7000107266eb81c9009a0b9628e856707b6181c2e941c98af6019c03185331bae11ec01a83c50a96175421a814f032f3e5c76785210a1a004c037410b82161d22033c02d00ce082c53d81c9032d0b2634f83dd1d29065e033802d0416065a15cc3ff15690ace1cb84d502b71e7414e406780ce056a14bc3e51769056e105815a85030c7c5bc42738466228212dc2db0769085610a8ccf19aa08bc6634215842a34241168046842b08cc11c8d02834f069c5bb8cd5046e331a0fcc3ff16ed069e0d39094837f0ff46a041a7846a08fc6844197a1362eca0adc02d026105261ff89b282630ff41ff8bb682030c74117813106a2418c38240f9872e0a5a018c36b07bd00b601682bb005a3b64016803104ae3b5a018c0f9006200b414381df0b0214cc0808ef50a9609e42328dd706b60fac300851908f63d042df861f0baa044c5f581788203040401640f9915600c601580f916a600c42008c6481f300b42c085330292) (ReplayFast.packedGroup 6 0x1a40ad806683573f641f4854b07a63d52094c08502520afc4044109809a1d247bc81ab071a0644084868e80df3614037420d81ce013468981ab20b20b6c1ed82af03dd0456157844108f604520cbc1851bb20c9c80c819680370fa400d41ed8a72153a066c3e91092033410b851f1a263f642c881ed082e0834793844083db0fa47ec83350a6104460888e1480df063c03c80151a6611e4044908f1e8216d419e401b842e013401a825104823e3c03781ed00361d22102c2710e4a3c020f5c7770eb504667828e30814b0da412785c10b22081408c4045808a17cc3a38c0d1ca637a40b98285073e39cc0f580a4811711e404540a780562eda00dc0a700350a061ff831a81330afc09f8098821708e40854131805604c213fc23d004604fc3794243915205020fec085067d079609a878483ab179c1ec41d3872a10320e4c689070a1a0205bc0b70046117c3674187830e0c840fe41c58f9a0c740dfc00b0e3106d609a8858834f14b44588530834303648268b1881ef176c16085c30602000a067c019019d02b6210844a8147035c3c84069850e077c1298e9b0145000602c864b005a3aec224800100d21da40568631034218ac00680f7034e13446a38c1b0ae60e5c1b789331a3a37cc06e890f057e33aa0d3c95d109615cc57b8d4701b6300a07bc64b0bba034418683b705d203da0d0c6310a96401c29b8535085a109c1e484d112ba15cc0ef8a4f016102b60348769005a192c2248ebb00b22a3c5488b1f1b3a308426880db016218ac313800d015a068412f875b178a108424b81a68343003416981c4815b00b45488a8f0a9a34ec43080ac8163152c7aa900680d3192c1e88001005a192c2248ebb00b201a4318895d0ae610bc57b8d4706da34f41dd827e80d301a4000802d0c96112475d80591a9a368c58f80b11b3a068400685f7072e0ac421f8d8d0872254c4a689210caa19ec4a741a18c9600b412e836519e203440fb8dcb062622fa058c02d1d762c7c5488a8f0a9a14dc29a8d9d04860eec1338d8d0ef63082034c64b07a2154c000802d0c96112402c80690c6225744b1842f037e19843088961001a0c3c1b183711112120c4a44069805a368c6ce8243077609842128d8d001a18d421c861112a10006016864b08923aec02c8ef500d21cfc3b48f4f001a02c430d8627034213642688d9d163234745df8cad183618c400e8237027e06d41298ceb057e0b7c0008c62836b306c00681b505a6233c67541a180d2016405886270e7e00343b48ef5005a192c2248ebb0342094c16981c50c6225744ab890d0392258406882a1053e230447b81d303ca1b8c19541c98cf6372c49682d906621d0c48a41c58c962c7c6ce8c2119e2036c15f8825121a24242ee86551215068603480590162189c39f800d1e9e1da414381df1dea00b43258449015a18c44ab841f051603441ac8df3067102b6006802d152230845e280a3015a3334741834281630a1c0ef854b0aa6401c29b8535085a109c7aa83c90bc628ec26882a1039101a632583d100b201a4318802d0c9611240e289570162095c1298259001a068415082cd118224340e982808343192c068892d0b9e3f3c316890d0c060cc448a40b180b200b43258449038a01a43188ebd083e14dc0d08ddb12ae3bd432580b11be2422448681d516f102c64ab895d0c960a2c068836706c20e9c058890d03aa2de41ae8cec851719ec78a892d121a0bdc2e681d50df61cec28941a18c960684145834d06c20342034c02d1b4601a46ed8243805a0e4a0e2c5c10aa6095c00680690c6225744ab8963037e198430882a112c233b44608fcf03a62432034c25900d106d6064854d0a6a0f22051c0c91ebd01a60168bc50802368a02cc64b00b200b46fa8069038a00ac3258059036a090c016828d0c9601640da824301450aee37a8fd885630fcc49d8fd8855b339c6b382bf1831090e01a83c5092213fa0e2c6310ffd06d603482ba80b3152c016864b089201a402c80630576141416784ff0bc63d543ad842520fe059407e41458056182207ec88d0aa501a602c864b005a15dc2b8844909aa01a40a280471d762bfc01580fd1a8635641dd83f31fb22e8460484210922125c6a980db034f04fc21841458c56356407ec02b1a860eec2008ba080d3152c2a9853900d20fac1dd8ee280d309841ff8ba080b3135432580590a0a01a43f940ad91be09b406483ae80d3192c02c8505005a112403484d5015a15c426a80fd1e9e06d207ec2b10c9617dc75d80630bc6173c33d85dd1ebe09641ff83df175e2f4c55f8bcd07320712056c02d0c96112428282ac80b301a414384d500c6192c01681450c6215c477a8ebb0892257405684370ed2189c24a8491111e01643ad8fd9077e22cc16980fd12320cec48740ad805a192c2248ef5050e17042a5855307f213fc1e3854b07f225ac75d85e31f9e3d544878fd9015a0efc499834701f9051612180a1005a00ac0a282bb051a028a0a2c1a7005a192c224802b014201a40318145014700b405143af875e33345d74243814201a426a80630c9600b401581a704a6090c21e8ebb0ed2112422681450c1e125424880591fb231846b38c1919ce2eec72d8f771a35051612182530a960fe40a283c780fe0a8421480ac828b14dc1fc85e31f9e3d547ec83c7015a359c1968144889b))) (q (ReplayFast.packedGroup 6 0x9404c415782ae003426781b484b70e0412d44cf85a6175c2ec9030805712ec01583d4881f03640da4155881e0552266c2af07c609120d0c7cd0e321a941b5402b80560682075c02b01d503fe01580fe82bf00ac0af42a380560a8a265c02b0f4d101e0158406878300ac1e0412b805604aa264c02b0ca1129601584a4898700ac84444bf8056409a25dc02b209912e6015901e896f00ac81044b38056398a258c02b1ccd12be015898a895700ac50044a980562a2a006c02b0019129e0158bc4893700ac5df44838056318a23fc02b196511f60158a9488f700ac4f24477805628f2237c02b150911ae0158a9288cb00ac55b446380562d92230c02b16a5117e0158b8888b700ac5e3445780562a5a229c02b152111360158a8c889300ac54344418056285221ec02b1a8d10de0158d48886b00ac527443180562f02217c02b151110a60158d98883f00ac6d2441780563682206c02b1785100e0158da887ff00ac65843fd8056366a1f5c02b16390f960158bfa87bf00ac60f43d9805630821ebc02b18390f560158ac687a700ac5a043d18056308a1e4c02b13cd0f1e0158be8876f00ac60143af8056306a1ccc02b1b390e4e0158da6870b00ac58f43778056368a1b7c02b1b550da60158d4a86cf00ac6474365805632d21b0c02b195d0d760158cac86b300ac6cf434d805628fa1a4c02b17c10d0e0158c44867b00ac634433b805630fa19cc02b18cd0cde0158c64866b00ac635433180562b32195c02b18b90c9e0158c4a864300ac68e431f80562bba18dc02b1a090c3e0158d1e860700ac68a43018056348217dc02b1a490bde0158c8285e700ac69142df80563632167c02b1b150b360158c16858f00ac58842c18056338215cc02b17650ade0158d88856700ac6c342af805634f2156c02b14f90a7e0158d8e852f00ac675428d80562c6a145c02b16410a060158ad8849f00ac58c424580562bda105c02b19dd07fe0158cd083f300ac67941f180562b8a0f6c02b18f107560158cc8838f00ac676419f80562fca0c5c02b16f105de0158cf082e300ac5134149805628a2098c02b173104be01589ba81bb036c09440639f4a03d202cc1950b4e0bea015cebb0055011e2d184fe8067007c72f805c805700ac0978033130e0164023851703fd011e019812f15c200cc0978059006a261c201802d162a018c023842507fa2c4c1a48f5502162c0c2fe8aed06ee2c5a02cc033025e0ae2019c047005604bc1438403005a04c406e8149006a00cc3b4834919ce01646b382ad03ee08e43b48c191bba042c6c883dd1a36036c0e08fd68293011c2ba80dd026200ac0978063050e100c01a80330aca1da41a483c5084e042c0b8814914462fc466a8f0d01b617f46748deb1eae139c1cb80f30a0a05b61dc8830829315d40fb88570489042e29c824d10710376201802d005604bc85880470aea04c4015812f00c60a1c08580c91d3639f406e83dd029213ec78683370bfa0ffc5da8ba5177a2e1c27388c9072e09ac7e2410b805605dc0c5802b03f215d4015816d03ee00ac29c883d0bfa0ffc5da8ba5177a2ee4267810a83170ffc14b41778aea00ac762816c826300ac0978403005a0adc0988de5026204bc0238575005600d41fe8ce505f2371c68c417199c60be468b416d87fe2e1c17c8b76826304c4097c3bb025e018c6898f03202504be0268e1d025d049609281710ef104be023812f050e0fa482d412f8776018c0978539049605b41f48ec91fb2003c836883d0aa207540bb416d849614e41f483fb07a641b42a1855108ea05b2097c20b025e018c10b412f825e018c0c583e5033d06ae1cb8fbc833f0ffc7e4418b8a7203741f48ec91fb2003c83681d5031615bc0bb854a83170ffc1f48ec9001e07547ec804702ee152c2a8858d04560ff45d58bd516fa06ac5e841778baa21241fd8601082e3b3c23f412f80c6067c1ee83d307ca385476483f31fb211d423c8477001e05dc097906d0b7e0f542ea85d1038e12c425b858d03160c7a0cfc5391ba214e40238287038e163470a83e91d920fcc7ec8475001e05dc097886f07ae12e425b84b10ea210d42ec893b0ba215440c581f1033e03b20e3c5391c2a0fcc7ec854b08ea24ea0d5c1f7056501c603887488227091c3b288b91e52044c0e3838705e505160ca874881c7188c2ca81ec819b059c3a4807120b102fe0b484a71d3d024e01b88b902260b1c07140538c1606a2023c0bf00a6033401980351c5e0eec0158ccf012600d469f83490ed2011c0538c0101e606aa066c0bf00a60ff401583bb1a8102fe066805305160512019c0bf00650336140805380a60ff4066824f1e9e014c066802b0571093e0158b1283570afc2bc40cd8142077c1fe8053019a0ffc4b88f0282ab3f642c884910355041e74d8154819b0ffc55d40538142014a058c8d91de20b52053c56505a50166010801f17ed014e02984030059014e1fe80cd07fe077c0538059012600ac5da80df017200ac5bb8bbb13661da439f859101e62cfc5d282bf020e2ef431185fd01623d54278824f078a05bc00787831fee3e841818052820f15c43c840598056100c0e58591020e2ef402c8bb8819b0334145c1df042d093e31185950c6641fc75a42179a263c0a066c1df009a0fcc0668078814f0ffc05341d58bd207520adc76904a6) (q (ReplayFast.packedGroup 6 0x16e00680bd0226016c0e3818b03fe414c6f3833b033e021419f80351b8e075202dc071001a3aec02d8431086e0a3415b90531bce07dc1f18043066e03741eb405b80e2003475d80e900b6119412283d520a60cc4042833f02160c7a02dc00d004203e482980351bb612946e3822b020e016c1958349064e0f8c02180db03ee1b9440f405ba0a6008418e82d500161ba437587190d3e1adc36287090f163e8c082847b0792133c166800702f607dc1a883e30f9a016c1e884d701a60382083c30307ca0c6c1a183e30086036c0fb812881f304c41e982b903ee036c211836b0d6a0b22074c071001a3aec6f3886d08ca04bc09882b9004208e40fb843317d610ac0748f0d08be098c40f826b11de153439b845b0ade1bc407c40e99bce010c1f1812f10da041c20680e90f99041e5f580430a863d9c322851501d23bda066c58d1d862faa038c00d00e2071c0c581ff20a6379c19d819f03fa0332038c00d020e10c48298de700e20cdc1eb8fa5061d041e0068ebb020e11948298de706620f547d280cc820f0134006810704260fcc09d89130d7a00d40938f7882770704119802102620f4c0fb881f057e12d2093c38d0419041e00683f3019a04c422f83d30a72036c2118e1505921aec38581dd020e116a066c04d20a6244c066807106860c043a483db07ca131c0bd8200822702f408982fd001a01ac75d823f080210dc14682b703ee010c1c481b50d3a1a6c1eb86a90e1e0d3c3e6811d01d6060420b411385fa3aec05e83f309c2003420083d701b60fa41c041079fb2163424240bd817a024c23784490732044c09d810704a611bc224803b0eb603243b481268277020c1598297027606ac12a849a8357112476a83210c56095c026835d041e093c23782350ed238e41d7802b07f604cc7aa834f09321ab403c84c51c8210ea09dc29701060acc1ae820f049e003409d849b0482078c6ef8321090602c41d7413b841e093c010846f089208fc09c806d0d5e1a5476a832105aa120c23982ba8227024c13a8112824f3a6c087c203021d044e05e8093052e1cfc049820f049e02f47b7849b003a003411f81130566010c3b483af024e0c840e0873d090603bc0c280810d261f0a093cef50125044e76a87bd0642120c7d281aa817b024c05084290802126a049c093093637940898093093610f41cc8297024e0d7405e83210276093c6ef85e1174e0ebc0068fa5090504ee40f87370de208b413581f705f20a542b9839506b2003413085a0817b024c24d8113052e049c1ae843d0be614e41268ec51d3e03cc01580bd047209ec00640bd852e10f412781f707fa0e6440a88990bf2191c05e8358824f0d2c0b390531bce09340068483075e3e9419041138126126c6f281128067007c3ad84211cfa0f7404d80330d7607cc34a8f5d0761044e049849b0f6a024c24d8035052e0e64089835d087a093c09d83210a7209346c081271d96047411c800d0b8e0c8c1d7802b0906070c70a84750585070e1fe8829194605f479f413b903e1ba434f83bb1bba0f8415941278126126c1cc8113049a049c1ae850110521efa093c46f0892093470a847511de10a41ac850705de1efa089c429087a059c8298de7001a120c1d78085067e042c190409388de11240498127052e1d6c7898112824f10f41cc80250476049c190881f0d2a1abc09d835d0802070c036413b887a207c34a86af04763aec12782f9040e0d3a093c0931d8a044a049c43d08de11241cc809306ba049c3ad8037064209ac20084290ed23d543ec83af001a0e5413f856f0ae63ad41ac4127887a024c1ae8399052e049c1908dc10276070e099842903571da41d741279d7610f414b823b01260d741cc824f02261da41d781330355024e21e846f08920e6475d824f024e1d6c01b832104d608c420084290ed23d543ec83af001a04fc1a786af0d4e1a548318092806f1d6c01d8317048e070c01b810e824f10f475d824f07320a5c09383211b820be4103c11d0ae60d641fb8112824f0a5c75d824f07fa10f41cc81130ed20ebc0938483040e11cc0a68cdf001a1ce40c181ad057e04fc1ac863110cd049e11d812703570d3c35786f70a7217f441e8359001a15cc0d54113880210a2049c483215a3df201bc0370126012408941e3852e0d7453383af01e600ac0ab41d1801a05e41ca879f1ce21de20c4c4d90736226a0c3cf671dee14540e8411984a210da046c189011a061c0f181188a071dec16044ff884212f227dcebb048913ce75d83ea890b1064279434789be108c09b869d0d421ccc02f8e41090a000c1a38e8a849311cc70a83fb0492239a279c93b0a9513b6012806c89d714043c684e989a6137c20b44e789a613ac20143cb88720f2a234c0d901be2a9a1e5c3cb0e2a1c4c2344023804604cc2f744e59d3603241a684fa89c700e47f244c982661322270c4010519136e00684bf0c4107ae12981ea89af0f7c3c5833889ab082c40f8300899f02841db406f828a01ba022cf93008912f600f8e328537050c14d415b8532056a0eec39703b9042e08584bc8003128400042ed85b60bb2054c0a9005907862bf802c83bb050c49f410f83ba043c0f0443388662faa1e6c687108a1a2217ec401038d0b2607f82fd001906d606d81b507020b243554381836a1aac35b8f5b079906d601287728133) (ReplayFast.packedGroup 6 0x82a010c2370466062a009c0bd0026008401487b5051a013c1eb801f086e0d8406f802906ee00d4022800d04c201d4472811d066e0214046830f006608b40e3875b084229dc35c86a11cfe0eec15b403386ee0c3c13583d70066071c25c83bb03ee1ba415b869f06d5011603283d7003e10dc06f8395026a0114187815f04d60eec21282b7084239fc069869c809f0a34014843706c2037c1bb85c7001a0e540328045061e057c1f982b7009e30540a784171e3610540e3404f84d6171c0068361095210bc19b8b051f2a418c2b784170e0a07d40b082670c1e14d42a540458a72379412681c7047207dc02e86a30dee01c2014cebb06c200a41eb80d901e613ac0928ff5032a11e4044804b00a601f2014cebb005210dc218828d003a0d842548377008a1a7435486e7015e00340278151038e1404274823b103e1efc125830e815f08f42a040459cfe0fcc15b40299d760d842188337024210dc1bb828d01be00a421884370952013c0e38dc1062a0c3a014c00d02ea0e543bc8e750f3d008605e8013004200a405785e1008902be0148367015e0edc0108245003e011401a88e5064e1e2c35c86a11cfe3b2415740af805200842e38045880204c2014cebb004200a420080f3008a00ac04680af0ac6129c22f812504d606540448781036240da057c029008a00ac07984ea811b00ac0798539049613ac70a847908ea049401a8ecb0585016e1818dc10581014e70a9036808b00a401083c70802118c13080351f4e239414080f50f161ae435083bb1bba0d041ee845480533aec01085c70802129c0978465009e062c06e831508bd0086200802902621ed4014836700420edc06c840102620034122801f07760abc1a38e7e80431004014813106ce003401080450be637947db8369063607fc1398326804300a42008131048a0fcc15784cd004237940ff402186ce003409e84df00a60c6c01080431cde105434e83690dce305416a832680a7010c06f8de503fe008473786a112f239042c6805280533aec02d802909be00341ca80f3005602bc09e81d1011a097c3ad842108b2183c48240af8a0e05b2046c4df001a04f41ca81a90da21a7c367805f03a237741ee8425084202341ea829b03e1023602e844b03ee067a02dcebb001a00a41ca813d09be100402d84530b6e0e14253826901be1b4434f84330776377416f83dd17d6010c210842b0f662414786867502ed016e0068029027a137c200805b011a110c25780af063e37745f580cd03e23c6c12f8eee819b12bc219844317d610ac78681c1103e0df4375828b0dda0332057c00d1bca07c411c824d09ea37745f58979015e16342948409114d023606f800d04d21b4434f86cf0e66137c0468f1b04be39f43ad80af07ba400c0ed408d88660e5409e8ddd07ba2fac02e8421085607dc48281710292184478680cd03f101c60fb8ee50539016e0068395027a137c4368465025e09a421986370d9e1ccc0668ead17d500a603883c708461004231881b088211fc02d8029008a17cc0b98de907fe140408484c706821c9c3f4405b801a016c1e3814308460a0406d801f07760d041f180431d2a1a7408582f704d6034a02dc23900b501c6200846308fe3aec40d8441001a0a041dd834107c6010c03883ff182a07d407a8beb08560384477822b0119038600683650a0e0ee41518ec709ba1844495408d903611042c6826712f214d417b87b104d60c740f68fd3011901c61a0804307c61f3438c86a50f66016e6f281ec80af036c1e34013817a016c009805702ce10c202bcebb051a10dc1bb80e107ae036c00e8071056e0f8c021877b00ae105c34e86a90dce03a4187826b046208641a78319048503a618b8091038e05042f7407180e20c3c0748edf038d03a617c8dc10ade15cc08e8141083e3b24312854b00220fe41724071849601c470a40e19d760a3421b84a906ee013c0e381f707e60adc1c4869d062a1b9c40f830e815b1dec206408d8d361eca009c05b017a1004056801302ce3aec232825d07a639f41ee803b025e21b4070814b1dbe0ae43bd840d08f20232070c3d308c21e2c35c86a11d923a5402182b8815b004c0b3812f009d004e0b381311d761194253818b03ee02b41e980db0026117c40f86e90d3e1adc1b5878b057211840c2814b1ef2039c02e83dd1d9221240088d850229004e0b383d30a720244125846102561e2c35986b90db61a8438b836b06320ae411380131d9102b60b38ebb08ca04c40c584a7015a117c06ec039103e1ba41e183dd0d3e1ecc02180d587e60ae2056c167025e0c52038cfd91c721064158405b801a3aec05e805b1bca01c4253886d086211940978131015a0f4c07f80db0846007c73e803707ba117c135822f1dbe0ae402180d30d3a3a52069c05f0dce0352056cde5026204bc75d846510da129c73e875b006e0f7422f826b07e60ae405684610e620404374845b0d6214440c340ad830a1dbc0a380d3081901c66f2800d1d7610041bb8437051a08f403883d701fe036c1a786ab0d3e1adc73e875b07ba02b2038c00d047a12a42178de5006e0c3c1358edf056e01c407581850ede051c20b80d386321f34812854880e30d3c353870f20c61f3419b876f082d016e0068ebb017a016c1c283770802129c8298de7067a0f64042878b0d661b6c7d1822305e5)))) (q (q (ReplayFast.packedGroup 6 0x3fac016800b01ca37a40b48425092e03a412f824d006a37ac07580b101e60cbc053842d084e108404c8003012502c61e488268007002400180b1063503ae427817108f6110c40d80b108ed03a67f5802d001610947b58de881cb3fac0168ba70015038668986f4806b00d46b980351fca003206ec19f07ca0be41ec40d986ce09141b48a63055d03561c8864901930e3c03e4071809a01c201ec03d0092066c142807c80e341641ed4027804e07dc06b8f4900e102de3698e7e8133011c19d83490686035c15f80030466205c12c83268127011c0a4819f02e23c3435f8f570415011e75d804680e703541b4404781160024006807301160024006862b0132383c1988093048a11940908047063e092c76283eb02fa02dc0f8823b0f3211440b583d4816f022c004800d0126091404c84650c56383c1988121008e0c5c18f4047805a0e146e08046813300240068093011612bc22180991e260faa04cc08b107a0c7c122802d070a18ac250809903e23f0c12e845908ca0a2c20e82311f8d0266045883d063e09140168385095e110c06987890515024e004800d0e7e022a01dc25b1179002675d808b088612bc00481f11c36002475d81f10076022c74d84af08860cbc049875b01921da4129810e81273aec045800903e212bc22182450eb6145c7aa876908ca3d5c1ea8093027202dc1f540619a260ab2027c061026208bc22f400981163aec12784af08860674016800908e6026402782491c2a00ac1ea831f0eb2119405f814507d502fe11981c1004e0cbc0ce84db0d5e1aac35686950d6e390410d88dd03ca0c64040817b0826045a04cc009049e0734197819d048a026476283eb0ed200ac07983d502ae04d405b8464813300243b4824504720734197819d005603cc1ea8157057e098c85b4009805a0e1425784430662048c004824504720e5404c831f1f2a207c1a283eb0d2a0afc23686af07aa0fec05f84ed08c902660048331049e0cbc76283eb09a602641638f8308720f742568e1707a902661988ec507d605f470a8ec507d614e412284af088606748368efb0bfa21c41458505077207640c44009805a06740278ed506620cbc18f84cb06f208cc004846504b21eea004c2d50d2a1abc119812309d9001e35b809880070afc09a8027047207dc06b80070006075c35c80090d420152003c0d70dba1b7c35c86a311ba001c462406581be019205bc23d09a602da06ac4d50725034e2b9872a819b248c417845d123d02be057846302820f1a057c0af08c2047c1e940af828204841a440a58e8a328a04fc4d31ca9026e1ca816f0f3d024619e808306550236166802d01060f62045c02d001501c600f8070810f0824162407587e23e7a038c0d7013501be2b9902a80c308f411b831a804b00942f740478eb607c201cc4d9081500ce29c82470a99006e7aa900a80271adc25e400b817a004c143820f00160ddc146803304820c3c00d82b70106010c8298119066e071c6f383d70e7a059c006401b803600ce1bb8431006600e415b8083030a083c1468205061e011c20b87cd0e221b9c13a81c7046a1f0a01cc20f051a10c400e833700720f5c0a08085041e0a3415b8043010601841878275038e1cf4178800d0d3a16441d3825720ea0daa01cc2b7010612a414381df17d63bd4187826f086612a414381df08563c3401c8337056e10c4107828d001a03ac11b831d00de105c7b1818f1c5234cc0fa82ed04ee005404f80e5075a16442a58f6909f23b1a037c1bf0f9900ce218820f051a01341f983d701b600cc3de80f300de0c3c03a800d00e2095c1b0850109d2206411a80a5038d01d6218820f051a1ef41b084c907ae013411b85410d5a3fd43a48e41082e05ec3c2403388620fcc19b83d7028200ca032c32f063a0de44054033810a083c1468ed50e923de4187817b04ca040c36386c30d2a1adc25e84210eb6071c11a84b88017004c0508013017a002c03280330016083c02683f30802118c1e9846909be108c09b8075010e01c6202827700e1021e253820f01e61404206883b01f61d241c8884b0c62116c2ca8625075101d610780f3009a05e440988110a0203ec0ca8405011601bc6df407180e2168c283407183ea19fc2d1864280df3fec08882b48067002c01980658802014e25380830571013e107804e8067002c019820f0802118c1e9846508c21e2c35986db1d6605ec3a4404f870a020c163404588fe020c1a0403380161004253808301a900a61ff8393010e0b3a005c045074e002c04881850296011c019400b808a095c1d3800b041e10041e9846508c204ac00f80850f161acc36d870f0e2e040c18c817b1ff61d2422f82b900861f3434581c100510116005820f008a1ef40c28205008e10041e9846505721ca420640479ec638a413b801500dd0116005800d041e10041e9846508c202143c586b30db63b4c7d183191ff6117a005c40100160a1c0ef812f04dd002e0058185040a065a005c00d086600e414381df01d63bd4200812f08c2117c18e800b081a3d8c0c78e291a6607d4176837904ee00540f780e5075a06ec27c845b0c5a190c308891b122219742c8891680173bd422f8461063a129c1078465025e0a1c0ef83f305720db43e6845b0e32165400581eb004100ce02381b880530a1c0ef859104ea0a9415481490836) (q (ReplayFast.packedGroup 6 0xc01482b900360094016820f001200ac22d83b32102035431c80208057103401684a706da126a014c2870006006c012840d005a129c0ef804d104606341d680212102116c31880290e9e134424d4029850e000c00d81df10460eb40168025009a0634010908108b610342b78155000100863ea864880370a1c001802d03be014c00d845b0042022c23680e1106d0086001801b08b600b400580e308be02f4206859500a6118c00a8461025e056c0c58273001a0dd41e980af0149006e016800308c6005423084a70036103401c83d30ed2002a00dc02d050e000c029812f03be002c23682ba802b0a1c2ce81df002a02cc005859101d600562c880a90042006c2ce801500b214140008028803700542ce801b06dd0086010859d015202dc239804880431674054800a8037020c14f40178056015a00ac2870b3a077c00a800b0b1609e41ad80c50ece1d7402581931b7100562ce80a9017a005423980cd00b20a1c0ef820f00121da407980450b2a005c01080c30926038400d88af00520234006840f0a05008600a859d01c6000c2ca8fe9002e003405880210986117a058c4730c46127c08e859d1fd200542ca80170006038c05480cd0162129c0418fd9057102c62ce800d041e1da4022802b019a02a405e8015098a11cc02c8009003a0d3c35586ad0d3e390473f81a502f61d24014808d060602fc160404588e60334054859d008a1104024c28703be0aea00ac0cd00b2167400a81530152012410780f3017a033c026838d05da3de4689828703be02c2067c20f0012011401480df00cf134c3c64015850e077c00a81910326019c13c858b0ece0d6c6dc804a80cf00540c9819100b20a1c0ef80671a263de417680b18742166c05840678b3a02f40668059041e0024022802901be134c3c6876901e5005623980cd00b216743a488b5022e0054067876700ce00a2066c59d030a0ecc3ae800b029a13f40dc404b80960a9a062c2dd05d206443db40c380c2020c15e8452816f0184041845281630f348348e6a80f30f8c0218439079620fc32a8842809301240c8807881573f4438840a18f221e1c149877c813b35ec1a7405988f2009404e8ff5001e0134024859d0016031402c409d811239ec08690b902b2065423c811b00fa09c40584093816e342a043c7f90f2e124418481b70139019e0d684a2806f1f4403f4027846e150200bc21d00cd0026004809300ea011a004c003002e01d40458465005a0e1400680ab09fa188c7f7833100120c7c043802701421da41ea400980ea00240f88443095e00da055c00900ea07c422184af014e02ac01b831e815701d40168385004a13cc3188017001a000c232808b046e021c013857320661d3437387311efa42b4198408780ea022c00480b903e1005e00b802500ea0faa00bc0750012022c0f8862b02ca097400b8e390e71005e00481f1005a0e140538631002e09d41224017850e00240f8825d004a00b4045816506e6029c315838500061194043883d1c7241cc18f849d04d608c446382ab117a06cc0d8400981ea009c03a80470126009427980e9070a110c257800308ca022c0e6876907aa093c07c858d014e18c406984d1063e14e441e800d027e0afc1cb8017015600248248e03121900260128903035a3f5432382d9001102ae0e680e900ea022c2578443008e024c012824f000611941c280f50ed20f5407c858d09e6029c318802701a60c7c41e800d027e0afc1cb801702ba22bc23382cb05a602ac7ec82dd0b520b1c22384390199005e3b480fb0306119c7e78307002e030c11240fb90ce412443140f98ed2009427980f90c5605942a58f550b6103e60e6800d01fa04fc15f86231bea42cc05380010c62125443340f580ea011c049808b0b223bd418f87690e7e0f540068fa5066203ae66f87f1070e403a074c075005903264b78f0681833cbc37740b18062064c1c3807c804f01d412240258f9603040138025016211b438183fb0c0a190c1748805001e0134062cdfd0789030601288870015009e27c80c1012e104406280c11d8a143c01340c58182077c14382e1004a063c0d882851ec5030627c818f004a030400580c91f76244c1d180c5106d03962608e8c819303040c784f9004a3c8400540c189f21662058c0250015009e27b886c804b00b42c48354804703a468080c918520394597801f080602c466180d70b3a03040fb80251b2e010c02a869d0d523fac0118bd8804b100c2ce80c107e202c466180e91a02039459780c9185200946ee8bd8804b04cc01286ab0d3e1adc013842107d902c620183f11c9202c2074c6f9080503962018aa5103903262718402816336d4200800317b1029e75d828a814b05f405240a1863a04fc4a1409f8112087c33f4099835e38f2049c28107e23e7c14040638c8606640644009a0fa08a4708872480073fac016800b174e3fac016800b1bd602f405080351bd2109424684930006145c6f184ab086a11041a68e2b013e1132001cfeb005a002c6f48169006a0cbc0858035065e3fac016800b1bd205a40538425085a109c21080b10ade37ac05080630012014407980990126000c06e83b680c73fac016800b1bd205a46f58035078e07b403182f681633aec01a8feb005a002c0728de902d203a412f824d084a125c6f580eb0162110441340b18142) (ReplayFast.packedGroup 6 0x3c73e83bf017214b424881e900520b741888edd089d003e0338075005a000c006800f004200940048003005a006c1ee83e9017a14bc0f9803b047a00fc02a80270872039201fc13f01b6027201dc04b081a068415c402187ba002405b804500361f7c3f085df0042129c2b9845a804302dc02287e30fc2003400d803d00b208f41a7879f0d561ab40b7869f0d6e390401087dd013e0c2c011803708d60d9426980d701ee358c02e81a30ebe00fc02081fb02fe1a62010c01b098a1254141803703a60d92007c075001a00f4001802d00ce008427e80bd0012030c00b878f0f2200ec02c800f0ef100ee00d84a708c6155c1ca807d0cee1e5a007c075004213c427e803d000612240b783fb1c2a14dc311802d01aa1a0c058803b070601ec024800f05ae0322010c62300ea00f4001802d03921a0401080251d8a03040b7882c80cf01d403b802d00ce17f429c8079079e01c203cc02d1b760e2c2914067805a01dc29383dd07d2148c03382e70c8607d43234067801a000c016801b0bce14546dd852305c6029403c807f01a2186c31384950b7e0854037805900ce023c077406f801a006c1cb84a7001601bc2064079801a116c01b80a7013201e203bc5e70a2a0f742dc85bb0a6a146c1368eb5045601d4001800d00ee116c01b80a700f301e414f40778a3214d47ab8eb50b6619042f385270b7216ec28d854b04da08ac03a800301660364006801b0a2a0f741cb8009087e02f406f807700aa10341678079827e02ac77b4077817a000c00084d10366125424881b7078a1d6c00780cb007201dc13e82f5012a014c16f80db00f1025600d86310ae6252c447884d12ca25542e580950175037e00d80d109221d6c1de81f702ee01bc10540d98036011405b83ff08fe01bc1b240b3801a006c0ce8395008a01f204dc1d908890246048830d00a101f6023819d007a030c02b87868017026c03a8f2f00fa002a04dc025016601d401e801b08c60034259809a8167009406f80250166033c06c8075007a0034259801702de1de206fc07501bb011c23140d9861a142a026c2db05b20132067c0750935014602880f081870144079402980a200a2004c3f5001102fe1f78008805f00bc00440878c96021a057c03d01b9016e02d801a8113135400d406b807a101a034c03d015d019e01e832880cb0f0400d4059807a12fa02bc03d0975015601e83de80a700f41ec404b807a0f4a01bc03d07a100ae01e83c6804f00f41664017807a014400b401b80ea006c03a802700a6009402b80bf007a016403281df00d63c0c3bd802a804f01d4013801b80d2000c200801a804f01d401e804700a20674079803700ea011c025803d00b2006c09980d70ef2009c02b849300ce01aa01bc075007a0164023819d00a2009c00f8fd9006d012e1dd8075004e00f402c8047003e01440ce8037818601aa013c027084a01d401e8059008e035c044804b003e108453b86b90d4201ac0138e7f077600aa013c07500ca077c7898075008e006c01e80590112012c042811f003e1d6c7628027006e08d4036845100aa05ec3a4802a80ab1aac35b869f0d4e01d401e8059008e035c00f804300aa073c3ad802681133cbc03ecf57032a0314044822100f9033675d8009004a1034253836d08b500f63b4808a800f001c01e4071800e01c2062c0070ddd01ce00380728077001c01d404f800e013a061c00701b1030600380c0817f001c27d40b9800e03f205bc007054502ce00382d08163001c1bf40a9800e0e7a052c0071175026600388a48123001c456408d800e416a041c00701cd01ae003843c80d3001c21b4065800e10d202cc007076d015e003836880a7001c1b3404d800e0a12025c007064d012600383b4808b001c1dc4039800e098a01bc007063500ae00382ae8053001c1084027800e07fa00dc00702610056003855301fa00ac1b1807e800f1674054800b000e1cfc0064007841e001c012802901e600e405480b700160a1c0ef8f131eae11b476280bd003601ac00a8009065e12cc25b816f004e127c06d8547100d00a60548007004a02dc005828703be3c4c5f54027865e009c0038025003601ac00a84b30152002c76280bd041e0024079816f078e01941f240278152002c0038025016e0a1c0ef8f131fb200a2003c01b002a02a400580370c5600343b48329007216440138ef50986011400380bd050e077c107800907f60bb42a38def202e3b8403084ab038a0d3201bc045004e1644054800b050e077c0248553009628ec17585e308ae0a8401b404b8a963d542d8849901320f12024c0270152072c00540458b220fe42a585910152002c1fc900b001a00540138ef508e20cb400380bd0036188c243848b091e06f40008335096204b41f340278b2201141fc8ef5004e152a022c3fb015202dc005828703be14e40138f550089009e2c880070152002c00a862b0c4600342828001004d01160548591001616c43b480a90016006c03580150e7e05ba013c33506ca009c17d40078152002c01c80070ed20f7a01cc0a90172002a003c0150672021405480bd041e002406d800b0036082c01c873f0dd2001c00640398b2202a422680150672002c39f8ef500d2003418082d50415009e00d820f00120d4c013402b86be14243d2888a8037167400d4029802a024200dc02d0016))) (q (q (ReplayFast.packedGroup 5 0x2e00081e10b1e02f4000858f000e0ae4025801f0b1a116c0f0801b01b6002c0128ec5018a118c034809280170ae4056804a800f000404b8216800301d4000832f006a2254315801b005a001c007801500160d9401b836f05f604cc6e0859303f1002e0008895005a003c00d800b0056014c0238573004602ba005c001112a00b4003800f003600f400582f705e6011c1cd80d70ae61f8404887908017000444a832f006a00b4003800f002a006c118800b08fe011c1cd813301ae0d3c3568e410352068c26284d902f60e4c71d81f500c5002e00d8001112a0cbc01a802d000e003c00a82310ae6002c01080468017003c005402385320002010c01b04d600b401e82f90f8e1f04026808304ba014405181ec802b006c01e845b094e012c23180dd08be15cc13580d70f8e1e44026808300a1003e000800f074a00b4012800720920cbc01a88950c56164c01080290046109c216854b06e2154c29b8535002a0d5c0358cdf028100a600d845b081a129c22f80d30315003e01080230042003c00380010c5601fc213842d0a96178c1b882d71e19008e000862b000e115c23e8826804300040b2862b0b61003e0128007005a1072003c001000e05941fb4007800e00b400088950532002c00d8047007a01f402b80c301421e441478781009a079c014400b80160002003c0010756001c005c00b053207b2005c02d08fe000444a82f70036206c220832f006a118c3158dc100d2209c7f4400780020eac1978035008e0e74325802d003600f444a862b0902015c06187950f220c143b8876b0ec61dd4005906700d21de41b1877f05120a44003400b8cfa19dc3c9879705fe0dec003c77d01521e02000c0030002001c73e80b8800f000c000800f0a96178c29580b9016a3b02000c04100ea00b405e800d0006001c311800f0bba3c546e5800b009a3b140198001014e116c01b802103f2036c09f849710b10006016801b00020e5c1c98055041615cc47d400b8c46003c6e5831302c6006a003c623090e124424a800b000e03b40108f7b07f638540228547001e19e46e58f59066500860118359014e00dc3bd8fd9053d001e2438e150016121c6eb84950c4e188c0108f7b07f6003c2f18dcb05b60b6401888d7000d0086010861b0c46121c6eb800b0c8212542488003001a013c3ad80390076010633d800e8077006c006839700de236c461885b11aa156c09f805280171254311802509de3d5c7628045016e000c0068547009e002c02c885a8043121c6eb84950c4638540269073001f01d4016800f00423d5c7628535011a069a010c00f004200bc1e14021801e14c4001802d017a) (ReplayFast.packedGroup 3 0xf0c1e285250a52108406380051ea60c94044400f800207840128cdf035a03bc008858d0b1e0b3c16f829f0c62134404383c4801b00042c78003001600740a0801f0656003c042806d001a1aac2108012803f000c00581410002163c02183e30ef63a5419c869d010a017c27f800c802b01843bd844c801b000c005800103c21d6c1df801507ba20f4006823d007e07dc160877b0415005600e806500da1abc35386950e1e01cc3e6805b05bd003e00d8003001608f4118800d107a0c0a004c02f00120f0a005c00b000207842c780dd004a003c15c80bf10e2026c70a808c801f033c00580010b1e163406e81e10199)) (q (ReplayFast.packedGroup 2 0x30c00081e1017a005c04b8f571d8a03142a280690efe1de4118806509ca05ba002c0090002078404b80250b1e163405e800500a6015401b821706da009a002c00103c2163c05e80090006002c00d8025003a025c06d8007002a00340778cdf00220064040800f00860f8c3bd8e9507261a7402f86e70d1a) (ReplayFast.packedGroup 1 0x75011601d40048005007a030c00081e1017a005c2c680030a0a1e3427383ff09a20d92001c0090006002c00d8005007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24373 : (runProg 6 (evenMask 217) (s24373,get4 s24373 0) p24373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h71 h72 h98 h103 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u114 := (R u118 (R u116 (R u98 Z2579 98) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4901 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z6264,Z1021,Z1021⟩,⟨(R u38 (R u37 Z1914 37) 38),Z7229,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z406,Z5165,Z406,Z406⟩,⟨(R u71 Z1193 71),Z6584,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2329,Z7414,Z2329,Z2329⟩,Z3311⟩,⟨⟨Z630,Z5604,Z630,Z630⟩,⟨(R u27 Z1404 27),Z6828,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2483 u108 108),Z7560,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3574⟩,⟨⟨(R Z750 u7 7),Z5982,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u91 Z1584 91),Z6957,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u118 Z2889 118),Z7722,(R u118 Z2889 118),(R u118 Z2889 118)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4979,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,Z6360,Z1083,Z1083⟩,⟨Z2117,Z7270,Z2117,Z2117⟩,Z3196⟩,⟨⟨Z484,Z5308,Z484,Z484⟩,⟨Z1238,Z6666,Z1238,Z1238⟩,⟨Z2382,Z7442,Z2382,Z2382⟩,Z3355⟩,⟨⟨Z673,Z5725,Z673,Z673⟩,⟨Z1476,Z6862,Z1476,Z1476⟩,⟨Z2632,Z7607,Z2632,Z2632⟩,Z3694⟩,⟨⟨Z796,Z6046,Z796,Z796⟩,⟨Z1641,Z6980,Z1641,Z1641⟩,⟨(R u57 Z2916 57),Z7803,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5033,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,Z6426,Z1124,Z1124⟩,⟨(R Z2219 u108 108),(R Z7313 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3258⟩,⟨⟨(R u91 Z544 91),Z5402,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,Z6730,Z1329,Z1329⟩,⟨(R Z2433 u103 103),Z7478,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3443⟩,⟨⟨Z689,Z5770,Z689,Z689⟩,⟨Z1510,Z6909,Z1510,Z1510⟩,⟨(R u101 Z2745 101),Z7654,(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3754⟩,⟨⟨(R u1 Z836 1),Z6077,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7010,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u57 Z2947 57),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5115,Z175,Z175⟩,⟨(R u118 Z1141 118),Z6501,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2241,Z7368,Z2241,Z2241⟩,Z3275⟩,⟨⟨Z585,Z5491,Z585,Z585⟩,⟨(R u91 Z1383 91),Z6797,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2449,Z7531,Z2449,Z2449⟩,Z3508⟩,⟨⟨Z711,Z5851,Z711,Z711⟩,⟨Z1539,Z6935,Z1539,Z1539⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7698 u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3859⟩,⟨⟨(R Z934 u114 114),Z6190,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1825,Z7180,Z1825,Z1825⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1030 116),Z6296,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2054,Z7236,Z2054,Z2054⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z434 65),Z5177,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1205,Z6606,Z1205,Z1205⟩,⟨Z2359,Z7422,Z2359,Z2359⟩,Z3316⟩,⟨⟨Z645,Z5634,Z645,Z645⟩,⟨(R u91 Z1424 91),Z6833,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),Z7579,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3602⟩,⟨⟨Z754,Z5998,Z754,Z754⟩,⟨(R u91 Z1591 91),Z6963,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2893,Z7770,Z2893,Z2893⟩,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4987,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1094 u69 69),Z6372,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2150,Z7286,Z2150,Z2150⟩,(R u118 Z3202 118)⟩,⟨⟨Z496,Z5329,Z496,Z496⟩,⟨(R Z1253 u72 72),Z6715,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2401,Z7459,Z2401,Z2401⟩,Z3373⟩,⟨⟨Z677,Z5735,Z677,Z677⟩,⟨Z1495,Z6869,Z1495,Z1495⟩,⟨(R u116 Z2692 116),(R Z7617 u108 108),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3725⟩,⟨⟨(R Z803 u8 8),Z6054,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1647,(R Z6985 u108 108),Z1647,Z1647⟩,⟨(R u121 Z2933 121),Z7811,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5039,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z6458,Z1129,Z1129⟩,⟨Z2224,Z7332,Z2224,Z2224⟩,Z3263⟩,⟨⟨(R u91 Z554 91),Z5431,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1350,Z6758,Z1350,Z1350⟩,⟨Z2437,Z7493,Z2437,Z2437⟩,Z3449⟩,⟨⟨Z699,Z5801,Z699,Z699⟩,⟨Z1514,Z6915,Z1514,Z1514⟩,⟨(R u118 Z2794 118),Z7661,(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3778⟩,⟨⟨(R u65 Z875 65),Z6082,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7016 u108 108),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u57 Z2953 57),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5127,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1150,(R Z6506 u108 108),Z1150,Z1150⟩,⟨Z2248,Z7375,Z2248,Z2248⟩,Z3279⟩,⟨⟨Z602,Z5506,Z602,Z602⟩,⟨(R u91 Z1388 91),Z6801,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2453,Z7538,Z2453,Z2453⟩,Z3521⟩,⟨⟨Z715,Z5870,Z715,Z715⟩,⟨Z1545,Z6940,Z1545,Z1545⟩,⟨(R Z2855 u103 103),Z7704,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3868⟩,⟨⟨(R u91 Z971 91),(R Z6206 u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7194,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4912,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z6316,Z1036,Z1036⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7242,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z3174⟩,⟨⟨Z455,Z5190,Z455,Z455⟩,⟨Z1214,Z6624,Z1214,Z1214⟩,⟨Z2367,(R Z7427 u108 108),Z2367,Z2367⟩,Z3323⟩,⟨⟨Z660,Z5661,Z660,Z660⟩,⟨(R u91 Z1428 91),Z6848,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2564 u34 34) u52 52) u54 54),Z7583,(R (R (R Z2564 u34 34) u52 52) u54 54),(R (R (R Z2564 u34 34) u52 52) u54 54)⟩,Z3644⟩,⟨⟨(R u71 Z761 71),Z6022,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1598 91),Z6969,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u118 (R u116 Z2898 116) 118),(R Z7780 u108 108),(R u118 (R u116 Z2898 116) 118),(R u118 (R u116 Z2898 116) 118)⟩,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,Z6384,Z1098,Z1098⟩,⟨Z2162,Z7295,Z2162,Z2162⟩,Z3219⟩,⟨⟨Z506,Z5352,Z506,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6719,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2409,Z7463,Z2409,Z2409⟩,Z3403⟩,⟨⟨Z681,Z5748,Z681,Z681⟩,⟨Z1501,Z6883,Z1501,Z1501⟩,⟨(R u116 (R Z2699 u114 114) 116),Z7634,(R u116 (R Z2699 u114 114) 116),(R u116 (R Z2699 u114 114) 116)⟩,Z3742⟩,⟨⟨Z810,Z6066,Z810,Z810⟩,⟨Z1651,Z6991,Z1651,Z1651⟩,⟨(R u121 Z2938 121),(R Z7822 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5074,Z141,Z141⟩,⟨Z1133,(R Z6466 u108 108),Z1133,Z1133⟩,⟨Z2229,Z7342,Z2229,Z2229⟩,Z3267⟩,⟨⟨Z560,Z5443,Z560,Z560⟩,⟨Z1357,Z6780,Z1357,Z1357⟩,⟨Z2441,Z7504,Z2441,Z2441⟩,Z3471⟩,⟨⟨Z703,Z5821,Z703,Z703⟩,⟨Z1524,Z6921,Z1524,Z1524⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z7667 u108 108),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,Z3823⟩,⟨⟨Z896,Z6098,Z896,Z896⟩,⟨Z1800,Z7022,Z1800,Z1800⟩,(R u121 Z2975 121),(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5135,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1177 71),Z6514,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u101 Z2310 101),(R Z7381 u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3284⟩,⟨⟨Z612,Z5533,Z612,Z612⟩,⟨(R u91 Z1392 91),(R Z6811 u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2464,Z7544,Z2464,Z2464⟩,Z3545⟩,⟨⟨Z719,Z5956,Z719,Z719⟩,⟨Z1549,Z6946,Z1549,Z1549⟩,⟨Z2867,Z7710,Z2867,Z2867⟩,Z3876⟩,⟨⟨(R u91 Z980 91),Z6236,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7206,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R Z3076 u52 52),(R (R Z4882 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4959,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z6344,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u121 Z2096 121),Z7263,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u118 Z3186 118)⟩,⟨⟨Z480,Z5243,Z480,Z480⟩,⟨(R Z1224 u8 8),(R Z6629 u108 108),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2376 u102 102),Z7436,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3341⟩,⟨⟨(R Z669 u69 69),Z5704,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,(R Z6856 u108 108),Z1447,Z1447⟩,⟨(R u116 Z2621 116),Z7599,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3651⟩,⟨⟨(R u71 Z770 71),Z6041,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1622,Z6974,Z1622,Z1622⟩,⟨(R u116 Z2902 116),(R Z7797 u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5018,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,Z6416,Z1106,Z1106⟩,⟨Z2175,Z7301,Z2175,Z2175⟩,Z3241⟩,⟨⟨(R u27 Z518 27),Z5370,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6724 u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2421,(R Z7469 u108 108),Z2421,Z2421⟩,Z3417⟩,⟨⟨Z685,Z5752,Z685,Z685⟩,⟨Z1505,Z6904,Z1505,Z1505⟩,⟨(R u118 (R u101 Z2736 101) 118),Z7638,(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩,Z3747⟩,⟨⟨(R Z827 u72 72),Z6071,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1656,Z7004,Z1656,Z1656⟩,(R u121 Z2942 121),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5090,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u118 Z1137 118),Z6490,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2233,Z7348,Z2233,Z2233⟩,Z3271⟩,⟨⟨Z578,Z5462,Z578,Z578⟩,⟨(R u91 Z1379 91),Z6785,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2445,(R Z7515 u108 108),Z2445,Z2445⟩,Z3489⟩,⟨⟨Z707,Z5847,Z707,Z707⟩,⟨Z1530,Z6931,Z1530,Z1530⟩,⟨Z2813,Z7676,Z2813,Z2813⟩,Z3828⟩,⟨⟨Z930,Z6176,Z930,Z930⟩,⟨(R Z1815 u97 97),Z7030,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2982 121),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z5145,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1184 71),Z6532,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z2317 101),Z7403,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3302⟩,⟨⟨(R Z616 u108 108),Z5583,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1398 27),(R Z6822 u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2471,(R Z7551 u108 108),Z2471,Z2471⟩,Z3564⟩,⟨⟨Z723,Z5972,Z723,Z723⟩,⟨(R u27 Z1559 27),Z6951,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2885 u52 52) u54 54),(R Z7716 u108 108),(R (R Z2885 u52 52) u54 54),(R (R Z2885 u52 52) u54 54)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1003,Z6250,Z1003,Z1003⟩,⟨(R u101 Z1901 101),Z7214,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3101 u108 108),(R (R Z4888 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4902 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1022 116),Z6286,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2011,Z7230,Z2011,Z2011⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z5174,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u71 Z1194 71),Z6594,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2348,Z7415,Z2348,Z2348⟩,Z3312⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5607,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1421 91),Z6830,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2485,Z7569,Z2485,Z2485⟩,Z3575⟩,⟨⟨Z751,Z5986,Z751,Z751⟩,⟨(R u91 Z1585 91),Z6958,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2890 116),Z7726,(R u116 Z2890 116),(R u116 Z2890 116)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4980,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u69 69),Z6368,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2130,Z7271,Z2130,Z2130⟩,(R u118 Z3198 118)⟩,⟨⟨Z485,Z5313,Z485,Z485⟩,⟨(R Z1250 u72 72),Z6668,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2388,Z7443,Z2388,Z2388⟩,Z3357⟩,⟨⟨Z674,Z5729,Z674,Z674⟩,⟨Z1481,(R Z6863 u108 108),Z1481,Z1481⟩,⟨Z2646,Z7610,Z2646,Z2646⟩,Z3696⟩,⟨⟨(R Z798 u8 8),Z6048,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1642,Z6981,Z1642,Z1642⟩,⟨(R u57 Z2923 57),Z7806,(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5035,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u118 Z1125 118),Z6442,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2220 u108 108),Z7314,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3259⟩,⟨⟨(R u91 Z546 91),Z5420,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1330,Z6749,Z1330,Z1330⟩,⟨(R Z2434 u103 103),Z7482,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3445⟩,⟨⟨Z690,Z5771,Z690,Z690⟩,⟨Z1511,(R Z6910 u108 108),Z1511,Z1511⟩,⟨(R u101 Z2746 101),Z7658,(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3756⟩,⟨⟨(R u65 Z862 65),Z6078,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z7011,(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114)⟩,(R u57 Z2949 57),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5116,Z181,Z181⟩,⟨Z1142,Z6502,Z1142,Z1142⟩,⟨Z2242,(R Z7370 u108 108),Z2242,Z2242⟩,Z3276⟩,⟨⟨Z588,Z5493,Z588,Z588⟩,⟨(R u91 Z1384 91),Z6798,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2450,(R Z7532 u108 108),Z2450,Z2450⟩,Z3509⟩,⟨⟨Z712,Z5852,Z712,Z712⟩,⟨Z1540,Z6937,Z1540,Z1540⟩,⟨Z2834,Z7699,Z2834,Z2834⟩,Z3860⟩,⟨⟨(R Z935 u114 114),Z6198,(R Z935 u114 114),(R Z935 u114 114)⟩,⟨Z1827,Z7182,Z1827,Z1827⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z6302,Z1032,Z1032⟩,⟨(R (R Z2058 u102 102) u103 103),Z7237,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z437 65),Z5187,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1206,Z6608,Z1206,Z1206⟩,⟨Z2361,Z7423,Z2361,Z2361⟩,Z3317⟩,⟨⟨Z648,Z5635,Z648,Z648⟩,⟨(R u91 Z1425 91),Z6834,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z7580,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3603⟩,⟨⟨(R u71 Z755 71),Z6000,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1592 91),(R Z6964 u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2894,Z7771,Z2894,Z2894⟩,(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4989,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z6374 u108 108),Z1095,Z1095⟩,⟨(R u98 Z2152 98),Z7292,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u118 Z3204 118)⟩,⟨⟨Z497,Z5338,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6716,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7460,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3375⟩,⟨⟨Z678,Z5736,Z678,Z678⟩,⟨Z1496,Z6872,Z1496,Z1496⟩,⟨(R u116 Z2693 116),Z7618,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3726⟩,⟨⟨Z804,Z6056,Z804,Z804⟩,⟨Z1648,Z6986,Z1648,Z1648⟩,⟨(R u121 Z2934 121),Z7817,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u118 Z1130 118),Z6460,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2226,Z7335,Z2226,Z2226⟩,Z3264⟩,⟨⟨(R u91 Z555 91),Z5432,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1354,Z6764,Z1354,Z1354⟩,⟨Z2438,Z7495,Z2438,Z2438⟩,Z3463⟩,⟨⟨Z700,Z5813,Z700,Z700⟩,⟨Z1517,Z6916,Z1517,Z1517⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z7662,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3780⟩,⟨⟨Z878,Z6084,Z878,Z878⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7017 u108 108),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u57 Z2954 57),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5128,Z247,Z247⟩,⟨Z1152,(R Z6508 u108 108),Z1152,Z1152⟩,⟨Z2249,Z7376,Z2249,Z2249⟩,Z3281⟩,⟨⟨Z603,Z5507,Z603,Z603⟩,⟨(R u91 Z1389 91),Z6805,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2454,(R Z7539 u108 108),Z2454,Z2454⟩,Z3522⟩,⟨⟨Z716,Z5871,Z716,Z716⟩,⟨Z1546,Z6941,Z1546,Z1546⟩,⟨(R Z2856 u103 103),(R Z7705 u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3873⟩,⟨⟨(R u91 Z973 91),Z6210,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1848 98),Z7196,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3052,(R (R Z4876 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4914,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z6318,Z1042,Z1042⟩,⟨(R u57 Z2067 57),Z7243,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3179 u54 54)⟩,⟨⟨Z459,Z5191,Z459,Z459⟩,⟨Z1219,Z6625,Z1219,Z1219⟩,⟨Z2368,Z7428,Z2368,Z2368⟩,Z3325⟩,⟨⟨(R Z665 u69 69),Z5670,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),Z6850,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2567 u34 34) u52 52) u54 54),Z7586,(R (R (R Z2567 u34 34) u52 52) u54 54),(R (R (R Z2567 u34 34) u52 52) u54 54)⟩,Z3645⟩,⟨⟨(R u71 Z764 71),Z6034,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1606,Z6970,Z1606,Z1606⟩,⟨(R u118 Z2899 118),Z7782,(R u118 Z2899 118),(R u118 Z2899 118)⟩,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,Z6402,Z1100,Z1100⟩,⟨(R u98 Z2163 98),Z7298,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3231⟩,⟨⟨Z507,Z5364,Z507,Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6720,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2415,Z7466,Z2415,Z2415⟩,Z3412⟩,⟨⟨Z682,Z5749,Z682,Z682⟩,⟨Z1502,Z6901,Z1502,Z1502⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7635,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩,Z3743⟩,⟨⟨Z813,Z6068,Z813,Z813⟩,⟨Z1652,Z7001,Z1652,Z1652⟩,⟨(R u121 Z2939 121),(R Z7826 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,Z5077,Z149,Z149⟩,⟨(R u118 Z1134 118),Z6470,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2230,Z7345,Z2230,Z2230⟩,Z3268⟩,⟨⟨Z565,Z5457,Z565,Z565⟩,⟨Z1358,Z6781,Z1358,Z1358⟩,⟨Z2442,Z7506,Z2442,Z2442⟩,Z3472⟩,⟨⟨Z704,Z5822,Z704,Z704⟩,⟨Z1525,Z6924,Z1525,Z1525⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),(R Z7671 u108 108),(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,Z3824⟩,⟨⟨Z898,Z6100,Z898,Z898⟩,⟨(R (R Z1812 u97 97) u103 103),Z7025,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2976 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5140,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1178,Z6516,Z1178,Z1178⟩,⟨(R u101 Z2311 101),(R Z7382 u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3293⟩,⟨⟨(R Z613 u108 108),Z5535,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1393 91),Z6812,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2465,Z7545,Z2465,Z2465⟩,Z3546⟩,⟨⟨Z720,Z5962,Z720,Z720⟩,⟨Z1550,Z6947,Z1550,Z1550⟩,⟨Z2868,Z7711,Z2868,Z2868⟩,Z3879⟩,⟨⟨Z989,Z6238,Z989,Z989⟩,⟨(R u98 Z1857 98),Z7207,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z3077 u52 52),(R (R Z4885 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4962,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1067 u5 5) u53 53),Z6350,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u121 Z2100 121),(R Z7265 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u118 Z3192 118)⟩,⟨⟨Z481,Z5261,Z481,Z481⟩,⟨(R Z1225 u8 8),(R Z6631 u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2377 u102 102),(R Z7437 u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3351⟩,⟨⟨(R Z670 u69 69),Z5707,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1449,Z6857,Z1449,Z1449⟩,⟨(R u116 Z2623 116),Z7603,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3689⟩,⟨⟨Z773,Z6042,Z773,Z773⟩,⟨Z1626,(R Z6975 u108 108),Z1626,Z1626⟩,⟨(R u116 Z2903 116),(R Z7798 u108 108),(R u116 Z2903 116),(R u116 Z2903 116)⟩,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5022,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1107,Z6417,Z1107,Z1107⟩,⟨Z2179,Z7302,Z2179,Z2179⟩,Z3245⟩,⟨⟨(R u27 Z522 27),Z5371,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z6725,Z1307,Z1307⟩,⟨(R Z2429 u103 103),(R Z7473 u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3418⟩,⟨⟨Z686,Z5761,Z686,Z686⟩,⟨Z1506,Z6905,Z1506,Z1506⟩,⟨(R u101 Z2738 101),Z7642,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3750⟩,⟨⟨(R Z828 u72 72),Z6072,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1657,Z7007,Z1657,Z1657⟩,(R u121 Z2943 121),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z5091,Z165,Z165⟩,⟨Z1138,Z6492,Z1138,Z1138⟩,⟨Z2235,Z7352,Z2235,Z2235⟩,Z3272⟩,⟨⟨Z580,Z5463,Z580,Z580⟩,⟨(R u91 Z1380 91),Z6787,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2446,Z7516,Z2446,Z2446⟩,Z3491⟩,⟨⟨Z708,Z5848,Z708,Z708⟩,⟨Z1533,Z6932,Z1533,Z1533⟩,⟨Z2815,Z7677,Z2815,Z2815⟩,Z3830⟩,⟨⟨(R Z931 u114 114),Z6178,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7036,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z5146,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1186 71),Z6570,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u101 Z2320 101),(R Z7404 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3303⟩,⟨⟨(R Z617 u108 108),Z5587,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1401 27),Z6823,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2476,Z7552,Z2476,Z2476⟩,Z3568⟩,⟨⟨Z724,Z5974,Z724,Z724⟩,⟨(R u27 Z1571 27),(R Z6952 u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 (R u116 Z2886 116) 118),(R Z7717 u108 108),(R u118 (R u116 Z2886 116) 118),(R u118 (R u116 Z2886 116) 118)⟩,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z1006,Z6258,Z1006,Z1006⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z7219,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u57 Z3106 57),(R (R Z4898 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4903 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1028 116),Z6288,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u38 Z2025 38),(R Z7231 u108 108),(R u38 Z2025 38),(R u38 Z2025 38)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z411 1),Z5175,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1196,(R Z6602 u108 108),Z1196,Z1196⟩,⟨(R Z2352 u45 45),(R Z7416 u108 108),(R Z2352 u45 45),(R Z2352 u45 45)⟩,Z3314⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5609,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1422 91),Z6831,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2486 u108 108),Z7570,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3598⟩,⟨⟨(R u71 Z752 71),Z5994,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1586 91),Z6960,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2891 116),Z7732,(R u116 Z2891 116),(R u116 Z2891 116)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4984,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1092 u69 69),Z6369,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z2140,(R Z7272 u108 108),Z2140,Z2140⟩,(R u118 Z3199 118)⟩,⟨⟨Z486,Z5314,Z486,Z486⟩,⟨(R Z1251 u72 72),Z6688,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2389,Z7453,Z2389,Z2389⟩,Z3359⟩,⟨⟨Z675,(R Z5732 u114 114),Z675,Z675⟩,⟨Z1493,(R Z6867 u108 108),Z1493,Z1493⟩,⟨(R u116 Z2679 116),Z7611,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3708⟩,⟨⟨(R Z799 u8 8),Z6050,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1644,Z6983,Z1644,Z1644⟩,⟨(R u121 Z2931 121),Z7807,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5036 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,Z6450,Z1127,Z1127⟩,⟨(R Z2221 u108 108),Z7324,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3260⟩,⟨⟨(R u91 Z548 91),Z5424,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,Z6750,Z1344,Z1344⟩,⟨Z2435,Z7488,Z2435,Z2435⟩,Z3446⟩,⟨⟨Z691,Z5773,Z691,Z691⟩,⟨Z1512,Z6911,Z1512,Z1512⟩,⟨(R u118 Z2783 118),Z7659,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3757⟩,⟨⟨(R u65 Z866 65),Z6079,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z7014,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,(R u57 Z2950 57),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5117,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z6503,Z1148,Z1148⟩,⟨Z2243,Z7371,Z2243,Z2243⟩,Z3277⟩,⟨⟨Z592,Z5503,Z592,Z592⟩,⟨(R u91 Z1385 91),(R Z6799 u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2451,Z7533,Z2451,Z2451⟩,Z3517⟩,⟨⟨Z713,(R Z5859 u114 114),Z713,Z713⟩,⟨Z1541,Z6938,Z1541,Z1541⟩,⟨Z2841,Z7700,Z2841,Z2841⟩,Z3861⟩,⟨⟨(R u27 Z941 27),Z6202,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1836,Z7188,Z1836,Z1836⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4910,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u116 Z1033 116),Z6304,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7240,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z443 65),Z5188,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,Z6612,Z1208,Z1208⟩,⟨Z2362,Z7425,Z2362,Z2362⟩,Z3319⟩,⟨⟨Z650,Z5637,Z650,Z650⟩,⟨(R u91 Z1426 91),Z6837,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2537 u97 97) u114 114),(R Z7581 u108 108),(R (R Z2537 u97 97) u114 114),(R (R Z2537 u97 97) u114 114)⟩,Z3613⟩,⟨⟨(R u71 Z758 71),(R Z6002 u108 108),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1596 91),Z6965,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u118 (R u116 Z2896 116) 118),Z7774,(R u118 (R u116 Z2896 116) 118),(R u118 (R u116 Z2896 116) 118)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4991,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,(R Z6376 u108 108),Z1096,Z1096⟩,⟨(R u98 Z2160 98),Z7293,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3207⟩,⟨⟨Z498,Z5339,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6717,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7461 u108 108),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3376⟩,⟨⟨Z679,Z5737,Z679,Z679⟩,⟨Z1498,Z6876,Z1498,Z1498⟩,⟨(R u116 (R Z2694 u114 114) 116),Z7621,(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩,Z3727⟩,⟨⟨Z806,Z6058,Z806,Z806⟩,⟨Z1649,Z6987,Z1649,Z1649⟩,⟨(R u121 Z2936 121),(R Z7818 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u118 Z1131 118),Z6462,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2227,(R Z7336 u108 108),Z2227,Z2227⟩,Z3265⟩,⟨⟨(R u91 Z557 91),Z5436,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,Z6771,Z1355,Z1355⟩,⟨Z2439,Z7499,Z2439,Z2439⟩,Z3469⟩,⟨⟨Z701,Z5819,Z701,Z701⟩,⟨Z1519,Z6917,Z1519,Z1519⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z7665,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,Z3820⟩,⟨⟨Z883,Z6094,Z883,Z883⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7020 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u57 Z2955 57),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5129,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1161,Z6510,Z1161,Z1161⟩,⟨(R u101 Z2304 101),(R Z7377 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3282⟩,⟨⟨Z605,Z5508,Z605,Z605⟩,⟨(R u91 Z1390 91),Z6809,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2455,Z7540,Z2455,Z2455⟩,Z3524⟩,⟨⟨Z717,Z5872,Z717,Z717⟩,⟨Z1547,Z6944,Z1547,Z1547⟩,⟨(R Z2857 u103 103),Z7706,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3874⟩,⟨⟨(R u91 Z977 91),Z6226,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1850 116),Z7202,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z3073 u52 52),(R (R (R Z4877 u8 8) u72 72) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4937,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1063 u5 5),Z6320,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u57 Z2080 57),Z7247,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R Z3182 u54 54)⟩,⟨⟨Z472,Z5192,Z472,Z472⟩,⟨(R Z1222 u8 8),Z6626,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2371,Z7429,Z2371,Z2371⟩,Z3326⟩,⟨⟨(R Z666 u69 69),Z5692,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),Z6854,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2594,Z7597,Z2594,Z2594⟩,Z3647⟩,⟨⟨(R u71 Z765 71),Z6038,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1620,Z6971,Z1620,Z1620⟩,⟨(R u118 Z2900 118),Z7785,(R u118 Z2900 118),(R u118 Z2900 118)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5013,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1101,Z6406,Z1101,Z1101⟩,⟨(R Z2166 u108 108),Z7299,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3233⟩,⟨⟨Z509,Z5365,Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6722,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2418,Z7467,Z2418,Z2418⟩,Z3413⟩,⟨⟨Z683,Z5750,Z683,Z683⟩,⟨Z1503,Z6902,Z1503,Z1503⟩,⟨(R u118 (R u101 Z2732 101) 118),(R Z7636 u108 108),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩,Z3745⟩,⟨⟨Z819,Z6069,Z819,Z819⟩,⟨Z1653,(R Z7002 u108 108),Z1653,Z1653⟩,⟨(R u121 Z2940 121),Z7836,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5084,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1135,Z6472,Z1135,Z1135⟩,⟨Z2231,(R Z7346 u108 108),Z2231,Z2231⟩,Z3269⟩,⟨⟨Z570,Z5460,Z570,Z570⟩,⟨(R u27 Z1377 27),Z6782,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2443,Z7513,Z2443,Z2443⟩,Z3473⟩,⟨⟨Z705,Z5834,Z705,Z705⟩,⟨Z1526,(R Z6925 u108 108),Z1526,Z1526⟩,⟨Z2806,(R Z7672 u108 108),Z2806,Z2806⟩,Z3825⟩,⟨⟨Z901,Z6170,Z901,Z901⟩,⟨(R (R Z1813 u97 97) u103 103),Z7026,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2978 121),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5141,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u71 Z1180 71),Z6526,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z2313 101),Z7383,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3294⟩,⟨⟨(R Z614 u108 108),Z5538,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1394,Z6818,Z1394,Z1394⟩,⟨Z2469,(R Z7546 u108 108),Z2469,Z2469⟩,Z3548⟩,⟨⟨Z721,Z5966,Z721,Z721⟩,⟨Z1551,Z6948,Z1551,Z1551⟩,⟨Z2869,(R Z7712 u108 108),Z2869,Z2869⟩,Z3880⟩,⟨⟨Z992,Z6240,Z992,Z992⟩,⟨(R u116 (R u98 Z1860 98) 116),Z7209,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u116 Z3089 116),(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4965,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z6354,Z1070,Z1070⟩,⟨(R u121 Z2102 121),Z7266,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u118 Z3193 118)⟩,⟨⟨Z482,Z5294,Z482,Z482⟩,⟨(R Z1227 u8 8),(R Z6632 u108 108),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2379 u102 102),Z7438,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3352⟩,⟨⟨Z671,Z5710,Z671,Z671⟩,⟨Z1455,Z6858,Z1455,Z1455⟩,⟨(R u116 Z2626 116),(R Z7605 u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3690⟩,⟨⟨Z777,Z6043,Z777,Z777⟩,⟨Z1636,Z6976,Z1636,Z1636⟩,⟨(R u116 Z2904 116),(R Z7801 u108 108),(R u116 Z2904 116),(R u116 Z2904 116)⟩,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5029,Z88,Z88⟩,⟨Z1109,Z6418,Z1109,Z1109⟩,⟨Z2193,Z7305,Z2193,Z2193⟩,Z3246⟩,⟨⟨(R u27 Z528 27),Z5374,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1318,Z6726,Z1318,Z1318⟩,⟨(R Z2430 u103 103),Z7474,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3433⟩,⟨⟨Z687,(R Z5762 u114 114),Z687,Z687⟩,⟨Z1507,Z6906,Z1507,Z1507⟩,⟨(R u101 Z2740 101),Z7652,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3752⟩,⟨⟨(R Z829 u72 72),(R Z6074 u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1658,Z7008,Z1658,Z1658⟩,(R u121 Z2944 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5104,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u118 Z1139 118),Z6498,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2239,Z7362,Z2239,Z2239⟩,Z3273⟩,⟨⟨Z582,(R Z5488 u114 114),Z582,Z582⟩,⟨(R u91 Z1381 91),Z6791,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2447,Z7517,Z2447,Z2447⟩,Z3493⟩,⟨⟨Z709,Z5849,Z709,Z709⟩,⟨Z1534,Z6933,Z1534,Z1534⟩,⟨Z2824,Z7681,Z2824,Z2824⟩,Z3854⟩,⟨⟨(R Z932 u114 114),Z6182,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1818,Z7173,Z1818,Z1818⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z5155,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1188 71),Z6572,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u101 Z2322 101),Z7405,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3309⟩,⟨⟨Z618,Z5588,Z618,Z618⟩,⟨(R u27 Z1402 27),Z6824,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2477,Z7555,Z2477,Z2477⟩,Z3570⟩,⟨⟨Z728,Z5976,Z728,Z728⟩,⟨(R u27 Z1572 27),Z6953,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u118 Z2887 118),Z7718,(R u118 Z2887 118),(R u118 Z2887 118)⟩,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R Z1011 u52 52),Z6260,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7221,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 Z3132 121),(R (R Z4899 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4906,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z6294,Z1029,Z1029⟩,⟨(R (R Z2036 u8 8) u39 39),Z7232,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,(R u121 Z3143 121)⟩,⟨⟨Z429,Z5176,Z429,Z429⟩,⟨Z1201,(R Z6604 u108 108),Z1201,Z1201⟩,⟨Z2358,Z7417,Z2358,Z2358⟩,Z3315⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5615,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1423 91),(R Z6832 u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2487 u108 108),Z7572,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3599⟩,⟨⟨Z753,Z5996,Z753,Z753⟩,⟨(R u91 Z1590 91),Z6962,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2892 116),(R Z7769 u108 108),(R u116 Z2892 116),(R u116 Z2892 116)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4985 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1093 u69 69),Z6370,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u98 Z2148 98),Z7281,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u118 Z3201 118)⟩,⟨⟨Z492,Z5320,Z492,Z492⟩,⟨(R Z1252 u72 72),Z6714,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2392,Z7455,Z2392,Z2392⟩,Z3372⟩,⟨⟨Z676,Z5734,Z676,Z676⟩,⟨Z1494,(R Z6868 u108 108),Z1494,Z1494⟩,⟨(R u116 Z2683 116),(R Z7612 u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3718⟩,⟨⟨(R Z801 u8 8),Z6052,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1646,Z6984,Z1646,Z1646⟩,⟨(R u121 Z2932 121),Z7810,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5038,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1128 118),Z6452,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2222,Z7326,Z2222,Z2222⟩,Z3262⟩,⟨⟨(R u91 Z550 91),Z5430,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1347,Z6756,Z1347,Z1347⟩,⟨Z2436,Z7492,Z2436,Z2436⟩,Z3447⟩,⟨⟨Z698,Z5798,Z698,Z698⟩,⟨Z1513,Z6912,Z1513,Z1513⟩,⟨(R u118 Z2788 118),(R Z7660 u108 108),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3776⟩,⟨⟨(R u65 Z868 65),Z6080,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1765,Z7015,Z1765,Z1765⟩,(R u57 Z2951 57),(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5126,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1149,Z6504,Z1149,Z1149⟩,⟨Z2245,Z7372,Z2245,Z2245⟩,Z3278⟩,⟨⟨Z593,Z5505,Z593,Z593⟩,⟨(R u91 Z1387 91),Z6800,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2452,Z7537,Z2452,Z2452⟩,Z3519⟩,⟨⟨Z714,Z5869,Z714,Z714⟩,⟨Z1542,(R Z6939 u108 108),Z1542,Z1542⟩,⟨(R Z2853 u103 103),Z7703,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3866⟩,⟨⟨(R u91 Z967 91),Z6204,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1845 98),Z7190,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4911,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1034 116),Z6306,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z7241 u108 108),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,Z3158⟩,⟨⟨(R u65 Z450 65),Z5189,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1210,Z6622,Z1210,Z1210⟩,⟨Z2365,Z7426,Z2365,Z2365⟩,Z3321⟩,⟨⟨Z654,Z5649,Z654,Z654⟩,⟨(R u91 Z1427 91),Z6838,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2562 u34 34) u52 52) u54 54),Z7582,(R (R (R Z2562 u34 34) u52 52) u54 54),(R (R (R Z2562 u34 34) u52 52) u54 54)⟩,Z3642⟩,⟨⟨(R u71 Z759 71),Z6006,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1597 91),Z6966,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u118 (R u116 Z2897 116) 118),Z7775,(R u118 (R u116 Z2897 116) 118),(R u118 (R u116 Z2897 116) 118)⟩,(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5004,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1097,Z6378,Z1097,Z1097⟩,⟨(R u98 Z2161 98),Z7294,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3211⟩,⟨⟨Z504,Z5341,Z504,Z504⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6718,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7462,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3378⟩,⟨⟨Z680,Z5747,Z680,Z680⟩,⟨Z1500,Z6877,Z1500,Z1500⟩,⟨(R u116 (R Z2695 u114 114) 116),Z7632,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,Z3729⟩,⟨⟨Z807,Z6060,Z807,Z807⟩,⟨Z1650,Z6990,Z1650,Z1650⟩,⟨(R u121 Z2937 121),(R Z7821 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5069,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,Z6464,Z1132,Z1132⟩,⟨Z2228,Z7337,Z2228,Z2228⟩,Z3266⟩,⟨⟨(R u91 Z558 91),Z5442,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1356,Z6773,Z1356,Z1356⟩,⟨Z2440,Z7503,Z2440,Z2440⟩,Z3470⟩,⟨⟨Z702,Z5820,Z702,Z702⟩,⟨Z1521,Z6918,Z1521,Z1521⟩,⟨(R u118 (R Z2803 u102 102) 118),Z7666,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,Z3822⟩,⟨⟨Z885,Z6096,Z885,Z885⟩,⟨Z1799,(R Z7021 u108 108),Z1799,Z1799⟩,(R u121 Z2973 121),(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5131,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1163,Z6512,Z1163,Z1163⟩,⟨(R u101 Z2307 101),(R Z7378 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3283⟩,⟨⟨Z608,Z5510,Z608,Z608⟩,⟨(R u91 Z1391 91),Z6810,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2463,Z7541,Z2463,Z2463⟩,Z3525⟩,⟨⟨Z718,Z5954,Z718,Z718⟩,⟨Z1548,Z6945,Z1548,Z1548⟩,⟨Z2859,Z7707,Z2859,Z2859⟩,Z3875⟩,⟨⟨(R u91 Z979 91),Z6234,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1854 116),Z7203,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z3074 u52 52),(R (R Z4879 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4953,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z6326,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2093 121),Z7257,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3184 u54 54)⟩,⟨⟨Z475,Z5228,Z475,Z475⟩,⟨Z1223,Z6628,Z1223,Z1223⟩,⟨Z2374,Z7433,Z2374,Z2374⟩,Z3339⟩,⟨⟨(R Z668 u69 69),Z5703,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,Z6855,Z1446,Z1446⟩,⟨Z2613,(R Z7598 u108 108),Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u71 Z768 71),Z6040,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1621,Z6973,Z1621,Z1621⟩,⟨(R u118 Z2901 118),Z7790,(R u118 Z2901 118),(R u118 Z2901 118)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z6414,Z1103,Z1103⟩,⟨Z2170,(R Z7300 u108 108),Z2170,Z2170⟩,Z3240⟩,⟨⟨Z510,Z5366,Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6723,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2420,(R Z7468 u108 108),Z2420,Z2420⟩,Z3415⟩,⟨⟨Z684,Z5751,Z684,Z684⟩,⟨Z1504,Z6903,Z1504,Z1504⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7637,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩,Z3746⟩,⟨⟨Z822,Z6070,Z822,Z822⟩,⟨Z1654,Z7003,Z1654,Z1654⟩,⟨(R u121 Z2941 121),Z7848,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5089,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u118 Z1136 118),Z6474,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2232,Z7347,Z2232,Z2232⟩,Z3270⟩,⟨⟨Z576,Z5461,Z576,Z576⟩,⟨(R u91 Z1378 91),Z6784,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2444,Z7514,Z2444,Z2444⟩,Z3475⟩,⟨⟨Z706,(R Z5842 u114 114),Z706,Z706⟩,⟨Z1528,Z6926,Z1528,Z1528⟩,⟨Z2811,Z7673,Z2811,Z2811⟩,Z3827⟩,⟨⟨Z904,Z6174,Z904,Z904⟩,⟨(R (R Z1814 u97 97) u103 103),Z7029,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2979 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5144,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u71 Z1182 71),Z6530,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z2316 101),Z7402,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3300⟩,⟨⟨(R Z615 u108 108),Z5571,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1395 27),Z6821,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2470,(R Z7550 u108 108),Z2470,Z2470⟩,Z3550⟩,⟨⟨Z722,Z5970,Z722,Z722⟩,⟨Z1552,Z6950,Z1552,Z1552⟩,⟨Z2879,(R Z7713 u108 108),Z2879,Z2879⟩,Z3881⟩,⟨⟨Z1001,Z6246,Z1001,Z1001⟩,⟨(R u116 Z1863 116),Z7213,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z3096 116),(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4966,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z6358,Z1077,Z1077⟩,⟨(R u121 Z2106 121),Z7267,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u118 Z3195 118)⟩,⟨⟨Z483,Z5307,Z483,Z483⟩,⟨Z1229,Z6654,Z1229,Z1229⟩,⟨(R Z2380 u102 102),Z7439,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3353⟩,⟨⟨Z672,Z5717,Z672,Z672⟩,⟨Z1456,Z6861,Z1456,Z1456⟩,⟨(R u116 Z2630 116),Z7606,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3691⟩,⟨⟨Z778,Z6044,Z778,Z778⟩,⟨Z1640,Z6977,Z1640,Z1640⟩,⟨(R u57 Z2915 57),(R Z7802 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5032,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,Z6420,Z1112,Z1112⟩,⟨(R Z2217 u108 108),Z7312,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3251⟩,⟨⟨(R u91 Z541 91),Z5399,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1324,Z6729,Z1324,Z1324⟩,⟨(R Z2432 u103 103),Z7477,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3441⟩,⟨⟨Z688,Z5765,Z688,Z688⟩,⟨Z1508,Z6908,Z1508,Z1508⟩,⟨(R u101 Z2742 101),(R Z7653 u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3753⟩,⟨⟨Z830,(R Z6076 u108 108),Z830,Z830⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R Z7009 u108 108),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114)⟩,(R u121 Z2945 121),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5111,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u118 Z1140 118),Z6500,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2240,Z7364,Z2240,Z2240⟩,Z3274⟩,⟨⟨Z583,Z5490,Z583,Z583⟩,⟨(R u91 Z1382 91),Z6794,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2448,Z7520,Z2448,Z2448⟩,Z3495⟩,⟨⟨Z710,Z5850,Z710,Z710⟩,⟨Z1535,Z6934,Z1535,Z1535⟩,⟨(R (R Z2829 u39 39) u53 53),Z7697,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3858⟩,⟨⟨(R Z933 u114 114),Z6186,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1823,Z7177,Z1823,Z1823⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z5158,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u71 Z1190 71),Z6578,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2325,Z7406,Z2325,Z2325⟩,Z3310⟩,⟨⟨Z624,Z5601,Z624,Z624⟩,⟨(R u27 Z1403 27),Z6827,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2482 u108 108),Z7559,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3572⟩,⟨⟨Z734,Z5978,Z734,Z734⟩,⟨(R u91 Z1580 91),Z6954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u118 Z2888 118),Z7721,(R u118 Z2888 118),(R u118 Z2888 118)⟩,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u116 Z1019 116),Z6262,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z7227,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u121 Z3136 121),(R (R Z4900 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24373 ok24373)
