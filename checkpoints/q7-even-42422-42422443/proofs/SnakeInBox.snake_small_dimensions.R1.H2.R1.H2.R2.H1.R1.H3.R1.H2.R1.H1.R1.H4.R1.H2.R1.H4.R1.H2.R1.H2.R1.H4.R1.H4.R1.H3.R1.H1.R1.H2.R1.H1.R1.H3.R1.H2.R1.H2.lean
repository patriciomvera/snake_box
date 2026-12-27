import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 972891880533196848) (lf 57349)) (node (lf 8412526040113757855906) (lf 14227996756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 135804182691928) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608430249) (lf 108861046964284) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10470137988) (lf 3391859) (lf 8781650096957661364312) (lf 10470137988)) (node (lf 129205167022243) (lf 9371846792941266337816) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 1153030368271532102) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 765690006005432334) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233365) (lf 1026927929101942830) (lf 48930482233365) (lf 48930482233365)) (node (lf 91882494649641645491191848) (lf 8412616109902717845544) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 136904298930329) (lf 6493974564656153624584) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114816747) (lf 9445525680646158417940) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 94568469331996) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 1116998268758130752) (lf 12953526441) (lf 12953526441)) (node (lf 15772475619) (lf 738668413609869326) (lf 15772475619) (lf 15772475619)) (node (lf 141303956119745) (lf 9445705831228323332128) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597603) (lf 3195205) (lf 1153051258791133232) (lf 1597603)) (node (lf 15503515783) (lf 139654620758136) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 135803645837326) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943787) (lf 122059750473822) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 130303739125901) (lf 9150611964845915668504) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748167) (lf 1112519964743286878) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 891790796243042318) (lf 8389566565) (lf 8389566565))) (node (node (lf 119309428007061) (lf 1135017070347386952) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482931) (lf 8412499018511429255212) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 9445705824631253565460) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516209176) (lf 102265856147496) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311931) (lf 1135017065582559304) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611234) (lf 891794099475628052) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211529) (lf 999889283538452516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3162463) (lf 129757942186044) (lf 1105927)) (node (lf 128104447402149) (lf 7379454317788934766616) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964745) (lf 129754385874976) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 1153049057351958632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 61026049810447) (lf 6641611578635998052380) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287348761) (lf 999876092217769992) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 1062968268845416462) (lf 991351) (lf 991351))) (node (node (lf 12483543196) (lf 1035953271707844708) (lf 12483543196) (lf 12483543196)) (node (lf 516135) (lf 1035922479812231212) (lf 516135) (lf 516135)) (node (lf 1144037465621446814) (lf 114358336585736) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9408965512754617893054) (lf 8781415878990712094752) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453062808) (lf 98967723868206) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723570745373) (lf 1144039658134306916) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076843046387410583718) (lf 1044923083876270112) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 8560289139485441769508) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 1071986466974711878) (lf 9740205143286557491204)) (node (lf 8560081976655523119240) (lf 7379481339386699038744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874766045382) (lf 891811144321777712) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129856913457) (lf 8191075022739054264334) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080579607) (lf 1116999920173121560) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 8412679154799943008286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441764553) (lf 1062927586511929352) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905641238713) (lf 6493992585651732906004) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 9076653869361316282518) (lf 9371810779537410097204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025113761) (lf 1153035862943989768) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889525313) (lf 936857584882204704) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88253503491431971867082756) (lf 109964048269376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 135799216635918) (lf 12819226783) (lf 12819226783)) (node (lf 62129454227497) (lf 114360618942506) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195179) (lf 1153035865225691178) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 1071971072335527984) (lf 286727)) (node (lf 8412526040113757855876) (lf 139652339056726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231119024) (lf 135805256433768) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835670185) (lf 127552744915004) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3424633) (lf 1153051261475487832) (lf 1171471)) (node (lf 1053944578930204834) (lf 954846691403137048) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7852433429) (lf 135805256990824) (lf 7852433429) (lf 7852433429)) (node (lf 2056419) (lf 8560054940210190172174) (lf 2056419) (lf 2056419))) (node (node (lf 84628054252200188107210772) (lf 878307492533633076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11216124835161333661736) (lf 9150539916047970631720) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9150593986187843240088) (lf 7969714090555602108424) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2072701) (lf 129752304680980) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749213) (lf 10469900316) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711622825) (lf 9372062987713613070400) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 891790800940744718) (lf 1876069) (lf 1876069)) (node (lf 1157564758855778496) (lf 1071986464424575008) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 1153030364848504892) (lf 2483101701)) (node (lf 26940786647049) (lf 6641530511643681980440) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 806232304161914900) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639781) (lf 140751448146048) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237139) (lf 3473791) (lf 1237139) (lf 1237139)) (node (lf 130303739076749) (lf 1143997876692451352) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 130857722863726) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 129751902027790) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007049) (lf 1026937276360065108) (lf 119309428007049) (lf 119309428007049)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 936842190108573704) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 1153051256912085012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677910169) (lf 11275206696) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064438813) (lf 9150593983432754987092) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611172) (lf 1044916486806503444) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3293535) (lf 1153052355081388092) (lf 9597689991)) (node (lf 101716705222821) (lf 756688307798474776) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047028745) (lf 1153057305031344160) (lf 7047028745) (lf 7047028745)) (node (lf 1648386740367253550) (lf 5903624714399380570126) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403519221931) (lf 7084360458003596869660) (lf 131403519221931) (lf 131403519221931)) (node (lf 66526963769429) (lf 1152998479548645384) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 8781695092272004923406) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477269) (lf 1144039662764933220) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515687) (lf 7379508373079091216430) (lf 1515687) (lf 1515687)) (node (lf 53332690018337) (lf 129751499374600) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023841377) (lf 936845490254118944) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11476967587) (lf 11677859886) (lf 11476967587) (lf 11476967587)) (node (lf 4362592303) (lf 1144050653250650224) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243941) (lf 765702106002047012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178785) (lf 1153051257985826852) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205152083657170948) (lf 3162479) (lf 129756869296216) (lf 9740205152083657170948)) (node (lf 1400875) (lf 7822230218754297856024) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 1044933531652653104) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380161132323209264) (lf 9445453619753585475598) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10671562903) (lf 1135014318951071772) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959233624260750) (lf 8412490009113151242280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930391) (lf 6272559592575707807752) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360920) (lf 1062939681945321492) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805829783) (lf 105563317338136) (lf 10805829783) (lf 10805829783)) (node (lf 3825639449) (lf 9372062981116543303732) (lf 3825639449) (lf 3825639449)) (node (lf 15101272225) (lf 9445705818034183798792) (lf 15101272225) (lf 15101272225)) (node (lf 70926620958785) (lf 1062958374448578592) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414894044227608580) (lf 126456722931776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 98417297686564) (lf 35738221944865) (lf 35738221944865)) (node (lf 66528037642313) (lf 129753781731370) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 9445705836725881471018) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 1062968271127117872) (lf 1204357)) (node (lf 6912598055) (lf 139653010145376) (lf 6912598055) (lf 6912598055)) (node (lf 1153027619828400288) (lf 135805659086958) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117020816129196200) (lf 114362497990726) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1215997190170861574) (lf 3539321) (lf 1153051261878141022) (lf 1215997190170861574)) (node (lf 33538393350187) (lf 8486466127796380549144) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564368533) (lf 16577822928) (lf 14564368533) (lf 14564368533)) (node (lf 1859763) (lf 7305703364793423233038) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507029) (lf 1144021519816441908) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 1026913081534218280) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239453) (lf 8781370829800298774536) (lf 15101239453) (lf 15101239453)) (node (lf 141304224768237) (lf 999913476418420756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53330676293663) (lf 95668115193886) (lf 53330676293663) (lf 53330676293663)) (node (lf 67624059232299) (lf 1008916275210747976) (lf 67624059232299) (lf 67624059232299)) (node (lf 13134604255219359170596) (lf 1044913188271620110) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3195139) (lf 1062942981553995812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3260743) (lf 15839395900) (lf 303109)) (node (lf 57727649128457) (lf 8412417942723020161048) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035937878814244998) (lf 806241101060374560) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 138554371817700) (lf 1071975467966120024) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 29139004465171) (lf 13087522846) (lf 29139004465171) (lf 29139004465171)) (node (lf 1062946280693907596) (lf 6420223628153316507676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061472918) (lf 720652915320291336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114357) (lf 8781541969884674048014) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969822186296669536392) (lf 1144030866671910996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93091568007182266614972436) (lf 7379562415175108132908) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12913288357932668993566) (lf 8781415865796572561416) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304358887647) (lf 7969732118148251156512) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863938201) (lf 102266124582956) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221977629) (lf 9150621006130030886998) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118798886) (lf 738678309214519328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260687) (lf 1044949473765949476) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 129756332343366) (lf 10134610055)) (node (lf 128105521160357) (lf 6862963498122637312024) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 1112507866222886948) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485231) (lf 8781316789903305113614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136316053) (lf 17047249022) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458762415) (lf 864776897878818844) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287234073) (lf 6272532570977943535624) (lf 53332287234073) (lf 53332287234073)) (node (lf 2039929) (lf 6493974571253223391252) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 1144040762276560998) (lf 1319069) (lf 1319069)) (node (lf 1466535) (lf 900815590502498350) (lf 1466535) (lf 1466535)) (node (lf 15101321433) (lf 8560181037701221892104) (lf 15101321433) (lf 15101321433)) (node (lf 70927023808577) (lf 1062946279820492832) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8338730055520019054755) (lf 109963242962996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 806232303356608520) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 972867688861466660) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 1062946280491581482) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 1071978771064406110) (lf 110512261243017)) (node (lf 1342104577746755618) (lf 8265006119719660945432) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 15034097864) (lf 13960110140) (lf 15034097864) (lf 15034097864)) (node (lf 958547) (lf 7305649321597894688782) (lf 958547) (lf 958547))) (node (node (lf 14429642899) (lf 107213658914856) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 7379481348182792060968) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043033) (lf 7969660047360073564168) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 9445498659048394145812) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88521357582479) (lf 123155503644696) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120705081) (lf 8265042170506912530496) (lf 8120705081) (lf 8120705081)) (node (lf 141302345441489) (lf 1062977064535916552) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002337) (lf 999913477223727136) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (node (lf 96716463925156082222497824) (lf 98418102992944) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807456308923179341512744) (lf 891809492638416944) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260721) (lf 114361020940336) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1062977067220271152) (lf 1335431)) (node (lf 11745419427) (lf 16643981424) (lf 11745419427) (lf 11745419427)) (node (lf 6778691657) (lf 1112477078420455438) (lf 6778691657) (lf 6778691657)) (node (lf 16846266603) (lf 129755660779590) (lf 16846266603) (lf 16846266603))) (node (node (lf 11678236815) (lf 3391869) (lf 11678236815) (lf 11678236815)) (node (lf 97318390292621) (lf 9150593950447406153752) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 135805525491800) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 8560081961807954444302) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954912905) (lf 107215269527616) (lf 88520954912905) (lf 88520954912905)) (node (lf 105564995961000) (lf 1116985074618597416) (lf 105564995961000) (lf 105564995961000)) (node (lf 15034122396) (lf 738665109706276872) (lf 15034122396) (lf 15034122396)) (node (lf 17249050869) (lf 8191327227616722354196) (lf 17249050869) (lf 17249050869))) (node (node (lf 10625756950164884652056) (lf 139648580960286) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1126004372998078634) (lf 1026930673720262728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134706081112293) (lf 720657313635237908) (lf 134706081112293) (lf 134706081112293)) (node (lf 3318163) (lf 1062946280088928292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 129756868313148) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 6420178589958019465240) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5973286983) (lf 972875936540852256) (lf 5973286983) (lf 5973286983)) (node (lf 138554371768492) (lf 1071978766501003358) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189349391) (lf 756690506821730332) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882133) (lf 76974941241352) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547861) (lf 129756331884558) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550660253) (lf 1135024766928781398) (lf 12550660253) (lf 12550660253)) (node (lf 1098979476296319140) (lf 8265096202707324796972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699579551) (lf 8560081958509419560968) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 6494019613846566944800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008894837821505688) (lf 126455380754476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723839311901) (lf 9372063005305799114848) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777063) (lf 891800696545394720) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 8560262117887677497380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3539301) (lf 1062968272603512902) (lf 13356032135)) (node (lf 128104984289417) (lf 8264916047727113371672) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 806241101731463210) (lf 128107668971721) (lf 128107668971721)) (node (lf 139654017663150) (lf 6493974567954688507918) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403384971407) (lf 756691606333358110) (lf 131403384971407) (lf 131403384971407)) (node (lf 103971162662587912732344344) (lf 936826796945555464) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643749955258445950812216) (lf 8560009907512451268628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88521223348365) (lf 1135043458626453624) (lf 88521223348365) (lf 88521223348365)) (node (lf 2023615) (lf 7379562419573154644020) (lf 2023615) (lf 2023615)) (node (lf 123710025179345) (lf 999913475613114376) (lf 123710025179345) (lf 123710025179345)) (node (lf 70926889590897) (lf 114359947198496) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 972875934930239496) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 1071946880663797796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 1153014971685634090) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7379454317793297612932) (lf 3457393) (lf 130857723101294) (lf 7379454317793297612932)) (node (lf 129205167038635) (lf 8412616101106624823320) (lf 129205167038635) (lf 129205167038635)) (node (lf 15034097864) (lf 114362498310214) (lf 15034097864) (lf 15034097864)) (node (lf 2056437) (lf 8560027918612425900046) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 878300894926897196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 8412553059507934543912) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307448473) (lf 8781316786604770230280) (lf 119311307448473) (lf 119311307448473)) (node (lf 8523833403) (lf 8191147083631627206676) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095695) (lf 136349643374616) (lf 12819095695) (lf 12819095695)) (node (lf 12953526453) (lf 1008911877164236864) (lf 12953526453) (lf 12953526453)) (node (lf 9445746397715736690848) (lf 1153051256106778632) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141304358772929) (lf 1153035864554602528) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905424130181) (lf 13422690376) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 13960110220) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 1044931879969292336) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391797) (lf 1071953475719888944) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 999913478297468976) (lf 155653)) (node (lf 8412490009117514285188) (lf 139652204838996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 122057804316766) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 13959790652) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11543879812) (lf 3252619) (lf 1062977069904625752) (lf 11543879812)) (node (lf 837765199746654370) (lf 7896161310237346398232) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 963886882651390098) (lf 118761215909976) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023651) (lf 7305676343195658960910) (lf 2023651) (lf 2023651))) (node (node (lf 31337759285257) (lf 1035935128356700206) (lf 31337759285257) (lf 31337759285257)) (node (lf 11216124826914795126824) (lf 8486403086197690269736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903761928345) (lf 720650711196762120) (lf 136903761928345) (lf 136903761928345)) (node (lf 17114816699) (lf 114359141892116) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843072142) (lf 95667980976156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526425) (lf 1135012667536048192) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 765690011374141454) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124410592) (lf 1062971568588308512) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 873787397950718084) (lf 3227973) (lf 114362497417276) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229559387750471) (lf 972875935332892686) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15772442795) (lf 127557308612712) (lf 15772442795) (lf 15772442795))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 1035911484695953432) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 129757942800488) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 114358739238926) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 1144024269602144328) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532083) (lf 783720900679024684) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 1062939681140015112) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 1062971567783002132) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357631641) (lf 105564391079976) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504365) (lf 1144024264971518024) (lf 33539064504365) (lf 33539064504365)) (node (lf 1062977070778040484) (lf 114359142547476) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227913) (lf 129753378422820) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3211615) (lf 1153049056546455612) (lf 1006706695)) (node (lf 97318121824393) (lf 7822176175558769311768) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 135805525032992) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291503) (lf 130857722544238) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 14362894422) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524510375) (lf 7084333436405832597532) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526426882121) (lf 1044912088491556872) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040503) (lf 9445705821332718682126) (lf 1040503) (lf 1040503))) (node (node (lf 12483526802) (lf 125357412712548) (lf 12483526802) (lf 12483526802)) (node (lf 93696104730989123072213014) (lf 9150620983040286703660) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139652943757470) (lf 972852292208787464) (lf 139652943757470) (lf 139652943757470)) (node (lf 2105473) (lf 9445498665645463912480) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 105564793733166) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919687724) (lf 1117019159479058534) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9076870068535266164902) (lf 129753110642720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 1062971568856743972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9445804931310846591046) (lf 9740205152082650513412)) (node (lf 8560118005452542083208) (lf 7822203197156533583896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972891882211819656) (lf 114361223217200) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 70926084202545) (lf 8560009904213916385294) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5838675991) (lf 1135014318682636312) (lf 5838675991) (lf 5838675991)) (node (lf 8781442908838841073806) (lf 6641602578033813061672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136903762043093) (lf 8781289765007005958152) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956185305) (lf 936838892378947604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 52229017165839) (lf 95667712540696) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515577) (lf 9371900851529957670964) (lf 1515577) (lf 1515577)) (node (lf 141302345490593) (lf 8560262102494514708488) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 7969885240535582031904) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274414894044227608610) (lf 117660629778496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 98416223944724) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 972870987396349994) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244331) (lf 8560262121186212380714) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 1153035865628344368) (lf 286739)) (node (lf 1368103) (lf 15033303136) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 15839158412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020816129425608) (lf 15838838844) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 148436083138566) (lf 3449251) (lf 9445804941206451241048) (lf 148436083138566)) (node (lf 1053944579064422562) (lf 9150539907251877609496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14564368595) (lf 15839395891) (lf 14564368595) (lf 14564368595)) (node (lf 2056403) (lf 1062942980077600782) (lf 2056403) (lf 2056403))) (node (node (lf 84628054252196339615170568) (lf 1026927929504596020) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 8486466136592473571368) (lf 97318524526761) (lf 97318524526761)) (node (lf 9150593986187843141784) (lf 8191075019440519381000) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711438235534573684) (lf 1153002877057728532) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 53328528793629) (lf 136349911810076) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622809) (lf 9372081002112122585152) (lf 16711622809) (lf 16711622809)) (node (lf 6778806309) (lf 114358739894286) (lf 6778806309) (lf 6778806309)) (node (lf 1157563659344150720) (lf 1153051257717391392) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 73733) (lf 3162439) (lf 118761215164476) (lf 73733)) (node (lf 57727649128485) (lf 7084252369413516525592) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023044231) (lf 806241100255068180) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900350637) (lf 999917873928061016) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1728659) (lf 3309953) (lf 1728659) (lf 1728659)) (node (lf 792728653582860428) (lf 9372062965723380514840) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571270) (lf 135805659873390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 1071934784022216718) (lf 16980582645) (lf 16980582645))) (node (node (lf 6789122479188201341064) (lf 116561319690324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 9371756731943835041836) (lf 33538661720085) (lf 33538661720085)) (node (lf 1576329145255452758) (lf 7969759126551875895304) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 115457138711701987074490430) (lf 6493992592248802672672) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 123705863954585) (lf 138549740404776) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 9150621005030519259220) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 129752305336340) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1062958374717014052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 972891882009591878) (lf 10134560903)) (node (lf 97318121808009) (lf 9150341748868272947224) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745161) (lf 806241101328810020) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584177088541540398) (lf 6493920524759159963662) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 86321931657349) (lf 1597552) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524477583) (lf 7084387479601361141788) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287332377) (lf 5460875831733246869512) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089207) (lf 1071986463216615438) (lf 2089207) (lf 2089207))) (node (node (lf 1279055281669775380) (lf 126456924340326) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1515671) (lf 7379562416274619760686) (lf 1515671) (lf 1515671)) (node (lf 70925010329633) (lf 1152996279987961864) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 7969786161343779700768) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 136351119769646) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 1144052852273938544) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755045) (lf 792723703766319140) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 792726996932493354) (lf 3211553) (lf 3211553)))) (node (node (node (lf 110512261111943) (lf 3211631) (lf 1071975472529522776) (lf 110512261111943)) (node (lf 32438747504683) (lf 7896017195049270280216) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874766045320) (lf 129754386006064) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13577380161132323209264) (lf 6272631653468280750094) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10268893319) (lf 107212987826206) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 8486276985408123666472) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 6493920521460625080328) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445854497302812360888) (lf 8781388850795878055956) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805829775) (lf 109961363914776) (lf 10805829775) (lf 10805829775)) (node (lf 8120639541) (lf 864793390553235514) (lf 8120639541) (lf 8120639541)) (node (lf 17248821457) (lf 8560289124092278980616) (lf 17248821457) (lf 17248821457)) (node (lf 70926084087873) (lf 8781541979780278698016) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 95119098552483) (lf 12885819456) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 135800693030948) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642281) (lf 1071950179198681130) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178801) (lf 1062971569259397162) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 9445705840024416354352) (lf 1335429)) (node (lf 11342766243) (lf 126459138850916) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 140749501988992) (lf 1630403) (lf 1630403)) (node (lf 1117020815994978472) (lf 972886380559138886) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 96217938911367) (lf 3187075) (lf 9445804944504986124382) (lf 96217938911367)) (node (lf 33538124898341) (lf 963853890657894424) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416725) (lf 130855843815534) (lf 16443416725) (lf 16443416725)) (node (lf 1728691) (lf 936845489046159374) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 878307492936286266) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 9150611973642008690728) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16980385949) (lf 9445453616455050592264) (lf 16980385949) (lf 16980385949)) (node (lf 17249050875) (lf 1044949472692207636) (lf 17249050875) (lf 17249050875))) (node (node (lf 53330676293661) (lf 117658348077086) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558541550665770) (lf 9150593976835685220424) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 130307766132963) (lf 129751902683150) (lf 130307766132963) (lf 130307766132963)) (node (lf 3219847) (lf 792723698397610020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 130855843250236) (lf 9463472261)) (node (lf 89464347826477860678582308) (lf 8486204919017992585240) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466154191170060422) (lf 1112497970349654048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 1153040261258936408) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062944631225090188) (lf 6641584557038233780252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798001593970114710) (lf 738667313829806088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 972891878251495438) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576584) (lf 1008923977362178134) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 864785693971841068) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862871) (lf 792708305234821128) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887615) (lf 8560027928508030550048) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454621) (lf 105564659515436) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 9371981935014948159574) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777123) (lf 765699906978791456) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293455) (lf 129756332064804) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3375461) (lf 1071971073811923014) (lf 11208351879)) (node (lf 128104447385737) (lf 7084324427007554584600) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 1044933530847346724) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203773452463) (lf 9445399576558056931342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 878294296514854936) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403519221903) (lf 1144000075715706908) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769369) (lf 6493893499862860808200) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621024345) (lf 7305631310497920057364) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537312397) (lf 136352529055856) (lf 10537312397) (lf 10537312397)) (node (lf 1466519) (lf 1144009971320356910) (lf 1466519) (lf 1466519)) (node (lf 15101321425) (lf 1062958372837965832) (lf 15101321425) (lf 15101321425)) (node (lf 70927023743073) (lf 8781442900588476366880) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1351717) (lf 12080513076) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 806234502379896840) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243913) (lf 999889286625738788) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 114360618287146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 756688309476966532) (lf 3309935) (lf 129757943038056) (lf 756688309476966532)) (node (lf 1342104577880973346) (lf 7822320290746845429784) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 15034097864) (lf 16577593404) (lf 15034097864) (lf 15034097864)) (node (lf 1007715) (lf 936838891976294414) (lf 1007715) (lf 1007715))) (node (node (lf 10671546503) (lf 1116999921246863400) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 783718701655769128) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622493385) (lf 8191020976244990836744) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056315) (lf 7305703368091958116372) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 125354526933016) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825541145) (lf 900825486107148352) (lf 3825541145) (lf 3825541145)) (node (lf 123709622460577) (lf 8781695088973470040072) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304359002305) (lf 1044949473497514016) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 108863664783430) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751456828358694338600) (lf 114361021595696) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 972874282441343024) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 8781695110963702595632) (lf 1597575)) (node (lf 15503515811) (lf 16912449648) (lf 15503515811) (lf 15503515811)) (node (lf 827477) (lf 806237801317482510) (lf 827477) (lf 827477)) (node (lf 15906726059) (lf 1071965572361470022) (lf 15906726059) (lf 15906726059))) (node (node (lf 95668115988614) (lf 3416479) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577771) (lf 9371954879332323426328) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151126) (lf 1153040263876182104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 1062946278612533262) (lf 8121131109) (lf 8121131109))) (node (node (lf 119307817394325) (lf 1116999922857476160) (lf 119307817394325) (lf 119307817394325)) (node (lf 105564995944616) (lf 1144006672785473576) (lf 105564995944616) (lf 105564995944616)) (node (lf 16913268892) (lf 936838891573641224) (lf 16913268892) (lf 16913268892)) (node (lf 17249050861) (lf 8560262109091584475156) (lf 17249050861) (lf 17249050861))) (node (node (lf 87046201075363972919820312) (lf 94569274638376) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738222026805) (lf 9150611991234194735176) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132901) (lf 738671712144752660) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 9445525689442251440164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 1071975465952673852) (lf 11074117765)) (node (lf 89464347826477860678565896) (lf 7822131139562495524888) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7047028807) (lf 1112507865954451488) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 1153043559793819742) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 13087752250) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060971) (lf 6641602571436743295004) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106603545) (lf 891789701160681480) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547829) (lf 1071971070053826574) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550643859) (lf 123158389456992) (lf 12550643859) (lf 12550643859)) (node (lf 1098979476296319124) (lf 9150539918246993887276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139653010940118) (lf 1062946278209880072) (lf 139653010940118) (lf 139653010940118)) (node (lf 9445881521099734106302) (lf 936842191719186464) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8265006124671624773784) (lf 11543642156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 33538661785629) (lf 1035953266137808996) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608413863) (lf 114359947853856) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227925) (lf 1062968270321811492) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3359079) (lf 9445705852119044259910) (lf 1122313)) (node (lf 128105521160329) (lf 9150359763266782461976) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013001) (lf 129754385956906) (lf 119311039013001) (lf 119311039013001)) (node (lf 139654017630382) (lf 7305631307199385174030) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230218758660702340) (lf 963877532842246168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403384938639) (lf 7084333437505344225310) (lf 131403384938639) (lf 131403384938639)) (node (lf 103972048137830297584074776) (lf 7969633025762309292040) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 113643491687329514818043960) (lf 1062937482922033172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805813397) (lf 1144052856904466556) (lf 10805813397) (lf 10805813397)) (node (lf 1368215) (lf 7822284277342989189172) (lf 1368215) (lf 1368215)) (node (lf 141302345490649) (lf 1044949471886901256) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926889590881) (lf 999887084515196960) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528357437477) (lf 12483166266) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 129754385678344) (lf 12819325103) (lf 12819325103)) (node (lf 57731273269289) (lf 1153011673956614180) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408169) (lf 972891880130543658) (lf 3408169) (lf 3408169)))) (node (node (node (lf 900812294652502150) (lf 3482023) (lf 140753327751296) (lf 900812294652502150)) (node (lf 102816082649251) (lf 900803495874592792) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 135803646296134) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1062939681542668302) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 8265006128515753967656) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762026649) (lf 9445399573259522048008) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114833147) (lf 8560081965106489327636) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966579343) (lf 138548666662936) (lf 14966579343) (lf 14966579343)) (node (lf 12416622761) (lf 9150593972437638709312) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 9445804897225986129928) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 8560262115688654241824) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 13959790711) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659625) (lf 129754184384560) (lf 128108608659625) (lf 128108608659625)) (node (lf 3424565) (lf 1153018270220517424) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 1044949474571255856) (lf 286725)) (node (lf 8412526037914533249156) (lf 123159664394326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 135804585345118) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899561) (lf 118756651761724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11544002701) (lf 3375481) (lf 9445777919608686968920) (lf 11544002701)) (node (lf 1053937981860438178) (lf 8265096191712208519192) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1744981) (lf 122059750793310) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 936842190511226894) (lf 2023635) (lf 2023635))) (node (node (lf 48929945329673) (lf 107214061568046) (lf 48929945329673) (lf 48929945329673)) (node (lf 11216124835161333678124) (lf 900812291967615016) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9150593986187843240136) (lf 7305631303900850290696) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16846250171) (lf 972858889278554132) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 16711688377) (lf 1144019866925006912) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 792711609138413582) (lf 15772442787) (lf 15772442787)) (node (lf 1157564759124410560) (lf 1062977066146529312) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1089541) (lf 3260741) (lf 999907975236206652) (lf 1089541)) (node (lf 1384489) (lf 6198808653873847435288) (lf 1384489) (lf 1384489)) (node (lf 1468220762355195910) (lf 129754385727502) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16846250155) (lf 15839395980) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 130304007577765) (lf 9150620972045170425880) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 1071984266676387944) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 999877188910546958) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307817394313) (lf 963886881576763476) (lf 119307817394313) (lf 119307817394313)) (node (lf 1466531) (lf 6862999537914772619308) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 8781388844198808289288) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726655) (lf 8781650059574266019860) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 106113677910173) (lf 109962437656616) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504349) (lf 8265105231896812109908) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867797004452) (lf 972858892768444436) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260681) (lf 1153011673150750756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3244383) (lf 130857722298428) (lf 4764803079)) (node (lf 128104984289447) (lf 8412471985918548705304) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047159881) (lf 1112519960582537248) (lf 7047159881) (lf 7047159881)) (node (lf 1648386740367253606) (lf 140753327194240) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 83418980840616371656237060) (lf 15033983072) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015240155307) (lf 783712104586002460) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106505241) (lf 129751768432648) (lf 48934106505241) (lf 48934106505241)) (node (lf 974951) (lf 1062971567380348942) (lf 974951) (lf 974951))) (node (node (lf 12483543186) (lf 1117018065000661092) (lf 12483543186) (lf 12483543186)) (node (lf 1515699) (lf 1135001672419770412) (lf 1515699) (lf 1515699)) (node (lf 1843297) (lf 999873890375663624) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 792721499374354464) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2885984291) (lf 109962840309806) (lf 2885984291) (lf 2885984291)) (node (lf 95509714830349899919687708) (lf 1144040757645934694) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9076870067985174806694) (lf 1071944681640542240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522841) (lf 8781650068370359042084) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 999917878491463768) (lf 79791760605869319544422404)) (node (lf 8560118009301034123400) (lf 7084360455804573614104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044949476249747592) (lf 972875937614594096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 70926084153393) (lf 1062937482519379982) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5838725143) (lf 107212853608476) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715651726) (lf 7822194198753371848744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441764505) (lf 5903624711100845686792) (lf 119311441764505) (lf 119311441764505)) (node (lf 141303956185273) (lf 7969732111551181389844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52228882882575) (lf 98966247473176) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543157) (lf 9371954894725486215220) (lf 4362543157) (lf 4362543157)) (node (lf 15101272273) (lf 1062968268442763272) (lf 15101272273) (lf 15101272273)) (node (lf 70926621089889) (lf 8191246169420499304480) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 88255274378863047984037892) (lf 123158187999296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 98417029251104) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 999892585160622122) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260715) (lf 1062968270724464682) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1161947396767268868) (lf 3178813) (lf 8191327243009885143088) (lf 1161947396767268868)) (node (lf 3154452519) (lf 136354475212896) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231053472) (lf 16577822860) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117020816129425576) (lf 130851279847484) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 148437156880390) (lf 3473785) (lf 1062977070307278942) (lf 148437156880390)) (node (lf 1417261) (lf 9371900836136794882072) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 15839396019) (lf 14295916693) (lf 14295916693)) (node (lf 2056371) (lf 8781415869095107444750) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929301) (lf 107214464221236) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 1008898683024703528) (lf 106114751783085) (lf 106114751783085)) (node (lf 9150593986187708924056) (lf 8560009900915381501960) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 14020102025499227619388) (lf 1062958373643272212) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 35736342749209) (lf 138548935098396) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 8265105225299742343240) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 972855594233561102) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 6494019616045590200356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 122059750096956) (lf 2483200005)) (node (lf 31338833158153) (lf 7895909108658213191704) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 114361222987796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639725) (lf 1044953870201847896) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 1062946280693907620) (lf 6641539521041959993372) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571222) (lf 639588122027474952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 1152999578522845198) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969714099905612644488) (lf 1117009268907638868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93091568025198314593337380) (lf 7084387488397454164012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1576312652513853470) (lf 8560054936911655288840) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358985951) (lf 7305649331493499338784) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454623) (lf 95669054717996) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 9150593984532266614870) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029942616135) (lf 1071938084570775572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211535) (lf 972891879727890468) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3342687) (lf 999913479773864006) (lf 11208302727)) (node (lf 128104984289445) (lf 6420241640352802766872) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013063) (lf 114361223118884) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773485287) (lf 936830095883141134) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339658901) (lf 16644595832) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221927) (lf 7822284264148849655836) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526426865689) (lf 5903597689503081414664) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 1153051256509431822) (lf 2023655) (lf 2023655))) (node (node (lf 10805813397) (lf 1117019164512288870) (lf 10805813397) (lf 10805813397)) (node (lf 2023609) (lf 7822284274044454305838) (lf 2023609) (lf 2023609)) (node (lf 70925010280481) (lf 936857583271591944) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023808625) (lf 8191147090228696973344) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 8523358271) (lf 98415687041032) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498697) (lf 891802895568650276) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244321) (lf 936845490925207594) (lf 3244321) (lf 3244321)))) (node (node (node (lf 110511187370117) (lf 3244399) (lf 1153040265822339160) (lf 110511187370117)) (node (lf 1342097980676988962) (lf 7379535382582227583000) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1925315) (lf 1071955129416925232) (lf 1925315) (lf 1925315)) (node (lf 1657395039200673840) (lf 6493992582353198022670) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 774711502401011752) (lf 26941189365801) (lf 26941189365801)) (node (lf 136903762043081) (lf 666607515668217864) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812229816) (lf 6494019607249497178132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (node (lf 4362543145) (lf 9298023806540972556346) (lf 4362543145) (lf 4362543145)) (node (lf 15101206689) (lf 1062971566977695752) (lf 15101206689) (lf 15101206689)) (node (lf 116061638510494949099438144) (lf 9445624766435030515744) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 125905424130211) (lf 136352327729216) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 98417700339754) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129453998121) (lf 1153014972491497514) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211569) (lf 8781650071668893925418) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1062971569662050352) (lf 1597573)) (node (lf 11745435815) (lf 15301738596) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 140754065391744) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 999907978323411014) (lf 16040960235) (lf 16040960235))) (node (node (lf 10604372102) (lf 3219847) (lf 1071986469256413288) (lf 10604372102)) (node (lf 33538393350181) (lf 9150548914451132366872) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098997070630109332) (lf 135805659644014) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9224480056518695862450) (lf 7969786151448175050766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307817394327) (lf 107214866874426) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318457409704) (lf 1035920280788975656) (lf 97318457409704) (lf 97318457409704)) (node (lf 16980287645) (lf 6272631650169745866760) (lf 16980287645) (lf 16980287645)) (node (lf 16980599021) (lf 129756331933716) (lf 16980599021) (lf 16980599021))) (node (node (lf 53330676293657) (lf 123155906297886) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325099) (lf 9298167929425630068808) (lf 12819325099) (lf 12819325099)) (node (lf 128108474425509) (lf 1071934786035892238) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227907) (lf 936845490522554404) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 140751448047676) (lf 10000343173)) (node (lf 89464347790445215167578120) (lf 702645112269930520) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1035945575395639430) (lf 114361223086112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371817644) (lf 1044957168736731230) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693858444) (lf 7084306414808068325404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777753) (lf 765688911594078216) (lf 1777753) (lf 1777753)) (node (lf 16980549845) (lf 999913476015767566) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822190145161560200) (lf 117660831318102) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 134702322458773) (lf 9298023798844391161900) (lf 134702322458773) (lf 134702322458773)) (node (lf 123710025162911) (lf 936845488643506184) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358756543) (lf 1062939682750627872) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454617) (lf 109962706092076) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221912093) (lf 1144031961552912470) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608643271) (lf 792721504743063584) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326223) (lf 1071971071530221604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3391845) (lf 1153035867104739398) (lf 13355835527)) (node (lf 101716705222793) (lf 7379472332187444281368) (lf 101716705222793) (lf 101716705222793)) (node (lf 119310502125705) (lf 1112516662316040228) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654017663206) (lf 6051252710184853962766) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6641530511650192507012) (lf 878297595049787416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 96218744414351) (lf 6420223629252828135454) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426767385) (lf 639585917903945736) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950943320) (lf 936836693355659284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286293) (lf 138551552344176) (lf 1286293) (lf 1286293)) (node (lf 1564839) (lf 7084387492795500675124) (lf 1564839) (lf 1564839)) (node (lf 17248821471) (lf 8781541966586139164680) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743041) (lf 9445525687243228184608) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 806241099449761800) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 1044925282899525668) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227941) (lf 129753781076010) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900803497552822404) (lf 3342703) (lf 1071984268622545000) (lf 900803497552822404)) (node (lf 102816082665643) (lf 7896107267041817853976) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712328) (lf 122057803939900) (lf 1712328) (lf 1712328)) (node (lf 111830139851395718072385586) (lf 7969732108252646506510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 9371729708147047514152) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930389) (lf 8559955857719852957704) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523849851) (lf 936845489448812564) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326799) (lf 126454038577176) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639529) (lf 954868681635692608) (lf 8120639529) (lf 8120639529)) (node (lf 141302345441441) (lf 9445777875628221857800) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358969569) (lf 129756332032032) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 135802974732358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205353373736) (lf 972874285931233328) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326257) (lf 1044931877553012784) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 9445777897618454413360) (lf 1335443)) (node (lf 11745419399) (lf 17046683760) (lf 11745419399) (lf 11745419399)) (node (lf 1459221260487163908) (lf 806241099852414990) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040943843) (lf 1153030365654286406) (lf 16040943843) (lf 16040943843))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 8486529178191163850776) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511405016791359471638) (lf 1153057308789440600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131093) (lf 8781442890692871716878) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 434227) (lf 7084333445201925619756) (lf 434227) (lf 434227)) (node (lf 16913170588) (lf 7969732104954111623176) (lf 16913170588) (lf 16913170588)) (node (lf 16980549869) (lf 1062968269248069652) (lf 16980549869) (lf 16980549869))) (node (node (lf 10625756967207516225564) (lf 95668786282536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026797) (lf 9150620998433449492552) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705812644005) (lf 765693309909024788) (lf 134705812644005) (lf 134705812644005)) (node (lf 3383707) (lf 114360215633956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 1153040260453302332) (lf 11074183301)) (node (lf 97318121824421) (lf 6641584554839210524696) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 1112511164489383968) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574823) (lf 129757942481000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83418980732527781374738436) (lf 13087801408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 61026184060943) (lf 6862963500321660567580) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348809) (lf 114358605643784) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443416757) (lf 1153035863346642958) (lf 16443416757) (lf 16443416757))) (node (node (lf 12550660243) (lf 1117015865977405536) (lf 12550660243) (lf 12550660243)) (node (lf 1098977826827436180) (lf 1008900882047959084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269340830) (lf 8781442887394336833544) (lf 123160269340830) (lf 123160269340830)) (node (lf 9445881521099733975230) (lf 7969759139746015428640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079196) (lf 136350985551916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723570810925) (lf 9150621013826612281444) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394310) (lf 972865489838211104) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 8781623046772594769956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 1062971571138445382) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 9297933715856727310360) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 1071955129014272042) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 936836692953006094) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 1008913529116033048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131404458745999) (lf 783713204097630238) (lf 131404458745999) (lf 131404458745999)) (node (lf 103972048137830297449857048) (lf 8190993954647226564616) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643749955258445145505848) (lf 8781370836397368541204) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805813389) (lf 85772107743256) (lf 10805813389) (lf 10805813389)) (node (lf 2023591) (lf 864790092018352180) (lf 2023591) (lf 2023591)) (node (lf 123710025179297) (lf 129756331835400) (lf 123710025179297) (lf 123710025179297)) (node (lf 70926889590849) (lf 129753109987360) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894308389) (lf 136351925076026) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 135805524836360) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642341) (lf 792727002301202474) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457321) (lf 129756332113962) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812294652502148) (lf 3539313) (lf 1153052360450244718) (lf 900812294652502148)) (node (lf 129204361715875) (lf 9150485864056349065240) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430150867) (lf 1112516664597741638) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8781388847497343172622) (lf 2007251) (lf 2007251))) (node (node (lf 48929945346057) (lf 954870335063883822) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446953) (lf 8412580081105698816040) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930377) (lf 6051252706886319079432) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980599019) (lf 1062946279015186452) (lf 16980599019) (lf 16980599019))) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (node (lf 12416622745) (lf 9371954901322555981888) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 666610819571810318) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751809) (lf 1062968270053376032) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229436549) (lf 138551887888456) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 16577593484) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 1071953477733564464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473717) (lf 1062958375522320432) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 129756332163120) (lf 155655)) (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194036617376) (lf 127555362455656) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474212521) (lf 122055186694204) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 94568470126724) (lf 3408249) (lf 1071986468182671448) (lf 94568470126724)) (node (lf 1053944579064430763) (lf 8412670144302153367576) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5973385237) (lf 127557308932200) (lf 5973385237) (lf 5973385237)) (node (lf 2023603) (lf 7969759129850410778638) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233353) (lf 878304193998700596) (lf 48930482233353) (lf 48930482233353)) (node (lf 11216124835161333678120) (lf 9150485872852442087464) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8265118743802991411352) (lf 936836692550352904) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1144052860663447738) (lf 999880487445430292) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 18144022470681) (lf 105563585773596) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416524441) (lf 9298276011418640646208) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 78074721304590) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564759124213952) (lf 9445777888822361391136) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 129755660206140) (lf 1409359877)) (node (lf 26940786663433) (lf 6420169582758764707864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1468229558448218118) (lf 1071955127135223822) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9224444023324234498218) (lf 130855843496046) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577741) (lf 1116976278525575192) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 1112519965414375528) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 1044913185855340558) (lf 7852564533) (lf 7852564533))) (node (node (lf 119309428072601) (lf 1008922877850550356) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466515) (lf 7084360466799689891884) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 765686707470549000) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 1062977065341222932) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954589) (lf 125355600674856) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860085) (lf 9150548947436481200212) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 999880490532716564) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293449) (lf 936857585150640164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3277151) (lf 140753327095868) (lf 4764852231)) (node (lf 128104447402121) (lf 8486258962213521129496) (lf 128104447402121) (lf 128104447402121)) (node (lf 5973286921) (lf 1153019921635999776) (lf 5973286921) (lf 5973286921)) (node (lf 1648379043718676526) (lf 1153052355886841966) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524510351) (lf 6862999529118679597084) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426882073) (lf 1071933686255829000) (lf 66526426882073) (lf 66526426882073)) (node (lf 974935) (lf 1062977064938569742) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 1135032463510175844) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1144008871808729132) (lf 1564857) (lf 1564857)) (node (lf 70925010329689) (lf 1044909887320457224) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023841393) (lf 7305703374689027883040) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11208532131) (lf 117659421818926) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 1135043453861691504) (lf 4362592315) (lf 4362592315)) (node (lf 1908841) (lf 1153009474933358624) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 1071986464693010468) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152083657170950) (lf 3342697) (lf 1044953874765250648) (lf 9740205152083657170950)) (node (lf 8560118009301034107016) (lf 7379508360984463310872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044953874296258696) (lf 999897535378866224) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657395039200723048) (lf 8781370833098833657870) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268893331) (lf 1116999920441557020) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 8264916056523206393896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622509769) (lf 6051198663690790535176) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 8560027921910960783380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52231030431759) (lf 102264782405656) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825639465) (lf 1144013269855240244) (lf 3825639465) (lf 3825639465)) (node (lf 17248821465) (lf 8781623031379431981064) (lf 17248821465) (lf 17248821465)) (node (lf 70926621089857) (lf 8560181050895361425440) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88255274414894044026257412) (lf 125357211287616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 135800424595488) (lf 1581121) (lf 1581121)) (node (lf 57731139051561) (lf 1044928581434409002) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309867) (lf 8781623050071129653290) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3195197) (lf 8560262124484747264048) (lf 1106053)) (node (lf 6912548903) (lf 138553498501216) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933327044768) (lf 130853897338990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1049465172316979368) (lf 140746884644924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 148437157003279) (lf 3506553) (lf 1071986468585324638) (lf 148437157003279)) (node (lf 26941055131685) (lf 8265105198911463276568) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443449557) (lf 15839395959) (lf 16443449557) (lf 16443449557)) (node (lf 1859795) (lf 792711603769704462) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 1135014320561684532) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 8486529186987256873000) (lf 106114751783081) (lf 106114751783081)) (node (lf 16980386005) (lf 1062937482116726792) (lf 16980386005) (lf 16980386005)) (node (lf 14020102025499227619388) (lf 972891878654148628) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 53328528793625) (lf 139648446742556) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399019) (lf 9150548940839411433544) (lf 34638710399019) (lf 34638710399019)) (node (lf 7852564517) (lf 999877191997833230) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 936842191987621924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 172037) (lf 3227975) (lf 127557308317756) (lf 172037)) (node (lf 57727112224777) (lf 8264843990133075312664) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 972875935735545876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127590573) (lf 129756868739160) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029715) (lf 13087506460) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707655931444491223180) (lf 7084261378811794538524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076770979996205891734) (lf 666609719791747080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114389) (lf 1062958373240619022) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161576596) (lf 1135023667417153620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93091568025198314593337364) (lf 9297996777246626889772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1576329145255452702) (lf 1062942979674947592) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358985919) (lf 936838893184253984) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 106113677893785) (lf 98967589650476) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977645) (lf 1035945569556414550) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808365639) (lf 1153002877863591956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244303) (lf 999913477492162596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1044949476047650886) (lf 13355786375)) (node (lf 101716168319113) (lf 6641602569237720039448) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 135803646017572) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994799) (lf 1062930885449515022) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015240155279) (lf 8265006121918684200988) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769417) (lf 6051171642093026263048) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023639) (lf 6051252713483388846100) (lf 2023639) (lf 2023639))) (node (node (lf 10805813389) (lf 1135033563021803622) (lf 10805813389) (lf 10805813389)) (node (lf 1564851) (lf 864786793483468846) (lf 1564851) (lf 1564851)) (node (lf 12987084341976450662432) (lf 7969885227341442498568) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70927023808609) (lf 8560081971703559094304) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (node (lf 8523341883) (lf 135799082385416) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498665) (lf 114360216289316) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277089) (lf 8560081977201117233194) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110512261111941) (lf 3260783) (lf 129757271949406) (lf 110512261111941)) (node (lf 1342104577880981547) (lf 7822284261949826400280) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1917122) (lf 1112519961656279088) (lf 1917122) (lf 1917122)) (node (lf 1007733) (lf 738668408241160206) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 1035935127954047016) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688749) (lf 9150359772062875484200) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441666201) (lf 936830095480487944) (lf 119311441666201) (lf 119311441666201)) (node (lf 9187586568371679461560) (lf 8560054943508725055508) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (node (lf 4362543129) (lf 900822187572265018) (lf 4362543129) (lf 4362543129)) (node (lf 17248821409) (lf 8781650052977196253192) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002361) (lf 972891879459455008) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862469153) (lf 135801095684138) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500509225) (lf 96766418976816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244337) (lf 891809487940714544) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8781650074967428808752) (lf 1204359)) (node (lf 15503532199) (lf 15435956326) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 806225706689396750) (lf 1859779) (lf 1859779)) (node (lf 15906726115) (lf 1044943974597197894) (lf 15906726115) (lf 15906726115))) (node (node (lf 11678113926) (lf 3375485) (lf 1153051262549229672) (lf 11678113926)) (node (lf 97318390292645) (lf 9371909843336049639448) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 129756869058648) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8191147080333092323342) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507017) (lf 1144021520219095098) (lf 119307280507017) (lf 119307280507017)) (node (lf 105564995961004) (lf 9150620980841263448104) (lf 105564995961004) (lf 105564995961004)) (node (lf 16913268948) (lf 6493992579054663139336) (lf 16913268948) (lf 16913268948)) (node (lf 141304224719085) (lf 1071971070456479764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625612834976808796184) (lf 136350046027806) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16845856939) (lf 8486529204579442917448) (lf 16845856939) (lf 16845856939)) (node (lf 130307497681061) (lf 1152999579328708622) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260675) (lf 7969786163542802956324) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 999917870841004092) (lf 11074084997)) (node (lf 89464347826474012186542088) (lf 9150287705672744402968) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1646665) (lf 135803645984800) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 129757271392350) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801155093) (lf 13087653934) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 8412471988117571960860) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 792710509358350344) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 1044949472289554446) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671595667) (lf 1117010368419266646) (lf 10671595667) (lf 10671595667)) (node (lf 828761849185206420) (lf 9371810775139363586092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202833862815) (lf 7969786148149640167432) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824383) (lf 9445471644047699640352) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 864779649745649816) (lf 117659287601196) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311917) (lf 1117015860944175200) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407277777095) (lf 87970325954592) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 1153035864823037988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3457381) (lf 8560262136579375169606) (lf 13355901063)) (node (lf 128105521225897) (lf 7822194189957278826520) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 129754385907748) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344877742) (lf 6272613639069771235342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822122132367603810436) (lf 878300893584719896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015105904783) (lf 7084306415907579953182) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297584173128) (lf 7305550239107557474312) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943288) (lf 8191075026037589147668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286285) (lf 139651063988336) (lf 1286285) (lf 1286285)) (node (lf 1564823) (lf 9297996781644673400884) (lf 1564823) (lf 1564823)) (node (lf 15101321377) (lf 972891877848842248) (lf 15101321377) (lf 15101321377)) (node (lf 70927023611969) (lf 891800691847692320) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894275619) (lf 105565599039546) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 114361222889480) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755017) (lf 129753379078180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 1071950177185005610) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900812293645844612) (lf 3441009) (lf 1153049061915361384) (lf 900812293645844612)) (node (lf 129204361732267) (lf 8265042148516679974936) (lf 129204361732267) (lf 129204361732267)) (node (lf 1835217) (lf 135804584968252) (lf 1835217) (lf 1835217)) (node (lf 2023669) (lf 8191093037137563779086) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 1144021519011135528) (lf 14429642887) (lf 14429642887)) (node (lf 35737416605737) (lf 8412526037910170271784) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622493337) (lf 1062930885046861832) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389615675) (lf 7969786154746709934100) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546511) (lf 10201464856) (lf 10671546511) (lf 10671546511)) (node (lf 8120639513) (lf 9371909865326282195008) (lf 8120639513) (lf 8120639513)) (node (lf 141302345375905) (lf 1071986462813962248) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358969537) (lf 1071971071261786144) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229469349) (lf 126457259802696) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268019740704) (lf 13959790643) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 999895883695505456) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375413) (lf 129754183729200) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1071986465498316848) (lf 1597587)) (node (lf 15503581351) (lf 138555109113976) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 114361222938638) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 118761215590488) (lf 16846282987) (lf 16846282987))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 130303739125925) (lf 1026904285441196056) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110882003) (lf 129757271711838) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 9445525677347623534606) (lf 8121131061) (lf 8121131061))) (node (node (lf 119307280490633) (lf 109964249923656) (lf 119307280490633) (lf 119307280490633)) (node (lf 483379) (lf 7822203208151649861676) (lf 483379) (lf 483379)) (node (lf 138553499222172) (lf 8191093033839028895752) (lf 138553499222172) (lf 138553499222172)) (node (lf 1153060609606975724) (lf 8781623037976501747732) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756967207516225560) (lf 98967321215016) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026781) (lf 1117002666804641864) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079461) (lf 792714907673296916) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 972867685371576356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 738671712145571973) (lf 3342681) (lf 129757271015484) (lf 738671712145571973)) (node (lf 92919941079177) (lf 7084306412609045069848) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745223) (lf 1112516662047604768) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897071) (lf 1071984264059142248) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840616371656237074) (lf 13423370312) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026049810471) (lf 7084324429206577840156) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769431) (lf 972854494453497864) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040562678857908) (lf 8560262105793049591822) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10604478610) (lf 1135030264486920288) (lf 10604478610) (lf 10604478610)) (node (lf 466983) (lf 9150593961442522431532) (lf 466983) (lf 466983)) (node (lf 139653010940062) (lf 9445525674049088651272) (lf 139653010940062) (lf 139653010940062)) (node (lf 9445881518900173848766) (lf 1062942981285560352) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453079192) (lf 138550008840236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723570810909) (lf 1117018059967430756) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266394278) (lf 999887087602483232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 9445705833427346587684) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098481635332) (lf 3424615) (lf 9445777909713082318918) (lf 9740061028098481635332)) (node (lf 8560118009301034123428) (lf 7084333434206809341976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 98418102337584) (lf 128107668906121) (lf 128107668906121)) (node (lf 70926084202601) (lf 7969714093854136991758) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957885309060) (lf 107212585173016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010555477762724118670) (lf 864777997390446622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709622509781) (lf 8559928836122088685576) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641238745) (lf 9445453623052120358932) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537312397) (lf 92369177608216) (lf 10537312397) (lf 10537312397)) (node (lf 2023575) (lf 9298023803242437673012) (lf 2023575) (lf 2023575)) (node (lf 141302345490641) (lf 1071971069651173384) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889525345) (lf 1153009474127495200) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 98415821291534) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227529) (lf 891806194103533610) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162411) (lf 1071971071932874794) (lf 3162411) (lf 3162411)))) (node (node (node (lf 94568470126724) (lf 3359091) (lf 1062971572346404952) (lf 94568470126724)) (node (lf 129205167055019) (lf 9298059816646293913624) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916691) (lf 129755661099078) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 6494019603950962294798) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 963877534318641198) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 9371810772940340330536) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709622395033) (lf 6272613635771236352008) (lf 123709622395033) (lf 123709622395033)) (node (lf 16980598971) (lf 8781442893991406600212) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 92369446043676) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 9150620994035402981440) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 720654015100354574) (lf 15772459235) (lf 15772459235)) (node (lf 141304224555201) (lf 8781623044573571514400) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6641602578041397330052) (lf 139651399532616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 118759269433432) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915945) (lf 1153018271026380848) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506485) (lf 9445624775231123537968) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p29077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478e083844100c1478609f91df802e02528eec16b23110b5e16b8360a3b701248ecc03500e5470628d85190dfe1ad48e051d387ae474c0c151d7820e01828eac9f113ca1d3c4f651d38696101a257c6cf095d47461f48304a39f0a74445c1c90511217e445885e8feb20543fa51cd88fa1a528e5c55109221462440c231193919d64408674a393188432c51c78072054c05280dca38b006410151c3803207fa8e0c48d073246fe8da86948f7303a48ba47a38f4201a644a87b880cf220c3d1800180d2000403351bd86ae101a8ddc30923731e8c44187eea2a71b3c8a947bb91061eea8dbc1c9040946d620b862308dd46ce31286230d2946c60248096a35f187c30e8694a35b15b4239408780760a7404351ab8dfe0e628d4c4170d29469631091a4a34f188423751a5853a440a8d1c1c903fd203e44a880ea3430e0c203519f8aee11da8cec29d21e1466e01d81c9053a07fa8ccc55f08ed204e4388812a32f006404b47cf90e21f3a3efc7df11261faa8cad187001e02528c9c7312323155429f518f8d6a1c7a8c6c0490129462e310828aa313029409f518782ba02028c2c6cf0d96150a8c1c6cf0d9614ea8c0c3510d2216fa8bfc799104d45f60e4820288070ff42018360a2f70c9c19280228fe7212c3f951798022021a8bbc61b08dd45d603b8075070e04ba0b8c17102e60d828b9c20f213145c61c38132a2df03c425651198d960f7c88c473d8d961cf219cc6ff0e3d07be191833b067200f40f780a5004545b637a86c30e8e1904393516b864203341be833aa2d3022c03087ab8f56224c3cf51678aae146a8b2c3d90811458e36484fd21094586031912d91061e8a378c6c90de1228e89688a2a1971b24865515f8716432a8aec44f08e1456e1eb8406a2b30614206481b90362074450c8a10e19229645288a2a2af1b241c486eaa2ab06cc2064821912a2082842c6092109454e07a847d095d454602384270116453e41788830f5d453640d881d11411fee44587faa29702dc197480b914a202a8a4c2170b81451e1ab812aa28b1acc1c0832103ee0ce28a1c5930d29445e3648389222d450636486050dd544fe22c8470a27b198c83c513b8d92445a89cc45b08e544de2458694a26b0f8c32b513381a2146241bc6c10d3a42ac36d8801a25a20da3cdc79b10010cbe18e832ea2631b2c37d8738a25f0c841bc86b7067544b6452888484730dd436082388fbb21ec3ee512b903222264458888867b0c8419e423984721b6c894c7dd10f62232893c32106f20cea892c7f9110d448e3cd881aa243159428c511f8d921ab488d83490dd521fe36486b106fe1baa3cec79d10fe19d288ed10b0f85446e2be85c08ff3226c3fc51198e061cf2401c79d10060d0a42dc8a510b5445e35586ea90f321ec43c43f1902e0fc288ac6cb07c61cf439f868d059a0d82889c12500f1444622c8474a21f0c8c36587030d294436190833887271bdc18f8392a217229441b42e58df61cea171c2e306aa0b92884c61b2205441e2b4811b220b056c0e0510383920a1252dca5b0992295a111c1c70445440641287bd90e21ef287fc47d09292aae19183990d020d8219bc321066d2a1636780ed08fa12b22d4c6c90d5a2a122d1c6c915551046366821b0b0616fa09ac5a30cf616a2096c135069604b2206c411068e10325e3cb81178e1d2c5e450fd8d72168287dc77907b21cf287cc133026205660ac90f7807202021fdc40107f60d8287ac4a3085d219641385f10f331e6443250f3855243c601d80829047220c41150ef87020994876c355081143ae01c815f010143a61c286f0a1c31374867c821112a20ea218c413086142be364908587121bc2133c2170b850986130834904cd2a161c486ee896f2a145458a95096e2a6282dc38b0de12aae1c586ee950b2a0c54784b915092a0e25f84c915052a365558a9709722a327f4c21f0afa16fa7dfc6ad0dd114e607a853907ca12b4345873c9ad3025404b807700ea03d41f083872151327622190ce95eb224c3ef421384264222579c2a301051f9e023808a8fc31acc34a4213842638ca3c9c7990fcd1e3e30a846e8427008423790af21c23efc64d8c9d0c32161430d861503a23fa484583550426086439d878f20260a9c18a478f88ea10dc0e190cd05761f7c3f0878f0f261f4441690c5210a113c22e905b1ad20114213822915e618f457a50e7823203523ecc84b0fb143868708e32a1cb1c7434a50e38c2a18ca870c01321bf0aa404150dda15a09b286dc8950fc14366021808ca1af011c86ac2bd0119434e04690ada15a1f82868c031045210f4867c04500c5433615d826ca1971aac37650c98026431e1508082a18b00c4115858d03c9430e12c8076a1830e0c207482b912620aa85fc0630fa622543d050bd86861fdc4528802a177092c03b50b9808e023285bc25300ed032e1f286fb019542d61528632a167224c3d550b182260d82857c28d0026020a856c8950f591f5644187d4909f214442750ab88f6126a065c6cb0a6e1dc439e40c7818e032c01150a98d9a085c1b050a7870606bc09746538d96194c852c21f0b89428e8518bc30bc22c5a851c5c90b9e2c622e6c5c90b9a2e7a850c2170b7d13be277909ca13f17242bd8590a13b03b4256424584ae09141b0509b86ca0e6c1f950998af616c236ac6c10da9) (ReplayFast.packedGroup 6 0x408c6b48f03254a1eb43d787d3225a017c0578fd30c360a8495ac28505120854959c3db05cd4ac681892431c064a847f891f91a82010c9518f9d04524a9c03f828d05423f4c15c81c525621eb43d787d30f2244b40f0809d00be0ca407d80af01aa3c0a958d2431c0647e486c8d40a55f0ae4046529ba5364aa69548ea2a55b05ac54152a99c0646560b59194a537380c8fd8d412062490c9508ff125463e74114929b254e31c46398043249e10f481192a50f5a1ebc3e9912d088e017c815856924ca4aa403f80391e0602bc7e992ab8c3618ca057c1c5051e07840578794a55331cc638903124864a6c9278e0323f6350421b92a31f3a10f48118447205615a493292a50f5a436c14682a11fa6486481985b70c1d493e81892431c064a847f891fb1a82010c9518f9d04524a9c92752a3855200ec03f529b9c0647ec6a0903124864a847f8902f04624a8c22489a4a49f4aa403190230f3e42cc94d924f00fe0a847e952a3a062490c70192a11fe247ec6a0902f046210dc95192a91d46015404290f3012e0a341508f9d056e3f4c0e290c50fa22bd413652a99c0647ec6a092a700864a943d58062a54f40c47019243004a00a403f82a91f394a9620990312486380c9508ff123f6350490e878f20654a8e8fd8464a5430a9c042529f8e36432a94ec6b106fe1bb294dc0112486011c941808aa5331264211529781aa1af406b529582ea4632949c56f0a35108e2d68422a5231864947c6170d29483e369920ea51b035406b86bd22194a2e35d833ca51305bc09f5287839e1692942c1ff0406167c19d528382c204fa940c71b0c6949fe21382b70b56195a93ec7f3060549ee24c8424a433071490c50e588de146c30c90e4a4f31a5430c846e85170b6414552778942120a93ad21d24e71eac02f5271814e120a901c01d0405037e901833a81b3037c00880d8a4df186c14d8284a4c7167c2cb9262a4db05ac04d526b8c5211ba934c85d10961642933c71d23cb1c548f28694a4cb16642c992638a36146438a9136a16b185485a5261a166493a92fc7930f7d497614d82590629496e0048426a4b3090c03952578e3618c292ac6fb0e81494e1ef87030e81450e2cc9142a4a315f42df524f857242e2926c2c121b1492e02a9249858e025a923c09500a20d82922c47d0959490e0ae8e02a4830b1c88450b1824642c291fc82b103d48f62cd8632a47714b491cc847106148de415879e854700ec151807ea46b013c03a47318e6214ea919c0ef01e6008a918d0b3011548be0b6814307322054345922d8cf2146c28e85690929437686e8090a457071413652298d1e169a913c5b70859489615b808ca447013c01152218f3e20ac212521fa40201ca90ec04321a9486e12c8318a4330b0413652178b72195a906c5ad084d481621391f58c8e21cc41951dd806e092c03951d9856e0a128e0c3f9240946ae08c91d8a2e70b4c04b513f848a0c62855c04301151e36169809883af03040eb878ca137015404d509984a601e26b4c5b70861090e121825506c12a0e02a8094915742cc046489b809e104c90648998646470244ac0491ad120de25c88369127117c8fa48838ae244fa43dc6c522e521c62698a8290d31b1484c45b18d8a16c224dc6c709351b6636390aa8d831b0436c46dd8d821b7236bc6c10dad1b6e36086da893b1b1c24e47298d861ca2395c6c30e551c9e36187268b9b172c2e6432d863a0cb2198c31d066121461e3909a903b05348ee4815864646aa3e2c81d0f891fa640a87e88f8320543e047b5902a1ed23c8c8950f211f4e44a87d29073214441c47c790a21f1a42bc87b10ad19d644d867490ab226c44c484b91362152420c84b115520f6438883c8f2b220c3ca482f910620ba3c6c8930f19201e4498868900b224c4204343900e0d0a3cbc805068500363cb800c8f231e4400647958f2a00323c6c78d0019457e364915ea30315cc89c50858d9242128b6c3d122d945263669148a2df12048b742e58d960b928a0c3892281447e2fb911ea2371b3488d50fb8d9643ea29cc6cb0a71416e364905a9f7f1b247df50e98d9243a27f4c6cd1fd1099e3668266886b104c21a442d882610b239cc6cb0e711d0636587408e771b2c39d439986460e62241c41509051bbe36486ee8dd71b2437546e98d921ba239fc6cb0e7d1bb636486ec86770c8419d45c18d9a1702852c6cd2149171636685c48b7b1b342de50a18d9a42822dfc6cd0b7d170e36685c28867104c219442f882610ba2c3c4170b0d074619281d089df1b3c277509d8d9e4272255c6cf095512ce36784b2895b1b3c25644b18d9e12c2343c68723012a162728a84a2130a7c88445a98c0a16a290ac2c702d60262909c6490a5e21be437884790e2211a908c8210f41483e3918bc8a41b00dc0e48022a4170b2c1b04873909621ca904c7230c91481e1698656a3fb04648fe520587fe4802901c03d04054806025804d06c147f68fe80d6a3ff009c0828060a3fb005c03951fb82ba47e60198080a3ef01843d4c8150f5147d6092807d84b201ee03d800f00f9478e2b58476841301148f142018412004c10042db80a60b6c04b51f382ee0d8212dc25b06c120261a1881d101147c616c91c8a3df0e0420351ed8c2618442be85c4a3d708248db82b0a3d305ec8f051e7846200028f2c41508dd)) (q (ReplayFast.packedGroup 6 0x131454784cf1529131626a84d1175912f625e84c3098a2a629cdc04701214e66224843b1a992c064d28b1713f1179e2f38b00a6331a7c98c5397911221da58bc5eb0baa2e722f6c5d30bd217b458b5395887638429c9c6cd0d9619529c8c04300c54e3e02b8430975300f406a4ba7860a13cc85c44b7896e21c45d2cba5098212ec5d44ba5974e132c5d64871899a21c42638ba4a40317e488d45e7a402179c2f685df1625179e9008b190bce2efa900c5e90bde178c5884b9fa40201e2580cb01271e2e642f28b9ea71f17842f58b9a96032c1458385dd16014e360b0853ca1eb015487a538b809e10ba9c4c047084d4e1e07980e900e91ee603a80770f7208549795385893213629c1c03326094e060a1930d027d4dfe0088080a6fb054409f537b89324de60238424a4b342c492c53778c360a229bac45108e54dce08c803507f20ffc9469201014649629b8c16b012948be917813ea6df0114212536d801e005c0ab846f028604fc03f851b07ba4dae13c881489e3115403c84f1085d4da621e8d56a6cf087c2df50fb8df614cc87d5365804645ec10c8360a6c711f427284ae8dfb1bf42375361871613c4099535f8b9621a29aec00f0032081a137c2bb04dd4d6e22b804f1ad14d660ae8518a6af15b423b53558366102a9a9c055012d4d46027842f09d601d29a7c74b079a0fd2342c6770d0a12529a6c6b722d54d2e30a8634a6931bec39e53478be21e64419534587ca1d029a1c48320454d062b38d40a67f144c042533d82ae0212579c03b15e54cee29e853b07ca1cea99cc7dd0ff94c469889188a657050c28e930d87ba2052985c175037d4b6e0a885188fb7427c42587daa5271b5c89583f2a51f00e40af807ea463009c9215221891640ce2479290a063054c8c4412782ba4a8208ac127022a0d82816d2310f3d05360a6816f231140ae364860ca04718e431986fd251d3f4e12682a506353e761a388149eb305d404a4f038e364a4a751c68f0c4d380e202831a9a831c6c28b4791838a0792326c1750f1913ce85987ea8867058c04740b1802e01e2057ce03015e350401980b083ab4b6c23740af9c0610cc0a390f703aa02bc209930b08de10cc0a38011027e4c340a140b18866051c04040af815e3d642198f0303aa051c9858011027e05ec81681791c0600ec0a19023087a011407f802b248648843d0902b010a02c4150903081633e742198f03028e3f4c1cc8815038a19e428e851b0f220cf427984f70162299a0ead32b1d46010c0578f59005610cc0a38e031e0603fc99c9023082619349858011001e00ec09f81431f3a05841ee9033086e111c81590f5205a060c95f834b01d21ebc19b912d00be25940ea80b10f2140ce0578f5901fe010c01591688c9b104c02180af1eb200ac3d087ad2596018495f902b086e40b42a890f5094614ec00b9033085a19342375339886602bc7ac80ff1d46010c0158147087a01843cf90b32156058409f801126154c9e0bd91888c431aec993428b8c420a2a99bc3990e0a11ba99ac441244105fe0bf8094a6671894237533188aa01d2997c4a5085d4cb622f807aa65743ac70144339c0643ac21951cb82be472a994c7b5257d4c9e0fd910ca64b0af4047532384a60812990c04f08622254217531f809e104c22a90f4a63b002c13644339c0610cc98dc03326114c661b586d6a62f0b0485c53158b0210d2219ce0326160054008843302ae04fc0a1846f261b05e4382839922ee40c2639cc7301794b4e28d85190d6a1bf434a502f88a635a2639c00700c131c6209845321e91c0e38183df0e7510ce6a0930b0022003c00a8ea325a6408c7018043015e3d6478180ff005e31c46398157027e050c0b083dd21561ebc3d8912d0f9e4b2c0308199205610dc224854521ea40bc28c851b0306122c24786ff094a1a542da8432a5a7010c0578f591e0600bc701843d24861e7c0ab90b3261a04fa819d0330086023485582c102c23f4c0a2853d0a860e5c969531383064c461ee8142a61f0b048699218a61b0584855530b9c064c260ab8080a60f05ec8c65305854e020a981c5e509b94c0616090dca5ff0a6404152fd808a009c221920d246e490a97dc64725f321cc3d947b98f7201d297ac0492416090c97a52f78aa2145a97ac11d23b5096e07a84b0848f091c12d52f38252045c1b0525d858e4972978c59f25214b9602492e525cd482e04a920b012d4bbe1be833aa5db123494852eb83920a7c10152e9823e1182973c04923b90b5e16a82d6a5cb025404b811d021e482e1f0920aa5c700dc02490baa5c3120425752df82aa4b760528142a4430824022849924414b6e0a18705073107c60f88022a5b301440298360a3e705e48f952d7828605e440a52d587be1c0c1cc52d3872a156c39d52d180320812967c12102220d82966d0ad011d4b2e22391d6a593104c3c752c782c6152495f8199258b1f3c3d852c38f3e42cc95f52bd890e4af2960c05906c14afe0b1808aa57b040405e52bb814a00d4248811f01ad4ae624f8482a56f072414b8202a5630b0404752a98e3a124c28e52a7839e161a938d2710d294a961178c9ca537041c927c04300c1490e07f8060815f02bc9544ff1842a0b82057d2431c0640c48fc92a325424a6c1308f9d1fe2350411492a70112493c02192b1086e10f400780130072) (ReplayFast.packedGroup 6 0x4422a3bc25300f50a0638282810c4d51d635d85a0a26b44d432a5439806e50e2a39c16d07f206f2a38c57d0bf64282a37c5570a3151b607d80c0801b1ef4006546b82aa4622a34c0070f9601a405e48998aa62262a33c549093214b2a32c55308ed518e08c91dca17700dc85d53b787c20b82707c03704a607242cd82029a97352c7075351824a1182961c03523f946a6080819888f315cc23c4d4b82ae352a756c033009e11449a893b69a973ab48fc8d4aa06b0a8403f4f5f8faa1f8a756cead1ebe4d5c81a49a78b1a269a756cead1c1d41262518453244d411e02a902ea07b125c26d502980864afa7fdc46f1fb310548d44fa580864b0c9654f0b890e25b2756d03528c23ab47858fa520793c2e021802b25963c2c3cf904721660a84153808d1fb20ae47fd4fa5a8c23ab40ab9463208e3c2c81492a3054e3e948248ffaa8c710dc596546182ae02040428011002a04fc0a1846f02f209e40ea51c7a51e057c01c80a52062471c0a180d70a3a1adc1ee881506fa0a74886545f82a64c9aa2ec6570cb60f9430f85370e794fc630d8284a6f342fc031526185320212921c43d26f140a61468e0f1e1700ac021903520523d7c93093f121561ebc8969243251e3c2a9f8c16102ae4fc2930d035086e111c596903ca09300ac114804300c61e84823879f2166487482486150fa642fc7ec8e0f054218cc2c481e50386489414250bf8f3e410e85992aea0530564785802f02ba2c1c8fd8081051a352c01d80431f4a411c09382a11ff63f6411481c5217e410c8d68437089e018c81492610f3d42fe1148449217e4312a2dc47d095551660249172a8af0714980545588ba11d2a29c4e709615146275909ca89f09d49a7c3db10294496a2091252631206e37a881b269d1c3635086f70e19034635e80d125dd5136108863f10d1512e1db870ca8930dd436b544789220ceaa22c4910a2d202e2b984768213038c084439390160e4a949c36d0bd61a7c3b39292a8871a642f586d687eb0dc434c83a10dee206c1fa54418d3e0cb2a1fc379287b1adc886543b8efa0e1486552c18d3e4b02a1cc24b040550de35586e8a86b0f8c39f48a18f362282a19c24d06351c3e387885590aa221a966d2cd243150c638a93caa85f155c0dd47298df21ca2a16c6bd21fd50ae2278d68a84b1ac4a12542987ae102aa13c37f067550961bf86eea8470dfc358910ca8430a9431a541f838a0782893c6bd01a6449aa0ec413082a4e82a0dc8c500451dbe3b790caa70f0e143bb91648f730f8403a8077270e1ee408e821506c1506603b9387048d505e86b8047229e4832a0ac45b271921be325886f0a55504e842905b00e55046047940f89e60c128e8c29523a150360ab807ea817071486644e389c643faa04c105281109c60e28270a813112c0005407a43a0af4a0154058076461aa01c4f3060550060bc80a503a94ffe01d8080a1eb104c87a51f58b5a0aec8fa53fd900e191a9fdc055150610bc0b084970a594fe61be8336a7cf4f9c04653f7894614ea9fac04f00ed4fce023920ca7e345e409f53ef88da008a9f6c2d326a54f1e14c93c6a7d70f741b0411f823e01ea9f4c50120b5484e3919212a38b003c8e253e78f6621cc32453e5803210442184645906621cc32252a580524a928fad1f527814f8e01b92b6a7c3191c3f4c7e910e94f7e22893dd809e10c29edc57d0b794f6691b8064a7af00cc04153d5808a110c64e9237241905a60548169027d4f4e1bd8336a7a301546b453cf847e071c0ff53cd84960c6a9e5c59f0b2e1a52909c095012e058415b9212a793058c59252ff80664bfa445c29f111549fe02390b3105649fc04653c7858e020c0078096a6534dec0239329106948ee2208045093248ec212538d8ab211ca9a8c45b00664d449ba408b905642cc02393790116125c9c653c58aca4f0e2268472a783011421353bf8aa611ca9dec3ef0a9a06829ddc1c9050506fe04a81bf00a2014c20144df89be12b29dcc59b0c714ede03a842f01da45d29dac0ab09054ece0ba8a82a76315546a046d981ca1b62960c36b0d812b3602b92c094cb2b3453251b7a36e3dd29d7c3e502894eb60ab8518a75703a429e51b78a9641ba36dc23322521b6a5adc2b1236e0ad2566c3ed07d63d42532cf5d07de3fda05acacd14ca02d45ad53a9a0d2111c6ae4b5b81662d6a532ca6514554e9e209846e94530cac5144a6594ca02e453753a580aa10ba9d1c38308154e8607684aea73f011493d539d9096221a8afc00f25a1451e1c19147081540b60a1813f175b0f741cc4b93803a08125c7d2d100e52e361ce89ce959b28ac56480b715992cb62b28472962f130c5024b0782ba021255fc50122bd2af629b83e50e7d033e73d858d1d8d032606780c900450ed61da83bb07522d5255dcabd073e2aec1cd8abe873f2af41cf83a5164d2c0e58b8b070ba22c0a592c043205a018a55ecabd164a0ec45964b2f98560cac6254b299e12121c81c4a9995322cd4594839b165d2a6654c8b2d074e2c9a54cc3a107662c9254ac43d20952a3e82c843d1ac929f66ad844720cd039e07580e7004529de2d0829f0b491356115832b03d1134602180471975133e0788022898b0a546eb40ef81de008a25ec4bd098a133c53b84bf14f9133e26384c11725131625e8b8d14ea134c5c744bd897a))) (q (q (ReplayFast.packedGroup 6 0x545e2b3850caa2b15a4248851ea95b0544a56551384624f52829d05320e954461958b2aaa1f47cc84d550d8a960fbc0cf50538876414aa85c21f0b8554264518726aa0f0de41b050b7806e42da53eca7d088a11246ab550580aa10c4a81d353043e225209ec13d2a0604f48c38e24aa07003c9b855018d9e1b2c2a054ff83e60362a7ec3850c1953ee3b982e4a9f305ac9be54f581a20cec35b851ea9e745bc21a549b806e048ca4d519187aa102209ec13d29be389480391911ee953be1f58f78a32346446ae94ef20de41a42a4810729e63c54a7a8fb3045200043d287cf015e0fa40cf94f782c251aaa7ac02b20d24cd482894f31e2a104c0af8087280153ce01590690a92121c057810707d2052425287cb0f9a01a48968c72a9df53bc6ae54f1a19a1f7ca7154efa9da3ecca778229005603fc00087a100d21f4c0578295065605240f0800b017553be8e38f14a9db00ec984545f829202f29e8c10701fe3c3a8c8cd5d1eea4f44834810723223ecc11480010f42436c0bd8157298e04fc008801700fe026c14682b704ea48ac7ee51919aba3dd49e89069020e05eca2f8f15025a055ca6380af010e4b541f481492322103451553d19aba3dd42a891cb1e2a03fc9e88fb3045200043cf882b02f614f424b84a326de41429e8c17b27a1129608084a4a9d70f6439f45878396161aa74c3e929c5539e38c8516a9cb16dc21a517d80760a748be54e385760a4418246e18dc2183296ec15325b949a62bd92690b6153862298430975304745d45099806e117c84c54dfa6363892a6ec35706b60b82a6dc68f0b4153660548022a9af0c841928204a9ab07cc9e954d386420c9433f86910b420812051c035021e028c06b424f849e08fc1b054d185b2025aa67c0e906c12ea61998ba885af008c05182d6a99b0f6c17054c5838608128efc01d03fd04f6648813c850705ec8ef8144827b323409e8283276d2c0e54a8b031a994f462a88157298e14fc04392d4a76f414421e8d5c8187002c06151c78922471a8dbd4c50ace1c4c38c9137275921be0e391f2900f03a4054813e8f730fbc2a5819c8c4b055c28e44a582920682111c5b9044504f63dc82831c4a04f402a8c71275104f621b8055086216d42d5842f092e4f4420993a9094a1284437813d1f66015421b842f0942401c21885ab082602bc14a90071eea02bc1f4906f20f24edc83d840d08de44f43918625100e4d145c2486fa75241e47ee9007057641bc83c93b720f644f48db872310dd201e04d82b7100d532e6af844720d553263918b84a76f055c9db54c782ae0502a62c157239f159c28d413d853a00ec0e4813d05ae0944101859d0d2a18948e7413d80aa104c14e803b039204f401151cf853a00ec0e491cf04a20e5c101859d0d294ede2b392d308dd225654193b726a51ee644a94c4850710dc3dc8e24827b426c09e8282a98b10dc9ca87b927334e64827843d1ab54e569ca8e228f730124019918d0f7246c244ac43700aa10bc2188e25112a53148394807860a191c40387eaa98b11246ae54c387da0672a60c049006e45eaa5fc04900aa119a0fec2cf01320f5c18b41f183fa07c2a5ec201225e0c6a901c011240552ee852844f0b7d52e6a51814301564a420bfc05102fd52de04d8017028952d62098465117d52ce029920aa9631b3436794af80aa10d2a56c16b028148b60b5881d02a204fc0a08017015605cc1cc8815245905ce1678173013552ae077807aa953186c14d8632a64303bc9a982cf05962a0c2098049006a51348ed917b023a4bd4a4790a98d9a10d2077d353059e2a0ca2c804904b20954077806f086210bc34380f5215103be12a825926a60b3c1658a8308265164024917b2642523c21a86cd082203ba974c049006a476c974807689bf11f426f52d7814a4b5c8c454a7808a5222a52c61b058e0a1a861c049006a430aa51c3270646050aa50c09502ee482aa4fc815028552760bd8094a3c305440b591e0a937093c03954998ae211c2a00d46b02aa5002a4bc17903a9525636984dca927128434a549182ea0262923c053012d443635d910c8d1319e434485a482e305c4923548f8d9e03d41b0502b8d9a40aaa46c61b0512222c943548b8b5a197c3918bc481df0124121806f01dd513608791daa897197c3918a1ca88703a409754418092492240dc74b1035135601684d4912b00cc44a52cd8d42512a949c2fd25250fd616092cc876b1d741fa439f876a0e7a95ec02f25794b2e01592ca89e30a94278536988ba430a892c36b22494d563ac9442952b111c54a4b0388724da22f6c5ed160521c607d8870a47b0de49aa4e0f854a48f22c2c29f1c1d0a062c28280a79f1724a26536186d65102394c037279d0f3e1e78728a54f03b49b0487b8b9e21ea445c61b11152afe3bd8abe8c47188c953536381da4d8a8b7c6cf22dd45063569140944728844f8875d1445037e06f8200a91310ec9065487809e114485d5485889e11d285ac2c102c64b32278c259006e166c10090b50406071c0e586390e36521400c84f0a90b115c22f85c5253a1832278c0790c1e184c1c585c509e2432a95dc1552575520e07481828ac3158423b548188a211d2a3fc1510a3506ae0d5937ca8fb0f541735451806e094c2cd847100f2184c2a9856b28a20e2c33e86eca8f7186c31a5479856e) (ReplayFast.packedGroup 6 0x4b9c97993fa8f832fa40ffc03703fd03be077946525d109566ef82931c0103be8ba938300925164a55921308ea10dc6f5945900924e0c8ba94ab242611d423b916308b615148d880ef04ce095404a8161056e510408b87c11822303ca504deba882045c9c18deb086e11d48674deba2ea012404a816123620b2c15b9441022e0a349c194592956484c23b847508b60c6c2a2845121d2170c6f587c18f8238547158e351c7616b4369865f17851f0692e884910e64b941498db31b3a378c6ef832b02921f02909cdbb1c4e388c7108e290a96197c90954aba882045c9c191e3219d4ba6a2081172706433a972cd4b1c12197c9044deb9bd60a4c7065175a882045c9c19455219f37845a1c293015d2bae1258dce82ff1c6c2054117822e05fc5758b4184964a32575c17f23620b2ca2c8117264251542e1938323b6513408e90c3251a4e0ca268e1b006a4c8415281ff25ca1b245fa85ad16862bac2f58b40a18701246038c09241505fe08b94412b1646c49c1817f2642430c97484612b05430e9c18259107f513441f4e1ba3620b3ca2c8c11181e4bd241fd1b1059e2ff45fc92f482ff4c8421b90c32729045e08b843708ea045c9c1817f23620b2c167883f296256345fc92f2907f10dc9c19579272905fe08b84370092516441f817f236245d416580152af611bc82586170b7e10c241fc117086e0124a2c91b1012a0b2cabd904b29564e9421880e92b09045ea2c811723624634a2a8475056e0b1c16582cf02c211442e1812908ee151423a845b08a24e0c8f194650e7e20fc7188dd91b8a36b471c8e1b1c7e040424384990062163426c90cf083920fe41f8dd51b9a376ca458dd2907f20fc6ce8da72456497442387e4907f56049158de31bbe37946f3858d107d560601887e30fca208c423925d1c5638d4a5ec4870b1a107292ec52f0e4638cc6e394671c3904a623a845b2b0e463208bd38300924974973803704960a940ff93fb022e04a45fe920aa7f7559c15292e308c252f49a9525da70651649fd82c72496497414d926f0822388c7138e110b5a26e29fdd383009236ec6d18de117fa2fe46e781c523620254a5082b702c205ec12a922b1c421f8c3f28823108e4fec70f95810252163403d845f1c454fee01784870a92519c20e8e110b1a4fec22b8e22ab0300bc9c194591c4e36ec0b080af0656079c3ec958f104e152cac0841cab1f1f443ec8805104e14bc20e87232b0312149a08e28907f00bc24384992b0210723e0c02f0202121c24c8549018a13643e0883eab1b1154a555589a7f201eaabec6350c72185c2d2528da31a46c416780a508ee0b1c94680e9023a0554abe528d806a476c12a830b251a562428880daab0f4b9c12582a501d255dc18d554f8e2a1c743168ffa995332a46558360988331046218360a97b092cac394bd006e4b9c165846129622a0c074954eab1712449865589a21a50f431c5587854a00dc0ff92e7059e0b2c974944d023a166c81583608f0f159c38d8786ab0b12b434785beab070c2c4da5581903e20ac211557b84b2012403b801500f6430cabd8094aaff14d4256557d8092050ca5183990d02482aabdc0e9025e0e0c1c5831b0c2618ac237557984b2552403d945905960b3c8f692f30dc6140427d86912746429418d860f0c5e145aabbc383025d55d624680a701ad55ce20880deaae3010c918552f8496471410091dd065254ba241c48b090508f6124823d06c144862489120aadf05848b4556d867a26baab5c04f08a210ba89cc565227155a61ad8349025d559e15294bcaacb02ac24a5365a6ca08741b04a73820a121c53954bd849a166ca5e93b8aab70c4c1a4955aaac74e9c2334b3f899a132c59f55618c7218cc871831b062a185ca1d955fa14a1832aaec5530115556e1a382e8a4e34aa428e871524e151be3e981e0a6e70d7417451c182b651ba827c11923824dca5c8c035209d2dc65c8876116e155662a98518aaaf1624a54555588ae10baaa9c7230a5555461c58501025d553e0ff831506360f541fd93a2aa9b0f6432c411f88be047aaa3c3dd03050b361669546aa97116c85d55498d9a1b2430852e9a6424ba21afc35f069a04ba0ffc321064a07fa9fac45127e9551e1688360aa6f01441eb9536aa8b0b1c14b8314aa8742e431f9388aa83091418a553f845e1e42a9ec47508ee15942335537a05654daa9dc3fb063154e622c938ca61b51ac96f930d2a4154de10295078642541aa9ac7a9249d472616491c88447014c11155338ef64a723abc72123aa1d443ab8a0ca6a311246b0530b80e64d4403b505790564f020b8d491059e15740ba95011eb2014c0b846db86ea1b6a0b8c11502e20ffc9854d51a0ae3544222843b1a9d354682b8d630872354282bc449088e10f482b55318d764bba9f1c24b27c554be07d80c4a38347048ee552d8ada146a8b4c04322d154ae365865aa3fb4be4904504f82b647f223cc45908f1412e82784450876412a827d0670872413a399c6af09f6168a372c5b70dca4e3c3998244aa531ebc417937aaa4f115c9fa510582324412372c5b71ad218449c780590dca0d84399c2d10e66196a2bec6130c2215f42d355258a2e44de2479136a88b1594a2255238ad611c2a90c1550a39547e2a98516aa3b0e3496f532782aa4c9aa8dd0830b1a3eeaa8cc1510281)) (q (ReplayFast.packedGroup 6 0xa0c02994cd01314b5e0b7937c977305ec29f4b89a8ca3ec23ffd54f0a351f1e024809a865f086c2c185c085af072416b414b865e052c3e387fe9597140494e4ac7870a1ab43c086ec95770da405b8330873f2aec1cf8acb158e0e745644acb875e0e8c5654b7ba5ae2e245bd875517714b8e1ee813e97131d4c3b58b88a5af1d9c3b2874d16f903ae07480eb0129464e3a289eea2a71d5c50847318e62454c8c952d1812e0f8404a5299806e4b4403c528d8e364d2a92fc1570ad2461c042851b28e6004414c949ea4bb159423b525b8d5e1bb2920c9a913460bd44ce522387b248861e98706a4270154218411b82b6046c24880d8a3ef42b491551db84524632873c03521cd46c6152824d0b3608028c6c04326f1184622985b70c2145d600490c4a1c308bc1158bd4a19b0b0462c4325864a0c842cd932298bb03bc09e4c1ba19a0aec3efc7df06052b3e56782bb057a306a613c7410f0513ce27982fe959f309c15c8c5c94e3010c957418f864a0c8c9bb418b87d222f20c3c18b031e061c567418b94e2062c51550cf86460c84861c9cf13ae0e9c4f7503d8faa0782811c1c502e700b40b94fc7806637aa751c16106460c9c0a241ff854a07fa70dc32506460a6c9bb41ff849607fa6f5c325064e104c9114bfb82ae528a5fbc0d706fa03725f5d0230e3a18e22ccc59924f12ec6189834906aa102a535c4ad147b1a2c75148338b56176481e8434817b4c7405e480f8a36137c28e47998b0216fa04fc4a10905003600690eb013e2fd2133c26727b610441014645852648aa116c5ad294e197c3918644813f027c0068039260a4f1c1168fdc813f027c1168e2524823782116c22d21d60032116c269045a00322c5c24d0b365582006c58b02fe1e642c58fb3192200323cccaf30b1703bc6dd8cbd1b46162c97e8e228b17027c20f863b0b1638923cbd1f71051120e05584828ceb1c8c54045f386fa53d22d7c17b0135163e2a8849f2675162e12682a50b364ee410086330d6e44bc19d861706260dfcaaf448982f614f204fcdcf17fa027a20dc29319690f162b3871b0a2e488431843918e3618e21c7c25b14d509c624c939f0e46079e41888470a55027e04f800d801a02860bf8f74801b05fc05790eb071e01149e38031191632346478f151fba03fc0a4832b038a0a4c5f5800d20e602740ab80a10286079c1c687d115ea09c21c7c0ef06c735740bfc2a72679027e04f817f17e90afe21e858d0b5a08bc9a394a682ff38946dd843d0062107c077817f08ca388c2c685ad045e529c5f5883301f6041c3cc8e1f0be217cc248865f0da2545c714417f82fe08b60aa92d728d60554993930d02c2146c71084910a8a48ec70f409f97ea38946dd80af008a10f401883c5038a0a4c6d18bf717f62fe407f814906562fac711800d0142079c3e887d715ea20ac3de827124564f04062838d071e0e4415f85af0912027a050c32b0062163c2c5841b0142497c06240a186560a4c138922b071a0e3c1c882bf013d003600680ba813f03bc04e80a1013e051433a817702f21e5c1228363045a0cdc0958a3c878b02bc022843d1b4637840a4832b17620a6c30d838d0c6a1c2438d92311c521e841f6880f07892fd60778cbc97df26bc9fc896084af00a45f7417f858e2ec414d861b062e0f4c18a863504ae05fa5f7c22f27a92fb6984815700220054a4b813e97d7110c022822f27b24832119c37504652fa635b833c90db191c435886d21b620bc92d826c976f1c8c2a384990a612ec614d94a4975f0cac5b24aeb88220744575843496831b4c5db4423887e108a585c65f0c8d284e21f9298907f4f8491547c18bc20782211c49928ce48e421141a38d161c7a05dc02d02920cac05d41738656079a077c1730346092c01a80ef107e2bcca698c0d0f8120fe0d18af303464b8c22e8bae8f8305cc02491db289a047490541a382e643aca2c8b0b02e64c84a2c8049006a2ebc9b491b10596170c07781351bae38645098e3c82e7068c57981731681068ea2c80ef0f823f1c0b9c83f0346012441f817301de2fa497391b10596302c60690b0907f4c6c5d891b1059651548c680ef009251645f492e70496521caa580e90b86510c1c58e191c5e38f42d693071c6e12c424c883e97d31f040778dd697631f040778baf15e63eca5d7c0ef1c49068e019804927ae47e48d8918d0616068c0394a138b5a163450947c1a6361f025a0d459161703bc72147c181de38946d591e3227239147179357090e46c416782cb006203bc6e194550202153471e87c10b1a1b4c870841c95d71a3c2564a919522385c2228e12952310ec21c8e2c8f8303bc6058c0d1c7a111421d8e2f1c324bccac640ef81de05ac8c64243858e49ba094cbef17da0d8208bc723176903be0778129168246c4165945901de4c8409494550b8611d422d8243059e012404a8117051a4e0c8ed944d0f82047470d92f52186523c3648c0117ea16b441f849928ca301241fcb0b175e17ac5d8412984864e0c5758128848703bc0e9928d25d104a69c1883f01df03bc024809523620b3c1658117051a4e0ca2c8deb28aa11dc094847508b637546cd8dd91b622fac5f484511ba2170c6e681010b5a4c1c0bb94a11ba6514c121849906360e0c5484deb81de4e0c57580ef23620b3c1658117051a4e0c3e08dcf17fa) (ReplayFast.packedGroup 6 0x4b1ca348c52a06310e49944ff9887a55727fac02b26693e4e0b194569d1f37bc015805b28ca075c7478fef1f264cd47fa91111fe53a3e6f7946503ae00aca308e8f02c645a408393c51fe53f2e965955d0f3d3e4e69983391ff23e4c1508fca9f273fe41548f93226a0a342c69030a26b1f643d392a49ff3110c94694a7226a18547fc528d906a1ea495290f31f2544d629094a727823fe42d5928d2696195489a93489ff7186c14f888b0c6618d42cf86ff1ff54bce3748fbf0d5618c287ec163264941160f990448213131c084488fa1fa1a3c24a484f8d36177436b454f911e213c2a743d18c821d341e886d711461caa971c7010e71047e129811e89af12642a384d6a5c30854173523f8e6a0f8429f50f79506025402884b08e1f19e434590f709291a7e34f870f263107a6014805e83c707a400281e2a3ef15c49e151f583ba01928d4c41308cd3ffe2f08ffea31714d412d5031805254fa589d0311f092c462ea8b12961f2c3c8c58b110b962c528c5c5e50bb22eea587c5eb0ba2177458750318b1a3cd280ec5ff229122a631e88a8885745bc011842b01ee12c2809c77f08ed22a6393866b10f222a2805c21b0b0607427ffc1dd17113e6e2108d549eab0d541a3825c9e030ae4957828f23ed37fe33091f482fb054c81892dd02fa021c99b4d3fa8d64b7c0aa80a92a8d11e623c8f0121d637fa545c3d708112a265448a430bd62a2a23cd18b1a7e402c23c8447087a404c9e28ffe9d3f48fc20e4479a01637fc8c58d3f1f36407474f810501fe404c23c8f549d3f4b848c58d3f23523a7c0179168a5c337fc92ac15702c2479e9bf813ea35351846ff519388724dea8c5d31b1bfd456e24792f6a25701ec03b804d25e5408616e809a9f374084879912b045e3e6a895d12b21d63c04015844902ae02140408011051a16346a5832b03d21f644139021083a0a8409f84852655453688c918aa2573e6c8799020a1eb217c43b470d8ec20e841f9914d0e1941161bd943ca0834a741bf9446a07f0c841bd8360a0730f5c0d68182a06f0f8c92a4b55877a0eac5aa502781fe517a7fbc3f322564c625abc39d076e0ebc5ab4fd5845208c45c44b878e422e1a120c1850019088e1208222834b06948ad4fa9843e52ea1dac3c707692e9600d936c90e321c45d24fa38aae4d627aec28f28153c26052931095771aa455d4325806e0c92754c15b2a29382e02a94e09a93003c9844c9d854a4ee2639c37526a92e5607a8fa881e303c49704b2988ba5142239c02718e50ce60578b2908e6113422c8c9d06723fdc5b8c0ef2a792996380846e8ae72dc45ca4339815e2ca419c911120810ce66a482eb165202bc2b985711a96103453283389a9311dc0574c9d965202bc7548473086e116422d844d20823524813802b1e123d747058ff704624f2464e81d70f3e15640454e0b9d522ca4057847308b635247848f5d1c1600ac22c9041086e2bcc7d1822f2792075c7e0c55908ed11ce0578473165215940574fb988824e7a7d8c43f282d2ca681c80af1652111c2228d4928aa4102594ce0b2636352459494611d512ca60158f091eba2ca47fb9039015e010c94d879f21663ec486a9027208a104c95791a71fa93ec6415955d26f6075a784d357015d2ca60578fc120723c246a48447005602bc08390371d52493c70587a115e643ac7dc88211f462ca47d8841ca06f51847054f09815e52047848d492636382a784d027015e3c24a3281d6a04b03fc9a34f09a07248dc78490eb1c153ee67dc8fc1a6ae3d727dcd485204e2bcc7d1802928ca075c99a911120713ec62c690409f4315cc9e14f5b889a43d2783c04f216d3a9622f94769c0f43cc62e4599805208a403145938b261662372c4530dc907f68b9805105a607f4aa041d783ae02ba60dc661183535161f78d4a98ef48743d58c758892479a0ebc1d71d4a518470343398cca27aa0ebc1d71a8a4c6c70341d79f7240940238339206e10e47d88f5b0056041c8eb91690f421e7c0b08069104251ac78384871c0e10740ab903f027e4a8c04e81d71f410ce62b28339275a381a19cc48f0aca31dc63a8fc108de007c00a84171c0e055c8db807f0a36050caa783389f83122c2478c7718ea4a4481f4fb99f72055c7034fb99f723f040a14fb99f72104c237870507324b8c7e0c0112612381a7dcc41322ee40fa054c057015210bc07a813e89bf10b49c784de9f6305442b6851b1c0e02040428011027e050c0b68815054240fa7d4c53509bd3cce17e899a9dcf0f8c39d4bcb8022005c03b4bc78032004c03b4b87970e2f1c5e59192970f1d343aa8747170d3756347909c97971d9c3a8875d17952d161a9869309592cce5998b450e962d1a690ce3d0b1a375a62ad403011913ce15c84f3255d314e2a491a897132e2477390eb1ba92e266ea8b89263634825c4cb89086e37547d88c5518a610f42238fa91f7239e620981570aca027c237936d25a616042184b89805e4c847998dd517123f040ab91f91a4203fc9918e79268f058c8b45323a8c2375291bc441008a4e7c91b91fea6433ec46ea918702ba2c1c008801526fa11bc0a1952d02da4daa98ec1550a314c1e327821f0f31473e38d91cea5eb4434318411ba20e056c08d943f2a2942b68568272a5d31a2431847ffa51e057c3ff52e78fe60c12972d49d02f6)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc13881310cfe0d443498321015a12542bb8bdb17b22f445e682a7090e04045798a5714d22f4c0ec81df14862a1c131860708e915de1a9806b02520d14099867f0d2602b424a8577020a3c2a2bbcbfb17fd09c60358bd70252320c2238c8d026219fc1a2869306a60c845fc82a721f243cc9828c4d007230b424a810514e6121c2358a5714d2077c0ec8a870c0e290a094c12917f62fe20ffc43d278104a68888475089a01aca9e40cf8bba27ea037c487151101ae037806b17f101be2bb806b826201ac70d92ff181501ae138863b28aa1a1c348867f03fe1694098806b00de1734438406f8cfe0d1437594990ddd01ae4c9834f04e218ec1a8813101de0ba4a2a868727be0d141a9806b00de033c5ef8c0702520b045908902819f0d4c34982710c76515434393df08b612bc4c9807100de01ac1a78351026203bc17486910cfe07fc2d2938321d645ec24a88d518b60b0460b8c23019e121c49448d58d2219fc2d288ff120223f446a84bb2a35264e138863b28aa1a1c348867f03fe1694098834508ea116c3778b0f10e3301c9c18ca284e304c45dd946504e22fe42bbcb9b026107fea2a81fe84e34d5c138442f886e11d2138c271026210bc5f9938318fd10be1388b1f009e11442179139168907fe09881ff04962c42138c35302620d3c1a8834504e22f949c18c4084e304c41388c032706327a138c13104e244e45dd427184e20d4c09880ef069e060c4388577177521c60988351069e0d141a98c0f270632a22bbc4750262058c3498353083e12cc3488351068a11742e085770c2a195432b91e3222915de09886910cfe16846058b99192e328c2c6849915c109c609880ef17be4e0c61241e3888209c20c7c58903c5054e2e888ca826304c46258c6b21e62fc2098cbf102623f1c0e986910cfe0d441a28c6328aa11d4634825f0b82169422d86ef161d04c66318475026231a45ea867f068a113c22c8c6118ca054c37684770aee157c6188ff518cd054e1a98693026231a42278459095e318421b8bd50052054c5ea8c650ada154c618933518cd054e5ea804518ca19fc349946518ce3ee441a87a902a612548758bf082a721c4030413183a61a4433f85c70b4a1634870835103a60d1412e834f06460c8457c8af718d6318c0988c590c3618c462f839b15fa404c2044131a1c20d440e9834504ba04c413482ab06422bdc1918af903a6317c59783a502a62ada098cc6b17e2318c0e981310cfe02144c9957c826331ac0c78c5902620a4c699413197e204c463180851327144c23b413198d6318c9eb8bd5031e0d441a7834506a64d2c170808308ea00e44c98459185604c45678c65020a29325dec55702ea14fa5ddcbf917374e0c6464b9995e6315a4c9c351069e003c00a8097132611ba5cbc5010dd92c862d68bf2959f2b3c63690cd1839240e481917a963f31e47e38bf896330c8419390e6962b0af462a4b11806e534a4efd0b907d6503a4eac9d50736277a580c7071fb12aae35d85a6940b0f6439e47b7a1661eda4dfcdf5087237c24cacb2108322c7a4c9c61b05c126361ae94b28b0732dc6fc822f1b9506a61be81a90b0603441aa8407035e06d428c4985919622dc17988b2879f13243a783ce930317aca2448a3867237ec1488de88b0703442c1934d0a2e06a42c1837d019a06bc097856708190f3e36a88a3079d160e555858307ae050233bc6210c6914964ca85251332148c4c945258a4a149c504458386fa06a42039507035e06d420480d10cee0cec875851f0e36303216fc09505bd0cd62c1841108a617120d4caab25be0cd4068837d225e06a409784ff0a2d06a655581a92a311b6e10686da90ab37140068db8866b2aac19a92df27f10eae4c08985075626321e0c8550e150ea61e089df075226fa1e0c3c1075a26c236cc5290db117ce1228612866b2c0433b833515560df41908a050be606d4095824b1796050a502c1af214e04ac125803722562f2c1eb8144932b2844502852913292c061be833b15564b7a2f7c6c90d961e0a2f2c59b0c25178e2f18b010bda175c2f78b148bc72c042f68bc30bb62c622efc5890bca2c422e9c7451a9517362e685df0ba62eec2f48bbc8ba7175c2e98bbe8bbf2e6c5cb85d1173117362e689f70bbe178c5e145e58bca17744784b1191e6254c2f08944961f2c3c8518bbf16222ef2555caab27f20334a1f9128a54b060ca354f4584661a647a24aab86fa0f4c55592a5080e4c9440a912981a214727a2d1290da92aae1be83d3254a101c55582971e8a0cd4992932306424cac0fb932d2a8a060a996c3d3254a4e8c2aa80d107a64a941be8407264a1462995c407052e037c187823d05464424606532586fa45ac06686790d7604ac9f18398a6470df41e99323073219e48c4833aa6470df41e992a5080e2aac14b91891e894a960d4946b25494c8624c88c2a6230dd441b52a5835e06d42f944ef89de10c42594f4586fa0cec09586bb28712aae0e381c9155534ce0578d3326ae3d12045c08b0f3d4846117858d00ca3fbe908841c9d1f04949964def809e04949984d33815e34cc6f78b2d1fe534ce6f78ff3086e02bc22d8e8f1a6537be6f793111fde4a940c290eb088e34cc75680aea62310e4952c0af1d1e34cc98d8deea51b197c3698bc88ca3150c29e865107c6157c39d513582c6) (ReplayFast.packedGroup 6 0x235c0418f29117a425c07f8311228e08bc46950a3a026236485150e1a026236457990a3881a22f2476d12d2595236680988ed15e62362476c8d711d923666a5847907d23e2a46bc0cd21d644447e48d4b202604b47c58f291af2422407f832b090e235c46c89138d7a0cf2066c0cd1a9523b609a90972146231a066d013019a11e4206818b27ae244c15494552026033423c84171e6e242c7c3832b11da169435d88b89227404c7c59013019a10340c58478921324241d38912921743ac76f48ed815a08ac2c6890b29aa23b2066d3d723f2005400d90eb15e64c149b48135019a535484b90e11e51033600d801526d201cc06690971e5204d4870c90b1f9143564a188ed0bd62512485c32b0b1a242a866c18b1a9542f645c839b117542ee45e88cf076622e2851c58d1f9140b62e38461117d404e9ab8015230e38a27f7c4131f8f4e64a5a492d84622ada493c927124a24b264fc0150036504a492c4150826134c25f88d927422492603c04f2aa9068e33e81a296ef155c88247979e1640b2217c59b085e18a69ab8e22885f166c21786290b2e167c6048c0723c910be2cd8e230b3638245bb8da91b8200bc2c487970a8a15942b58e2d1c82121c1f6842f083a20943e784a498f31f2c03492bd000e4b1a3cbc59b1812165c2cf8c071b822ddc6d4802f0b12145c3cb8fc71b22327c70b8413274e49e430c847f18f211f49ba93bf1c5a14f46618437020255ba7e3c489177205ec23e910f24f23cce00f8144993f107c28b84851b5200bc0238c9f21fe1254548853d082a10740b091770f1e207c6f38e3f21660b049cd4c9f9812301c28b848509164a44a108df91e661eb4410841d086e4e323cbcb770b3630242cf8c070a2e12147048da91b8205242c48e35193e122c94893a71c2e00bc89c8b2d198610dc02280ff0f2e107264fc4850b362ddc6d4859f1c5a43fc0808549193e2a44223956b1985327e2cd8e2d16ee36a40178589083a209441487bd107a1ea426c84991c2e55ac2398cc296ef166c6048c0716ee4c740aa848d2862146a5bbc59b1f8e404c70b8c090b2e301c7f78e2d0ad6154c2b68e411c6a370424c92df28d6055488c918b24e2143c5978e0907da327c31a8e3f054a1c8c2068b76a027166c60485970b3e301c209926b24f21234a9040d38a2e034c28d4fef8b36388a7e3c59b1c46166c6048c070b2e167ca22862923c929de2cb859f0b3629dca3d4f33811a4abc15b91091bcd3c2e19380ab2795386e1a4833b0e5132a69d384ae9947139c21a4c9f9862446c32a4c7f8efa290a638c9a518e227e263cd137257131c62f589fa98db18a400a846e98d73ccc4dd499b9376266c17989ac98d31044928820498cf013c11085c098cb3ee422095351069318e1558c618c3618c2494c38712512cee1f382fd2481296e52d84cb09a62cea62fc34706920d141a6834b24b1223e35c888e98b7012ca6c43cb8bf24f6a1b9c3d707aa0262070c0e10796200a11bc373046e4ce455d4bbb8d321d6c3604871861e2eea196c32d10e2427a62cc76105fa0fca62ac0f52afd1ff633e94da8f8b06bc8d041df8bba077c89247c386f2101a338c63f279e43d4335449b8ffa215c2c8410986ee1d3c0718109098e1f0c3e2910b1122126c33886c098972b3421a4c418d5e290a04dd2d9013530ce1bc8408821b04340d44c318caa087c32c4b6f96e62e841d08b6e985b4ccc8df432f865e170420b8022985701140828064984b0fac14894f08f2300c43c84c2385823f425edc03117b524a610a8928983b2cbc28e4c198da6135a60bc6cf0d9a10b2607c68b0cf2125428e414b86960d1c0c140b98172052a5e1c41f0b5a4f6c5e14c0d86f20e041024717802a020a388c7110e2e3f620e6c1cd05aa4fc2605cf5523dd300e35b833a95f30a3c57c4bf3845200a455b4bf18f5648725f2c6fd231d2f8e1aa834704c92f6e2c6879090d30834179823289df08443218868819b03349fc40ed81da13ba5ecc3d703052f561f5829506092f4e30a92f297a315445d28c708e1f055c04293090532004409f93810286147428d83dd0aca1c3c1cc4bc5867205fc702458ba90a162a5dfc04f08ae01e25ddc381042a09725cdc28d1b860ce414a90f11e692b3e567939097333064a588c32972f4b441704b2fa5524bb2590c4871fde502258fc03308552c463308231280d192e15e87230c952bf62d68af9857620fa57bc2a127e121b615d886c95c30aa49474acf8f5602323efc7df1eb92ade021939114d31eac86a4a578e46198c5d144df88e216dc26f4a4d809e115485d458b854a162a111c2d3044609348b980990632003c00c953692ff25fc4c482fd130d0b5e01e82d690030c741e590bd12051b661f186fb05ca1e3c38f44b98d3a12e436c88010d81290e1c286ea93270e143c0869292530f84a6749038d4a0ecc19644fb8d5e0e2c27d86ec920300d403a48ff8ee6102247ec38b172d133e358942681ef03dc26748d58efa1022073c0e7035121c642b87fc8d271abc27a86ec8217038c23d80b7093a447408544e38d5e138a348d2e3226218d2137c29104dd15de30d82a1267e18d2138c0392069098e2e3863b0e86197c391913117462f142eb85db1792455c58d41e38a8e078a094c12926ae09c2094c32302522fec96f8be282530d4c0358129068a)) (q (ReplayFast.packedGroup 6 0xe8462c48018dea0f3445447f988ee11d42b884668fef11943cec57108ed1cc620b8c128e4b009c81347079632413a085c3d902151b1e25a89268d8b132449246c38bd621a2354c3d911fd1a8e1bf88d485ab0b5492345db888637fa2c7c6bd20810ede1db8b54866b086c19a4501978a3fca27ac6ab18fd13561ec94fa81fb1c2407e449d889a39e224dc5db106511ee345858e86cf55248f643438aaa1cc2198c44714e50cb65fd91b6863b0a5426a418b882e104c80e40fd819a062c1a180e301c20e14364831d01fa105c209895908160d3c1aa83d907a643e47ec83311222245c2e286970d5a0e9c363916312ae23dc4a8894912220d9c0ee832c8833231c45f841911810c76070831d0686038c1f8c1b30a390da607e88d08687033401080150036007c465875f2835038607088bc863b233406687591195084610888b6846f0f4c61940fd81fa233c72380cc821711b41ac83d3160103f639080cd004200541a1849b01c608dc198831d121e1aa408590e9158e171c4a3841901fa2482085c413096a13a427e850112722484471841906d2251c8a0911f11ea042c4a7433181c60c841f8431d819a1d1c24d80e3046e104c486831d096a13a427e8501126a247c46f911d06d2450488f88f11296042e02e842102150c76066849b01c608dc35187470686008400a90e9158e171c88e891f01fb458c2fe820501f908de4978747125503f6390846d0caa033407e894712aa243c47a894f06ce077431e887b1f7a217424387f9066103f6390846d0caa1b0c3a386f5121a250c478894b063a07742bd820f01fa507449a847b0f3a214c2c840fd921a0d9c18e84850d86005400f80db11be02dc55d82371dd63b943fb872501fa200a24dc49b0e8e1d2449d449b92aa1d4c49f43f18d9211b400a801f15961ac47ec870707a648f406b84ce86870384066891d0e8e246218fc415082614cc27384aa81c3038446740e3802a105400f84fb0d5e1a4c27a851106fe442a070c0cd21ea0384485894d07e2038c0668761082e104c4ad892b1286447432986a3123e252c8b184fd1f9215ec478929d121a077424d890281c703343b083e7082e105420991410d5a447c47e895b125623c446f894b11d2443c351836d0d8a083c49a891508f6038c25d831f078e0e8440183430fee20e48a5849d121a1084870887e81c3242c4a680cd01c244a41f8895b019a1d842368413157a2394400911f0cad239664f85fd28b9200688e891e8d8f248c4a484191261038606690f5121603821f8c51111cd03864a680cd0ec2105c20a88e512b62414475851111d20f2449589350d8e0394400894322821ab447888fd221e0db410682f111be24540c6831f074203841f84801819a1d8420c891f22c613f4478929d06da083448681dd1001242e06683e7222a242c0a38015003e44ac27d80dd159644a2895c147019a005400f80d501ae4a7427a90f4a25343d4066511d928610644954c9f89fa327c8d45115828e03341f3890b082a146c28e86af09ea125287ad0f512aa1dac49f50f58ec21d8c49d5097803e050c87a813e929b425c06648e9882a104c4a648e7819a005420a801f0a3623a428e875d11ce13d427d929d0d5e442e06a84948e2f008400a86b30e2d43e623683d52a9943d629b9118a1db11dc27e8474a1ab176446445df8bbe43527e3d30b1f8d439e1ea82e084770e1423693872442102211ac23b067e08d2870c90b0c06247a866c021002a166c10250a387ca0b9284bc75d1199404e1a490ec929b13a429984aa928325342ee89409f9317242e788f09e871b2c37d8fd892070d944814e478e8a23322ecc5d91165304e35685a48a07140c039495988da0e14911840a9217242c4aa89530eba24620c5c18b11951d6e3ad893d127e1d6449d475b8eb625543b289588eb71d7c3ad895292b7304c3aa876112b5304e4ab874b12a9246e3aa88d09217242c48e87591235242e3b3876112b1062e4668759119d03360c580cd08da105c6098c151c8a499c31a48f38aca5492477d14911911e4625a84150826233426984bf115a4e8446145d98bb223322ffc5fb0bfe1afa275c53f0a8613aca0e4311a16620acaa1418b8316232c18880cd202611b400a801b1e864da423a8e4108b6327c3c8890b0cae23bc18585d10baa23ca485c417002a006c20991490b8201cc1aa821f27460c62477c46d0cae253418585eb11dd1e4600d8311002a062c7a19369119611d422d8c9f121603340778d97008e390414684170826391c2de94890b5a3914416894d05360a943e985eb0bba37b43c88dda9e8703340c588cb0622105c00d841319923d0c6cb8097012a45cc23b90a5157a235c7234f439216011421e88cb06223f243cf8f429f93033423690b3105649fcaa18e469e8711dc23a80cd2026371c015929b00c638cc22c84fd1c8217ac466418b9a9603348098479081a062c6e3490b819a104c70e48d9842e171246bc8c90c7a234238bc6b704090c4671480cd819a41ec06690131ef200549828717219a11e2066d0130622033445e8717802a4c1420640cd86220334809801b08261c5c14682a705420aa423c8d4b07d23db4689890b1e6e3d0c015843d04520cac0e291db03c239a43e8809715ea0adc32248d38c4218c2188c8d9019a404c00a8f8b1af243847e490a321d6) (ReplayFast.packedGroup 6 0x7ce19c84c51bf5062e46780fd0e86105c20981d303160c340fa81f71196233445a88b9077a44942e385d111dd062e26188cf01fa03e42368417082618c464683f7067e07cc0c586530f090dbe36486cb0f0907ce0e980fd0e86105c20a88cb115a22f446388c906de1a8484f88591096215c3cd8887113e240c42788b9119a1ac40f986c90d2a22d437992cc867f11b431884c301f208540ec833f027a51f219fc0f907aa0e040e984c3119e03f410a81d9082e104c463833f0b82062c32982530f0608d42ba840687ef130c236863103a6233c07e80f9042a076420b801b0826108429b809528fa231c19f85c10316194c1fb82530f0608d427b8418867f1a84465863b01fa11b401080150036007c32a88c90eee1de42e4909f119a506c934884b0f220cfc4438bba8a6f323423689290d9a1b2c9c98cab0a07235c46544218986233c07e85030842094c299c6e304691086261866908da18c464680f90a06062c29983e308422342299c5030e6603e40ec801b098611b43188c8d0d9224a404a818b119e03f497086550eea145a281c4c3119e03f407c841708261e1432985030b8e19a42e64503919e03f43c2841701f2104c32981d30af5134e269895309a6252c2e5894289a725042e485d11289130e46791e301f90fde20b84130d890f2637c831faa124c6207cc46d01f2196412381d9119e234445b88cb119203f43a3916d114e217c44493cf118e0c343c28783119a1a642e886d726320ddc45c88ad06421aec0da810b0f850c36302830c81f303e41ec80e10e6a0c7c3ba88cf079222f218fc6cb01f20d3c20b841507b203843978695063e233a07cc8cf01fa03e43bc877707ed12ae25582bd05763a12255c6c71d250fde00d8021002a007c45b88cb283623343c884ab0d32232c07e874308da105c209863b0cae085c2e085c707ed12ae34c80fd0e86091c464863f0ba20fde36a888d10f2199a123c4170826236207cc8cf01fa076423688bd116e232c17a824701f20f240c587750cae232423b83f6879322dc46582f5079203f43a1846d082e104c466869906e212ac32b82170b82171c30085fb0dae4e5c28144ab86e21a6407e874324a622ec1d0870d07e6231c40c9471111223242e886d681f3076445e88cb05ea04c407e86cb082e1054290872d0d2a0c7c3ba85370a66156c46688b1118603e41b8818901ca22fc45785110bd220dc460424783b222dc45e88cb05ea04c446780fd0d96105c20a8413048e1cb434a831f0ac6156c7a380f91e9610e445f431f81fa1e2c3578516848f22dc45e88cb05ea0f2407e81d908da091c8cf831f0f16062c32b88c907ef18fc804431f81fa1d0c20a84130aea1dd425588cd11861a641b883f71032222436086d7098640b2123c1d908263d1c7a6824708ee11d43ce831f26423d2a123c1d91e9103e68cc86cb0036007c209846108c6134c12380710a6e14cc07c46c785823f32362c6010b81134e20984770f16182423044cd8d8e134c26684cb1279134e25a88dd0d8a2382260c731098224cc26989368e63237447084bf11b51b4620a8413095612bc07a853e8cbb105420980f50965130626384c11279175e10a809688431c8423680150036104c46488bf1fde01d42eb84211252197445b864320a510864648721082a006c20988b109d603b446184210a5241322ebc4130d9e1b2446188cd0842175c63e4671802a1f14040466d842a51f2334c4130cd1065601080150036007c0ca466980e211920cac8bd283606544564393919a22ec1b886d7078e0e841c988848b2308547aa82e68af703843a188cf1192233446388bd0d320dc42bd86d7273a1642186c46d082e1cc435681f50c6a1682107c4130fee119a0ecc20f03b20bac46780fd04b20c3411a86e3096a1d0c2e388cd0d321b5444688790cda232a281c5c7119603f43a184170826182c2e284018c7619a2186c5c701fa232c3a182eb08ea181c3048601118e233446486710cda22dc43b830f111222f41b8884e841f233c07e8413041e1fe47f7420f8826105c0ec91491192232c125820f0ba217244668731118d083e0ec8413082e45242368015041e0c2c04186351c79083e46488cb08da005445b86570c7e38fc982909483b30bac45988cf03b2083c11cc8cd119631cc44688790bd620e2107c0fd0e860bac10785c7119608cc11a847708ea1e043ba85fd117a234440088c8846b104c2318b03117d08ce2e388b3002a006c02d80770c0617f446388c90d4208cc0ee88b903a6508a119c7db0469083e00a801b0826083c7f7846100ed083ea1288b91166008400a801b0826232c23a846700e6168c35688c7040a3ffa0ecc85303b2083c46641db802a006c0ed41d9919e214c0ec84b501fa22cc17586d10d32232c3c587850bd615c442e8fef00b608e20ecc4b51166083c46681d90bd6232a107c015003643b47f781db8a0601da0ecc0fd08021d0c45982eb0d325124442888d114a1f740ec830d119622dc106916d0472234402d877908ee3fba0ecc8b30042005420988b503b22e2411982030416083c88d88c883b3074c0ec81db11724434463485d882e104c106820f116e194c4644853919e03f437188b311962334639888d10f2171c175883981fa1d0c33645a7882e1a5c35086990b4e2512419c3b30742241a401c36d078e))) (q (q (ReplayFast.packedGroup 6 0x8420a801b003e0bac0ec87730efe04a4460941b11a2232c35a80e10e261a5436693932306062a0ecc1db046603340ec88c483b70bac094807503b61ad47a188d08467017403a850f1181083e287892a841b1c4c34a41db80ba23020d2c07500ba145446040ed80ea0334960877d1199039620b8413065e16f202ec075082e008400a84150036007c0d280cd00ba1b2c37d83d901ca506c46581db0eca1a5435588cc81cb01d402e80cb116243ec46180e507b206949a485210df61b2c0768225082e10540ed86950d661aac2ef93111199076e1a2812905d6102202ec1a5019a03b4112848500ea11b420988d1041a2314465874d119a50ec27a8abf03b613f427488ad083222fc461805d0bee195446488d71f35083606681d98ea6232a0d2c0ed044a01d420b8021002a105400d801f0ee61dfc3be88cb11a2506c46685eb06ea1a7407083d1079e22dc45d83230dfe513c04181a50e221a5435986b70e2e07746eb41a591a2008400f80150036506c07088cb08da460c9c98417082642940c5c8d719410386070836e81db121403a84170042005400d801f11660e040c584d5048e234446488cb11ae07643a1877f0efa11dca0d88cd0f221a742e886d5110a223442d88a510f2083446386b301da181c6528ca70e221682076c8c900ea1df446685d10042007c00a801b0efe506c3c8874309aa235c20b8415192a41ac649866b0a0a143434a82eb01da13ac37f81a50285083612388c900ea1354468801b09de4d7c45b8341061e0f54970872b01c202520ecc075019a1d3446691170c12181420c418b9166121423681d9065e062c32a41d9a1f207641c088ff00e90766236841708260c3c32b9149031717ec300841882171bfc11d40fd869e101a070c5210a461974461407580ea062c08580e10e86130c07e84b503b222cc46788cb117a3fbc1b685c70dc61e143c588cd0ab61b74446889110f2448c40188bb0802494a0ecc0fd0216038403a8015003601dc03981db09fd03f60ec80fd284a130c0c58075119e232c119823483b3062c11c40f983f603e2085c0fd06f20764085820f233e0832107d16506d1042e07e8379064201d40ec841708261034203835706aa042c87c81a90d761ac42e2860d0989083607e8379075a0764107820d06d20f64619420f8316076400a80831bf508361fe874300ea03f416f833f06f20eb40c581d90c42083c15a88b3119e3fbc11a88b703a6171c25a86e3041a3d14466420f80ea03f419f83790316076400a80810ce2056489381b3066e133c19d820f03a6177c2668697116e1b6c466433f81fa0de403a81d923220f5420382df067d0eb623686770c610cfe8cf8743031603f403a8417082622cc4678fef046a171c25a86e30aea1e0c466885d0ca63d1430681d322190b7e00a801b00e6044c0d4420f80ea22ca0c5c0751166233c07e8075061a0de40ec846d1196261417c83d5116a1f0c310863103160ce445d83ad115e449c0d985168317005413a9187056103f603a88b30316233419f88cf1172083c2e380fd0e860b7c46582f9116a261421080fd0e860fdc46886f50d3d0b7e19f80751166232c17c88b5061a26141ea88b9119e0764236801b0a060e9c45d83f704ea04e404a82df18620b8a1c9c1b521810cfe0c5823980ea22cc11c88ce841f062c03a820f0bbe008400a820507262e22107c8cf01fa0cfc03a830d002a006c1078073070613dc0ec840707aa261227bc0150036104c8cf8fc6867f062c0ec84f7019a0da419f90970eb513de0ec8d33098a13dc281c8cf11720efc45744ff89fe1e2a27bc1d91a66062c03a8417082613dc86a85c106aa1f1485d44f783b234cc20990bb0f8a0d5487c901b22361f141ec8502898b01d400a801b00e6083e10784751fdd0cfe06680e122aa1d6a11dc3d30731062e19f818b00ea13dc0ec830d270e0da43c084770a663fba0c5c075067e13dc35686c903b2105c20a81310d2a062c34485a103a613120c5c1d9067e1ab43648417082a04c434a823b00ea13dc30186e3031508ee11d80e089ef1ab400a801b00ee01cc0ed86030b45131619f84c508ea43b430191a8898b3fbc03a81d9219a3e5219fc33f00ea008400a820508da18c40ec8f99072701d40ee433f80ea008400a820508da18c40ec830d070a4e1c1b48781067e2d6c04081a50726077645988b903ba231a1c9c46d0c6214fc00d8021002a007c7e188d128360dbe29388b0867f01d40108015040a11b431881d9067d0cbe23680150036007c2098c31065e1952186c8b311960bf445e418b88ea08d207cc417155501d6236818b0c6218d403a837b0c4101d607c846d031618d446780fd00ea18c4186878507ee0e4c1b743f784ea4b521b7c4c3015d062e0c580f9042a07641fb836f04bd0fde19c80750316233c07e80f903b200541c4837b0f0a0e4c96a8275010607cc47d83b311f10dbe0c580f903b20fdc156827506de3cca1c9c83312110dbe0ec80f9042a130c0c583f704ba171c64688cf01fa01d41b7801500360f84a0c860907250fde00a833f81060cfa1c9c5a701fa1d0c156826904ea0e4c45e407581f208540ec818b0702097c43888cf01fa11b41fb86310c0e01d2210c69f0dee22ea03ac3d5002a006c03a84070f8a3c0a1fbc38107aa00541fb9187080d0fde15a833f916a) (ReplayFast.packedGroup 6 0x16ac41793c08ab700445c9454f8c32083229bc6170b0d14ce66380ef1b29149e248931c8a471d344ff4505813a4df2281c011270113fe0ad870716ed0cd619a81828487090c163919682db461c00880850532497c09f8143270205b427ecc0f073113de0ab851b0c5a45e49c044d389a60ce2277c157099913ae3d982b925cd13861508b0689a716b40fd44cd85420212262d27d0f4d130e8e2930a8983053c94444b9852a0ce223dc11929fe4b0a237c61f041911b607f8da48833159c20c442b8aa2460c10683d187e6032c1e844219a9245ca20cc71b0bde0f1220bc3e9094910561b7847907da34ca209ce891d323d7476444018e9628721fec62d18390fde15d8f5d0fd248221f9c71d22b50f4623d92908197154438d93b10dc617bc3c1848b01960f121e7c379066d02fe0168295017d0f360238f0082e7002c0b943c98c4e08321e3c2d303190eb60528f0903a902fe0a480be8163004405843a586221e7a1cec02926690dde195800286eb186c150863286e300ac0188d1c86df0fa46a2436d853618d2101c0470405005600a8c5a86d300549354341802a30b219fc01517c90cd600a9232865f00549b240e7802a039a07bc01501ed0c7e00a86d8861b005458f417d802a05f216fc01508550b5e00a82d684df00542c941f1802a07c2123c015298108e600a9400846b005493c40c9802a0322119c015234d088600a917a8437005437e41d5802a0752108c0152665083e00a90e4841b005423740c7802a031a011c0150045080e160920483f70a4443641efaa3a09ba0efd1091b650776149921883b74f4cac441a58f82408a0cac7bb000506468648af6831b1b34a95418b85264c3a0c4c2932045061e10185e5066a18320a9c0150f1d042615d8229051e1f7a079c2030402072c35e869481d300548bb40d581aa2b5c56d82f315bd035606a8ad505ea2b6206ac2f105fa2b72062c187032206340c48a2e81871ae48e6403982be00e494740bf8656030c0b94039802a029401c92dd027e3c240c1814b01d203cc94b81ef01a9000e0628003017d03f614b820081f3276c4c483a513a503b600a821b0442008a072c5e31fd2179a071c01514ca1cf2070c5e72236178a00dc3b3003503361429103250d032e3969142816f0d2c8de40759efa03fc78e405d868a04a4175840680430d341ac8408803f215471382411c21006e35288a11205005601080cd0036017403a8015003e039445e88cb117203843b380cb119a22c407186ab157e23047a188ad01b60d141a780b7031a1dbc9a4855d1851039603a83210d6e3d0c070c021019a017445e891b1195008600d805d00ea11b420b84150e861dec3b880fd004216ac32a80e106e2039419086b70212062c46588d111ae0f340a983f3032a1c4434a86f30dfe1c9c45d88a7073a222445a80ed01f106561a68c6f194e50f4126943303f618320c5c5ab082e171c2ec84d303ee16920a9c817114a206444480fd079a03841b8802100ea006c3a186d70cde1a74393863d041d042607280fd00ea01740c540e5803601d43b888d101c200842d580fd003601d43b88743079a039408481a50df2232c45c88d70ba20c7a072c0e100421d0c07288b9032a229c44481532631065607e83cd01c20dc401085ab003601d43b887431196235c45d85d10e4e4c647fb8673110a0ebc42d88b50b62513c10840e581fa0f3407080210b56006c03a877b0e8622e41b88417073621447fb88190b8e134c3fd86b30b4a074c9b040e1803601d43bd88cc8043006c03a877b119a232c070802111921b34072819501fa006c03a87710e86105c20a88d1117222cc1e69319252622341d790bd0fba22d419186ff289e1a5445b86b303ba1b0a0cac0e5032a03f400d80750ee21d0c23682470bf619640ed88b9118e22d41d781de83b703f403a944f061642f4699419581fa006c03a87710e8601741868109048e069446888b90c760f1c1e4418b861a411408440e580ea1b3435b8417082a0c841064021803601d43b8802081c3006c03a87710b8e008607288c88037017445e80750042005400d801f28360384066871b00ea062c28a88c1082e105406687190e26065445c836506720e6c45d83230272443c34a88b111a21b3c36488c3097223320c5c075115e062c066871b032a22e41d88338832b01d4389871900ba105c20a83210d2a1b3c1a686c91806076c0ca84c10466145424881c1187508ce36486cf09821464284815b1875076e9a6913281f303e446341a580ea22ec465944f05ea22da0c5c0e11189042645a82fb119503f602e88bc81db1a6c2e586d681c3017445e876b119501760c5805d00ea008400a801b003e230407e818501da034489783790d5222b405688d1034a1a8c20488cd0e861dfc1bb88cb283603843c8810911861b4427088bf0bd2153c36e41a580ea03b402e88c101a203f40d283d70a1e06e2076c07500ba23040d288af002a11b420b80210036007c45c850f283603b40ed8359069e0f4c93388bb074a0ce2076c021003e005400d807500ba230407e850f283622e40c287430ee61df4468879101c2153c07641db80ea017446086b5031603342048345070a3d0c466874f11a103f603a805d11821ad40c58417082a103438981d90d2a0d1407e41d9869a0d64203418b802a017403a846d082e)) (q (ReplayFast.packedGroup 6 0x6e00d815d2545006e0a9801b29d603dc80980c31c52170c29b8021024a31040d485730c62186489b8461209617b20d4c01b024a31040a980e11c5253ac31c86350cd206ca061c01b01ee054ca7581f9018606a41248e288353404c02780371bde526c204835703d601cc0d781b50352147c6348a85086907ae0fa81eb0c624fbc3cc94f284930eac2b4846b14fa17b2061d01302a651f407086390c6a165c92886190cd204940618435009e43bc0d982ef08f104961f8851681ef054c00d80e1054a0ffc1fc86390b3e290c07b812527b609249cc87351c450926152803704962f1c2d0928481ef0a9431a8619003618e42cb83f907fe054c07b811308d609242b48517182a44da089c3f9009e477436181128493054c152801b0c72167c52180e10c6a19a4a7581b281ef305c56680f709d906ce0d983a9015d038630d829f0c69006e71486dd03a6054c364887f049203847fd84550ae618c430c861700361ca42b495248ae718ac10644558c7218d42cf86690cf503860a980e10ae6115414f887f0e9e18c430c80af07660e641ee8be30ab64df23a7c7591f7d15ce31c86350b2e167c30c874e81c3054c15293cd0c721a4431a859f14ee1d749cc84650ae6352c3ac86e90cd2038472046698c320e641ee835928d619a22b9c6b90ae615a436b475d854a18d430c86390b3e165c0a98691279a1d3c35c875908d61d7418980e51c811d76a38842d271e054440747598ad251fa3a7c6c910fe1b5c8ab82350dee44dc93b4731a386526a395c9db14360e9c4e9412588c21194092824b23ba0c5410e82e883db092c0f646eb8cbe1994804401ba732119400d45738ae61b3c5b98763174119ee39880ae89db10c49b3831483f343a443f8a430cf6167c31c82a508aa404c87785bf22be07e222ac4ed0dd642bc8ab84550cf642849ee46eb90fe00dc02782050e56104437486f1086a19f41a584ac89db00dc0fa872b1f7d092639f8739068e19e437541f9886a13b421841b383660eaa0f6c113243d03de0f68249214208f40fc80f718951bee3ac86fb14321d3c50e4759942228343a68a0a8a4727e429189fa8d6352c4a87416d83a61ac20a7c14f02d903962e380e48e5f0a3c3ae46cd80221b3236bcfbf0e5d1b3e3af86d689ef186c27b40c38d9e030a3abc4410eb119b61a88756861f0c3c33645378b2e14da3b0c63b1785098e29082628ebb198457e475b8cc630923acc0271855192e331864a8eaf0d6c4c64755899e0812179c2f313851b0636089e08ea74a74865825104011d4601b887f2276457c1c580728e9744641ed865a8e6b27e44fd85d113ed1cce8af949a8e5321fc23090af20b64a62261c037098508fe01b835b069208fc39481a9243d1b6e1f586da8d9b12040fb401b93fa27444ff89e10dea1d2c00d45ed8d9a27f20fbc0f7096503861db8b6f03ee17b4189821f01c11cc643f8a43076d034e28b80d328591cbe43f90af04010d961b2881a8e5b296459f8b388e57013c22a91128e4f12a49d54113822606a439490b085ef2de459e82f716191b7636e87270ec21d9c50f472793da1d644f74717805600bc6574713a3aa1d5c8a9876914411bf643f915704010be69a8907685df0bbc4cd42eda482266c17682f913910bbe17789a905da27221d5c6fd07551c4650c8a1d0e8a286a386c9e514161d5450846fd8df628743a48a1a8df71d943a98a208d432b34997836085df0be4177899c87571a8450743a987520eaa37cc9eb13b60e8450d440193d6100450d46f78022477a359c6b30dee1d9c3aa8a208def28643a88a1c8de71ae41d98d4a8dbb286c50c875d13d50ed61da89aa875f02dcabb439b875e0e6a067c9f9019e27d236dcb6b16ba0e9c5c146d98db22b4455c82f115891b6636c82f505e62ad236ccab105fa2b0a36bc76b0ea62e2a1dac9a1076a268a36ac9dd143e0e844f641c183722a2c0e046d19442265c2948a0687cb0f9407146c588f21b146a546cd93f61d144ff46c782f24082362c2911bd91b0e36790a8875f0ebc1d18b8c875f27341d789d68d8327e43aa89fe8d6727ac4f6874d13e10ece86189d507420ecc4e6420783920a7c10343b78d662a641db8b5f07462db235ccb8714451ace1f38b5715310ef64da89d1077a0e8c4fe881513b11ac62ef82931f991abe0218ace8d5b015465192128d5334cc1958e4a89d70fac27546a387ca4d221cdc9af13620e6c4d946a194161d645064611a05e015c56682450dce184234fce231c3e1b4c714469d806a17da34bc14b28511a26195867782922b22339c2ff07d202ba338c349080d19be15c81632821095612a8dcc8cd70a541498ddc8cd33c2c32b465d906a1ed404845bd8b7a330a0d2c1c505260cac01681a48caf054491746558b121072329d1370ad24b6a313c54b29851886858807c8c0f0cf435e871d0a3901761a7805c8c0b2bdc00990348c03162405f45fb887e4ca2275c4eb255d169633e85a48b7b16f41158cb28bef029401145e9a21237822f3c5e9015d17662ec85e71ab517a620a94ef1e91179e2ec8d350456346a2efc291052a3e3a2eccfd5200a08bc7ca45bd9faa160a2d8ce931d0a0a4405745a78c3244da076c0ed0b89168e948820c8b4304645c8807b092211822c9cb97012d161e24992ec8af751ac96f81790731157685c860d0f5e) (ReplayFast.packedGroup 6 0xa8c7978607052654420f6c2a7251e2bcc76a80af1e5e07045d741dba5c608320d4cb2f041902ce289863880fb183c30985b50dbe08d200dc01b00fa4654710407d80fa06a433182eb0e46006c3a1815302a2465440e94ad0e062b4c05783eb170a08dc1e9840916ce0e0c55480b31b4506d6898834711a61b6a0d6c2eb057606d4a1a8b8520260bac13482bb21ce2d4a0d4c01b0352090c91641a9a32a37ca0b6cde31eba3742089c691168d01f600d8153232a389a00dc74302a601f40b68c8520e23ad4801801b0cc63ebc0eb82951c4247ec0898d5882db01f43a18153035206b4391816d0cc6057405783eb03b606d40f5c6050955076e27082e2836b2d4ca758b4e82db06b40d4807d0e8604a4749801b1f2a00c48fd8d351a66010c2708e9309563f340b681c503ba43743f181610a0a1e520d6c1a900fa1d0c0a98c9320123aec00d8fb502ba47ec6af80af008608a41f5829509e63f7c150861b04e240d478b801306564ad43038ae28353362c09181a9036a198c3918743057a02bc1f58295282202bc0e9815302c20544a3595190c0e368c38181ac824b04947ae41b58e86373c5fc801a835301f46f9412382a6389a089c229280d02e615e804327cd01f6093874305d604a400d81531b9e389c7108bfd0e4607c403e81af01721a7c71181a90b1a197c5e08fbf179101f60f88e2102a6389c3918d8b0e860bac094801b1b9e02bc6d1832b03ea224c0898e1f00fa115c708804703d501f624385470e8601f40ed812303da2d945b18693036a1ae20fac0af1b9e368c1958e2102a6389c39187431c4606a42c6865f17824a2c5b341f182a6389c6c5874305d604a400d8dcf015e32f402181f103ea07e60748de083eb0714160829329ee43720f8c74305d604a400d8d8b197a010c6e781eb81d207aa0f6c547090e2d942878b6283d700c40a98e27015e37840e2829324321f8c32b809d0f29070619b942306f22dea0d9c32b1b4502e612c811902b61c1c8d5921b063606dc10e83e1017106be2b48526835b0cac5b341a9a5c61ce489892e8824b1fa43244113a9d650d490d40f987762d9a067c1eb0db902e614d82e8814f1bac08990048043296c396401ba1e6054c06780a7006e006c445829f22120f6c97082e723464bac1a4804d0d7607c4052833a803738a40538037019e054c00d9131035e02e408c87150e3a056caba80210d2a4f2c0e58beb08f6143c8828c0d0381008601086b28173006c05381af006e054c38e81f50172094c3069527035206b205cc1f50036029c0d780cf02a644c40f6912f021606140a986fb0a1e144c0d981251432274c50a8a0101f21a6c1b580b883eb006c38e80a7035e033c0a982e32262166c317859703ea049470d85bf0d6644bc4dd8a1d1392274c50b89db0c8609ac1d18fd683db006c05381af02a607ae89886b2835f06bc0f582531d1e432c94e873283d7445c3a841af806e166c3179141227621fc39841ad9c3618cc0c3c6170b8904963758e228227198c83a40a7819e054c00d80a711160a7c88486ff07b60b9c1ad835d06924aac6368f0b065d029e7148113007a006c38e80cf02a60b8c8988125030e06b405380210b4506b688386b30186094486541878e3a061c88386e90d65044e714801b022606a6316820c824b033c6f941138226166c00d8715019e054c89886330c2e0494897810b0402094420483d72a31049635986c90ca61d4a089c01b019e054c1719131022618bc7148153226204940c3c4f50df615a453e846b0a450496359911710fe156c32b4113822611e436282ef137626b487782f51365044e38e81130dfa1acc89790ef0401044e38a815303ea044c27a9013004243bc928812505de178c80241138d66445c43f82ed073634ca086c59b030d03de22986c30d41029e0ad9575014e123408680dc819f0a9400d80cf0b3609348d8902b17d63f4c897815b007a0434aba40cf854a006c0a987150e3a033c0d686fd0c66185c0d483ff07f2044c17c8e4103da3054850873508d6119456680f683530a9431986170e3a1bf438a8153279a39040d48c1521422fac2e6846b08ca44dc25080f7002e4d0a0d6c369003504969e5859708d611942b4913724c612840d78508819f006c15281532262033c0e49109255631b409286b307fe0c3c94286fb035a51aa092d11710fe468a067c01b0e3a0a940a99131024a13d40f586330226185c12490a10df607e42b48e2308d6033a124c4f507fe07b471141eb8036049427a83f9054a054c8988c6d03d602bc12491450df615a42358a7d077909261788e23049231c2178c6fb0ad229f20f5c3f9049607ac9b98314849311ac2b486fa824b006c15281532262049435941f9886e4e6460b842d14fa128411a41a98352388a0fac715102a05441ac87968227092c08984c283db080458786b72ae507ae1fc83ff03d906ce4c589890e9a263a0d4c31326ce2c3a092d1172ab644ea07bc6c3292610d200dc01b01ee4ee41548e2881ef054c00d859b0c624b8c30c93b9053e327417182a9024a094c0578df301ee030c11d8e8f036504960d481251be603dc50d8a1d0e8a1d2450c8993141506ce50d8a1d0e561d1494e8a1883530b8c36e84010d9e1c342b48df30186198c30494cb0d8103de3318e26818749040618b3b05e5030e4f582f11391))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40fa250c17b150511ee01f802287bb055c1539179027e050c1ee82ca87ff05541d642c385322c1a0b4c71b04d504561b6839525ae02ac00e855702de54040a88169029a1464937947f0d6a0b0c24a811506c20ffca17446f9eb22ef4a4880e900a60f8c17041a982aa06a4a9043fd82be0ff494742d7807a4424103833305ad119638d83910ace18d42f785170afe169a22ac1572612140c28d442d8292189a204c4a72675100e25392d28803406c1608fce87f30a4c1fa43f182a2155c0b7814122ce042c0de43e18e4633221ecc20d08de154430e913727590f5e07f81071dc90dde0a4837687a7055c04f84a30aa24e9c5d29183262a4b4a1d3ca7f074e29b21e1c029004e3baa1dec32b149d0eee390855127ed0eae35a90fe87534adca3a91a2872f0edc19c437f950229843208a7a86db05bca8c436b8a264e0219dd26f003a4df20b3c16702ca0414768430da2de04fa135c61b06d901d603a810704d50b2e1cc870504190a1602a935315060b2c0bb8aea839f073c1424195832a1f8a168d04905a2114c60b42d18b6e40bc30886e5002e0b443a593af0cb506ee3a181ba849f07244458037072e0054785824f25d505b60b68e3083571614712407b80f62f2c0d5427582a63892107c03502322efa091c33b0246013c186827500361b0c94a81530e860dac33191fb0aae03a417184ab0a9e083430b933b094e0dfc01b8deb02a2083a1bfc0af0556177c591436b865e0c32091c123067747ec6f9433588262e22091c275061a006c8fd92951b1609d418680af07d647ec19a81230cc6384415e804721ae1ecc3d787f3105e0c14a71828d1bc24aaca44842e866b09d418680af23f60cbc33182bd066a1fac85990d71c210cd65ea8dce865f47ec0914313a0b64a748578fbf171d0c368fd8e2484eb47ec1868e291c4a158c13a430f8cc241ca186d1fb03760bce714856f04e90ab62ba82758e3651fa11bc2ed184d082e41a87b5273506ee0589006814712140aa80a2833b0524629418f80563e920c1c6e30af9059e08381659e9634dc07f8ef68207055c9d6851b0e3255949c040c184ea51aa058d06f20f60304712813d1d723dd40b18c9102ae00e478a802f02ca00cc081807f046e021c14680af011e0fa40a487ad0f661ec4a0888210fe61f3c17f819d032e314c112854501f641a428d93ad065a4e04242830d016241cc21b85e10839059609e818282073ecc09e8e2500723c540ab8eb91eea058c019807f0072055c05782ad07d2052419581030296474c19b8ac88207055ca638aad155e0e543e140c1827a41bc712815d1d7203049ff8fb2818341ec057856f28fe1c249d6848523f63574015815d192208a425c80c121562c943d68437276e4ea422487d309220cb48398f150b6a1b8c195818f0c1503061148169008600ac83d856f191e322c6488c8d02c2059c0b2946b26fa546478a809d071a0cac06080fb020606ec1f384030786082c406881110262024859912d0fe221f490e85990612112433340c183d21e8c0604183a61200ec0c14275807a0554784833483074c240ab8011010a050c09f814b03060d6c12e82ad23a609d4061418383062f647aa82f2861b1b8c22f82530b2a184a17ac253177d0bce1f080c28147462478480a3030501362b79105009a46aa11bc237057a41e2178c1c922fa466c34e953083ef14340fb850a85df115c60393dd20160c32176c78b07b21e0a0fbc47d03ed0b9e24081428547010c11484b916290a1e67b8d650202343a135c1051db5094612d90f684933f542de423988fa4e2a11bc2b7057246947ee423584621314a04421d841a4c1c21a41f58f5647fa0f8c149145107b630588d90c25070608093d11aad0136026804b080506d600e86cc835b115c783417382e602ea089cc630c7101f63a18153003601f408980f920e23dc4801866307de075c206815715a243ac0a48f10822705fc07cce2100fb006c3a1815301f201f408980af081a10540ab92a3267a43ac30381b50e4606b47ca86891de906d67da86891e2d044e03e80f900361d0c0a981230e4602bc2068415022637cc0d6c7430cc62e1439f925325c606d2089c74302a61a445c286631be501f60bf80f9003602bc1f682eb0252152c3a181531c4e1c8c08980ef03820a9414d8bfd003e32f40ed820d0472186430b862d0c56368c0fa80ff035a15e4356809f226e114c948807d27a617fa0e0c01b01f2044c0778153015e389c39183ed05d604a42a587430d222ff400f8cbd01d2083411c86191b4603fc0d68579013e2fac9e5826f03e906b65be91471535044e07c801b02a6389c089874302a602bc713872307da1a446c5816313e21a5c4cc4113851a0a9414d8d8b1b9e42d46f0410d82c640a4962862681f3006c3a181531eee1c8c07c8f490cc602bc20685e7170a06b439f925325c644c479d83470db6222c97a40f98036054c7bb87230e8604340578dbb054e1a4408982a7251e055c1518ad30c0e03e2086c1531eee1c8c3a1865f1ee602bc6dd82a7251e1a4476a81ed0a8a151c3b587651ede043479781c106562cac5b08b6905260e1479d840b0c360f541e98286821b0a9c01d8c9d049a46c4086837f180507b63a181531eee0a9c348872303da1d0c0a982a70d2207c42bb8f3a83e30a9c9478ed5015e054c7bb872302ae) (ReplayFast.packedGroup 6 0x3844101815b023213fc0268707036e38847148161232648e45db4203a3f6048c6d182031b9e559c7124203a3f605be2438e2523f600bc09180af040605bc07c82f284071efc3de8793104a077420e95571bc105be195816e80cb019411a84cb04064c6c26e8f7b088e343226ec449088a3422101c4cb0b7e080c8758e631a1a010c7bd8ed909ba47fc5f88f4e840716fc26590eb09ba080c72c8e5f1c9233340158487020a31d43d08821083a39942c68598840717a4101860a8bd33d2c6808ed10086009c8ff84870f421e7c41090b31ea21074046858d056e0b0479591091e71137617584dc8b7f4c6c265cdc11b7a11146e08d7f099632c42df82031b6916fe6bf8dc11b7a132c658802b1b8616fc6cc85e90c4236c22f4c22f29ee2c922dfc043090e47fc3d0879f104242cc20e808d0b1a077c6d844cb9afe370431d84cb1b6a198415e94171b7211446e180e905c62d42265d4811b8235fc6dc93f3106a1ed43f3816128d6132a2d0d4651b7d132e6dc85bf1b8512ee6b88bf31d8d0fc62228449197d07d602181f524390cee6cf8cb7008647fc01384870f421e7c41090b31bf61074046858d056e0b042658dca85870b8c4e44235a6ae019203fc79f058222aa032c0651b7643ac7b98f6f1cba3b5403f8f49046a0fc468342359ee639747a48033046a3cbc86f8f74846b198415e802d045602bc14a832b162a0c0c004946f0fd901fe76a807f025a2bcc7b78f7300fe341c082844b00863cbc016822f00c61e7c859808d056e0b0479d8299281a004c937846b026a2c4c53c407fa7063dd2032c07f02b2362c70f8e2300ca37cc0918cbd0896080e118802b156d01967118e1f02b601941018cbd089611ac71282a51e061a7c36b89fa840712ec12585a080cb373c0328d8a80ff080c8fd82c300fe40147898eb720ce356c90e80430f5e44b453e91fe80ff0b0c0ae91fb067600ec951808700fe12ac14685e919b23acc7268e930cc208d22f4c28d0c0a010c588808d1dea40043d78105004e44b4225806086770b0c8fd85d9067633647598e4d1ce6112c013940909e71e8441094bc867747ec53e91fb0586176419d84f30bd22adc5f980271dc517a677a9001020a009c8b486af02c20adc255937d003a2bda279d1fb0bb2098469a866108d62c1219dd1fb0bb209842358b050cc2401a161c2eb0585080e6d18d8b1c3e388c101833b1be6048c65e83f18462112c279433b9b16388c70f8da3067638941f88cbd0086112c8ff879f2166023415b82c10bd10fc619d8d8b1c4a0a9431d83f1006e092c7108e031c521a7c18985ff0e46272ca1a8a208677362c7118e1f1b46373c0168e250c4e32f42258105045e45a43578161056e0b0419d8de08c4f368c6c58e251b9e00b47118e1f0c76013c1f88e21090e11142c685ff083a054440f90b3011e0584781937d061a5464714869f0022494c3918c5f1406149434986d08407388c70f8d8b1c223ec46f98e2504063842310cdbd1b8218ec8f19465054a371c3488dbf0c271b5c2fac65f241d132e8848ddc8977013ca314065a1d6387c711844502b600c42c686111e0638a434f865f0c2632f4021822f0bea218c4308867104220143d4841d00ca121425d84cb2382554c7104613a1d618440ad8f031c522ff427f807c8c2343ac712460b9a1a343c87984ef0c1515de115858d0bea45fc20e44dd89ba3b446808f4f1cb23d2c01781670896010c2438f5121e6484479544dd89ba11dc2bb83dc8c1733346728d0319fa06e467f44dd95e604d45898f85025a3b6c7be802f23c6121c222841d104a20f430585451a1e041426e86d31f15182e24391e31a1e0414543833f0afd0b0e8c38b0700760b0c09382a11dea3a4c8028f951a6606e47e642c3a00e3ae416180af1fba41cc78a9187007606e47d94605a3f635721f8c0e907e117fe16081f88bc7428c29d431d890e00bc6e6858d083a209c3ec831d1c0117862c6822b10ca10722e6d1fb230e00ec69145bf9522080c6dd8d7f1b8236f46cc946527e6121c6df883123c620f460c8dc6840718a49ab8202879738ac31d83ca88c34fcc5098d8e840716b4548863b1b16368c70f846127e6121c017882d104210742c4858d1b9e0a941c88e290d3e1b5c32f8b9d04061044a85926f1bc10f2e0b494a9053638cc1e58691291516f69f98031090e3a7a2d3ce1f23f63dba2ccd0f31ca9077e15b82c103bd155e26783b2837316340c4416f82a2155c96b816f013a51b40dc42f180660bd4027825305e101ee22b825902a201ec9ee94730b7618822cbc0391df105ce08081728b2b00cc14e457f82ae146a2bac48f29cd151e125803727c60a5ca9891a28a6f368420b8e008a4f37346f88e170a0a377a12ac2551b9a385c6d08e011b12377c291802d06560b040c481c5107e1f8c2e7903c8a47147c6c4418983ba3d7c0c4451f9c0237340ee8dde8a1b37c470082bd23a114161158504853b0a74a06450ba60e0832282c1c5051e306a281ce7502123a1a27ac4f5020e041476e44f59e3e03fc7bf44f3804e2ada276c2eb1faa09844d444c58b6e489c9c784ac8987055c8f344a3881a19da201c2c12562071485640598542186c00c805905124acc9f8429f8c360a8431b4207841a185c2a7815d0aae3c0c99d91830805073614f888b22124bac10381cd07b6)) (q (ReplayFast.packedGroup 6 0x258a177c043243a041c014822924e50b0e86d81df9eba07e2092cdcf1b1637cc15e863b03be3784171828f055626b208ec01b023a0492139c44722d104966c58e1f197a0494138c04304db0b04127c08d040f23b43d741df81d2389208ec01b023a02842788e24823b006c6c58dcf023a3894a7b80e91bc22d0c1fa419580fa38a208ecdcf1c3e368c0808e25090e03a46f080af021f0524195819503b902866c58e1f0c76388c0508445023a043c6f98661057a505c7088bf917fa38940ef82c283eb061405783e90292260c4e180b7214d077e44d888b072a093a08ece231c3e11146c58185197a11ac015810722d225ac0b0946b0259043e0508d8b03be38940278bf917fa47740fa810f023a1a74a3592df038e4faa0facda3005e387c243804f23ba03ec15280370496388c222863b015e151c0a48de10582002c20e858928720e44100952f082238a434f831301a201a42a68bab161220ec24d400b8292121c41388250f261ef495e8003001609b41d1827283bf388c70f84451b1638449f98047106a1ed47128065011a51e46f0406780ce1eba092c1f91c4902867128dcf1b1602bc0188e230b1a387c22280e91bc206e40ee8da30fc6208c20e8485261901969f9914f262d01662238bf2809b20b441a806910421ea400191f50839006e032801b009a028402c40b38aa6556419f851a814343ac092844f2a465154050812d0166396472f8ccd1cd239240828663088e29ea059c125089e548ca2a80a10c764efc0ed827103ea077c23882a92546166c05941f5857a18ec0ed81f5040e0bbc90e8bf30f5a111c86d8f5d01d23cf2177c63b1a26342c331872316a603a41714207840e198c7c54271825a3d2c680847902ce3d34223867483bf343c7be81df1db5081e0fa8d0f04522e6ca0341f599fa3cc476781df888e07d2092c0a11ede077c68384470249077e0ef8033040e09c417882f502ae201c09783470296531c1cc86ff181d09c60198f7502ae40d41774207840e00cc0508e5d1e920af461a8c370c76083460384a704e2094c1788f3b05c602bc1488f750a9e0aa413780f3132909c67978f7501d23cec05781c50eb63de42aa84f6840f081c0efcc35186e077c10642078c76028472e8f49057a3dbc10380331daa3dd405781572546181c81a8f2f05c60cac5a44207886e115c09240a1a90a02820efc3fd1ee9016602681df040e396402c8e5b1cbe09c487593bf1c92398424c931b199a04b4220810514ea516c198427188ba33348758e4928ca39847dc88350f521d5c73282290b31081e02c863b071e4efc98d82071a123d2c7b182bd087a27145f982e3233a3cc2103c20704e10e3e21b845d28ca09c46848f4b17e63cc48798f7c84e343ac096827121e60e941c78ed117e63b3a1c7d0f321d607d40828f471e9a34cc79584990656055c2618607071d0e966828d0b1a024dec15e88350f6a49549cd42719a1e09c47688ed3029a3b5a138c1f51ea1077e026805921d651940ef8e5b1cbe3924730847508ba48dc66642078872111c68241dfa8ca05fc7b48f7d15e63cd47c18339232620b486d815703ba021414c8f3e80b339747b78f6100b209c47a482bd074a3dd4057843921ae1eb43d790db104220bc9c485ab040e10e40198ed503be00bc2438253083a3cbc2c483cd06ea3cea1d2cd0708820492138c0471ede4c6c68384411eea0a9c9478ed5025a041453d83a523fd01667b7843700b24c6c092420782be09c40f78f3a83bf02bc76a802f090e10742c483750c1a3cec26783cd052209b4a628f2e824b3d2472e8d0703ea43ac76a40599eea4e0c231404d9b7652140268dbd087236e2026c04d08ea36ea026cd7f1b7a36ec2278db91b8601346da9465029a36fa026cdbb089e36e422e8cb1009a077c2cd8c9d049a0a9438d87530ab901366dd844f1b7236c40748db3262e1eb486d81dd1b6d006e00d8437009a46b48fd84dd099647ec21b8b0302ba4a8c093863b024a13fc90e87ad0f66436c439844719063eb478182071eba41b48328fdb0c9601642d5843089ff111c800412582ba4a8c09391fb0c762f5c69a8d1b1e06081c15e8d61024a356226ed1fb2751132e66c84471d65013600d843700ca46b40264305860a32fc21e8e12860b111c21c8cba85e732cc2208dcc84b310e470c420f887237320dbc4391c29013670f804d088e32f20c5c18b1bc101ee86981dc809b2fe470f8bfd024610e403d8e1080370194026801b26ae05640db4203838a1d6c6b041b7836e461c58380111d720a8432b41b782ba06dc021820f024e4a8c10190011dea47fc3cf90b3011a07ae15b81ea846b198c182420f836e05749ff8203029e401a101cbf31dc607d47d641b782ba06dc6ac8d5d024e4a8c7818d351a36358415e81258cc61c8c09284e11a5106de5eb815d0c763574093820725463c0c69a8d4d1a3602bc6b082bd0cc60a544ef401ba6ae006a0b7c5e30a790536a9490d6823337dc5f98dd280c337d45f98dd0803701840a68e2502b63c0c00d40619b1601940268cbd0086387c6d18105004e0464030879f216602341608de1020a009c03087a11042121c20e95571c49006e00d8e288233362c0218df314d20182026c04d08ba46b2026d1fb0b4e048c6c58259009a115c783820f1b9e05bc6d1404d824609648fd8bf917fa) (ReplayFast.packedGroup 6 0xa4a32844702334d1c08c41b98c762e246e58231057a03a4171899c823b32dc08e948528ca32ec66083050299047665b8cb304c2330c1158661135102fe0518d93198a375c23a843717e637ea051c1850c76028c05f8d8d1b0232b4083811d1b1206e422793bf2a46363c6cb87231a7e32b46c68447025a076c54041b9817e028c6c68d81195a041c6c88cad1b1a112c11780e91b0600043d087d317b60a4c6c3411d820e00a407482090f4201a41ff8d7d090e0ddc6c340bf814602fc65f8dd1008606e408e8e2d089e03a49df8de31c5607140b1930105262f1208eccbf005208bc131811d1c55098e02180e9277e378c21b82c1159d06e66e88e1301d2378c98b87ad21b607745e240bf8146061405f81b904d6113c9df952304c600a469f8185025a111c08380430c764a6c3cf81db216648941bf426381d2098a135c1b9020e028c135826d0052111c8b494f70052041c9a3929b1c6a13cc6d3426d831e374a135c107008603a49df843704c600a494d91690f421e7c0b08821216602341608de728d616346ce84870839098e021826d1b9106e605180bf196606e4660816301d232d41fa841b197106e607493bf196a113c66183ff195e06e465c40bf84c602fc0668029060a041c0c2863b268e4a6c8b48e150f3e0584859882b062242e498b93c128d63794321812d02d20a6c3488aa8817f03a49df8437017e00a494d87a10f3e436caae851e84c732cc65d80e9196a4c5c3d690db03ba32e2051cd931c5e028c12accc5031e38da08ec3f127910336179811d1b99028e05180cd041f113c9df40cd9c5e33142238dd70052041c94d91690f422084a7b8d2104aa1072051d3bf086e028c71740bf89a232cc7e58dcc8147375c70c8cc5005255743cf929a802b028400d80150146117405f8d851b0203340b693df2a4616ac6cb80e90cc62be46c1416d9b1a4efc6c7863b1b1210e4a918d9707de198c3918b7329d62e8a066cd93017f028c22e8263277e023c05f93df2a4616ac06680e902da43f43d687b321b621cc7ae864b1bd905b671d8de50cc62be2066cddb04f6374a05fc0a304c6023c15e845d0c7603346e88e1321721eb43d980690fa6436c3f9816d0c3638148e886631c6615ac38d92570b12145c28d8485017e05546d240cda77e548c066866304d5033610780cd1c2a43f43d987f30a1909ae70e8e3b08720532066c2bd21721ecc3d787f3105e47448c981d6811f11749df8df51bee058c2a4826b2ad6548c24b84790e4614c442687b5011e0b04066426ba77e37dc6fa8df1137e4ca2131c0a31bf609ac1318e2e84d711749ef95230b56375c722866304d509ee87e92f90c9509ae15e864710ea1fd48e8833884c737ec051845d04b34efc70c8259029a38da107cdcd041e05346e940a3814636146c08d910cc2364c13593df0b562be4131426b9b223624397826381d2360a051c0a31c5a37d46e88661045614146f18e2f0c36098c9d38e1284c7011c58a82951c09028e31d80a304d6098c027845127ca1a72131c0a304c603a4293426b830a18ec1358da91bf2385c0808487057a55ac9ef8451274e1e64983835b2ad2298c23e93bf095909ae31d826b0cc20af413d822b058a4f7c2d584450b1a17c49fe8860858b3684548831c84f706146e68d9b088a4f7c2288101274e1e64983956914c109ae6cf8dcb1be204040168487088a1634ab5841d092e209441e84d90a8a4dd2131c0a30c7638649ef804f08a24f942d5869d1c7a37ec3308dd7088a00c42f08255890e36aa051c43904aa043c5c48df921ae1eb486d80a284ab38f40d6cfb11bf5043e7d88065019b03a46ee40a381d23d746f340158142006c00a94551b0236340c28d912902362421f80cd1afa00c42c6946508c220b441080a2819b00b46c681011b2210fc2c68487083a207c412882b0f7a483400380bb1b0d0056050801b021e51540c281ad019a38b41318de3002a38ba0d6c63b035a2a4470c94651b9a00c470b858d030a005428f87e31046028e051841c8417154c28d41ad806a55ac9ef804f08a24fd448093bf1baa42820d2d56b27be11449f293bf05bd03360d29465008e061400a80cd0416382471a81ad1bcd082e21c8255105a436c99481d703ba3792066cb891b92374c12a82c102c6082a00ad465006a0a6ca54861b04d61c74066948d058a09ec00a92a483eb0a4ca2b41a5a8ca53dc71e84231c6d04769948dd2821f0284a2a80a1003607d408e81a501d2043a1c7c65f0e21047600d80a103ea04740879465083e0a6ca54861b04d61c7406682b721721ebc41782551c6a2a449944255887e4fca08ec01b014204740face2d03ea378c12a8263858216b4a328e2b02c64e6c3d991e310e62c2c71941f583ea0956a408e1283eb38b431d841f1c5e51940b494a904d60f2c7158e3327b61c7413141a5a9023862087c0a10036043ca408e170a4609546e68da11c02377c3f187d50349043ea3281f5071e36a47048de70202121c087438f806210e49f9858d105a2084994841d05e3121c6d341f59712374c0b18422835b0a4c7c9411d8872348471e8dab0b7a375a050c01b1b16387c08e8df3014232f40d5c043024b081c90e40a1824a362c6f982bd014218ec0d68e1121ae1eb486d81f5035637840f780ae83eb387c6f98da3020238942c282e303ea))) (q (q (ReplayFast.packedGroup 6 0x404ab18d47052a295202cc0591ae102fe69c804f080203a480c40678146019c06680e7021e141405f8d2b0232353c6a894168233186c9d3410f819a34dc1b88449045e4f24072900c81cf34747cb8fd50056112455b40cd9f7640446b280bf88922fca033c0a3017e033407380670a0a43ac222858d01fa02840748ce881fb03a469340e7830a04c4018858d088a039c021822f009e063c9658b2505821e840b08821083a121c2cb85532a0203a43ff8eec81cf34cc05090eb19d5033605f80c1057a198403380e71a320fa4066941081cf058c68f80e58aa6035627b820c819b0a442778d148183345c02782c101d23e3205fc261026a02fc060822b134d030605f84450b1a34cc05090eb1df902fe7cc8d2300cf041c7ea921d0896019a051c2610bb211ac53e89a4814300c408081490656121c20e9101000502460b190fd258a314a03fd0eb02ae4c24261808500220a640a19381181e2eb2035c1010779013e021824e802b006c0508015009e01ac03f8d8d195a02440518d91290a51946c4802b266a363a051ccad1b0a06146c68107089608c400087a71082028c6c780c123c6365a051ccad1b1a112c6c2823100021e7c41594a71b1218ec2a980e91b060b8c15d8963133a1c9c8b8409180d6061431d82a5017e01ac152807f1b1a18ec6c880911b1e03546cb86910c25024603f8d91009e32b46c6806b088e0a9408385530122365c36b854d0cbe2d02048c55300562f845ef871b27620e4431a851b090a16242c38147083a35f441288290f7a1ea4239407f80d6013c0c2863b00fe51940488cbf1bea38ac15e921d02c61ecc3d787f3225a028c716842f290a0c140158e052ae24f241f48da5044a00f497582e3018f26448e989c281471984118830707de478c7194091809e01fca3280c7290a024426883050145031e027807f28ca031c083818f1bee31dc71a40c7998632dc66090fd0f66210406091e3199103062a48661018d01fe03581850c760a9403f80bf849a166c64e8e0f07221d4c30b85e50c1a113c066407f817e01ac152804f0c760354348807f1c6638b4a258e2a80ff0a94060804301d2063c965807f1bc90356152856b0e3605a41c886350b3e186411b85a90dde0e14aad40c19982330c31d86910dae17d466440bf80d60a9402781850c76154c07493bf086e030405f8467049a166c64e8e0f07221d4c30b860d019b3ea45d885c4818332fc6f18043058202343d7912d2ae20ffc6d240bf85d6460c09482a5017e041c015916902c214f425484a717d64bc465440bf85d604a48c180e90c7632d416083ff195e1c5c08084870a9e32e4005841d0b120e442048bea80d701ac6c9408f8a9a5252035c04f011e02fc03582551c5d01ae9df8437089e33147178107019a010c03590b3243a0cec6fc40bf9c5e030402780bf01a7010c03590b3205238da060c08f041e02fc08384470182033601594f722d10306027808f017e010c2a9863b00d642cc855808d02c23a8c15b82c10a7e14f425484a71bd2154c8c1829727760d0438183df0e3208f4a8f80d3111e03f205fc04f1989028e05193291bee081c86b40a3996e0534660409189a232ec0928df0811f38bc027808f012232ec0c78e1481230c149948e36811f013c18284d100d6557470c406b8f3e4b2c66240618d720edc6a5404f80c201ac22e808f1b0a0244027816c8123364c047c06b0122023c027d56b009e2ca2047c18500c201ac22e80910b36094c2f280a3011e0af49df863b0b0a0b8c1928037017e384c6f18e2b1c0a011c0b1829121ba070c0608754817f0af405f93bf205606140db816321fa152406a87b102961f3c94f81a9087214da05fcb5115e20bf45a540a3aa461032048c06b01224f7c2da803705ea55ac22e863b277e45bc84e889b0d160f22048ce2f00d6117412c80611bf501ae0308037030a18ec0358be11b0a364c0488d911b1a36242d684450cc203a46c181fb1b0d01ae0308037030a18ec0358c011bea02447168e131522505a048d56b27be013c22880be80d700dc31d806b2ad64f7c20882df08a2305c02793df2ad6061431d84a7014501ae0358061152251940488df11c2e385433090fd0a921ecc4208a0b0ad63874063c3ef0da61c8c3b64091818e3ec404840c7821e37e2035d48100d502fe208802305be1204051c55308221a1c10687990b020d241aa821725a62e7c063956880d701840358e3c8123053471a406b835a3862030c0370c76092ca43945500c20a94a32831b062a099c8f190e929d60adc03580e5086e028c0488d891b1e522c6cb40a39c2638aca458e3280d70a94125831506360f54175806b181210bc11f94a905d1024658780911c2a17d470e4091808e4fcc41a87b50122058c71d865f0da61d82030cd9328aa38bca4394651522521c03080a3017e385c71a8de7008e058c93d82c10cb902fe70c8047241a20d43da8de929ee0b0404840a3a90e38f470c8047241a20c46d58e37107a0404243854927090186175806b049600dc14b81c90752468c18d83150d060de407383d5243d0056050801b002a028c0308d8d1b0232b405f948528ca36241ce8d8e817f32b46c28d910cc213b2030c0a3017e32fc030830507e2521471640bf8146047408380bf290a51940668029060a046205fc0a3017e047408382610372) (ReplayFast.packedGroup 6 0x13e119804f00dd09ae6978d53079a348a12ac131038601bc17580a30466013e02781490671013e243802f04e635b47f582b9009d092e0e1806f1aba08cc021810f217e3f7210bc46b12d5070e98d813182625194712413184aa04c49ad8e3720623862098c1310386369c8188f0c838704c4712820d046601bc175845127be548c327820705620dbc2068b1d16620ae42228eee8263389471b8487005e12d40448273028e04c471e85fb1c3104c6228956b015245bc989830c80df0094037901f038643ac12581c300de085c803855322ba154c8c1820d0c3a04c425a81572ab2082c96983430345085e1258217038601bc051c233096a055c05185530509028e9ff80a2849701bc10b824a84c7113c262922701520b9caa3830c849734ec0c79014842f4c6c0e1cdfb00df12d403f806f035700947214165a50645a2037c06f01a712d403f406f80de023e0aa816480df38940699465096a5154a408e3d08ee151423a843723c6083430e806f01f655a49f480710b82070c0478da71b4236bc02381aa811f00bc243841d104a20f404784d91c76126470e406f9c7a12d4131824b042e47746338b0f111e36ac080806e84c736ac243802f0202348420e8825107a023c72240d38e2e51940698cb9198232bc0a4848704e5096622784de83571b4c03bc49900ed059611983ac821f010c9654091896a13d40808cf880ef1094418883d09b5009625a8089003612d404482630049012e2f3826a804b096431d84b5011209ec15e81650002009401d833907d2021c048859504a60b8c08791f908ba01dc4e194770096429a087c3e9096a043c78a4091835609ec0b284b50112009419c80871aba33dc0a48091050e35b2043c15f010e0ffa13dc1ab04b209ec98d8d3a850f154c0ab8087050b040c059427b84b237ea139c101226909c61a3812e84db161c106426b881a270a0d5c1ab096a0224131c01521e600920d5c26304b212d404481ab009e0b0400a802500760a747e84267896a3e0c03a8c651ed1098e04484b5003509660b28af3011212d4012416581120592058d13d0161093e9258284809b009c0264031806215da126c05b09d908fe03a8286846f2fec1ec4217806e0c4a0b3c05b02cd084e5fd849c841f159c2ba40b185d602c2103c2eb114507ee290807c83e30d2433641c9842641b20e1c589161d03cea6b80f2838327cc58b8a0c8373076ca454117999212643318116835b1e2481b878a82cb12d400a411d9f2a487468d405982ae061405781a5024a052419583e900b22b22060c01b002a0614012931b0372055c08e807f0382055c31d81a502ca0af40608229243a06b43d980ff0fe63c141f4829505fd03060b281851a8603046784165830a04b40b28ef703e214020e0c1570372061462881c100724b7478488988383347403f8f97057a055c0c2863b025a3b941eb8f97030a07047cf41b9a1d63eb40c2816d825a0534787812582ae02bc0d281f08183052419583e9159206e45604025803600540c2931b004a055c060811d807203f696e8f090aa6460c44c40c1804a01fc0ab8185025a030407e8029020e06b40928107030a18ec0c784470b2e45a42a9851b02c214fc26a80c481fb009403f8185025a03040e48185025a055c0d280fd19da0fa414a811d02c2058c09f8cf30156154caac851b0d6a125208ec2bd0386504467b8ce90cc605b207ec157023a0ce407e816301ca075a07ec339038603f20e4c12519d5070e0ab83f508060a341c6940d0022050a092c157034a047469940c1824a06ac0608f98824b04940ab863b1a2e339c15e8d17030a34640e0c3e9029228ac51381b9a8fa06de1ea8670835b00a4021822924e905b630d82a1250233ea012d0eb02ae0614096814d2612130c4ae802502c205b40d4c149015d069619e86b70d7a18920b6c27319dd05369e881c119dd052e52e8a5307422942092c1070202339a08ec10103e1043e0ab81850202052451389c300b3201cabb40018002016407390f31d81039e02c80e721e63b1a073c05915e6039c08790f3023a19848ce83391d1633841f482bb0462041c63a91b9060d04768798e9a821f00ec31d90f3233a069474d86611d5e3a2c22284d281cf43cc75c4059a6362bcc02c80e702ae4a8c84140e78c76055c04392a301ce06ac6b840e79a721004027405995e64c6c01d805902ae5034951828d20222c446b240cd805602fe224892c80b32bcc31d8157010e4a8c17183ff030a04b405f82bd03560a1c19c805919ed02fe69980bf19d609c477640bf820205246118a2680b305245134001830a18ec03f80592636098405f8b891d32337c75f8229020e111c00084bb0f42436c20982a1251e04b44af40bfa63602fc74a8cdb0cc2140c0748ec0817f4c6c13080bf019a08ac8758185025a257c08381011995033605f931b19a6041c225858d019a392c0508d32819b112c117928f051a00043d08e9b0fa60a845ed8e7e817f4c6c6678e6d020e3f54225866100021e9c3f98e7b1cde53a40748e6a80cf17c443188610fa620ac8ba920c80b301fc98d80a300ce2e2402c8d63201e010c1148029243a420c3d687af21b644b47ae805f1fc603fc150928f1e35016631d80bf05de01640738d2d0c3603349d38d5081cf0a3c1fa816301ca35aa066c1850542186c947812d19ea)) (q (ReplayFast.packedGroup 6 0x58c1f480c685d3141c11284850caa183a172c025011203047de42df804a022492e80c100fe3ef216bc02f087a4092168c70104190b3603f9086858b198c1f58b4e80af0d2c1ab805701ed0a5e2d682968573198ca64429d80fe38c2139c32b04e50a6e5f4928b0c6d073e8d981cf0d29095e97e82571dc50a5e16092fb262d0a1e03f8e271be6487486b8285997a09ee98f8e1084e7373c0448df3057a08a44cf8591138109b619380ab0b4502fe79380bf1df909aea0b8d3a84cf405490e908e84c7185c3cc90a12ad201e2046c08d258a4afa12ac3f32521092e03f9079243a0af46ae802520d210cc85c906f263e4142124c07f1aed09060918d5e846f056c0ba8bbd22ce461478182e5069e09b48e04207a0f2003482841d79eee00347b041cd9ee241c4120904c8387041476a40bd80d2436c05e40058462070c0028c1a83870aec33082310606306c3f7800922c106ee89687bb08e5043e75990690362070c0dd80ef021e387a0e1c1b1024e387a0ddcaf31c3d06c609e81ab9c3e43cc70f900120d63eb48ca8f6f01d23f6c0d5931b1aad06ae7ae8af50fd60a3c15d82290ce505b601e82d700a20732087cfad1ede43ac0b640e582a638ba03fc10f01ca009471780e5004a2ffc60080b300fd067e0a99068833b10f421d8d708243460409141118222048496782cd242d063e124858282cb110c592410fa1d601fa072c15324ba184403fc15300fd022e0459570812355743cf957111023e1203fc07f28ca024203fc09100fe03940878f23004a3c740158f270892053c9e4880b1db5053e118822f1dfa3ba45798daa821f0394048807f26ae053c01580251efa41fc0879082829f016c23a844d2a790396048802501ca444478e40e5812201fc9ab802b08ea009421b84591efa409483f4091812238940129069192208da048ce2500fe3c54072802520d215a46468c9101210396837802520d23234015805b1eea40949db8449087a41cc71280e505a2401a072c05b004a03948338c89190e3dcc812814f05f2159c04840e585d600940dd81652612003c8178d6901ca3dba0b2cf6120aa053e07f816320524b14a86410f8892409207ece15278a38aa072c4372049024610693ad0c3e187489b407f812201fc0128d651aba034e888953c8123537c98d8025227238ba046c1630f7101fe03f808d004a4f146b2408d811a11440128b2d1c5d02360698eac80ff537c6ae404f95e632f2012c07f004a03940468f17009e0564713408d804a039407e8d5f1c4e12d4a65810500860244027812702ba40249518fb523fe05943cf8fdf2166186c1509035011a004c8ec40fd804a0244197804e81cb054c04840318da600c2048c07f0122013c25a91fb275235740ac8f15020a00acab784c281a700cc8fc824b03624dd2062c159029d02a60918d34814719f491440919c4a01fe9ab804e80df344c0828ede809f01bc8758091009e009403784b51dba3e240548d110086111c03f8f5323fe1e7c8598a7101d23d02048c0a328ca0242051c15300de022401c80c501a6028c072802b00de013c25a808902ae098c13340e5809e3e12069c153009e02a468740c5809e3dd2051c153009e028c22580c5046600ac7a88231231a3cfa062c0d300dd028e2e3806f009e12d404880a3088a02a468584671a0a548c8c98d13106220d4369883d0f6a135c2438ce529ee1f9a054d31b00dd028e9648d0f23f2057c756406f804a013c0378dc48123013c0a98f7480df083430a8dc3009f028c875802500de031404884b5025a013c05180fd01ca009403780c5096a028c027809100fe02a40878447004a055c95183c300864d1c8eb819d1e4a405c7e287a106ea121c03487d30c02075a087c0251ade40c46aa40a9804a01bc06284b50146013c096809101fa01fc0ab92a3274e046427b856b021e113c054819f01120b8c0128d3d1ade081c0c7816317b228e2087c025021e067e1e18447033b010c012934723ae405c85f8fec821f33e46928d3d1af635cc24386650da6111401840fd82ae4a8c0128f17024a3ed2062d31b014502ce074820d0b0e4c32051c0b3009e01bc07483ff014651940128e39004a36b40b18101029231e40ce40b380de009470640a3804a389a037c153009f09540e181ab009e01bc01284b502ae067c2a9820b016603f4048812d06720fa405180c51456052467c90ab0f5e44b408740a38aa61dcc051853a81fb055c07e419f84aa06ac0e1804f00de0bac01284b5011200e4048812d06720fa413581491e4a067c67c426b82ae12d4515840d23a615ac186857f145e28b4a1d84bf146d095698d81aa833f041c2a4816320524b140cf424b88a248d20c7c2eb01120b8c012820714be0fbc849818f1af5081e01282b91a62063c7f641ab809e06aa0e1c025009e41e2098c6651af1023e1758130809f023c0274165808608a485f81e882630ac410389b2814755641d5820a809f070c02780a3088e33da051c24b0262070c027806f05d633dc0c7810f1e461e7c2a9955d1e1a4574051404f896a070c0968487020201bc044824b009e10dc22384392a46095423893bf1aa635e46b685b704b20fbc0b1938f14de40e451d404f84aa092c09884b5038604b4243802f020201bc0ab8bfb12da08cc10686850c3a013c2a9828722ba4b4c135847f02c9) (ReplayFast.packedGroup 6 0x4f201cc15724c21152012c04700ca010c01c81d3004a0224875807f011a15942b58553018240ec78f908121160524086931b1acd023623b8042808f010c044803903a6011c92e80c080f709a41ee8d00808f011c021806500f6159406a407b80fe01ec0238065004a3dfc2708fe680f70194021802504d201ec03f8f7f0ada115203dc0430aca01941348454808f00e40e980250112011c03f80c1210d019612b804280970a6c5714047a4ba010e01c804b1c4a011c03f8e27008637cc0128e1f00ca0a1a023ce2100fe389c0218df3008e36ec87e806585861eb2023c0251c3e010c03f8e2703a6048408d8151197a368c3038273015d010e03d8e2901f2010c0b0807b004a387c0328dbb0ad22fe403f815128fe4b6c1b681150e06042c2a084e5285d010e03d807f1c4e0654057804303ea07e2021c0251c3e010c023828480f701946dd80251c3e2ff403f8e2717f205a438d83c51bc23aa42c480af0312368a032c0651c22011c03f8e27015e03a40c54065804a387c5fe8bf9015e01947108163041a01fc713861b07f23782032c09f04aa4e9a025c03900ca055c26680af009605fc03f807b201209047ef90eb052a010c0148229038a3c5c19581e120861f4203dc04b02ae05fc04481eb011a02a47e6804300f5023602591fb052a02340488229243a501c3d6866321b63d747f04091840634a2046c08903a60ab4060404b8096055c0bf807f004a3ddc7b78f491e7602bc0e2875b239e3de2025c15702fe01fc0e98025030a02bc87581a5009641ac8048f17239e0fa419584a281171034564404b8112061403f82e3018207ac8e7804a810f4a2c5f4829e80cb01fc01c907900ca3f7404387ad21b607740574087a636357403f907900ca49347ee4065804a41a403f90790072074c032828d0532401c05782bd010e048c7ba83e904961ecc3f982ff23a2089489e830f20f6117c1078182810f019414c9007051a0094834807f20f200e46ae8b11243a0a8c83987af016244b45e890d120a101969478f15004a41a4646803903a602240ab940d002200cc0a1813f1aba0e540b0804321561ebc89680651eea03fc092923129060f4c9db406580fe41e401c80c50982401c05882a2807300e4032808729da3892043c0e9015e022403f808705c643cc6f08e270582009470f808b1c420234714871b0ace51fc7108df30112031c6dd408d9be60a4403f8e27004a387c1f586630e4619bc05c8dbb024232f2045d0f31bc2021c6f98291004a387c03f8e2717f20fcc0458e23085e032c714808d197a010c08e408d88be094c08f90b71d4a4bbc8af408b804a387c03f8e27019a198465e829704f5021e8798de1004a387c5fe807f17f20a942328e290116021c711408b9c1e0f4403e4087a1e62fe415280251c3e1194714807f1c4e0b0432f82971c22293465e804321b24f9c8fe83bb1c4100e6032825721e600e201dc001003500e612b8af3004a022401c803b010e404464b8c991aca4164a028f7d06720fa403f908700020af490e844f0f66548c3f990890cc647f4a74830720fe3f9411282110aa64cec253917d0b3a0d02043c03904ae2bcc043808b1ff9021e12b8339233a095c01c9405010e159403f803b02ae471c2bf93ad2702121404e808b1aa63c3483087250f6e4872045c213089a305a043cc4304263da201dd31b04ad00e612b931b011600e42e3825715e65014043819d0075021e03f80890886021c80f8f510b5a00ac8a893d525fa058c0a791cb0b2d021e2218086811700e412b8af3004a40446b28443282e0b32043c02b046224b444081651f121e7c0b18ff9211d00ee13582488073095c5798025007235c469d8d65280a159422c8d0f010e33dc9c6824921ae1ec43e7833902920fa45ee80251aca011c20f803b1ada058c04681971af203ec19686e3039607da01cc41f04ae009401c80910ac254e47be8a8f0aa6022c0be8f1c812300e412b8af3004a406484191cb280a3c9c013843d012100e612b8af3004a00e483f908d00fe11642b2829d04cd00e616f825715e60224a02807f1f0a425401582d7007202fa16fc25715e65014172856505bd0b9612b9405004a02247be82d700723c7216fc07f08b20b7c14ec7af105e011c21e8427248616ac24b829c85bf40a485c8f51057a3e2214ec02b0f5a1ebc410912d249e018c07d82e884af0094044925d002a0a7208ec66309d5019601282df023a095c6eb8dd12a7203a45c48dc905ca019465942e5804a44e46e84065804a374403f8dd908924f140328dcc84af0b7c08e802504ae3eec62b8559282a472c6918ee90ac23cd41e98fab087a022a12bcfc102a60b9208ec2df004a01fc6e78fb5189a3ecc7d68c4f239615441e98fa7023a3cbc1779383054e346c12b8b8907a218cc0ab926485df04746e780251f5a055c0578f2f1f2a0fa48e58ee30292473c2068986823b3134627807f1b9e00947d6808907a63e9c2a880af07e63ed4093815d23f63e8c7ca81eb22ce473c68d811d0916033438a8fb70f5e10f45c486950cc60fac41793c124ca2e9c2d586230bbd0b7e01282df1b9e3ecc7d682ef0ad20352177c0251f5a3ebc03f8fb51b9e0224797816305de3e5487e87b10f9e0bcc01c8ee285e73cbc0ab91cf015e10b47db42ef804a3eb46268dcf054e119403e8fb6818f)))) (q (q (q (ReplayFast.packedGroup 6 0x12644e3401b85520a84016863b00360aec0bf811f07d2012c031817d290a0b94330824c80c70a34868843d0f3e018c415863f03fd012e15d82a1051a00b43f18af5225a1fac184866103065214868817c803718ec15082e3055200b44ce82611816270c16283e9046a220c00d402d817200b409382a7251e01aa016c0b900b202fc06082bd0c760274879811b045201fc0168185003615a487581f9275a15fc27b80af239e122c2478715052a0cac0588663021209cc15081cf0b22012a016c18921d600b203fc15d02be01ae016818880c7011401583e92376018a00ac06b002a084c0a981f680d74974044404f8526507a005c0af001601fc69a806b009e346a03fc06b0016346c05f82eb027a43cc65e4079836e439a005c06b00b231740878091006e0164123807f009206140a980a9001610dc053859b04a601e406882050ab6072c2f2860f09c64e9407640a797fa10dc0a98059009201fc9ca82392426083481982628017002c048805901de03a4045400b81d202a4048807f090a368c017814902a6389c5fe80a707d20164123804901de378415d820d0c2e186489b81ab020202f400587cb0fda21ac20e81a51c4612949de81970a8a152471481611c421f1c29e923f05c211f410c8124834b198432385cf0601049601b859b04a6081406886bd21321252054c09117fa02b4048803700b2091c02480a90bee0294a358ba910dd0486a588c7a814f0244053410fa636373a045cdf305223782035c08b021e4c6c035805900fe31742468493009200d41108bfd0b4501ae09081d300b203bc03580e9056901ae0e9807f12260164077806a8243074c03f891300b203bc155806b835206146d18df31c3e0cac03583e9075e2c9a087cd5d021e03a41ee8cbc821f03a408790eb1979043e69a82950116074c0c2814d025a33bc092832b05562fba045c08b092201fc65e90eb0117074c08781a5024207840878cef0656052405f818502ae022c09e41e1821e04841b141b3a78e2fb2090d31b021f32f402c80ef2576043c0d98120821f03a408741a9852a37ca045d1cf0bce022a090c1d30cd60aac65e807f091e55b2087cbf50279017e13780e90be60b82016c08903f206a401681d300b202fc0fc80ff02ae02bc09281a5065604b4403812b07060e2c1c38ac915660fb411780b10242159c8e7820f275a13e42be402d823653b40444009891a124c8d94003865605240168295045203fc05d800303c21ef400487a500bd02ee07f87d70fb21ef43d380bb000e07a2012c025021d0b96012833485bf009435442d7804a14ca166c02517310b0e0128ce08583009467142bd804a3082156c0251d5d0a8e0128e9a853f0094732429d804a334a14dc0251d290a660128e52852f0094727428f804a392a143c0251d610a160128eaa84f700947404273804a3a12138c02519ad09ae0128e6c84d3009466a4267804a39aa12bc0251cdd092e0128cce8493009473a4241804a333211ac0251cd108c60128e58842700946ca4211804a32b2101c0251ca107e60128e4c83ef00946c941f5804a3a720f5c0251d1907760128e668363009475d419d804a3a820c5c0251d4d06260128e5c83070094744417f804a395a0bec0251d0505ce0128e9682d3009466e4165804a3b120b1c0251d21053e0128eca8243009475b411f804a334208ec02519bd046e0128e72822b009473e410d804a395207dc0251ce103e60128ec081cf009476640cd804a3b1a065c02519b5031e0128e76818b009476140c1804a307a05fc02519b102e60128eb88163009475e409d804a3a4a03fc059013a01fa054c1551b4501fe02c931b18ba01fc0fc40a780b203bc6f9407fa63601640778df300b2317405393412636389c714866300b203bc0918dbb00fe029c15d8c5d00b203bc091840d00fa2d3c2a892f707e605ec18f853e814f4c6c02c8c5d1c4e03bc0918dbb04d206c40538e230cc202a403f930d1b4610342438b748153198415d93b11c42152438d844504d24c3428e8da3015e051c0178101090e002c14883e9017a10743f6883b26060c02053c05901de06c498d80a71b9e389c15d8c5d024636ec13480a90e364ec49dc851d1c420a340a38549015e4c346d1802f0202121c05e87cb082d02a602c80ef03624c6c71382bb024636ec134807f261a368c2068101090e29bc5a6956929ba09c417040a780b24c6c62e8e27057603bc0918dbb051e3d7457a87eb016206c40548e212762029a054d31b051e3d743f187d50f76016462e8269015238a438d81d300b24c6c62e80ef024636ec9868da3015e044c2c4817281634c6c14781c51c4e3d743f187d5218a388c02c8c5d17f210ac9a08e211c5202a633183f6814f01fc11a8e28813b054c62e40919c0e0162046c0a702a641cc332900680ff37cc1f78e2880b300946c5807f0246023404880251ce63acc72e8e9321d6393408080588123009403f8e930246397405783e90122019475d8595095616c41718eb90552166c58e83910819019601280648123009403f808d1d66048c72e80e700ca3aea046c0251d7200946c58025006602348638e84811b00940a9807f04d20b8c7498ebb0576048c72e80af07d24aec726814902ae473c2068ac2811300946c5407f804a362c01293831d7101960a98eb8808f076c5da404385d6) (ReplayFast.packedGroup 6 0x76c2a2861b00620b5c65a8cbf19763324660872309322ed45d9863f0a56210c86d86451971019e03380a1806232e204ec0311979019e0188015197a074c0188cc30142330405380a902a609840c78295198e19840338cbb013a031405d919f008215242b58b0c817700c46638cc11992076c3918b1a813b00c40a98cc719823e848fb8041081a105466481db0139019e330858d0b5a10ec03340a7806202846608cc308ee054c0f884750a8a331c053844d0ae232ec2e181b91991029e0188cc7297e025c9248095056e32d420d816124561f9442391e307c214ba050c031014232dc23b815303e202ec23a40a182a6029c7ad80a0814f00c46638cc319761cbc0748cb48143010c0538031198616345e68bcf018a0fc405080b3195d02ee7e080ba80c7018c9ab804080c7054c07d8d7b015201ec6ba866122b2018a07dc15300f602a49ab804107de04246b9866501f50426054935700820fbc33180fb881a27aa076c21b0fc101eea42911100f5034630a818680f702a4018807b197e32ec0a9946523c6331c0ed8251022e3302065c15325c9031e165817907b60262054ccb7006300c4054870f00d634ea054c06b1ab900c6a7680310152497468d40a980d602a401885cc8153010400582eb21d604b48f1840d018a0dbc67b810112d100c60358d5d00624d5c687403180d6357423a90eb015249746ae91e31af2061421b8cf71aca04b411f848728ca35b40188d71089e354c128849912dd00c60988030818b32fc0358d648177119c02a8a830a6a10d43cc95628173000400a4043808600542b08043000202e2021c04301762ef4168804c8087467c06380c5008604a2062c0cb018a4ecc9b181750ac654040df40c7818a032c06880ed018e02ec23740ed817608dc87f40d1819603149d9936302ea158ca80867f037d032e06280bb1eb2015402880cb095e4ec4345868f027a48541e440cb818e4ec409e40c785d604a40b840c582ea158c29e40bb8c9a15840a9813c810b2e5410e4029845e0214014806f00b604b42e380c50b1a29147df8a4b0892290423393530176291c2e88a4881774c1c9d340858b1a02ec01480c500b6171c0e9826102a6031c037812d08920214a38805b042e11dc23a8467297e083454184350c2e169462a4085825a021453c847708ce144c9a9830b0c7102ee014806f00b602ea062c0c50532111411a858d0142352a063c06f00b604b411781d30b8e031c51280cb026a0342065c5c7215e28dc0a980cb146651c4068c58d1461032e2e88a34818f01bc02d80bb00d603066a580bf9b5e05246e340bb83a6163409680ba80df016c03780ff020e3c8205dc5c7026a25ca042c12d08d60be47bc814d14f101be0378f80805300a49ab906c805302ec6d7815d053202040078085012e0adc01481c51de20a847944029851a1634117802903ca1f447948af524560a8477840bb8b1a112c1178029164102de848806b1c7502c66b0800b00363de2056c65105a2150a054c001058502763918afe80f7000410840419a0e11dc0548d07014e342c04e8d11048201049e2857108b2341468981db1a1a522c023c5c32a16491a020c0a71a1602746888d0700821c8c05840419a12151468380a71a1602b468694851a0a12642958d09014e342c6878d070a8a02b468694851a0a1264054824104a210dc04e8d11108a20bc93d80410ad6344c02386631a02492467f807b196102b66848d07013a34440538d0b048202b4682935315060adc0b0852f109221cc324865f0163478c68940ad8932079c50940a988ea341a053d4651a0d02760a98d0e809b1cec0c0804c8037006c091409180020592044c5d50bd62dfa043c0930b2604dc10c802280ff0f8c071406ba8c20002031c41513d5013e9a28741009b0f8c04c404b886a14d423b402780aa540c21a400182a6000401390f30229009e000931b0582013401381dd01fe074c02580ad010e0a141e793f917d24f4c19b833d03d60d1c33c82930732052c15381f504520fa451f402782ba012c000931b0582013405692a3254204540fa8229004e138417183cf27a64902013c00103ba0a1400092a103ea4c6c16092a3022a08a40258329009a009c05680bb010e013c0f5404b80020a14000806303ea0004387804a80c700048798115009a0cac98d82c105d608a414a806326360b8c2c882a115c5018e000819103d60004879811526360b0411482eb009a0cac013804b009e1f643d3899f04c25214868828680b33f5417b8ae705f62bea026c153000243ac101404b82a606c2000c001054e4c1495080130096186c14481390985012e1ee8000803703bc02c4001a67a00041508159230e004432b4001805a0004a2a802d24ba00ea002c4490009000631d82a105c60aa40168001021a09ac12b826704960fa415d89c3181610344ce91991faa031ca42888301f63fd41244001854200b40008d3304d209ec7ae85050fc6062c896948521a20672000c2a1003608c4025802d08aa1594000404b80360a7411882a9005a52140b1843d008a43ac14780ff0292018c441804b05364dbc243804c80c70a74118828f01fe0b7c20a840d12d204b49fc845916b1012e8cc888302e6126414d401b8c760a84171802d003608941158229023a047ca4282bb04e2030c20680b72332220c0b484b10196)) (q (ReplayFast.packedGroup 6 0xbac09480af017a02cc01f80250062041c0358447003215146d18487029206ec3e6819902c2019205ec001018a00b401f802501de00c403580d1005600ec0e693351c2101965418000807f0004016842104e90066000803901a2031401d802d01de01940aa812d015e0064012803f150604e4028800101de04b46dd800105d604a4012803f03e252c41fd800101de00c4083897112d2259c2a483a112f61c6c837403f800203bc01881d7039a041c2a4897080330004175812902a60b4c8b982db00a2063404c801907f605e409c828b007d0196000803901a2031401d82eb005a04a4077806502ee05e407382d322e64fb416d8251031a02f48f9824522e20e2423484bd1c3d039e000806502ee00e406880c505d600b409480ef00620094073805529624d4c0f8920b07f603c46dd810712ba25c40c9896881e300ec1c581ac81cf0004062802d004a05dc068803b01de00c412d81d7039a041c2a4897102660e2c23181c080cb0004068803b005a2a0c09f8141002e06d48b9806503990346000816b080a05442b781bc818b159c01c80c48193000434a91af0b66481a062c0c5005a3892062c2eb025211942b98418817b0004029953a813700041a5835702ee026a049c001024200341e38c94812304840068c9480c7081c000402da4ba00b201fc319062e08f4159402da3c60bac09480010076018c0489173003200b400082d3031a07f404c803f0e1e11d423b82b328ba17e4111409180024fb45b84063a6ae00040318051007e03bc096917102660e0c18c831b041a51ac96f80930502513c064952080c7000404880bd00761cfc028803f018a03448f0870f08ea11dca42843728a6018a03bc045093201dc549874d152d018e00080ef006200ac07380631b8a3da439184991411018e0838e1900c6390a073cf8320ba423c083897d041225dc3cf863d20ad034601f870f1c5d031601f870f1c890146000805102ee0252048c00101222a0c077846708e902460008177000211d4106803b007e07c40778467010a492c535408580020834a9e8799295d00fe23b8565000203140b58177007602f401f84770486054c0f882eb23c6076c106870f0f320214094809101a20a9411e86d70636541c37b836b1b82371c1c78dc481a300040788153017a00fc01d80c502d6478c0ed81f1041a1e64042809101de090c1ff812d0e1e05dc01880e71da63db47b38f571eca3dac79680d10656197c391903f16cd039e0008055007602f401f8153086a45bc07340d19da63d8c7b38f2d020a0342078c001017a00fc0778475083e119a068c22f12bd02460688c4880c712640314085800203bc062816b048611dc01d91e307fe04b405e803f03e2054c10687990e1e05dc0b084750a8a00c4a9e94bf083e52c49a98435010a125c5a2916f095a07541b5867d028e1ba407382a5047a18e418d83e7012210bc0cd8a890f92201429682f101f9039e00080ef049e11ea071c5c90bba2a92069c3b30c5a0e6a068c2cd187a3114a458c3e818b000405e803f15062dc205ec001059e05e404c403f8002031405e809502ee4dc40779111007e0d3409986cb0d921a0401d948504a2090c0a980310e1e478c2bd8be7180a304460a868501221c8c54640c5807e44443878c00807f000488894850b1602f404a80c502ee090c0f880ef06c20914066820d0166185c30c80d1007e074401180ab04da450c37040cda8c20002062c2eb025102f617580c5025202f2062c34d26ae03148f1840a818b000423b82430d92003c98280170076478c1b5809d182902f6000805103e20d8412280010486031c00b911100765214128847703e208340a180d1028a144404993b5063209bca7e40bb833e009205cc4e30f1502b6a328f0e8153515401840a792ee25a417e895e80cf0004106817b0912150c056855f0e0652da00ac00100ce029c00a82dd05b205ec10680ad01e20b2c0a240a7800205ec04c4091820e11b2033c00102a604f401dc001050647a409d800102f6051404c82c7018d00562508001802a0002017c451006100568758014805b0b248a691c88003000405c829f26ae00b2000c0b9052e0614053802d005e02a405e8031025a03fc062806701760054000803b01221c3c151933512ee0ab4331844f2a46039a062c0a9018a083430a80f8818b02f401880a9030a04b4053802d002a08cc06280cd0ad6040a066c015000203fc4bb80e7002a0004017802d0cca03340b29335055a113c12c8330818b00b43878001054502f698d8014817702e407c40a9815200b406993c5005902a689c802c814f51940164065a4a61492016c0650059028654e85d11541027607186b8805b019c016801480cf0054000814e80c71c8c54b404186920e041b34031808200c46624041808203a40188cb480830274020800b23c6018c03382a5014d019e0188cc900ce00c4659809d0082002c03184770aa6054c0ed80a10062162c36b8cc7197e3304391928d1985028604e804124ba002a031c09d0082002c0318031179a028404e804100161c6c2b58517090a146c0a385ef02a601ec05480310522331c661820d0576198430c86170b0e23cc38b8caf29d232fc08080bd0fd902769ab809c814f019c0188cb280cf027410680310422185c033807b03e2054ca4285c5222211dc2a9825123c6) (ReplayFast.packedGroup 6 0xe602d809b025a00e204dc56d017500e603b80650176015421a80f5009612b433e816729da478c37480390135038e9d3807680974e9c09d806500aa193c02540d1817615ac2898169021e0272064c0c9233a04c2064c0770176053c2268065004e4e9c51e8c5508ed0136168804c814311dc05d40998132083203bc077017643ac050946501cd028603b80bb21d6028407181492222027c090816903c60322050c07721d6056203bc0a10202034408e80bb087a016c8f1816926ae519408f8167025a046c01d81870a9601da068c0bb014204940b480d12222048a068c0a101a20404078811702a604aa078c65f057e04ac87980f0824b1e7405d40a1814202eca32812500d6039a050c0a1019a03220a4c05b2a7a02ea090d1e30175028691b80bb024205a48cf812102d2033404f80cd0176220c050809b25fa0564071412182420524066815982a604c20a4c0cd01c60334116809a8243048488880ba8243033404f40efa6ae02ea04cc0ef031a052413f8098818b014c04b40b3841a054c30d818a8037006c090813d02aa528c059401b803602ee062806b0279006e09e806b003604f40c980bb001643443d090db02a6077c71340bb827a056400d813d02a6064c005802b15c22ff45fc8e272a2610bc0b6815f1c424cd4ac580ba82b301ac6e7401b827a06bc05d815902b63c0c00d41978086388200dc13d02a6006c01880431c42389c0f18e28832704f40c8c06b1b75063e0b88385022102b62b58d40810f02b478c400d801a228a000c00d010e0002027c04f0001009e00680270001031e0638000831b00349728000809b013400041218242000203cc00d00f1062e00685930001062600691ea81170034045407b801a01ea065c00d019600020c3c251000105b60b68000830716bc0004167801a059a089c00d0225060600686c4811b0034046417f801a179a0bec00d082905ee006839282f300340ec4177977200020bac00d1fe105ce006901282e30dcc000416b85aa00020b4c00d08f10596244800081d703ac0004163a4da00020b0d2d10001057e993800082bb4e94000414f801a5414000413d8002003409e414da9f200020a5d4d1000105261418000828b0034a6e4141801a2254000413fa97e000209dd353000104d616d800080a7014c0004131801a37ea095c00d1df9049e0069018824b003480a4123801a3bea08fc00d1da104760068ef68237003477c4117801a3bfa08ac00d05c104460068406821f0034206410d801a103a085c00d0561042600682aa820b003415a4103801a0aba080c00d1de503f6006825e81f7003413240f9801a0972024c049000103de006826081e3003477040998132000204ac0950001025e04b800081df05ec00040e7801a37da071c00d1bf903460068d9e819300346f840c5801a37ca050c00d1b69027e0068df4813700346fc405580aa0002049d2371b31011e0238000812300340f940638002014c2eb405795d22bbc2ee8aec807700041f2807f013100e601c8aa3154e172c54f403981c60282016c00128c238b200fc0012426142c9a9401985a21d02006c02d0072003401d8153003e0194000802d007200ec00c8e2902f601f201dc02d1c4a00e60d98000803f007c000400d8002003400c802d01de00c4021919502d64ab47108e291c4638443c6822d1c4d003600091e10002024c02b800d005a0064031803b0af2073401c81fb1c49018e0498057001a00b4175812900c6017e215807c801b000400c802d001a41f202bc00126a6000404d845305d600b4094809f1c1616ec02a80c501ee1b9c049809100ae017c1638e25017b2fb4000409b805a006401d857900720654712409380020064169809300aa411c2db909b29ca14e432d409380020bac016812905a6063404d842102a60064077803b012603c406892df017a12c42bc812d067e12dc70f40bd80020b4c0c680190076024c064865b0b66196430f82eb025244dc04d80d101ce16e48f980f123e2054c05e8383034612cc284836b002e45ca05ec00105a6063417581290136034405e80e681a3000416980190076024c06491f10216034440a836b002e1b1a068c0010032108401d82d301260324078871301a103c600082d3003200ec04980c90cb2187c0a986ab0e3d032688c86a301cd024e00082d301f603c4049803b031a0064175802d02520834119861f0c3a032428b913724b60d1c2c782cb01f202ba064c00105a6063400c82eb005a04a42bc84e90dbe120c06440fb8002108406840f1807603c410682330c3e08ec00082d3003200ec078820d0c3e281432d85b90c3a0bac0168129031a026c0a980ef01ce05e48f99507070602bc07c8579226e03ec9db85ec81f700042dc82d3031a0bac09484e72402120c35f80c881f3000496f820d0c3a187c21082eb005a04a407780310a2e44dc6dd814d08c62a541d38a6681e3000416980190d7244641f280e7a96e0002068c019005a38a2048c091000100360069054818b00041758129068e0b3c35840bd82f244fa049c001003213ec07792a7276a0e2c016809305d604a404d813302561b7c8d780c90cb21cdc088403f829a070a00cc001018a00b400c803f017a38949e381572612130c008817902860dac27e40bd805a184201fc02d01a201ac6dd800101de0344062802d0126))) (q (q (ReplayFast.packedGroup 6 0x2ea013c025015e50dc71480bb07d602343898b7917021ce42a686d300863dca010c47700271c6c2898021004e352c020804f26ae08340748369021e18b4009953321963e741cf404f80d638a2020cd4b0aca02142b4806b021e05fc05f8986804f0084013856500f9009e07480210a261c7438d802726ae08341b4810f0c5a004c36490cb068e0b2ca5c402780fa00862a8801480271c7438d801921c64aac0ed804121e6004c28985150e26009c0c0804f01de016410080df22d60082027c0410032014c04b402180420722009c0190082014c38d90e3255618cc38e871500ae013c04b80ef028a004a027c1db004e013c2bc401380b6016410080df2406300c00981c701ee035caba835901e5016610a80da80a7014c024935d238a0dec06d4057a6ae006c0578057073e300c1bd80ef238a025a020d2ab0e3a01049ab801b015e0cf40a8839f00af4d3c0a6801702c5010638d90e303b64aac00c804100ca1c4c01381691a9601647ea80770a2a015c23b80a080af015c07c802c80ef1c6c6a592ab0c66146403b839f064250f45f4834d0b0d01de38d8d4b02d24d3c06a83ff017e1b62032c0190e36438c95586330e3a15e4289804f88ea031c09f818b06ba52e2020c065009203ea013c71308ee02c200cc02708ea006201ec6f5078100660a9803d0e3601ec020856f05da00643c1404180f600f438d80af003601ac0a98027008218d4318859b01d20422020c61b0c32185c0a7804f03da1e142cd928b0c5601040b880ac807b02bc0358153004e00f4021820d01d2043c0bf86170116053c4d9862b03d900f60358194804f01dc0a9806b004e00f4040c043032900f60bf810f017627ac71386631c51009e03b80af003601ac0a98027010215bc2b3802501ea038c01e897512ee02ec7138dbb0c7a0fa4088877912f9020638d815305da1e0c00c807b81d2032a03bd1e3089e009c23b80770a2603a41b4860d00c602cc00b938080ef054c02a911101d2154c9ab810f03b61ae405b8187018e043c35c8d4b0a8a01dc37c86f30daa01ec17e817d076a01841bd806321e6034203dc9e913e2278c31e8529211648ec831402780f6009c2278092804f01ec2fc81530102495c30d80930852009a049c153214a03142e2408182a601ec04985c501020d542a7873a812710a40a980e9004d020603581530b8a0d440b98e2900be02bc05d83eb1c4e005415c8e2080f7185c106400189de025c04a80330102054c00040618ad6371a022c0bd10fe1bc41c29437068e042c1658396807f05c401f4035a8ca00e46df80351b7210f402280611b8a370c03d80a7013e49ec41690db1b7236fc04f803901d236cc6db81ef012501ee6e28db91b8201ec0748db2814f37146df84591106076c52b8dc680c3054c6e140359b86054c01a8db300723714a428dc1000a0a446db403581d2370a015c47726ae4974346867f06a20d3c1a283230642154c2b5873d0dda0434015804901b2088401b94a30166144c082806080570d141a793570ad6043433f925d0dda154c094835306420c9c02d802b1872326c1f7809d0a26143c01a80b5185d00ae92e93570ad60d3c2a9868d0e7a0d14086867f0dda00ac3598c46805749749ab856b069e154c346873d00560d141a9805b021a19fc3768b450252041c35980b7266a32040ae844f022a029a06cc0490066088201ac0d901ba016c01a411580c6036a088c00b030a006c071807312d104068f1810e801b00341468083006600e4080829106710406006828d010600cc01c90f109723e4207dc063031502e65998b350e8e2cda056c11107320eda04cc277021501e62a9804301d202b438d80790171005600a809881f32bbc2648ae481ef09f408a40f5801636ea078c38300b503be1a483470229039e024809681cb08cc085409f9c3e11dc0728e1f0ad638cc2a98e2b1c621c8c04f866303b6287200fc02f003d016e02d813281c7016c09640db80b603ea068c05b01f1019602d80f680630194018407180e200c2064c45b006101b60368030814711740184033806600c201ac035006100de01b803080930124018409d8e86027202fc15300bd01061c28040800b001401c404d809a076a01ec4b5007902862ef80ba813743cc2174085a242006a03dc5db007101ce00d93d080cb01240394055a8aa01ea025c01b1b4500fe1c0810c807b006c02d803e807300f40778039013601dc02a80bb02c204ec032805b28ca478ca428477009610d410f8084809703d48b784ad274e19f451e827f0dd203440a1403d81de00e404d807700aa02ec0b0948508ee012c8f180e9007a009c068916f03a9012e23b94850276019402a8535043900e603b803900aa02eca1580a10136019421a8153024e016c02580f5095a028c07b8b0f017601dc02a942b0136012c03280a1086a03d4256867d23c61ba2050c0770276193c9d3409b81764f1403b403980ee02ec9e280a1017600e403b805502c2019404d855326ae03242a7811901a20e6401382e718a9032601c92c900ed026e05d803900ee52142b5803d8de23efca1b8bd3069231840a04039807201dc05d844f08ea02ea01cc07701764f14064813500ee015405d81610276019402d81290096038c3278477086a523c07a916f248a12b43fe8039007a0ccc5fb80db034e04e48b892dd0311) (ReplayFast.packedGroup 5 0x440ba80470062004c01b81028023083423b8003003e154c0c3856b01ce002c98380110027000400689bb12c226e44db8045137a1744263802c8023000400580bd01c9002e008800b08ed004607a80332611002e009800b000a15ac024814b009a039c000820d04ee09fc99e8019002200dc0a18091021e05f428980b880330014024814b0026039c106827704fe11d405192df267a05ac00c91b50b8a09f402880030aa6058404a856b0056008c0558137003600c4842803f019d006ea2195512aee0e1c1af837d013a03b41cf8b0f1c110066a42801e802700142b580e70002083413b933d1c89002e10680e704ee002c00080331b85002e00080831b850016000813c800700042b2813c8003004c00081850042006c005807b004e1d0c014800300e6038c4bd8977000a1e043bc801912f225f434c86f50e16227444b8889114a26048b6895f12c60e0402c4005830a002c00d80e300e6054c012806b12e215247104003800206140148179004e008405d800b015e01ac0a980130ace3504242848b091e017420c92910c6a0a34713804b0006373c070809b000a3782014c0270026000401080bb015e0fa400d807b02a604443c3856724a6155c3c54027802600040c28021017602bc1f4806b021e044486789eb1c52017c0464021802600ac0108553041a49740a9854f277e547c8c180270b0e006409f8067030605dc03c8ee6804311dc014800123c605f40c2810f0042004c2b286f1008202dc23a813f0076025c0b0803d005e061c0a9950b0086268c031817501c203f2021c9eb0112278c016849920bd00f608a89ed13d627c44f789a30d3200f4639402980420d2423b84750aca04fc059402180aa444400c85c700d600040c2801308ea478c01d818f0072180c2fe860902fa4a7408989a313d627c44e789e713d2074c11386a70c7a49a2000c001004200049ab80cd0b41009e01586c90aa6547c2c384e302c90086035819703210006013800100aa4d5c0358034800300040139357004215ac08785650a42004c01440418d72054c0ed402988ea00ec09f86b9012e2f4c37892f30c3603ba000c021004e15ac2b29357008201849ab8f8708ea43cc875813f1e6e00a40004041804e4d5c010856b1a96043c2b28019253a010427780c701a60832020d35700c1009e010852100d601f40c8856f1c51008623b801300d651fc6dd4013802611dc38d804f0042004c0fd806b02a61c6c5fc8bfd1c4208340b7849f04a9008638d802100d6009c040810e804f00840a9806b00261c6c38a80270032432c02080e901dd010638d802102a61c54009806b004e006486583890186)) (q (ReplayFast.packedGroup 4 0x5f400180bd21d60044119806f001e01344f8872309e9001e00280030032041c0088015001a00140018019020e00440be8009028e00040d087cb0f9a01a489692cb000e4af40aa8daa80230014005800321d6038c009400580060024002800b02ae00d2007c0ff020e021a006c549000238da004c00b0006000401c801101c603ac87580f100b60e1c00b8009001a31ac04740098016000c00880e3000a0294075805b06fa0d34015820d25be002413f80dd001e025a00bc0110006002c07190eb0002005c08540118036000c005800100ea006c0018005001643ac00840178002083413c80990286005c04b401b800a000400d821b003a259435b91e30e3d00764ae8005001600741d8810112d1007600083388037006c4ae800512f6082c00e8965077e478c005803b12fa007c3528364803b0014105897b12ba002c00c801d0772007e0878968803b00ec94e897d0ba625e200dc00b002600668f180048027043c0be89688023027c08380348007000c005c00126ae04f2001c00b017a03d405480030092058404a80e7001602f423a946508ee478c064806d00e201fc82d817b0d66004400e83ff23c6416c23b80eb025e0df4063836b0de500460b485f7004604dc060897e800701240b080e70002002c05e84770006154c2b5801f030e) (ReplayFast.packedGroup 0 0x204f492e8007013e0064005810f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29077 : (runProg 6 (evenMask 217) (s29077,get4 s29077 0) p29077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h77 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u109 := (R u110 (R u101 (R u77 Z2311 77) 101) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s29077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R Z7660 u40 40),(R u1 Z3 1)⟩,⟨Z931,(R (R (R Z4872 u8 8) u72 72) u120 120),Z931,Z931⟩,⟨Z1650,(R Z6076 u6 6),Z1650,Z1650⟩,⟨Z2683,(R (R Z6983 u6 6) u94 94),Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3835,Z7825,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1086,Z5020,Z1086,Z1086⟩,⟨(R u121 Z2106 121),Z6598,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),(R Z7096 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z578,Z4400,Z578,Z578⟩,⟨Z1223,Z5376,Z1223,Z1223⟩,⟨Z2268,Z6781,Z2268,Z2268⟩,⟨(R u121 Z3142 121),Z7237,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,(R (R Z4753 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1425 91),(R Z5747 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2525 121),(R Z6887 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3309,Z7473,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7686 u54 54),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R (R Z4902 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,(R Z6140 u40 40),Z1773,Z1773⟩,⟨(R u101 Z2742 101),(R (R Z7011 u6 6) u40 40),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1131,Z5044,Z1131,Z1131⟩,⟨Z2198,Z6684,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7119 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z607,Z4584,Z607,Z607⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5425,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,Z6802,Z2382,Z2382⟩,⟨Z3211,Z7277,Z3211,Z3211⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4787 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1504,(R Z5784 u120 120),Z1504,Z1504⟩,⟨(R Z2588 u98 98),(R Z6908 u6 6),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3352,(R Z7517 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3750,(R (R Z7727 u54 54) u94 94),Z88⟩,⟨Z1019,Z4942,Z1019,Z1019⟩,⟨Z1827,(R Z6338 u54 54),Z1827,Z1827⟩,⟨Z2815,(R Z7033 u6 6),Z2815,Z2815⟩⟩,⟨⟨Z483,(R (R Z4016 u8 8) u72 72),Z483,Z483⟩,⟨Z1164,Z5102,Z1164,Z1164⟩,⟨Z2230,(R Z6726 u6 6),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7155 u54 54),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z4676,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u27 Z1371 27),(R Z5499 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2433 u103 103),(R (R Z6831 u40 40) u94 94),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3263,Z7421,Z3263,Z3263⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4813 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1520,(R Z5859 u120 120),Z1520,Z1520⟩,⟨Z2644,(R Z6942 u6 6),Z2644,Z2644⟩,⟨Z3420,Z7557,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3793,(R Z7794 u54 54),(R Z163 u8 8)⟩,⟨Z1038,Z4969,Z1038,Z1038⟩,⟨(R Z1865 u98 98),Z6458,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2866,Z7077,Z2866,Z2866⟩⟩,⟨⟨(R u27 Z518 27),Z4112,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1196,Z5286,Z1196,Z1196⟩,⟨Z2251,(R Z6745 u54 54),Z2251,Z2251⟩,⟨Z3093,Z7203,Z3093,Z3093⟩⟩,⟨⟨Z724,(R (R Z4736 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1393 91),Z5607,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2470,(R Z6862 u40 40),Z2470,Z2470⟩,⟨Z3279,(R Z7453 u40 40),Z3279,Z3279⟩⟩,⟨⟨Z904,(R (R Z4849 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1596 91),(R Z6032 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2660,(R (R Z6963 u6 6) u40 40),Z2660,Z2660⟩,⟨Z3519,(R Z7611 u40 40),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7665 u40 40),(R u1 Z10 1)⟩,⟨Z935,(R (R Z4882 u8 8) u72 72),Z935,Z935⟩,⟨(R Z1654 u94 94),(R Z6088 u6 6),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2693,(R (R Z6988 u6 6) u94 94),Z2693,Z2693⟩⟩,⟨⟨Z300,Z3860,(R Z7831 u54 54),Z300⟩,⟨(R Z1093 u69 69),(R Z5025 u120 120),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u34 Z2137 34),(R Z6616 u40 40),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2939 121),Z7103,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z588,Z4428,Z588,Z588⟩,⟨(R Z1227 u8 8),Z5387,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2272,Z6786,Z2272,Z2272⟩,⟨Z3158,(R (R Z7245 u54 54) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z780,(R (R (R Z4764 u8 8) u72 72) u120 120),Z780,Z780⟩,⟨(R u91 Z1429 91),Z5751,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,(R Z6892 u6 6),Z2541,Z2541⟩,⟨(R Z3315 u120 120),(R Z7486 u54 54),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7704 u94 94),(R u1 Z38 1)⟩,⟨Z1001,Z4908,Z1001,Z1001⟩,⟨Z1799,Z6174,Z1799,Z1799⟩,⟨Z2784,(R (R Z7015 u6 6) u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3884,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1140,(R Z5053 u120 120),Z1140,Z1140⟩,⟨Z2214,(R Z6702 u54 54),Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R (R Z7125 u54 54) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z611,Z4600,Z611,Z611⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨Z2401,(R Z6810 u40 40),Z2401,Z2401⟩,⟨Z3234,(R Z7291 u54 54),Z3234,Z3234⟩⟩,⟨⟨Z809,(R (R (R Z4795 u8 8) u72 72) u120 120),Z809,Z809⟩,⟨Z1508,Z5799,Z1508,Z1508⟩,⟨(R Z2593 u98 98),(R Z6913 u6 6),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3359,Z7535,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3755,(R Z7732 u94 94),(R u65 Z115 65)⟩,⟨Z1026,(R Z4948 u120 120),Z1026,Z1026⟩,⟨(R u34 Z1834 34),Z6348,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7038,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z489,(R (R Z4032 u8 8) u72 72),Z489,Z489⟩,⟨Z1178,Z5116,Z1178,Z1178⟩,⟨Z2235,(R Z6730 u6 6),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7168,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z683,Z4692,Z683,Z683⟩,⟨(R u91 Z1380 91),Z5511,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2442,(R (R Z6836 u54 54) u94 94),Z2442,Z2442⟩,⟨Z3267,(R Z7426 u40 40),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z862 65),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1558 27),(R Z5870 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2648,(R Z6946 u6 6),Z2648,Z2648⟩,⟨Z3469,(R Z7565 u54 54),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3818,(R (R Z7800 u40 40) u54 54),(R Z167 u8 8)⟩,⟨Z1042,Z4982,Z1042,Z1042⟩,⟨Z1869,Z6478,Z1869,Z1869⟩,⟨(R Z2881 u54 54),Z7081,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u91 Z544 91),Z4184,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨Z2255,Z6751,Z2255,Z2255⟩,⟨Z3099,(R Z7212 u54 54),Z3099,Z3099⟩⟩,⟨⟨(R u77 Z751 77),(R (R Z4740 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u27 Z1397 27),Z5651,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2474 110),Z6868,(R u110 Z2474 110),(R u110 Z2474 110)⟩,⟨Z3283,(R Z7458 u54 54),Z3283,Z3283⟩⟩,⟨⟨Z909,(R (R Z4854 u8 8) u72 72),Z909,Z909⟩,⟨Z1620,(R Z6046 u6 6),Z1620,Z1620⟩,⟨Z2664,(R (R Z6968 u6 6) u54 54),Z2664,Z2664⟩,⟨Z3525,Z7617,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R Z7670 u54 54),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R (R Z4888 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1658 u94 94),(R Z6096 u6 6),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2698 u120 120),(R (R Z7001 u6 6) u40 40),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3864,(R Z7847 u54 54),(R (R Z326 u5 5) u39 39)⟩,⟨Z1097,Z5031,Z1097,Z1097⟩,⟨(R u110 Z2156 110),(R (R Z6620 u40 40) u54 54),(R u110 Z2156 110),(R u110 Z2156 110)⟩,⟨(R u121 Z2943 121),Z7109,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,Z4468,Z595,Z595⟩,⟨Z1238,(R Z5404 u120 120),Z1238,Z1238⟩,⟨(R u110 Z2368 110),Z6791,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3186,(R Z7267 u40 40),Z3186,Z3186⟩⟩,⟨⟨Z787,(R (R Z4770 u8 8) u72 72),Z787,Z787⟩,⟨Z1456,(R Z5770 u120 120),Z1456,Z1456⟩,⟨(R Z2563 u54 54),(R Z6897 u6 6),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3319,(R Z7498 u54 54),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3647,(R (R (R Z7709 u40 40) u54 54) u94 94),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1008,Z4915,Z1008,Z1008⟩,⟨(R Z1814 u103 103),Z6302,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7020 u6 6),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z465,(R (R Z3984 u8 8) u72 72),Z465,Z465⟩,⟨(R Z1145 u94 94),Z5074,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2221,(R Z6716 u6 6),Z2221,Z2221⟩,⟨(R u121 Z2976 121),Z7143,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z615,Z4620,Z615,Z615⟩,⟨Z1331,Z5454,Z1331,Z1331⟩,⟨(R Z2407 u39 39),Z6816,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3245,Z7404,Z3245,Z3245⟩⟩,⟨⟨Z816,(R (R Z4801 u8 8) u72 72),Z816,Z816⟩,⟨Z1512,Z5829,Z1512,Z1512⟩,⟨Z2616,(R Z6932 u6 6),Z2616,Z2616⟩,⟨Z3386,(R Z7542 u40 40),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R (R Z7773 u40 40) u54 54),(R u65 Z125 65)⟩,⟨Z1030,Z4954,Z1030,Z1030⟩,⟨Z1851,Z6376,Z1851,Z1851⟩,⟨Z2847,Z7051,Z2847,Z2847⟩⟩,⟨⟨Z501,(R (R Z4048 u8 8) u72 72),Z501,Z501⟩,⟨Z1183,(R Z5144 u120 120),Z1183,Z1183⟩,⟨Z2241,Z6735,Z2241,Z2241⟩,⟨Z3052,Z7190,Z3052,Z3052⟩⟩,⟨⟨(R u110 (R u77 Z701 77) 110),Z4708,(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨(R u91 Z1384 91),(R Z5547 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2462 110),Z6852,(R u110 Z2462 110),(R u110 Z2462 110)⟩,⟨Z3271,(R Z7431 u54 54),Z3271,Z3271⟩⟩,⟨⟨Z878,(R (R Z4828 u8 8) u72 72),Z878,Z878⟩,⟨(R u27 Z1571 27),Z5970,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2652,(R Z6952 u6 6),Z2652,Z2652⟩,⟨Z3488,(R Z7575 u54 54),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z187,Z3823,(R Z7810 u40 40),Z187⟩,⟨(R (R Z1067 u5 5) u53 53),Z5005,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z6502 u40 40) u94 94),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2917 57),Z7086,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4300 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z5330,Z1206,Z1206⟩,⟨Z2259,Z6757,Z2259,Z2259⟩,⟨Z3103,Z7226,Z3103,Z3103⟩⟩,⟨⟨Z755,(R (R Z4744 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1401 27),Z5710,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2478,(R Z6878 u54 54),Z2478,Z2478⟩,⟨Z3293,(R Z7463 u40 40),Z3293,Z3293⟩⟩,⟨⟨Z918,(R (R Z4858 u8 8) u72 72),Z918,Z918⟩,⟨Z1627,(R Z6054 u6 6),Z1627,Z1627⟩,⟨Z2670,(R Z6973 u6 6),Z2670,Z2670⟩,⟨Z3548,(R (R Z7635 u40 40) u94 94),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7682 u54 54),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u34 Z1726 34),Z6112,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u101 Z2734 101),(R (R Z7006 u6 6) u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3874,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1124,Z5039,Z1124,Z1124⟩,⟨Z2175,(R Z6644 u54 54),Z2175,Z2175⟩,⟨(R u57 Z2947 57),Z7114,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,(R Z4540 u120 120),Z602,Z602⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5412 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u110 (R (R Z2377 u102 102) u109 109) 110),(R Z6795 u94 94),(R u110 (R (R Z2377 u102 102) u109 109) 110),(R u110 (R (R Z2377 u102 102) u109 109) 110)⟩,⟨(R u110 Z3196 110),Z7273,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4783 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1495 u94 94),(R Z5775 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2578,(R Z6902 u6 6),Z2578,Z2578⟩,⟨Z3326,(R Z7509 u54 54),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R (R Z7715 u54 54) u94 94),(R u65 Z66 65)⟩,⟨Z1014,Z4923,Z1014,Z1014⟩,⟨(R u34 Z1820 34),Z6322,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7029 u6 6),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z478,(R (R Z4000 u8 8) u72 72),Z478,Z478⟩,⟨Z1151,(R Z5084 u120 120),Z1151,Z1151⟩,⟨Z2226,(R (R Z6720 u6 6) u94 94),Z2226,Z2226⟩,⟨(R u121 Z2980 121),(R (R Z7149 u40 40) u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u77 Z647 77),Z4644,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1355 u94 94),Z5474,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2427,Z6825,Z2427,Z2427⟩,⟨Z3258,Z7411,Z3258,Z3258⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4808 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1516,Z5851,Z1516,Z1516⟩,⟨Z2627,(R Z6937 u6 6),Z2627,Z2627⟩,⟨Z3413,Z7548,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R Z7779 u54 54),(R u65 Z130 65)⟩,⟨Z1034,Z4959,Z1034,Z1034⟩,⟨Z1861,Z6402,Z1861,Z1861⟩,⟨(R (R Z2856 u103 103) u120 120),Z7070,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨Z1190,(R Z5204 u120 120),Z1190,Z1190⟩,⟨Z2245,(R Z6740 u40 40),Z2245,Z2245⟩,⟨Z3075,Z7198,Z3075,Z3075⟩⟩,⟨⟨Z708,Z4724,Z708,Z708⟩,⟨(R u91 Z1389 91),Z5598,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2466,(R Z6858 u40 40),Z2466,Z2466⟩,⟨Z3275,(R (R Z7436 u40 40) u94 94),Z3275,Z3275⟩⟩,⟨⟨Z894,(R (R Z4839 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1586 91),Z6002,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R Z6957 u6 6),Z2656,Z2656⟩,⟨Z3495,(R Z7587 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z191,Z3829,(R (R Z7815 u40 40) u54 54),Z191⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z6570 u40 40),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u121 Z2931 121),Z7091,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4320,Z560,Z560⟩,⟨Z1214,Z5357,Z1214,Z1214⟩,⟨Z2264,Z6762,Z2264,Z2264⟩,⟨(R u57 Z3118 57),Z7233,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u77 Z764 77),(R (R Z4748 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u91 Z1421 91),(R Z5734 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2486,(R Z6882 u54 54),Z2486,Z2486⟩,⟨Z3300,(R Z7467 u40 40),Z3300,Z3300⟩⟩,⟨⟨Z925,(R (R (R Z4864 u8 8) u72 72) u120 120),Z925,Z925⟩,⟨Z1640,(R (R Z6070 u6 6) u40 40),Z1640,Z1640⟩,⟨Z2676,(R Z6978 u6 6),Z2676,Z2676⟩,⟨Z3564,(R Z7641 u94 94),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7662 u40 40),(R u1 Z5 1)⟩,⟨Z932,(R (R Z4875 u8 8) u72 72),Z932,Z932⟩,⟨Z1651,(R Z6082 u6 6),Z1651,Z1651⟩,⟨Z2687,(R (R (R Z6984 u6 6) u40 40) u94 94),Z2687,Z2687⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3854,(R Z7827 u54 54),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1089 u69 69),Z5021,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R Z2112 u109 109),(R Z6602 u40 40),(R Z2112 u109 109),(R Z2112 u109 109)⟩,⟨(R u121 Z2936 121),Z7098,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z579,Z4404,Z579,Z579⟩,⟨(R Z1224 u8 8),Z5377,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2269,(R Z6782 u94 94),Z2269,Z2269⟩,⟨(R u121 Z3144 121),(R (R Z7240 u40 40) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z775,(R (R Z4754 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1426 91),(R Z5748 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),(R Z6888 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3311 u120 120),(R Z7480 u54 54),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R Z7697 u40 40) u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,(R (R Z4903 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1786 u33 33) u39 39),Z6142,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u101 Z2745 101),(R (R Z7012 u6 6) u40 40),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1133,(R Z5047 u120 120),Z1133,Z1133⟩,⟨Z2201,(R Z6690 u54 54),Z2201,Z2201⟩,⟨(R u57 Z2952 57),(R (R Z7120 u40 40) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4588,Z608,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5427 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,(R Z6803 u54 54),Z2388,Z2388⟩,⟨Z3219,(R Z7284 u54 54),Z3219,Z3219⟩⟩,⟨⟨Z804,(R (R Z4788 u8 8) u72 72),Z804,Z804⟩,⟨Z1505,(R Z5785 u120 120),Z1505,Z1505⟩,⟨(R Z2590 u98 98),(R (R Z6909 u6 6) u40 40),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3353,(R (R Z7519 u54 54) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R Z7729 u94 94),(R u1 Z89 1)⟩,⟨Z1021,Z4943,Z1021,Z1021⟩,⟨Z1828,(R Z6340 u54 54),Z1828,Z1828⟩,⟨Z2824,(R (R Z7034 u6 6) u54 54),Z2824,Z2824⟩⟩,⟨⟨Z484,(R (R Z4020 u8 8) u72 72),Z484,Z484⟩,⟨Z1175,Z5104,Z1175,Z1175⟩,⟨Z2231,(R Z6727 u6 6),Z2231,Z2231⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7157,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),(R Z4680 u120 120),(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u27 Z1377 27),Z5500,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6832 u94 94),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3264,Z7422,Z3264,Z3264⟩⟩,⟨⟨Z830,(R (R Z4815 u8 8) u72 72),Z830,Z830⟩,⟨Z1522,(R Z5863 u120 120),Z1522,Z1522⟩,⟨Z2645,(R (R Z6943 u6 6) u54 54),Z2645,Z2645⟩,⟨Z3432,(R Z7558 u54 54),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3794,Z7796,(R Z164 u8 8)⟩,⟨Z1039,Z4970,Z1039,Z1039⟩,⟨(R Z1866 u98 98),(R Z6462 u40 40),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2868,Z7078,Z2868,Z2868⟩⟩,⟨⟨(R u27 Z522 27),Z4116,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1197,Z5314,Z1197,Z1197⟩,⟨Z2252,Z6746,Z2252,Z2252⟩,⟨Z3095,(R Z7207 u40 40),Z3095,Z3095⟩⟩,⟨⟨Z733,(R (R Z4737 u8 8) u72 72),Z733,Z733⟩,⟨Z1394,Z5624,Z1394,Z1394⟩,⟨Z2471,Z6865,Z2471,Z2471⟩,⟨Z3280,Z7454,Z3280,Z3280⟩⟩,⟨⟨Z905,(R (R Z4851 u8 8) u72 72),Z905,Z905⟩,⟨(R u91 Z1597 91),(R Z6034 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,(R Z6964 u6 6),Z2661,Z2661⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z7666 u40 40),(R u1 Z15 1)⟩,⟨Z936,(R (R (R Z4885 u8 8) u72 72) u120 120),Z936,Z936⟩,⟨(R Z1655 u94 94),(R (R Z6090 u6 6) u54 54),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2694 u120 120),(R (R (R Z6989 u6 6) u54 54) u94 94),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3861,Z7832,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1094 u69 69),Z5026,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u110 Z2144 110),(R (R Z6617 u40 40) u54 54),(R u110 Z2144 110),(R u110 Z2144 110)⟩,⟨(R u121 Z2940 121),(R Z7104 u54 54),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z589,Z4448,Z589,Z589⟩,⟨Z1228,Z5392,Z1228,Z1228⟩,⟨Z2274,Z6788,Z2274,Z2274⟩,⟨(R (R Z3179 u46 46) u54 54),(R Z7247 u94 94),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨Z781,(R (R Z4765 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1430 91),Z5752,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2551 34),(R (R Z6893 u6 6) u40 40),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨(R Z3316 u120 120),(R Z7487 u54 54),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3642,(R (R Z7705 u40 40) u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1002,Z4910,Z1002,Z1002⟩,⟨Z1811,Z6186,Z1811,Z1811⟩,⟨Z2786,(R Z7017 u6 6),Z2786,Z2786⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3891,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1142 u94 94),Z5055,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2217,(R Z6704 u54 54),Z2217,Z2217⟩,⟨(R u121 Z2973 121),(R Z7126 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z612,(R Z4608 u120 120),Z612,Z612⟩,⟨Z1324,Z5442,Z1324,Z1324⟩,⟨(R (R Z2403 u39 39) u45 45),Z6811,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3236,Z7399,Z3236,Z3236⟩⟩,⟨⟨Z810,(R (R Z4797 u8 8) u72 72),Z810,Z810⟩,⟨Z1509,Z5808,Z1509,Z1509⟩,⟨Z2594,(R (R Z6914 u6 6) u54 54),Z2594,Z2594⟩,⟨Z3382,(R Z7536 u54 54),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7769 u40 40),(R u65 Z116 65)⟩,⟨Z1027,Z4949,Z1027,Z1027⟩,⟨Z1838,Z6354,Z1838,Z1838⟩,⟨(R Z2831 u39 39),Z7041,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z496,(R (R (R Z4036 u8 8) u72 72) u120 120),Z496,Z496⟩,⟨Z1180,Z5127,Z1180,Z1180⟩,⟨Z2236,Z6731,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7170 u54 54),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z694 u13 13) u46 46),(R Z4696 u120 120),(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,⟨(R u91 Z1381 91),Z5532,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2445,(R Z6838 u94 94),Z2445,Z2445⟩,⟨Z3268,Z7427,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4823 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),(R Z5871 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2649,(R Z6947 u6 6),Z2649,Z2649⟩,⟨Z3470,(R Z7567 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z177,Z3820,(R Z7801 u40 40),Z177⟩,⟨Z1044,Z4983,Z1044,Z1044⟩,⟨(R Z1870 u98 98),(R Z6482 u54 54),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2884 u40 40),Z7082,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4240 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z5322,Z1201,Z1201⟩,⟨Z2256,Z6752,Z2256,Z2256⟩,⟨Z3100,Z7213,Z3100,Z3100⟩⟩,⟨⟨(R u77 Z752 77),(R (R Z4741 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u27 Z1398 27),(R Z5659 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2475 110),Z6874,(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3284,Z7459,Z3284,Z3284⟩⟩,⟨⟨Z910,(R (R (R Z4855 u8 8) u72 72) u120 120),Z910,Z910⟩,⟨Z1621,(R Z6048 u6 6),Z1621,Z1621⟩,⟨Z2665,(R Z6969 u6 6),Z2665,Z2665⟩,⟨Z3545,(R Z7624 u54 54),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7672,(R u65 Z22 65)⟩,⟨(R u91 Z964 91),(R (R Z4889 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6098 u6 6),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2699 u120 120),(R Z7002 u6 6),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z343,Z3866,Z7848,Z343⟩,⟨Z1100,(R Z5032 u120 120),Z1100,Z1100⟩,⟨(R u110 Z2162 110),(R Z6622 u40 40),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2944 121),(R Z7110 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z596,Z4472,Z596,Z596⟩,⟨(R Z1249 u120 120),Z5405,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u110 Z2371 110),Z6792,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u110 Z3187 110),(R Z7268 u40 40),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z793,(R (R Z4776 u8 8) u72 72),Z793,Z793⟩,⟨Z1469,Z5771,Z1469,Z1469⟩,⟨Z2568,(R (R Z6898 u6 6) u54 54),Z2568,Z2568⟩,⟨Z3320,(R Z7501 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R (R Z7710 u40 40) u94 94),(R u65 Z62 65)⟩,⟨Z1011,Z4916,Z1011,Z1011⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7021 u6 6),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z471,(R (R Z3988 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1146 u94 94),Z5075,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2222,(R Z6717 u6 6),Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R Z7145 u40 40),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z616,Z4624,Z616,Z616⟩,⟨Z1347,(R Z5460 u120 120),Z1347,Z1347⟩,⟨Z2414,(R Z6818 u94 94),Z2414,Z2414⟩,⟨Z3246,Z7407,Z3246,Z3246⟩⟩,⟨⟨Z819,(R (R Z4802 u8 8) u72 72),Z819,Z819⟩,⟨Z1513,Z5831,Z1513,Z1513⟩,⟨Z2621,(R Z6933 u6 6),Z2621,Z2621⟩,⟨Z3388,(R (R Z7543 u40 40) u54 54),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R Z7774 u40 40),(R u65 Z126 65)⟩,⟨Z1031,Z4955,Z1031,Z1031⟩,⟨Z1852,Z6386,Z1852,Z1852⟩,⟨Z2850,Z7052,Z2850,Z2850⟩⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,⟨Z1184,(R Z5189 u120 120),Z1184,Z1184⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨Z3069,Z7193,Z3069,Z3069⟩⟩,⟨⟨(R u77 Z702 77),(R Z4712 u120 120),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1385 91),(R Z5583 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2463 110),(R Z6853 u54 54),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3272,Z7432,Z3272,Z3272⟩⟩,⟨⟨Z883,(R (R (R Z4834 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨(R u91 Z1580 91),Z5974,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2653,(R Z6954 u6 6),Z2653,Z2653⟩,⟨Z3489,(R (R Z7580 u40 40) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3824,(R (R Z7812 u40 40) u54 54),(R Z188 u72 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5012,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6504 u40 40) u94 94),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2923 57),(R Z7087 u40 40),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4304,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,(R Z5336 u120 120),Z1208,Z1208⟩,⟨Z2260,Z6759,Z2260,Z2260⟩,⟨Z3105,Z7229,Z3105,Z3105⟩⟩,⟨⟨Z758,(R (R Z4745 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1402 27),(R Z5713 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2479,Z6879,Z2479,Z2479⟩,⟨Z3294,(R Z7464 u40 40),Z3294,Z3294⟩⟩,⟨⟨Z920,(R (R Z4861 u8 8) u72 72),Z920,Z920⟩,⟨Z1628,(R Z6066 u6 6),Z1628,Z1628⟩,⟨Z2671,(R (R Z6974 u6 6) u40 40),Z2671,Z2671⟩,⟨Z3550,(R Z7636 u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7683,(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u34 Z1729 34) 38),Z6118,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u101 Z2736 101),(R Z7007 u6 6),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3875,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1125,Z5041,Z1125,Z1125⟩,⟨Z2193,Z6650,Z2193,Z2193⟩,⟨(R u57 Z2948 57),(R Z7115 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z604,Z4544,Z604,Z604⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5414 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u110 (R (R Z2379 u102 102) u109 109) 110),(R Z6798 u40 40),(R u110 (R (R Z2379 u102 102) u109 109) 110),(R u110 (R (R Z2379 u102 102) u109 109) 110)⟩,⟨(R u110 Z3198 110),Z7274,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z800,(R (R Z4784 u8 8) u72 72),Z800,Z800⟩,⟨Z1501,Z5776,Z1501,Z1501⟩,⟨Z2580,(R Z6903 u6 6),Z2580,Z2580⟩,⟨Z3339,Z7511,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R Z7716 u94 94),(R u65 Z67 65)⟩,⟨Z1015,Z4928,Z1015,Z1015⟩,⟨(R u34 Z1821 34),Z6324,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2806,(R Z7030 u6 6),Z2806,Z2806⟩⟩,⟨⟨Z480,(R (R Z4004 u8 8) u72 72),Z480,Z480⟩,⟨Z1152,Z5089,Z1152,Z1152⟩,⟨Z2227,(R Z6722 u6 6),Z2227,Z2227⟩,⟨(R u121 Z2981 121),(R Z7150 u40 40),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z650 77),(R Z4660 u120 120),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R Z1356 u94 94),Z5478,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z6826 u54 54),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3259,(R Z7415 u40 40),Z3259,Z3259⟩⟩,⟨⟨Z826,(R (R (R Z4809 u8 8) u72 72) u120 120),Z826,Z826⟩,⟨Z1517,(R Z5853 u120 120),Z1517,Z1517⟩,⟨Z2630,(R (R Z6938 u6 6) u40 40),Z2630,Z2630⟩,⟨Z3415,(R Z7549 u54 54),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z7781,Z141⟩,⟨Z1035,Z4963,Z1035,Z1035⟩,⟨Z1862,(R Z6438 u54 54),Z1862,Z1862⟩,⟨(R (R Z2857 u103 103) u120 120),Z7073,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z509,Z4092,Z509,Z509⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨Z2248,Z6741,Z2248,Z2248⟩,⟨Z3076,(R Z7199 u54 54),Z3076,Z3076⟩⟩,⟨⟨(R u110 Z710 110),Z4732,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1390 91),Z5599,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2467,(R Z6859 u40 40),Z2467,Z2467⟩,⟨Z3276,(R Z7439 u94 94),Z3276,Z3276⟩⟩,⟨⟨Z896,(R (R (R Z4845 u8 8) u72 72) u120 120),Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z6018 u54 54),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2657,(R Z6958 u6 6),Z2657,Z2657⟩,⟨Z3509,(R Z7605 u40 40),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3830,(R (R Z7816 u40 40) u54 54),(R Z192 u72 72)⟩,⟨Z1079,(R Z5017 u120 120),Z1079,Z1079⟩,⟨(R u57 Z2067 57),(R Z6572 u40 40),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R Z7092 u54 54),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨Z1216,Z5366,Z1216,Z1216⟩,⟨Z2265,Z6763,Z2265,Z2265⟩,⟨(R u121 Z3132 121),Z7234,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u77 Z765 77),(R (R Z4749 u8 8) u72 72),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u91 Z1422 91),Z5735,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z6883,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,Z7470,Z3302,Z3302⟩⟩,⟨⟨Z927,(R (R Z4865 u8 8) u72 72),Z927,Z927⟩,⟨Z1641,(R (R Z6071 u6 6) u40 40),Z1641,Z1641⟩,⟨Z2677,(R (R Z6979 u6 6) u54 54),Z2677,Z2677⟩,⟨Z3566,(R Z7642 u94 94),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7663 u40 40),(R u1 Z6 1)⟩,⟨Z933,(R (R Z4876 u8 8) u72 72),Z933,Z933⟩,⟨Z1652,(R Z6084 u6 6),Z1652,Z1652⟩,⟨Z2688,(R (R Z6985 u6 6) u94 94),Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3858,Z7829,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1091 u69 69),Z5022,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2117,(R Z6610 u40 40),Z2117,Z2117⟩,⟨(R u121 Z2937 121),(R Z7099 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z580,(R Z4408 u120 120),Z580,Z580⟩,⟨(R Z1225 u8 8),(R Z5378 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2270,Z6784,Z2270,Z2270⟩,⟨(R u121 Z3149 121),(R Z7241 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z777,(R (R Z4756 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1427 91),(R Z5749 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2532 121),(R Z6889 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3312 u120 120),(R Z7483 u54 54),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7700 u94 94),Z35⟩,⟨Z989,Z4905,Z989,Z989⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6158 u54 54),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2746 101),(R (R (R Z7013 u6 6) u40 40) u54 54),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3881,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1134,Z5048,Z1134,Z1134⟩,⟨Z2205,Z6694,Z2205,Z2205⟩,⟨(R u57 Z2953 57),(R Z7123 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z609,Z4592,Z609,Z609⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5431,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,Z6804,Z2389,Z2389⟩,⟨Z3220,Z7285,Z3220,Z3220⟩⟩,⟨⟨Z806,(R (R Z4789 u8 8) u72 72),Z806,Z806⟩,⟨Z1506,Z5789,Z1506,Z1506⟩,⟨(R Z2591 u98 98),(R Z6910 u6 6),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3355,(R Z7521 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3753,(R (R Z7730 u54 54) u94 94),(R u1 Z92 1)⟩,⟨Z1022,Z4946,Z1022,Z1022⟩,⟨(R u34 Z1832 34),Z6344,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7035 u6 6) u54 54),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z485,(R (R Z4024 u8 8) u72 72),Z485,Z485⟩,⟨Z1176,(R Z5111 u120 120),Z1176,Z1176⟩,⟨Z2232,(R (R Z6728 u6 6) u54 54),Z2232,Z2232⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7164 u54 54),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),Z4684,(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u91 Z1378 91),(R Z5504 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2435,(R Z6834 u94 94),Z2435,Z2435⟩,⟨Z3265,(R Z7423 u94 94),Z3265,Z3265⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4816 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1523,(R Z5865 u120 120),Z1523,Z1523⟩,⟨Z2646,(R Z6944 u6 6),Z2646,Z2646⟩,⟨Z3439,Z7559,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3799,(R Z7798 u40 40),Z165⟩,⟨Z1040,Z4980,Z1040,Z1040⟩,⟨(R Z1867 u98 98),Z6466,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2877,(R Z7079 u54 54),Z2877,Z2877⟩⟩,⟨⟨(R u27 Z531 27),(R Z4176 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1198,Z5318,Z1198,Z1198⟩,⟨Z2253,Z6749,Z2253,Z2253⟩,⟨Z3096,Z7208,Z3096,Z3096⟩⟩,⟨⟨Z742,(R (R Z4738 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1395 27),Z5637,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2472 110),(R Z6866 u54 54),(R u110 Z2472 110),(R u110 Z2472 110)⟩,⟨Z3281,Z7456,Z3281,Z3281⟩⟩,⟨⟨Z906,(R (R Z4852 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1598 91),(R Z6042 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,(R Z6966 u6 6),Z2662,Z2662⟩,⟨Z3522,(R Z7615 u54 54),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3598,Z7668,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z941 27),(R (R Z4886 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1656 u94 94),(R (R Z6092 u6 6) u54 54),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2695 u120 120),(R (R Z6990 u6 6) u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3862,(R Z7843 u54 54),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1095,Z5028,Z1095,Z1095⟩,⟨(R u110 Z2150 110),(R (R Z6618 u40 40) u54 54),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2941 121),Z7105,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z592,(R Z4456 u120 120),Z592,Z592⟩,⟨Z1229,(R Z5399 u120 120),Z1229,Z1229⟩,⟨Z2275,Z6789,Z2275,Z2275⟩,⟨(R Z3180 u54 54),(R Z7262 u54 54),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z783,(R (R Z4766 u8 8) u72 72),Z783,Z783⟩,⟨Z1447,Z5761,Z1447,Z1447⟩,⟨(R u34 Z2557 34),(R Z6894 u6 6),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3317,Z7489,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R Z7707 u40 40) u94 94),(R u1 Z43 1)⟩,⟨Z1003,Z4913,Z1003,Z1003⟩,⟨(R Z1812 u103 103),(R Z6202 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2788,(R Z7018 u6 6),Z2788,Z2788⟩⟩,⟨⟨Z459,(R (R Z3976 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1143 u94 94),Z5060,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2219,(R Z6713 u6 6),Z2219,Z2219⟩,⟨(R u121 Z2974 121),(R Z7127 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z613,Z4612,Z613,Z613⟩,⟨Z1329,Z5443,Z1329,Z1329⟩,⟨(R (R Z2404 u39 39) u45 45),Z6814,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3240,Z7402,Z3240,Z3240⟩⟩,⟨⟨Z813,(R (R Z4799 u8 8) u72 72),Z813,Z813⟩,⟨Z1510,Z5820,Z1510,Z1510⟩,⟨Z2600,(R Z6915 u6 6),Z2600,Z2600⟩,⟨Z3384,(R Z7539 u40 40),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3757,(R Z7771 u40 40),(R u65 Z117 65)⟩,⟨Z1028,Z4952,Z1028,Z1028⟩,⟨Z1849,(R Z6370 u40 40),Z1849,Z1849⟩,⟨Z2843,(R Z7045 u40 40),Z2843,Z2843⟩⟩,⟨⟨Z497,(R (R Z4040 u8 8) u72 72),Z497,Z497⟩,⟨Z1181,Z5139,Z1181,Z1181⟩,⟨Z2239,Z6733,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7171 u54 54),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4700,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1382 91),Z5533,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2454,(R Z6848 u40 40),Z2454,Z2454⟩,⟨Z3269,Z7429,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4826 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1560 27),(R Z5954 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2650,(R Z6950 u6 6),Z2650,Z2650⟩,⟨Z3471,(R Z7570 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z182,Z3821,(R Z7802 u40 40),Z182⟩,⟨(R (R Z1065 u5 5) u53 53),Z4992,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u101 Z1899 101),Z6486,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2885 u40 40) u54 54),Z7083,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,(R Z5323 u120 120),Z1202,Z1202⟩,⟨Z2257,(R Z6753 u94 94),Z2257,Z2257⟩,⟨Z3101,Z7215,Z3101,Z3101⟩⟩,⟨⟨(R u77 Z753 77),(R (R Z4742 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u27 Z1399 27),Z5661,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2476 110),(R Z6875 u54 54),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3289,Z7460,Z3289,Z3289⟩⟩,⟨⟨Z913,(R (R Z4856 u8 8) u72 72),Z913,Z913⟩,⟨Z1622,(R Z6050 u6 6),Z1622,Z1622⟩,⟨Z2666,(R Z6970 u6 6),Z2666,Z2666⟩,⟨Z3546,Z7625,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7679 u54 54),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6100 u6 6),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2729 101),(R Z7004 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3868,(R Z7849 u54 54),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1106,Z5033,Z1106,Z1106⟩,⟨(R Z2167 u98 98),(R Z6624 u40 40),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2945 121),Z7111,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z598,(R Z4500 u120 120),Z598,Z598⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5408 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u110 Z2374 110),Z6793,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u110 Z3192 110),(R (R Z7269 u40 40) u54 54),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z796,(R (R Z4777 u8 8) u72 72),Z796,Z796⟩,⟨(R u77 Z1487 77),Z5772,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2571,(R Z6899 u6 6),Z2571,Z2571⟩,⟨Z3321,(R Z7504 u40 40),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R (R Z7711 u40 40) u94 94),(R u65 Z63 65)⟩,⟨Z1012,(R Z4917 u120 120),Z1012,Z1012⟩,⟨(R Z1817 u103 103),(R Z6318 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7027 u6 6),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z472,(R (R Z3992 u8 8) u72 72),Z472,Z472⟩,⟨(R Z1147 u94 94),Z5077,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2223,(R Z6718 u6 6),Z2223,Z2223⟩,⟨(R u121 Z2978 121),(R Z7147 u40 40),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z617,(R Z4636 u120 120),Z617,Z617⟩,⟨Z1353,Z5462,Z1353,Z1353⟩,⟨Z2415,(R Z6821 u40 40),Z2415,Z2415⟩,⟨Z3247,(R Z7408 u54 54),Z3247,Z3247⟩⟩,⟨⟨Z822,(R (R Z4803 u8 8) u72 72),Z822,Z822⟩,⟨Z1514,(R Z5834 u120 120),Z1514,Z1514⟩,⟨Z2623,(R Z6934 u6 6),Z2623,Z2623⟩,⟨Z3390,(R Z7544 u40 40),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R Z7775 u40 40),(R u65 Z127 65)⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨Z1853,Z6388,Z1853,Z1853⟩,⟨(R (R Z2853 u103 103) u120 120),Z7068,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,⟨Z1186,Z5194,Z1186,Z1186⟩,⟨Z2243,(R Z6737 u94 94),Z2243,Z2243⟩,⟨Z3073,(R Z7194 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R u110 (R u77 Z704 77) 110),(R Z4716 u120 120),(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,⟨(R u91 Z1387 91),Z5587,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2464 110),Z6854,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3273,Z7433,Z3273,Z3273⟩⟩,⟨⟨Z885,(R (R Z4836 u8 8) u72 72),Z885,Z885⟩,⟨(R u91 Z1584 91),Z5982,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,(R Z6955 u6 6),Z2654,Z2654⟩,⟨Z3491,(R (R Z7585 u54 54) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3825,(R Z7813 u40 40),(R Z189 u72 72)⟩,⟨Z1070,Z5013,Z1070,Z1070⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z6514 u94 94),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2929 57),Z7088,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,Z5339,Z1210,Z1210⟩,⟨Z2261,Z6760,Z2261,Z2261⟩,⟨(R u57 Z3106 57),(R Z7230 u40 40),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z759,(R (R Z4746 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1403 27),(R Z5721 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2480,Z6880,Z2480,Z2480⟩,⟨Z3296,(R (R Z7465 u40 40) u54 54),Z3296,Z3296⟩⟩,⟨⟨Z922,(R (R Z4862 u8 8) u72 72),Z922,Z922⟩,⟨Z1629,(R Z6068 u6 6),Z1629,Z1629⟩,⟨Z2673,(R Z6975 u6 6),Z2673,Z2673⟩,⟨Z3551,(R Z7639 u94 94),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,Z7684,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6122,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u101 Z2738 101),(R Z7008 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z2194,Z6652,Z2194,Z2194⟩,⟨(R u57 Z2949 57),Z7116,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5420,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R (R Z2380 u102 102) u109 109) 110),Z6799,(R u110 (R (R Z2380 u102 102) u109 109) 110),(R u110 (R (R Z2380 u102 102) u109 109) 110)⟩,⟨(R u110 Z3201 110),(R Z7275 u54 54),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4785 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1502,Z5780,Z1502,Z1502⟩,⟨Z2582,(R Z6904 u6 6),Z2582,Z2582⟩,⟨Z3341,(R (R Z7514 u40 40) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R Z7717 u94 94),(R u65 Z69 65)⟩,⟨Z1016,Z4939,Z1016,Z1016⟩,⟨(R u34 Z1822 34),Z6332,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2811,(R (R Z7031 u6 6) u54 54),Z2811,Z2811⟩⟩,⟨⟨Z481,(R (R Z4008 u8 8) u72 72),Z481,Z481⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨Z2228,(R (R Z6723 u6 6) u40 40),Z2228,Z2228⟩,⟨(R u121 Z2982 121),(R Z7151 u40 40),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u77 Z656 77),Z4664,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R Z1358 u94 94),(R Z5490 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2430 u103 103) u109 109),Z6827,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3260,Z7416,Z3260,Z3260⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4810 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1518,Z5854,Z1518,Z1518⟩,⟨Z2641,(R Z6939 u6 6),Z2641,Z2641⟩,⟨Z3417,Z7550,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3786,(R Z7788 u54 54),Z161⟩,⟨Z1036,Z4964,Z1036,Z1036⟩,⟨Z1863,Z6442,Z1863,Z1863⟩,⟨(R Z2858 u103 103),(R Z7074 u40 40),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z510,Z4096,Z510,Z510⟩,⟨Z1194,(R Z5231 u120 120),Z1194,Z1194⟩,⟨Z2249,Z6743,Z2249,Z2249⟩,⟨Z3077,Z7200,Z3077,Z3077⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4733 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1391 91),(R Z5604 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2468,(R (R Z6860 u40 40) u54 54),Z2468,Z2468⟩,⟨Z3277,(R (R Z7441 u54 54) u94 94),Z3277,Z3277⟩⟩,⟨⟨Z898,(R (R Z4846 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z6020 u54 54),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,(R Z6959 u6 6),Z2658,Z2658⟩,⟨Z3512,(R (R Z7609 u40 40) u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3832,(R Z7817 u40 40),(R Z193 u72 72)⟩,⟨Z1081,Z5018,Z1081,Z1081⟩,⟨(R u121 Z2093 121),Z6588,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z7093,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z574,Z4388,Z574,Z574⟩,⟨Z1219,Z5367,Z1219,Z1219⟩,⟨Z2266,Z6779,Z2266,Z2266⟩,⟨(R u121 Z3136 121),(R Z7235 u54 54),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u77 Z766 77),(R (R Z4750 u8 8) u72 72),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u91 Z1423 91),Z5737,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),(R Z6884 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3303,(R Z7471 u54 54),Z3303,Z3303⟩⟩,⟨⟨Z929,(R (R Z4866 u8 8) u72 72),Z929,Z929⟩,⟨Z1642,(R (R Z6072 u6 6) u40 40),Z1642,Z1642⟩,⟨Z2681,(R Z6980 u6 6),Z2681,Z2681⟩,⟨Z3568,(R Z7657 u54 54),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R (R Z7664 u40 40) u54 54),(R u1 Z9 1)⟩,⟨Z934,(R (R Z4880 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1653 u94 94),(R Z6086 u6 6),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2689,(R (R Z6987 u6 6) u94 94),Z2689,Z2689⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3859,(R Z7830 u54 54),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1092 u69 69),Z5023,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u34 Z2132 34),(R Z6614 u40 40),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2938 121),Z7100,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z583,Z4424,Z583,Z583⟩,⟨(R Z1226 u8 8),Z5379,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2271,(R Z6785 u40 40),Z2271,Z2271⟩,⟨(R Z3155 u109 109),(R Z7243 u94 94),(R Z3155 u109 109),(R Z3155 u109 109)⟩⟩,⟨⟨Z778,(R (R Z4757 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1428 91),Z5750,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,(R (R Z6890 u6 6) u94 94),Z2537,Z2537⟩,⟨(R Z3314 u120 120),Z7485,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R Z7702 u54 54) u94 94),(R u1 Z37 1)⟩,⟨Z995,Z4907,Z995,Z995⟩,⟨(R (R Z1788 u33 33) u39 39),Z6162,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2748,(R (R Z7014 u6 6) u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1137,(R Z5051 u120 120),Z1137,Z1137⟩,⟨Z2207,Z6696,Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R Z7124 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z610,Z4596,Z610,Z610⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5432,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,(R Z6807 u94 94),Z2392,Z2392⟩,⟨Z3233,(R Z7287 u54 54),Z3233,Z3233⟩⟩,⟨⟨Z807,(R (R Z4793 u8 8) u72 72),Z807,Z807⟩,⟨Z1507,Z5793,Z1507,Z1507⟩,⟨(R Z2592 u98 98),(R Z6912 u6 6),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3357,(R Z7531 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3754,(R (R Z7731 u54 54) u94 94),(R u1 Z101 1)⟩,⟨Z1025,Z4947,Z1025,Z1025⟩,⟨(R u34 Z1833 34),Z6346,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7036 u6 6),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z486,(R (R Z4028 u8 8) u72 72),Z486,Z486⟩,⟨Z1177,Z5115,Z1177,Z1177⟩,⟨Z2233,(R Z6729 u6 6),Z2233,Z2233⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7167 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4688,Z671,Z671⟩,⟨(R u91 Z1379 91),(R Z5505 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2441,(R Z6835 u94 94),Z2441,Z2441⟩,⟨Z3266,Z7425,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4818 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),(R Z5869 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2647,(R Z6945 u6 6),Z2647,Z2647⟩,⟨Z3456,(R Z7564 u54 54),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3800,(R Z7799 u40 40),(R Z166 u8 8)⟩,⟨Z1041,Z4981,Z1041,Z1041⟩,⟨(R Z1868 u98 98),Z6474,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2880 u40 40) u54 54),Z7080,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u91 Z541 91),Z4180,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z5320,Z1199,Z1199⟩,⟨Z2254,Z6750,Z2254,Z2254⟩,⟨Z3098,Z7211,Z3098,Z3098⟩⟩,⟨⟨Z744,(R (R Z4739 u8 8) u72 72),Z744,Z744⟩,⟨(R u27 Z1396 27),(R Z5649 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2473 110),Z6867,(R u110 Z2473 110),(R u110 Z2473 110)⟩,⟨Z3282,Z7457,Z3282,Z3282⟩⟩,⟨⟨Z908,(R (R Z4853 u8 8) u72 72),Z908,Z908⟩,⟨Z1606,(R Z6044 u6 6),Z1606,Z1606⟩,⟨Z2663,(R Z6967 u6 6),Z2663,Z2663⟩,⟨Z3524,Z7616,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3599,Z7669,(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R (R Z4887 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1657,(R Z6094 u6 6),Z1657,Z1657⟩,⟨(R Z2696 u120 120),(R (R Z6991 u6 6) u94 94),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3863,(R Z7846 u54 54),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1096,Z5029,Z1096,Z1096⟩,⟨(R u110 Z2155 110),(R (R Z6619 u40 40) u54 54),(R u110 Z2155 110),(R u110 Z2155 110)⟩,⟨(R u121 Z2942 121),(R Z7107 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z593,Z4464,Z593,Z593⟩,⟨Z1232,Z5403,Z1232,Z1232⟩,⟨(R u110 Z2367 110),(R Z6790 u54 54),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R Z3181 u46 46),(R Z7265 u40 40),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z784,(R (R Z4767 u8 8) u72 72),Z784,Z784⟩,⟨Z1449,Z5765,Z1449,Z1449⟩,⟨(R u34 Z2561 34),(R Z6896 u6 6),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3318,(R Z7493 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3645,(R (R Z7708 u40 40) u94 94),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1005,Z4914,Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z6206,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2797,(R (R Z7019 u6 6) u54 54),Z2797,Z2797⟩⟩,⟨⟨Z462,(R (R Z3980 u8 8) u72 72),Z462,Z462⟩,⟨Z1144,Z5062,Z1144,Z1144⟩,⟨Z2220,(R Z6714 u6 6),Z2220,Z2220⟩,⟨(R u121 Z2975 121),(R Z7142 u54 54),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z614,Z4616,Z614,Z614⟩,⟨Z1330,Z5452,Z1330,Z1330⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6815 u54 54),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3241,(R Z7403 u40 40),Z3241,Z3241⟩⟩,⟨⟨Z815,(R (R Z4800 u8 8) u72 72),Z815,Z815⟩,⟨Z1511,(R Z5828 u120 120),Z1511,Z1511⟩,⟨Z2606,(R Z6916 u6 6),Z2606,Z2606⟩,⟨Z3385,(R Z7541 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7772 u40 40),(R u65 Z118 65)⟩,⟨Z1029,Z4953,Z1029,Z1029⟩,⟨Z1850,(R Z6372 u40 40),Z1850,Z1850⟩,⟨Z2845,(R Z7050 u54 54),Z2845,Z2845⟩⟩,⟨⟨Z500,(R (R Z4044 u8 8) u72 72),Z500,Z500⟩,⟨Z1182,Z5141,Z1182,Z1182⟩,⟨Z2240,Z6734,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7188,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4704,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1383 91),(R Z5538 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2460 u40 40),Z6849,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3270,Z7430,Z3270,Z3270⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4827 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1566 27),(R Z5956 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2651,(R (R Z6951 u6 6) u40 40),Z2651,Z2651⟩,⟨Z3472,Z7574,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z183,Z3822,(R (R Z7809 u40 40) u54 54),Z183⟩,⟨(R (R Z1066 u5 5) u53 53),Z5003,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u109 109),Z6488,(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u109 109),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u109 109)⟩,⟨(R u57 Z2915 57),(R Z7084 u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4296,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1205,Z5324,Z1205,Z1205⟩,⟨Z2258,(R Z6756 u40 40),Z2258,Z2258⟩,⟨Z3102,Z7223,Z3102,Z3102⟩⟩,⟨⟨(R u77 Z754 77),(R (R Z4743 u8 8) u72 72),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u27 Z1400 27),(R Z5668 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2477 110),Z6876,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3291,(R Z7461 u40 40),Z3291,Z3291⟩⟩,⟨⟨Z914,(R (R Z4857 u8 8) u72 72),Z914,Z914⟩,⟨Z1626,(R Z6052 u6 6),Z1626,Z1626⟩,⟨Z2667,(R (R Z6971 u6 6) u94 94),Z2667,Z2667⟩,⟨Z3547,(R Z7634 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7680,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6102,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2732 101),(R Z7005 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3873,(R Z7850 u54 54),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1122,Z5035,Z1122,Z1122⟩,⟨Z2170,(R Z6642 u54 54),Z2170,Z2170⟩,⟨Z2946,Z7113,Z2946,Z2946⟩⟩,⟨⟨Z600,Z4512,Z600,Z600⟩,⟨(R (R Z1251 u72 72) u120 120),Z5409,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u110 (R (R Z2376 u102 102) u109 109) 110),Z6794,(R u110 (R (R Z2376 u102 102) u109 109) 110),(R u110 (R (R Z2376 u102 102) u109 109) 110)⟩,⟨Z3195,(R Z7270 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4781 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u77 Z1493 77),Z5774,(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨Z2574,(R Z6900 u6 6),Z2574,Z2574⟩,⟨Z3323,Z7505,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7713 u94 94),(R u65 Z64 65)⟩,⟨Z1013,Z4918,Z1013,Z1013⟩,⟨Z1818,(R Z6320 u40 40),Z1818,Z1818⟩,⟨(R Z2804 u102 102),(R (R Z7028 u6 6) u54 54),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z475,(R (R Z3996 u8 8) u72 72),Z475,Z475⟩,⟨Z1148,Z5082,Z1148,Z1148⟩,⟨Z2224,(R Z6719 u6 6),Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R Z7148 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4640,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1354 u94 94),Z5463,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2418,Z6822,Z2418,Z2418⟩,⟨Z3252,Z7410,Z3252,Z3252⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4805 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1515,(R Z5847 u120 120),Z1515,Z1515⟩,⟨Z2626,(R (R Z6935 u6 6) u94 94),Z2626,Z2626⟩,⟨Z3412,(R Z7545 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,Z7778,(R u65 Z129 65)⟩,⟨Z1033,Z4957,Z1033,Z1033⟩,⟨Z1854,(R Z6390 u54 54),Z1854,Z1854⟩,⟨(R (R Z2855 u103 103) u120 120),Z7069,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,⟨Z1188,Z5197,Z1188,Z1188⟩,⟨Z2244,Z6739,Z2244,Z2244⟩,⟨Z3074,Z7197,Z3074,Z3074⟩⟩,⟨⟨(R u110 (R u77 Z706 77) 110),(R Z4720 u120 120),(R u110 (R u77 Z706 77) 110),(R u110 (R u77 Z706 77) 110)⟩,⟨(R u91 Z1388 91),Z5596,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2465 110),(R Z6856 u40 40),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3274,(R Z7435 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z892,(R (R Z4838 u8 8) u72 72),Z892,Z892⟩,⟨(R u91 Z1585 91),(R Z5998 u40 40),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2655,(R (R Z6956 u6 6) u54 54),Z2655,Z2655⟩,⟨Z3493,(R Z7586 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3828,(R Z7814 u40 40),(R Z190 u72 72)⟩,⟨Z1072,Z5014,Z1072,Z1072⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z6516 u94 94),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2930 121),Z7090,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4312,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1212,Z5346,Z1212,Z1212⟩,⟨Z2262,(R Z6761 u54 54),Z2262,Z2262⟩,⟨(R u57 Z3112 57),Z7231,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u77 Z761 77),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u27 Z1404 27),Z5731,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2481,(R Z6881 u54 54),Z2481,Z2481⟩,⟨Z3297,(R Z7466 u40 40),Z3297,Z3297⟩⟩,⟨⟨Z924,(R (R Z4863 u8 8) u72 72),Z924,Z924⟩,⟨Z1631,(R (R Z6069 u6 6) u40 40),Z1631,Z1631⟩,⟨Z2675,(R Z6977 u6 6),Z2675,Z2675⟩,⟨Z3563,(R (R Z7640 u54 54) u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7685 u54 54),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R (R Z4901 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,(R Z6138 u40 40),Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R (R Z7009 u6 6) u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1128,(R Z5043 u120 120),Z1128,Z1128⟩,⟨Z2197,(R Z6678 u54 54),Z2197,Z2197⟩,⟨(R u57 Z2950 57),Z7117,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z606,(R Z4576 u120 120),Z606,Z606⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5422,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z6801,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨(R Z3206 u94 94),Z7276,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4786 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1503,(R Z5783 u120 120),Z1503,Z1503⟩,⟨Z2585,(R Z6905 u6 6),Z2585,Z2585⟩,⟨Z3351,(R Z7515 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3732,(R (R Z7724 u54 54) u94 94),(R Z87 u98 98)⟩,⟨Z1018,Z4941,Z1018,Z1018⟩,⟨Z1826,Z6336,Z1826,Z1826⟩,⟨Z2813,(R Z7032 u6 6),Z2813,Z2813⟩⟩,⟨⟨Z482,(R (R Z4012 u8 8) u72 72),Z482,Z482⟩,⟨Z1161,Z5091,Z1161,Z1161⟩,⟨Z2229,(R Z6724 u6 6),Z2229,Z2229⟩,⟨Z2998,Z7154,Z2998,Z2998⟩⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z4668,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u27 Z1364 27),Z5491,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6828,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3262,(R Z7420 u54 54),Z3262,Z3262⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4811 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1519,(R Z5857 u120 120),Z1519,Z1519⟩,⟨Z2642,(R Z6941 u6 6),Z2642,Z2642⟩,⟨Z3418,Z7551,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3787,Z7793,(R Z162 u8 8)⟩,⟨Z1037,Z4968,Z1037,Z1037⟩,⟨Z1864,(R Z6450 u94 94),Z1864,Z1864⟩,⟨Z2864,Z7075,Z2864,Z2864⟩⟩,⟨⟨Z511,(R Z4108 u120 120),Z511,Z511⟩,⟨Z1195,(R Z5264 u120 120),Z1195,Z1195⟩,⟨Z2250,Z6744,Z2250,Z2250⟩,⟨Z3092,Z7201,Z3092,Z3092⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4735 u8 8) u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1392 91),Z5606,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2469,(R Z6861 u40 40),Z2469,Z2469⟩,⟨Z3278,(R Z7443 u94 94),Z3278,Z3278⟩⟩,⟨⟨Z901,(R (R Z4847 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1592 91),(R Z6030 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2659,(R Z6962 u6 6),Z2659,Z2659⟩,⟨Z3517,(R Z7610 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3833,(R Z7824 u54 54),(R (R Z294 u69 69) u72 72)⟩,⟨Z1083,Z5019,Z1083,Z1083⟩,⟨(R u121 Z2100 121),(R Z6590 u54 54),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),Z7095,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z576,Z4392,Z576,Z576⟩,⟨(R Z1222 u8 8),Z5372,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2267,Z6780,Z2267,Z2267⟩,⟨(R u121 Z3138 121),Z7236,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,(R (R Z4752 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1424 91),Z5744,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),(R Z6886 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3306,Z7472,Z3306,Z3306⟩⟩,⟨⟨Z930,(R (R Z4867 u8 8) u72 72),Z930,Z930⟩,⟨Z1649,(R Z6074 u6 6),Z1649,Z1649⟩,⟨Z2682,(R Z6981 u6 6),Z2682,Z2682⟩,⟨Z3569,Z7659,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29077 ok29077)
