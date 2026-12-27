import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s21110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080950779504295966) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 8707854071681992327180) (lf 26940786663461) (lf 26940786663461)) (lf 981902380739747986) (lf 974935)) (node (node (lf 5436219407) (lf 9298239982621621616704) (lf 5436219407) (lf 5436219407)) (node (lf 4362477615) (lf 8781641049076476379150) (lf 4362477615) (lf 4362477615)) (lf 1826911) (lf 70926621089889)) (node (node (lf 102815008776339) (lf 1112497969141694478) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622825) (lf 87966299422752) (lf 16711622825) (lf 16711622825)) (lf 1108016365720846534) (lf 3440955)) (node (node (lf 122608365592731) (lf 6051171644292049518604) (lf 122608365592731) (lf 122608365592731)) (node (lf 117661570228358) (lf 120952453726268) (lf 117661570228358) (lf 117661570228358)) (lf 9372026984762366017742) (lf 3506547))) (node (node (node (lf 1409392645) (lf 8855301941074556616748) (lf 1409392645) (lf 1409392645)) (node (lf 128655344107682) (lf 8191048001141289992206) (lf 128655344107682) (lf 128655344107682)) (lf 14967038151) (lf 17114816699)) (node (node (lf 83417800140907063963435012) (lf 9372026969911710318676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080969475564880040) (lf 792714902304587796) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8265145767599913156766) (lf 3318163)) (node (node (lf 51129237069837) (lf 1112485875721568288) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 1153009474127659040) (lf 4362592287) (lf 4362592287)) (lf 6778593321) (lf 3457353)) (node (node (lf 123705863954589) (lf 8117234002149041668108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1794253) (lf 9445723866517553774662) (lf 1794253) (lf 1794253)) (lf 62129856716849) (lf 1080950779504255006))) (node (node (node (lf 1376390) (lf 9372062976718496792620) (lf 1376390) (lf 1376390)) (node (lf 11611185293) (lf 8117306060842591354894) (lf 11611185293) (lf 11611185293)) (lf 136354475983000) (lf 1153060609606910172)) (node (node (lf 5838675991) (lf 9298276037806919712880) (lf 5838675991) (lf 5838675991)) (node (lf 828761849185206420) (lf 7305631313796454940698) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101321437) (lf 3195157)) (node (node (lf 121506572230797) (lf 1062947930162167856) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221944865) (lf 1062939679261327396) (lf 35738221944865) (lf 35738221944865)) (lf 2056427) (lf 3195229)) (node (node (lf 1859747) (lf 6493992581253686394892) (lf 1859747) (lf 1859747)) (lf 15906611405) (lf 132507124990128) (lf 9372026936926361485336))) (node (node (node (lf 5301854223) (lf 8855473082258443518004) (lf 5301854223) (lf 5301854223)) (node (lf 11879702671) (lf 1062927584633257998) (lf 11879702671) (lf 11879702671)) (lf 1810525) (lf 9408965512754617893054)) (node (node (lf 10805780629) (lf 76971183071244) (lf 10805780629) (lf 10805780629)) (node (lf 2023615) (lf 1062934181703188506) (lf 2023615) (lf 2023615)) (lf 7315693667) (lf 3490079)) (node (node (lf 52228882915343) (lf 135802974240838) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027619828400288) (lf 1153018270220681264) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 139104127590573) (lf 3309929)) (node (node (lf 125906229502117) (lf 990868890009960460) (lf 125906229502117) (lf 125906229502117)) (lf 13893165199) (lf 1859763) (lf 9371756723147742019612)))) (node (node (node (node (lf 90119) (lf 8486313014205142695976) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 8781713105571002810380) (lf 11342766245) (lf 11342766245)) (lf 1745107) (lf 2023639)) (node (node (lf 5436219425) (lf 9372081002112122585152) (lf 5436219425) (lf 5436219425)) (node (lf 4362477609) (lf 8781713106670514438158) (lf 4362477609) (lf 4362477609)) (lf 69825498701855) (lf 116061638510497148122693696)) (node (node (lf 981886983952629915) (lf 1112510063769780238) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 1071944679626866720) (lf 12819325083) (lf 12819325083)) (lf 7584145509) (lf 3309885)) (node (node (lf 8191075032088930599054) (lf 639588118269378572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5436416071) (lf 140746078945340) (lf 5436416071) (lf 5436416071)) (lf 9372026984762097385646) (lf 3187075))) (node (node (node (lf 4764852231) (lf 8855392013067104190508) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 6493974567954688507918) (lf 26941055082509) (lf 26941055082509)) (lf 9076798001593970114710) (lf 68727732019293)) (node (node (lf 83418980840616371656237060) (lf 9298240000213807661152) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417827) (lf 81369229656084) (lf 417827) (lf 417827)) (lf 1843297) (lf 3383707)) (node (node (lf 51129505521685) (lf 135800424103968) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341871) (lf 8781650066171335786528) (lf 8523341871) (lf 8523341871)) (lf 1925227) (lf 3260747)) (node (node (lf 123708011454621) (lf 693631313797922828) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 9445795924111591833670) (lf 1925339) (lf 1925339)) (lf 70926084186193) (lf 123151745351747))) (node (node (node (lf 122891) (lf 9298167915131978907694) (lf 122891) (lf 122891)) (node (lf 130304007577765) (lf 792711603769704462) (lf 130304007577765) (lf 130304007577765)) (lf 6241869907) (lf 70927023726687)) (node (node (lf 10671546503) (lf 639588116323221516) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 8707583863400931000346) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101321377) (lf 3375385)) (node (node (lf 121506572181645) (lf 1153018270221000752) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 96762392444976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68727060930661) (lf 3342685)) (node (node (lf 88253503491431971867082756) (lf 8191093036038052151308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5436465223) (lf 111830139851395718072385586) (lf 8486258964412544385052))) (node (node (node (lf 113811198697607) (lf 8855301948771138011194) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458762415) (lf 8117459183229922230286) (lf 131404458762415) (lf 131404458762415)) (lf 68725987057693) (lf 70927023841345)) (node (node (lf 1253525) (lf 1112510063635562508) (lf 1253525) (lf 1253525)) (node (lf 1515577) (lf 738678305187987488) (lf 1515577) (lf 1515577)) (lf 64328745918501) (lf 3260709)) (node (node (lf 88521357615247) (lf 1112518863621029958) (lf 88521357615247) (lf 88521357615247)) (node (lf 15302557900) (lf 9445723854422925869104) (lf 15302557900) (lf 15302557900)) (lf 9298240007368015970476) (lf 3260781)) (node (node (lf 1026919682631049378) (lf 1152998479011217420) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1071978770998018190) (lf 7852433461) (lf 8486457122796149047324)))) (node (node (node (node (lf 286739) (lf 8855473075661373751336) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 666610815545278478) (lf 12416589993) (lf 12416589993)) (lf 14832803989) (lf 8389615675)) (node (node (lf 10134659219) (lf 1080989262411497544) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 693635711844433940) (lf 106114751783081) (lf 106114751783081)) (lf 140202833862875) (lf 9482770506747171569856)) (node (node (lf 18143888236565) (lf 806241100255068180) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026805) (lf 8191246169420499304480) (lf 35738222026805) (lf 35738222026805)) (lf 7584145481) (lf 3522881)) (node (node (lf 1318945) (lf 8781289767206029213708) (lf 1318945) (lf 1318945)) (node (lf 876621) (lf 990900775847329862) (lf 876621) (lf 876621)) (lf 70926084202605) (lf 3383707))) (node (node (node (lf 1368199) (lf 8855446056262632734764) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 8117288046444081840142) (lf 59926672416781) (lf 59926672416781)) (lf 15101255833) (lf 68727329366109)) (node (node (lf 117110136316053) (lf 9372081019704308629600) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466531) (lf 990873288056635412) (lf 1466531) (lf 1466531)) (lf 70925010329681) (lf 3260685)) (node (node (lf 33537050976269) (lf 98417297031204) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 8707655926492527198244) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 3211601)) (node (node (lf 1008911880453079196) (lf 720652910220017676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7315529805) (lf 1153042459476590672) (lf 7315529805) (lf 7315529805)) (lf 8657969201) (lf 6346382606463792283672))) (node (node (node (lf 81000834017453136196747268) (lf 8855301945472603127860) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 8191147080333092323342) (lf 1433647) (lf 1433647)) (lf 14967087323) (lf 141304358985951)) (node (node (lf 1261025489527685140) (lf 806232303625043980) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564857) (lf 8191147086930162090010) (lf 1564857) (lf 1564857)) (lf 17248821409) (lf 3490073)) (node (node (lf 990878240020267148) (lf 5369200691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288670369) (lf 1071953475719888944) (lf 106115288670369) (lf 106115288670369)) (lf 110016382146554406048989228) (lf 3318163)) (node (node (lf 88255274414894044227608580) (lf 792710505600253964) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6375989319) (lf 2007251) (lf 9297933718055750565916))) (node (node (node (lf 113261375774854) (lf 8855401031261475225664) (lf 113261375774854) (lf 113261375774854)) (node (lf 12819226767) (lf 9445624756539425865742) (lf 12819226767) (lf 12819226767)) (lf 105181121531399715726917660) (lf 70927023743073)) (node (node (lf 1515673) (lf 1153057303689166860) (lf 1515673) (lf 1515673)) (node (lf 12953526453) (lf 7305703374689027883040) (lf 12953526453) (lf 12953526453)) (lf 134706081079461) (lf 3440943)) (node (node (lf 122606352326807) (lf 135804584968272) (lf 122606352326807) (lf 122606352326807)) (node (lf 15302557900) (lf 9445795912016963928112) (lf 15302557900) (lf 15302557900)) (lf 69826572574767) (lf 3211631)) (node (node (lf 11745435815) (lf 8707754992490189996044) (lf 11745435815) (lf 11745435815)) (lf 7583965257) (lf 16980549861) (lf 9298194926834138529820)))) (node (node (node (node (lf 1204359) (lf 7084333445201925619756) (lf 1204359) (lf 1204359)) (node (lf 15772115117) (lf 693632411967373326) (lf 15772115117) (lf 15772115117)) (lf 1761367) (lf 16980599003)) (node (node (lf 14161240211) (lf 1117024657037197384) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 7305631310497920057364) (lf 132504104607913) (lf 132504104607913)) (lf 140202699579599) (lf 3162371)) (node (node (lf 15944730714125) (lf 1112477079225761818) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 990879885126402080) (lf 68723570810909) (lf 68723570810909)) (lf 8121098341) (lf 3227975)) (node (node (lf 6509830175) (lf 6493920523659648335884) (lf 6509830175) (lf 6509830175)) (node (lf 876611) (lf 1153030364848586822) (lf 876611) (lf 876611)) (lf 7584211025) (lf 864776894858919964))) (node (node (node (lf 13355835527) (lf 8855473077860397006892) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 6493992582353198022670) (lf 59927477723149) (lf 59927477723149)) (lf 16711852185) (lf 141304224719069)) (node (node (lf 954862087250813074) (lf 9298240002412830916708) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661720085) (lf 1153002877057892372) (lf 33538661720085) (lf 33538661720085)) (lf 53332555735073) (lf 3211535)) (node (node (lf 88521223397525) (lf 135801497681968) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819226783) (lf 891802891542118436) (lf 12819226783) (lf 12819226783)) (lf 16040943843) (lf 3227987)) (node (node (lf 2617548835) (lf 8191075021639542636556) (lf 2617548835) (lf 2617548835)) (node (lf 7315496973) (lf 1071986461069115472) (lf 7315496973) (lf 7315496973)) (lf 132507192107185) (lf 9298023787849274884120))) (node (node (node (lf 13691617421) (lf 1116991671688036404) (lf 13691617421) (lf 13691617421)) (node (lf 61027123585039) (lf 891790796243042318) (lf 61027123585039) (lf 61027123585039)) (lf 14967070875) (lf 140203773386943)) (node (node (lf 88520954929301) (lf 1112485874379390988) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564851) (lf 891797393983979546) (lf 1564851) (lf 1564851)) (lf 15369789603) (lf 3244315)) (node (node (lf 52229017165851) (lf 140749501890620) (lf 52229017165851) (lf 52229017165851)) (node (lf 869299194036617376) (lf 990888681219424304) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507057823917) (lf 3539297)) (node (node (lf 125906229436579) (lf 8781442889593360089100) (lf 125906229436579) (lf 125906229436579)) (lf 6375989263) (lf 2056419) (lf 8412526031313100505116))) (node (node (node (lf 3288457229) (lf 9298167925027583557696) (lf 3288457229) (lf 3288457229)) (node (lf 131404458745999) (lf 1071934784022380558) (lf 131404458745999) (lf 131404458745999)) (lf 9298167940976811344076) (lf 70926889590881)) (node (node (lf 85232590957988797898440714) (lf 806234502782550030) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 8707655924293503942688) (lf 12953526441) (lf 12953526441)) (lf 1892455) (lf 3359031)) (node (node (lf 87421577519247) (lf 135805658841168) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821735768226848834) (lf 999907975236206652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 110621361578709332567638062) (lf 3342703)) (node (node (lf 11745419399) (lf 999876089399083020) (lf 11745419399) (lf 11745419399)) (lf 102157552558725185994768402) (lf 16443547829) (lf 9371720695450234617886))))) (node (node (node (node (node (lf 155653) (lf 9298167906335885885470) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 8781641047976964751372) (lf 31339370061861) (lf 31339370061861)) (lf 1744981) (lf 2040055)) (node (node (lf 3288604685) (lf 9372026958916594040896) (lf 3288604685) (lf 3288604685)) (node (lf 7583703087) (lf 9445723835731228196878) (lf 7583703087) (lf 7583703087)) (lf 69825498701915) (lf 70926621089857)) (node (node (lf 120409073901723) (lf 98415820800014) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 990879885126238240) (lf 16711622809) (lf 16711622809)) (lf 1108016365720846502) (lf 3506491)) (node (node (lf 122606218043535) (lf 6493893502061884063756) (lf 122606218043535) (lf 122606218043535)) (node (lf 126457663250566) (lf 122052099571772) (lf 126457663250566) (lf 126457663250566)) (lf 9372026984762366017710) (lf 3539315))) (node (node (node (lf 2483134469) (lf 9298023798844391161900) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124066) (lf 8707556835206096961550) (lf 128655344124066) (lf 128655344124066)) (lf 14967038103) (lf 16846250171)) (node (node (lf 83418980732527781374738436) (lf 9372026971011221946454) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564863656) (lf 792714903646765076) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 9371954918371161194654) (lf 3326211)) (node (node (lf 51131384569883) (lf 135800423940128) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341807) (lf 8191345248612301635616) (lf 4228341807) (lf 4228341807)) (lf 8121098313) (lf 3162443)) (node (node (lf 106113677910169) (lf 5903651734897633214476) (lf 106113677910169) (lf 106113677910169)) (node (lf 1925325) (lf 8707863110767084290118) (lf 1925325) (lf 1925325)) (lf 8657969261) (lf 1080958476085649452))) (node (node (node (lf 11275534470) (lf 8855301942174068244526) (lf 11275534470) (lf 11275534470)) (node (lf 15906218149) (lf 8191093037137563779086) (lf 15906218149) (lf 15906218149)) (lf 136354475966616) (lf 1139548161054703836)) (node (node (lf 10671562903) (lf 9372063014101892137072) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 720660608143589402) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 141302345490653) (lf 3227925)) (node (node (lf 88521223348365) (lf 1112518862144634928) (lf 88521223348365) (lf 88521223348365)) (node (lf 70922862567473) (lf 1071946878650286116) (lf 70922862567473) (lf 70922862567473)) (lf 1941613) (lf 3244381)) (node (node (lf 1351717) (lf 7305649320498383061004) (lf 1351717) (lf 1351717)) (lf 14832738445) (lf 1153054011731837104) (lf 8486213928416270598172))) (node (node (node (lf 5301985295) (lf 9298239976024551850036) (lf 5301985295) (lf 5301985295)) (node (lf 16040468655) (lf 1071934784022216718) (lf 16040468655) (lf 16040468655)) (lf 68725987057755) (lf 2105473)) (node (node (lf 101715631349909) (lf 98415686582284) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023591) (lf 1071941381092147226) (lf 2023591) (lf 2023591)) (lf 59930162520101) (lf 3178789)) (node (node (lf 52231030431759) (lf 990900781685899334) (lf 52231030431759) (lf 52231030431759)) (node (lf 581699) (lf 8191345257408394657840) (lf 581699) (lf 581699)) (lf 9298240007368016167116) (lf 3178861)) (node (node (lf 810742502202319010) (lf 999876089398919180) (lf 810742502202319010) (lf 810742502202319010)) (lf 16040845519) (lf 1728691) (lf 8265006121918684200988)))) (node (node (node (node (lf 155655) (lf 8412580081105698816040) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 5903624714399380570126) (lf 11879653543) (lf 11879653543)) (lf 121510330785941) (lf 17249018041)) (node (node (lf 1204243) (lf 1035951066443415624) (lf 1204243) (lf 1204243)) (node (lf 7583703081) (lf 9445795893325266255886) (lf 7583703081) (lf 7583703081)) (lf 69825364418591) (lf 141304359002305)) (node (node (lf 981886983818403986) (lf 1062947927880466446) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845889723) (lf 1153009474127495200) (lf 16845889723) (lf 16845889723)) (lf 8121016421) (lf 3326269)) (node (node (lf 8191210140627843104918) (lf 8117206980551277395980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 180325276262470) (lf 1153042459476590652) (lf 180325276262470) (lf 180325276262470)) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 4765048839) (lf 8265105209906579554348) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 720654009731645454) (lf 59926672416805) (lf 59926672416805)) (lf 16711868629) (lf 70926889492573)) (node (node (lf 117108525670547) (lf 9372026976508780085344) (lf 117108525670547) (lf 117108525670547)) (node (lf 417811) (lf 990873288056471572) (lf 417811) (lf 417811)) (lf 53332690051153) (lf 3178765)) (node (node (lf 33537319477261) (lf 1112511164489383968) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575611) (lf 9445732852826087604256) (lf 12953575611) (lf 12953575611)) (lf 7449976939) (lf 3293515)) (node (node (lf 864779649745649816) (lf 8117261023746805940236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128657491869900) (lf 999920069864292432) (lf 128657491869900) (lf 128657491869900)) (lf 70926084186161) (lf 1035951066443415619))) (node (node (node (lf 221195) (lf 8264979113515059462196) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 7305703364793423233038) (lf 130304007577741) (lf 130304007577741)) (lf 8255152219) (lf 69827243663455)) (node (node (lf 14429708439) (lf 806222408020246540) (lf 14429708439) (lf 14429708439)) (node (lf 466967) (lf 8781370839695903424538) (lf 466967) (lf 466967)) (lf 141302345490593) (lf 3408153)) (node (node (lf 8117288054694580748428) (lf 1153057306105086000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 990888681219260464) (lf 106115691323553) (lf 106115691323553)) (lf 68726792429613) (lf 3162463)) (node (node (lf 88255274414894044227608610) (lf 8781388846397831544844) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 6376005711) (lf 2023669) (lf 8264916049926136627228))) (node (node (node (lf 113811198828687) (lf 9298167921729048674362) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 8191246159524894654478) (lf 131403519221903) (lf 131403519221903)) (lf 105181121531399715726983244) (lf 70927023808625)) (node (node (lf 12416458905) (lf 1112511163147206668) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 8117306070738196004896) (lf 3825639449) (lf 3825639449)) (lf 15906676963) (lf 3309861)) (node (node (lf 105014166282395) (lf 120958292295760) (lf 105014166282395) (lf 105014166282395)) (node (lf 1736908) (lf 8707863098672456384560) (lf 1736908) (lf 1736908)) (lf 9298226494919463764140) (lf 3309933)) (node (node (lf 1026919682631073957) (lf 891789697402585100) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 6510223439) (lf 16980582645) (lf 9298167905236374257692)))) (node (node (node (node (lf 548883) (lf 9150620980841263448104) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 8117234003248553295886) (lf 828759099802173604) (lf 828759099802173604)) (lf 2007253) (lf 8523833403)) (node (node (lf 10403094675) (lf 1117018059967332424) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 8117261028144852451348) (lf 132503030849705) (lf 132503030849705)) (lf 140202833862863) (lf 9482770506746634698944)) (node (node (lf 18143888236557) (lf 98416223453204) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 8707755003485306273824) (lf 68723839311931) (lf 68723839311931)) (lf 8121016393) (lf 3547567)) (node (node (lf 2214846489) (lf 9445372553860781031436) (lf 2214846489) (lf 2214846489)) (node (lf 745551) (lf 999907975236288582) (lf 745551) (lf 745551)) (lf 62129856946257) (lf 3539327))) (node (node (node (lf 1630343) (lf 9150593961442522431532) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 8191075022739054264334) (lf 33538124849165) (lf 33538124849165)) (lf 16711868569) (lf 68726792364093)) (node (node (lf 117110136348821) (lf 8855473108646722584676) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466515) (lf 999880487445594132) (lf 1466515) (lf 1466515)) (lf 53332689952801) (lf 3293453)) (node (node (lf 51129237020685) (lf 98417297195044) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 9445525689442251440164) (lf 12819325103) (lf 12819325103)) (lf 15906726115) (lf 3244369)) (node (node (lf 1008911880453079192) (lf 7305631306099873546252) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5436448781) (lf 1062971565098647632) (lf 5436448781) (lf 5436448781)) (lf 7583965233) (lf 9297870665461944008728))) (node (node (node (lf 112711552966797) (lf 1008905279020531764) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189316623) (lf 8707655914397899292686) (lf 26941189316623) (lf 26941189316623)) (lf 14832853147) (lf 141304358887647)) (node (node (lf 1261038683667218452) (lf 1112477078286237708) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515687) (lf 9445525683944693301274) (lf 1515687) (lf 1515687)) (lf 1153045214564941984) (lf 3522841)) (node (node (lf 990879889489035404) (lf 12013142076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197695665) (lf 1153018270220517424) (lf 141300197695665) (lf 141300197695665)) (lf 110016824881924623630434348) (lf 3342687)) (node (node (lf 95119098552483) (lf 8117360102938608271372) (lf 95119098552483) (lf 95119098552483)) (lf 7449731143) (lf 2007219) (lf 810733699665920028))) (node (node (node (lf 113261375897743) (lf 9298122889031309770816) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040583343) (lf 990869989521752078) (lf 16040583343) (lf 16040583343)) (lf 105181121517887267174711324) (lf 70927023743041)) (node (node (lf 1269787) (lf 806225706689396750) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 792721500716531744) (lf 12416622761) (lf 12416622761)) (lf 15906676901) (lf 3178801)) (node (node (lf 105014166282383) (lf 129754385449040) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 9445804919216218685488) (lf 1630279) (lf 1630279)) (lf 69826438291503) (lf 3260783)) (node (node (lf 11342766215) (lf 8781541968785162420236) (lf 11342766215) (lf 11342766215)) (lf 101553901350691461298487368) (lf 16980549845) (lf 9298239962830412316700)))) (node (node (node (node (lf 1335431) (lf 8855220876281263800364) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 7305604285601620901902) (lf 102266259734690) (lf 102266259734690)) (lf 52232641470535) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 1135039055815114824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544936) (lf 720657309608706068) (lf 864788446912544936) (lf 864788446912544936)) (lf 122609976598687) (lf 3195139)) (node (node (lf 33537051025429) (lf 98416626106394) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899919622172) (lf 999887084515360800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7584129097) (lf 3293511)) (node (node (lf 4362346521) (lf 666609714691473420) (lf 4362346521) (lf 4362346521)) (node (lf 876635) (lf 8191345269503022563398) (lf 876635) (lf 876635)) (lf 7584210993) (lf 1026906483658874908))) (node (node (node (lf 13356032135) (lf 9150666019036560490540) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 738668408241160206) (lf 11879686309) (lf 11879686309)) (lf 16711950489) (lf 141304224653533)) (node (node (lf 954862087519248530) (lf 9150666050922397696102) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 64324987297813) (lf 6051252716781923729434) (lf 64324987297813) (lf 64324987297813)) (lf 70925010313249) (lf 3260687)) (node (node (lf 88521223397517) (lf 98418102501424) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325167) (lf 8707755005684329529380) (lf 17114325167) (lf 17114325167)) (lf 16846282987) (lf 3490133)) (node (node (lf 1351843) (lf 8707583855704349605900) (lf 1351843) (lf 1351843)) (node (lf 1810637) (lf 1153051255569743952) (lf 1810637) (lf 1810637)) (lf 141303419363505) (lf 1080947480969412632))) (node (node (node (lf 112161730035853) (lf 1135006070465953844) (lf 112161730035853) (lf 112161730035853)) (node (lf 11142112670088899641358) (lf 78070694772750) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14698569883) (lf 9445881521099734106334)) (node (node (lf 10268893333) (lf 98415686418444) (lf 10268893333) (lf 10268893333)) (node (lf 1466535) (lf 8191246166121964421146) (lf 1466535) (lf 1466535)) (lf 15504007331) (lf 3277083)) (node (node (lf 52229017165839) (lf 140754065293372) (lf 52229017165839) (lf 52229017165839)) (node (lf 1153027620231119024) (lf 999895880608383024) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104396091565) (lf 3228003)) (node (node (lf 99517413531813) (lf 9445525676248111906828) (lf 99517413531813) (lf 99517413531813)) (lf 7449731087) (lf 2056403) (lf 8486313007608072929308))) (node (node (node (lf 5435940877) (lf 9371954901322555981888) (lf 5435940877) (lf 5435940877)) (node (lf 8781505959783715618958) (lf 1152999578523009038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8265136760400524181660) (lf 70926889590849)) (node (node (lf 87421711769747) (lf 806241099852414990) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 8781442900588476366880) (lf 12953526425) (lf 12953526425)) (lf 7449927751) (lf 3424567)) (node (node (lf 122606218076311) (lf 140749501890640) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217785703672605851654) (lf 1062958370958917692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735727) (lf 3482023)) (node (node (lf 15503581351) (lf 1062926485121794060) (lf 15503581351) (lf 15503581351)) (lf 14430150867) (lf 16443416757) (lf 9297942726354516951070))))) (node (node (node (node (node (lf 286725) (lf 8486276985408123666472) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 8707863078881247084556) (lf 3288670245) (lf 3288670245)) (lf 51132995624981) (lf 2089207)) (node (node (lf 5436088333) (lf 9298276011418640646208) (lf 5436088333) (lf 5436088333)) (node (lf 4362477613) (lf 8707863079980758712334) (lf 4362477613) (lf 4362477613)) (lf 69825498701911) (lf 70926620958785)) (node (node (lf 837756402579759250) (lf 135799216144398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 999887084515196960) (lf 1531963) (lf 1531963)) (lf 1108012517094375590) (lf 3522875)) (node (node (lf 122608365592719) (lf 639588116927201292) (lf 122608365592719) (lf 122608365592719)) (node (lf 126458200121478) (lf 129749620490300) (lf 126458200121478) (lf 126458200121478)) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1035922479140896812) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 9445426598155821203470) (lf 1417261) (lf 1417261)) (lf 14430036119) (lf 16846119099)) (node (node (lf 83418980840616371656237074) (lf 8855464099248444571744) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 434227) (lf 8707655917696434176020) (lf 434227) (lf 434227)) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 18143888187405) (lf 1112497970349654048) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 8781641058972081029152) (lf 4228341791) (lf 4228341791)) (lf 13282196226605658701896) (lf 3195211)) (node (node (lf 106113677893785) (lf 693631312455745548) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794255) (lf 8781650087062056714310) (lf 1794255) (lf 1794255)) (lf 7584194641) (lf 1080969471201927232))) (node (node (node (lf 1376408) (lf 9298023799943902789678) (lf 1376408) (lf 1376408)) (node (lf 15906218125) (lf 8707601871202370748430) (lf 15906218125) (lf 15906218125)) (lf 1794139) (lf 1153060609204256988)) (node (node (lf 10671546515) (lf 9372081028500401651824) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319124) (lf 8117288053041151606810) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123710025212065) (lf 3277077)) (node (node (lf 121506840682645) (lf 1153018270220443696) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862567457) (lf 1153011673150914596) (lf 70922862567457) (lf 70922862567457)) (lf 68727060930667) (lf 3277149)) (node (node (lf 29139809902627) (lf 738667310071709708) (lf 29139809902627) (lf 29139809902627)) (lf 15906480269) (lf 140753663541424) (lf 8855148809891132719132))) (node (node (node (lf 81605370723245044522893318) (lf 9372026952319524274228) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 1152999578522845198) (lf 131403519221927) (lf 131403519221927)) (lf 68725718605909) (lf 70927023841401)) (node (node (lf 10805780629) (lf 76973800554508) (lf 10805780629) (lf 10805780629)) (node (lf 2023575) (lf 1153006175592775706) (lf 2023575) (lf 2023575)) (lf 7852630117) (lf 3195173)) (node (node (lf 86441664369572614550765582) (lf 1112510067527876678) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 680003) (lf 8707854091473201627184) (lf 680003) (lf 680003)) (lf 9298240007368016167084) (lf 3195245)) (node (node (lf 1026915284316102818) (lf 1062926485121630220) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14966972559) (lf 9224480056518695862450) (lf 9298023790048298139676)))) (node (node (node (node (lf 286727) (lf 8486367057400671240232) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 6493920524759159963662) (lf 11879653541) (lf 11879653541)) (lf 1810645) (lf 1153058410315284664)) (node (node (lf 1812111379) (lf 1080987063388209224) (lf 1812111379) (lf 1812111379)) (node (lf 7583834161) (lf 5903651739295679725588) (lf 7583834161) (lf 7583834161)) (lf 105784551419033653416149022) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 1071955127135223822) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 891800692518862880) (lf 16845856923) (lf 16845856923)) (lf 6913040457) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 8190993956846249820172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 647245) (lf 1153051255569743932) (lf 647245) (lf 647245)) (lf 1974385) (lf 3416479))) (node (node (node (lf 1171591) (lf 8855401020266358947884) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 7305631307199385174030) (lf 33538393350157) (lf 33538393350157)) (lf 14430150809) (lf 70926889492541)) (node (node (lf 99516339658901) (lf 9298276029010826690656) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482931) (lf 891794095449096212) (lf 1482931) (lf 1482931)) (lf 70925010329693) (lf 3195149)) (node (node (lf 51129505521677) (lf 1112519960582537248) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575599) (lf 8781713116566119088160) (lf 12953575599) (lf 12953575599)) (lf 7315742819) (lf 3342667)) (node (node (lf 1008894837821505688) (lf 6051252709085342334988) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1679437) (lf 1062970465587003472) (lf 1679437) (lf 1679437)) (lf 62129722499121) (lf 1144037459110920259))) (node (node (node (lf 1155085) (lf 8855274923874838855732) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 792711605111881742) (lf 130303739076749) (lf 130303739076749)) (lf 6241869851) (lf 115457138711704186634616894)) (node (node (lf 14429642887) (lf 639588120886624268) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 792718200839471130) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 17248821469) (lf 3424537)) (node (node (lf 990879889489084564) (lf 108863664209980) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197744817) (lf 999895880608219184) (lf 141300197744817) (lf 141300197744817)) (lf 110016824881924623630630988) (lf 3211615)) (node (node (lf 88255274378863047984037892) (lf 792710504258076684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7449747535) (lf 2056437) (lf 8486276978811053899804))) (node (node (node (lf 95668115988614) (lf 9298239979323086733370) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745419407) (lf 8707754993589701623822) (lf 11745419407) (lf 11745419407)) (lf 105180088500219139439820828) (lf 70927023808609)) (node (node (lf 1319065) (lf 1062947927746248716) (lf 1319065) (lf 1319065)) (node (lf 4362543145) (lf 8191093047033168429088) (lf 4362543145) (lf 4362543145)) (lf 15369789605) (lf 3326245)) (node (node (lf 122606352326811) (lf 135804450734160) (lf 122606352326811) (lf 122606352326811)) (node (lf 1867980) (lf 8781650074967428808752) (lf 1867980) (lf 1867980)) (lf 9298240007367613317292) (lf 3342701)) (node (node (lf 3154452519) (lf 8117459182130410602508) (lf 3154452519) (lf 3154452519)) (lf 7583965263) (lf 16712114405) (lf 8486529180390187106332)))) (node (node (node (node (lf 548899) (lf 9298194933431208296488) (lf 548899) (lf 548899)) (node (lf 12550791341) (lf 8707529813608332689422) (lf 12550791341) (lf 12550791341)) (lf 1745045) (lf 17114833147)) (node (node (lf 10403111059) (lf 1080990361923141704) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 6493974571253223391252) (lf 106114751766697) (lf 106114751766697)) (lf 140202699612375) (lf 9482770504547611443392)) (node (node (lf 33537319477275) (lf 135799618797588) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 8781541979780278698016) (lf 68723570860085) (lf 68723570860085)) (lf 8121016361) (lf 3162439)) (node (node (lf 53328528793625) (lf 5682263784414951669772) (lf 53328528793625) (lf 53328528793625)) (node (lf 876623) (lf 1062958370958999622) (lf 876623) (lf 876623)) (lf 62129856946225) (lf 3277185))) (node (node (node (lf 10134610055) (lf 9371954890327439704108) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 8707583856803861233678) (lf 59927477723173) (lf 59927477723173)) (lf 16711950549) (lf 141304224768237)) (node (node (lf 810733705035423890) (lf 9150621013826612281444) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482805) (lf 1062930883168305172) (lf 1482805) (lf 1482805)) (lf 70925010329633) (lf 3326221)) (node (node (lf 51131384569877) (lf 135800692539428) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 891802890870947876) (lf 12819325087) (lf 12819325087)) (lf 16846266603) (lf 3260753)) (node (node (lf 1008911880453062808) (lf 720652911562194956) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7315628109) (lf 1071978764487606352) (lf 7315628109) (lf 7315628109)) (lf 70926083956785) (lf 8855193843688383250456))) (node (node (node (lf 11544002701) (lf 1035926877187407924) (lf 11544002701) (lf 11544002701)) (node (lf 34637904994319) (lf 8781442890692871716878) (lf 34637904994319) (lf 34637904994319)) (lf 14967070931) (lf 141304358887615)) (node (node (lf 1261038684137005078) (lf 806234502648332300) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 84667764539418) (lf 1515671) (lf 1515671)) (lf 106993846205060452603936802) (lf 3162395)) (node (node (lf 1302559) (lf 7986610236) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 891809488611885104) (lf 141300197695649) (lf 141300197695649)) (lf 110016824868412175078228012) (lf 3490145)) (node (node (lf 125905424130211) (lf 8191147079233580695564) (lf 125905424130211) (lf 125905424130211)) (lf 5302181903) (lf 2056439) (lf 7896017197248293535772))) (node (node (node (lf 927837191354310790) (lf 8855446067257749012544) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452239) (lf 999877188910710798) (lf 16040452239) (lf 16040452239)) (lf 105181121531399715324264476) (lf 70927023611969)) (node (node (lf 85232590831888008332066826) (lf 806229005224329230) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 8117360113933724549152) (lf 12416622745) (lf 12416622745)) (lf 16443547813) (lf 3211569)) (node (node (lf 122606352326799) (lf 135805524607056) (lf 122606352326799) (lf 122606352326799)) (node (lf 56630687899719) (lf 108857020432444) (lf 56630687899719) (lf 56630687899719)) (lf 110621361578709332567834702) (lf 3285391)) (node (node (lf 15503532199) (lf 9445624755439914237964) (lf 15503532199) (lf 15503532199)) (lf 5839167571) (lf 16980549813) (lf 7895981169550786134046)))) (node (node (node (node (lf 1335443) (lf 810742495758942252) (lf 1335443) (lf 1335443)) (node (lf 128654538801314) (lf 693632413309550606) (lf 128654538801314) (lf 128654538801314)) (lf 12618104419007622332438) (lf 17114816747)) (node (node (lf 1220629) (lf 1144046255204073544) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 8117288049742616723476) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 140202699579551) (lf 3227907)) (node (node (lf 51129237069845) (lf 1112479278651703328) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 1062937480238071840) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8121000009) (lf 3342663)) (node (node (lf 88521357631641) (lf 7305577262904345001996) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385855844362) (lf 8707854103567829532742) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 70926084202577) (lf 1080949679992307723))) (node (node (node (lf 11275534470) (lf 9298239971626505338924) (lf 11275534470) (lf 11275534470)) (node (lf 11879686285) (lf 7305649321597894688782) (lf 11879686285) (lf 11879686285)) (lf 136354475983060) (lf 1153060609606975724)) (node (node (lf 1237015) (lf 9298240003512342544486) (lf 1237015) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 6493974574551758274586) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 70925010214945) (lf 3326223)) (node (node (lf 121506840682651) (lf 135801497845808) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 990882084149657636) (lf 17114325151) (lf 17114325151)) (lf 1958123) (lf 3359063)) (node (node (lf 15235063971) (lf 8781370831999322030092) (lf 15235063971) (lf 15235063971)) (node (lf 1941709) (lf 1153052355081388112) (lf 1941709) (lf 1941709)) (lf 141303419347121) (lf 8855473066865280729112))) (node (node (node (lf 1171471) (lf 9298167918430513791028) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 990869989521588238) (lf 11879702695) (lf 11879702695)) (lf 16846119067) (lf 9445881521099733975230)) (node (node (lf 10805780631) (lf 891811141905858572) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 990876586591518746) (lf 1564839) (lf 1564839)) (lf 1053968771944571042) (lf 3293467)) (node (node (lf 17044242358287) (lf 108863664291910) (lf 17044242358287) (lf 17044242358287)) (node (lf 1153027620231119008) (lf 1062946276331094064) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132507057627309) (lf 3211625)) (node (node (lf 125905692598437) (lf 891789696731414540) (lf 125905692598437) (lf 125905692598437)) (lf 14966972615) (lf 2056371) (lf 8855247889082935050268))) (node (node (node (lf 3288604687) (lf 9298194946625347829824) (lf 3288604687) (lf 3288604687)) (node (lf 1450033) (lf 8191345238716696985614) (lf 1450033) (lf 1450033)) (lf 9298167940976811278492) (lf 70926889525345)) (node (node (lf 102815008792731) (lf 1112485874513608718) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 9445525687243228184608) (lf 16711688377) (lf 16711688377)) (lf 131407143526599) (lf 3506487)) (node (node (lf 105014032031887) (lf 5460875833932270125068) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821735768159698950) (lf 1071965570347876412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773485231) (lf 3359091)) (node (node (lf 15503515783) (lf 1071933684510752780) (lf 15503515783) (lf 15503515783)) (lf 14295916691) (lf 1040503) (lf 8855301933377975222302))))) (node (node (node (node (node (lf 548869) (lf 8855211866882985787432) (lf 548869) (lf 548869)) (node (lf 10920724719606218145828) (lf 8781650055176219508748) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1531287650685304852) (lf 2023655)) (node (node (lf 5436219405) (lf 9372062987713613070400) (lf 5436219405) (lf 5436219405)) (node (lf 7583703085) (lf 8781650056275731136526) (lf 7583703085) (lf 7583703085)) (lf 53332690001951) (lf 70926084087873)) (node (node (lf 981871590655615122) (lf 990890333842407438) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751533025091634) (lf 1062937480237908000) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1108016365720617126) (lf 3277117)) (node (node (lf 7010483411371519295630) (lf 7305550241306580729868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1035945575865442438) (lf 130849266335804) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 1105927) (lf 1080958476085690412) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 6051252710184853962766) (lf 33538393350181) (lf 33538393350181)) (lf 122609976533143) (lf 2072701)) (node (node (lf 83418980840616371454885892) (lf 9150666047623862812768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 483379) (lf 9445525680646158417940) (lf 483379) (lf 483379)) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 33537319477269) (lf 98417028759584) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523341883) (lf 9445723845626832846880) (lf 8523341883) (lf 8523341883)) (lf 13282160192310947151912) (lf 3244363)) (node (node (lf 123705863938201) (lf 7305604284502109274124) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925327) (lf 8781713137456840015942) (lf 1925327) (lf 1925327)) (lf 7584194609) (lf 123151745351691))) (node (node (node (lf 106507) (lf 1080959575597318190) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8781388847497343172622) (lf 97318390243469) (lf 97318390243469)) (lf 6376104027) (lf 2089087)) (node (node (lf 14429642899) (lf 9372081032898448162936) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 8191075029336124031002) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17248821471) (lf 3326229)) (node (node (lf 121506840682637) (lf 1153019922709741616) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288176160) (lf 891809487940714544) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 68726792478821) (lf 3293533)) (node (node (lf 55528894308389) (lf 8117306059743079727116) (lf 55528894308389) (lf 55528894308389)) (lf 1695823) (lf 140753663525040) (lf 8412471988117571960860))) (node (node (node (lf 96217938911367) (lf 8265006138411358617658) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155279) (lf 891790796914212878) (lf 105015240155279) (lf 105015240155279)) (lf 68725987057741) (lf 70927023841393)) (node (node (lf 12416393365) (lf 135799081926668) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 738678303845810208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7315693605) (lf 3227941)) (node (node (lf 88521357615255) (lf 1062958375723958342) (lf 88521357615255) (lf 88521357615255)) (node (lf 811075) (lf 8781641067768174051376) (lf 811075) (lf 811075)) (lf 8855504637150434525356) (lf 3244397)) (node (node (lf 1026919682362613922) (lf 1071933684510588940) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 16040714383) (lf 8389566565) (lf 1035913683047874588)))) (node (node (node (node (lf 548871) (lf 9150449844055423057960) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 7305577264003856629774) (lf 12416524453) (lf 12416524453)) (lf 16443482325) (lf 8389615707)) (node (node (lf 5570256915) (lf 1035953265466703944) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191848) (lf 693635710502256660) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 105785658228184424664121374) (lf 9482770506747171700960)) (node (node (lf 1286173) (lf 1112519959374577678) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 8117459193125526880288) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8121098343) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 8707502790911056789516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 745549) (lf 1153052355081388092) (lf 745549) (lf 745549)) (lf 7584211053) (lf 3359103))) (node (node (node (lf 1237127) (lf 9371909854331165917228) (lf 1237127) (lf 1237127)) (node (lf 59927477755949) (lf 720654011073822734) (lf 59927477755949) (lf 59927477755949)) (lf 16711950551) (lf 70926889361469)) (node (node (lf 117108525703317) (lf 9372063005305799114848) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532083) (lf 8191246162823429537812) (lf 1532083) (lf 1532083)) (lf 53332690051105) (lf 3244301)) (node (node (lf 51131384602653) (lf 806241101328810020) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575583) (lf 792723699739787300) (lf 12953575583) (lf 12953575583)) (lf 8255283307) (lf 3178833)) (node (node (lf 8265006124671624773784) (lf 6493974566855176880140) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6241787981) (lf 1071977664975962192) (lf 6241787981) (lf 6241787981)) (lf 8657969233) (lf 1080990361923141643))) (node (node (node (lf 3020136461) (lf 8265006135112823734324) (lf 3020136461) (lf 3020136461)) (node (lf 1062946280693858444) (lf 8117360104038119899150) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6376087579) (lf 141304358985967)) (node (node (lf 1253401) (lf 1112467182681440268) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 792718202181648410) (lf 1515699) (lf 1515699)) (lf 15101304993) (lf 3473689)) (node (node (lf 990879889489084556) (lf 135802974158908) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744801) (lf 1062946276330930224) (lf 141300197744801) (lf 141300197744801)) (lf 110016824881924623630630956) (lf 3277151)) (node (node (lf 88255274414894044026257412) (lf 7305703363693911605260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5436465167) (lf 2007267) (lf 8855211860285916020764))) (node (node (node (lf 113260302033030) (lf 1080969471201968192) (lf 113260302033030) (lf 113260302033030)) (node (lf 16040452263) (lf 8781541969884674048014) (lf 16040452263) (lf 16040452263)) (lf 105181121531399715726983196) (lf 70927023808577)) (node (node (lf 12416458905) (lf 1112519959240359948) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 792721499374354464) (lf 8120639529) (lf 8120639529)) (lf 16443613413) (lf 3375401)) (node (node (lf 88521357582479) (lf 122057803939920) (lf 88521357582479) (lf 88521357582479)) (node (lf 1867988) (lf 9445732861622180626480) (lf 1867988) (lf 1867988)) (lf 62129856929895) (lf 3162479)) (node (node (lf 11342766243) (lf 8191246158425383026700) (lf 11342766243) (lf 11342766243)) (lf 6510223433) (lf 16712114357) (lf 8855473069064303984668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298239969427482083368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774947) (lf 5903651735997144842254) (lf 12550774947) (lf 12550774947)) (lf 14832803989) (lf 16980599019)) (node (node (lf 14161207443) (lf 1117019159478976584) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 720657308266528788) (lf 132503030833321) (lf 132503030833321)) (lf 122610245099679) (lf 9482761497348356702400)) (node (node (lf 51129505521691) (lf 806232304564568090) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 9445624766435030515744) (lf 68723839311925) (lf 68723839311925)) (lf 6912811049) (lf 3211591)) (node (node (lf 4362346527) (lf 5903624713299868942348) (lf 4362346527) (lf 4362346527)) (node (lf 647179) (lf 1071965570347958342) (lf 647179) (lf 647179)) (lf 8657969263) (lf 711654507528044572))) (node (node (node (lf 11208351879) (lf 8855464070661142249516) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 8781370833098833657870) (lf 59926403915789) (lf 59926403915789)) (lf 15101239449) (lf 141304224768221)) (node (node (lf 954848893111279762) (lf 9150666049822886068324) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 31339638464533) (lf 1071938082557263892) (lf 31339638464533) (lf 31339638464533)) (lf 70925010313297) (lf 3162383)) (node (node (lf 51131384569869) (lf 98418102337584) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 90165322678308) (lf 17114325179) (lf 17114325179)) (lf 1941739) (lf 3293521)) (node (node (lf 1335331) (lf 8117288045344570212364) (lf 1335331) (lf 1335331)) (node (lf 6241755149) (lf 1153043558988234832) (lf 6241755149) (lf 6241755149)) (lf 141303419363565) (lf 8855211858086892765208))) (node (node (node (lf 13691486349) (lf 1080962874132201524) (lf 13691486349) (lf 13691486349)) (node (lf 61026184060943) (lf 9445525677347623534606) (lf 61026184060943) (lf 61026184060943)) (lf 16846151899) (lf 140204578824415)) (node (node (lf 1261038684137005076) (lf 806241099718197260) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 2023609) (lf 1153006175592611866) (lf 2023609) (lf 2023609)) (lf 15504023779) (lf 3195163)) (node (node (lf 18144022454287) (lf 16576544828) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197630113) (lf 9445624775231123537968) (lf 141300197630113) (lf 141300197630113)) (lf 110016824881924623227781164) (lf 3514795)) (node (node (lf 125905692565667) (lf 8707655913298387664908) (lf 125905692565667) (lf 125905692565667)) (lf 7449862223) (lf 2023651) (lf 8264952078723155656732))) (node (node (node (lf 2214715405) (lf 9150593972437638709312) (lf 2214715405) (lf 2214715405)) (node (lf 131403384938639) (lf 1062927584633421838) (lf 131403384938639) (lf 131403384938639)) (lf 139103053766869) (lf 70926889590897)) (node (node (lf 85232590957989897477251082) (lf 806232303759261710) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 8191147090228696973344) (lf 16711622837) (lf 16711622837)) (lf 1099008066820260004) (lf 3391797)) (node (node (lf 122608365609119) (lf 130853897093200) (lf 122608365609119) (lf 122608365609119)) (node (lf 56630687948871) (lf 990900775847247932) (lf 56630687948871) (lf 56630687948871)) (lf 110620845065368920025317422) (lf 3309935)) (node (node (lf 15503515811) (lf 990868890010124300) (lf 15503515811) (lf 15503515811)) (lf 6107619411) (lf 16443547861) (lf 8264916051025648255006)))) (node (node (node (node (lf 10872832134) (lf 8855247897879028072492) (lf 10872832134) (lf 10872832134)) (node (lf 128655344124076) (lf 8117261024846317568014) (lf 128655344124076) (lf 128655344124076)) (lf 14967038163) (lf 17114816731)) (node (node (lf 46732801155093) (lf 8486511196778003169364) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880044) (lf 738671708118220820) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 9371954918371161194702) (lf 3260675)) (node (node (lf 33537051025421) (lf 806241101060374560) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899516968988) (lf 1071944679627030560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8120999977) (lf 3375433)) (node (node (lf 106113677910173) (lf 666609716033650700) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695949) (lf 8781641079862801956934) (lf 1695949) (lf 1695949)) (lf 70926084202545) (lf 1008893184392585246))) (node (node (node (lf 1245318) (lf 9372026947921477763116) (lf 1245318) (lf 1245318)) (node (lf 15906250925) (lf 738668409583337486) (lf 15906250925) (lf 15906250925)) (lf 123159665344664) (lf 1153060609606975708)) (node (node (lf 2080579607) (lf 9372026979807314968678) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 720660606801412122) (lf 101716973625493) (lf 101716973625493)) (lf 12987084341976450596896) (lf 3178773)) (node (node (lf 86322065875085) (lf 990890336124108848) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 999889283538616356) (lf 1581121) (lf 1581121)) (lf 1925347) (lf 3178845)) (node (node (lf 1368227) (lf 9445453618654073847820) (lf 1368227) (lf 1368227)) (node (lf 1679501) (lf 9445732885811436437596) (lf 1679501) (lf 1679501)) (lf 140753663541484) (lf 9298239960631389061144))) (node (node (node (lf 3154370575) (lf 9298185932829023305780) (lf 3154370575) (lf 3154370575)) (node (lf 12819243183) (lf 999877188910546958) (lf 12819243183) (lf 12819243183)) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (node (lf 1253527) (lf 1112497969007476748) (lf 1253527) (lf 1253527)) (node (lf 1564823) (lf 999883785980477466) (lf 1564823) (lf 1564823)) (lf 1876069) (lf 3326235)) (node (node (lf 34636696870927) (lf 108859637760070) (lf 34636696870927) (lf 34636696870927)) (node (lf 1153027620231053472) (lf 1071953475720052784) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 139104127590605) (lf 3228009)) (node (node (lf 125906229469349) (lf 76971183144972) (lf 125906229469349) (lf 125906229469349)) (lf 16040714439) (lf 1859795) (lf 9297969746852769595420))) (node (node (node (lf 5436088335) (lf 9150666030031676768320) (lf 5436088335) (lf 5436088335)) (node (lf 3288719405) (lf 8707854072781503954958) (lf 3288719405) (lf 3288719405)) (lf 9298154428528259072156) (lf 70926889525313)) (node (node (lf 120409073885339) (lf 891811142040076302) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 891800691847692320) (lf 12416524441) (lf 12416524441)) (lf 131407143297191) (lf 3522871)) (node (node (lf 122606218076303) (lf 5903597691702104670220) (lf 122606218076303) (lf 122606218076303)) (node (lf 126458200178887) (lf 1153030364848504892) (lf 126458200178887) (lf 126458200178887)) (lf 140203773452463) (lf 3424627)) (node (node (lf 1384489) (lf 1152998479011381260) (lf 1384489) (lf 1384489)) (lf 14430134419) (lf 974951) (lf 9298023791147809767454))))))
set_option maxRecDepth 524288 in
private def p21110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c3b287890f161b5437a8c21051e2ab40ff826d01cd32361f58b0c991312b42384a9987d62dd41f58a991912318c0b489eb023e2b62645c2f906b5322654c86b507d6318c643c15502ea05a463d4c858036316a628c39707260e343b1876b0f121d4436a86b301ea000c0284c49986e06ca54cc6b5078e31443b2878b0dea00b4037807104a20ce46248a9919160f5c6438c8902f232141a08083024e0a3c46e88df13e626740ff827701cf039c01e4c87822a3212624c3c7005a01bc35a8c510ed61d4435987650f161bd43b187890daa321c6248c8b07ae0f1c0168071191a09d44f94c8d81063212645cb11010627ba644cc89158131260bf8c491913020c4d34c87878e00b40378071067209440aa839707260e3461080f5000601444d988dd11be09d44ce834113e609b414783d703fe27bc01e818301cf039c1734c8584ea2c52628c395071a154c628808313e1320e586808313d531fe63f816915b2048c08d8c8197222fdc5564c7f821e2fec0378b910032048c02b8ad918fb0e840834c21872e0e4c6104c7b878e0e5c1ca8393071a2e545c98ad90aa60f5c3b18b970f121b5463bcc7701ed31d6070803e98d3100c2394c5d837631a259dc22f17292a6654c817f18ba2b0408f89b29533043c54c89b318ba049c22c8bfd13392a66087812b026e047c0988b0f1582191454c4aaf8eea1c1a35ac22f045a27c2219c70d0d690fae1ca838d079e0f341e58b3b086605545578a6d14d629642a987630ed21e243ba86d50e8a0fac0438089130e28b40b68a1b18ea043c0918057078629a263ac39707260e3407a8471011a29a45fb8a0e989f038405b4adb881a11ea557c43302aa0f2c1e68c7502ea05a45d28b79189e2b6c3b187890daa2abc63cc08713dd2abe1e38397072631dc07b812302362e6c5fb8aae98ef0c1413a853d0446006c0384c75879a0f1c0448b1518e700b4638c27500e131be22883c30292130c636c41108f531760958115134d1d063c5874094e314f41d54433879e0f3459d83cb078e0e541c9838d18ba318c5378a6d14d629c452c8c670ca6154c53487690eea1d142198a2d0996129422c8a1b02460fac238443387260e3463640ef806e00d413c8c370c1206cc21980ef0d220b9c2e9864298db12e462f4c6b8ed22f9c2384c698482078a633c4510ca6130c2524b3b967629b41178a589677089459d8b7b16fa08ac6328b3496770894113822f16762e9c632c2750a7a301262ec66307960f341e783c7072a0e4c1c68c5d0aa61da43ba874507d6021c0448c6118c629bc535898714b2195c5348471026a043c0918a0f00ae286c1d08bfc98c70f1c62c4c6198b228b232bc4c50786051c22884a508f611f432b85f30c79317e09784708c8b024c3224c5d879e0f1c62c8a6c98b714f41114c59805a01ba62bc09318ab11640834c5396fe194c5be4c4f872a0e345d18c4f16f12fee1e18bfa98a30e541c68b1315fe313e1178552989b1824302849e989709ac0384c4982ea05fc56046db8eea1b6a623c1bb049d31162dd8586988706ec1114c418ca6129261fc033070530f60dd81e49877105405b4c39894e1d1a61bc34f06aa0b9a61ac2b30562007a619cbcf0aa515ee34b857b0d2130c61aa8696985f05bc0b982e6985b0ee40108051179e1542253c7510ed5128e25383a509453026302833718111976302865c9857186c31e40ad855a02b417a82c485ab0b54168818e9853131423e472d8e5a0e723c8c78b0ec91e3e3c8878e984f260c0428a4c8c1b180c180860c984b113c0b080f4984706a41af4c21811a03d260fc7150ec5307607a8bd30d55306e03d8b60983303a401f4999941a2a8c03d8998982f07d42824c158c061832609c5b50b56167c5dc44a188421282608c0ed035d303e076803e8da3180c18086d0981b0cec2c249ab826a26aa605c6050c2a196a547c5f10c7d0b2615682c8831b0ab417882c48313062416f818c8efb2a3c0908aaa8e2317d431f46a78d4e1c4239ec0ed00791b363c386cc8def180c2f782f70c191aa6354877d0b911b2639e86c88d971bdc365478d89ae141237bc78d0ded3026310865c8da317ac30646a58d4a1b42161c2ad05850b1e15682c68c2303a402143078c220a9e15383068e7b1e4439e4c078a6e30160dd821c8d8b1dd4362464588a6041a160c2ad0581190632285cd0c81300e2f886431803176427b470f8be6190a37cc2cd0df21c3a1b0c60703ee136c281435f86c20b441af4bff90f622ac34188ae918321fc460866911852ff6049810697f7051c02b43538286015a1a6c353069a0b9a3b0c42107011a863508760849b09341e2805897f30b741ad4bf78786052402b4bf5877e01625f9c2f905fe06ca3aec7650f161d725f8c24700b12fbe0fa8506979301bc0388041007e032c19c82ff17912fb6131858497d711c45f4c6b117cf1dd43a246eb8ea21baa5f2c4550bc92f8e22c83aa97c318cc2aa4bdf80822f7601f8bdb85fe084a38ac7890e292f662ca85508df31e4437c4bd7841a010235bc7890d6d2f5606e82e697a71e2436a4bd18dae1e2c35c4bcf8ed61d443594bcd8d5e1b9e3c286e69797139c2a847558eae1d525e4c60703ea0b9a5e3c3370c420c3a03ac3e700e92f160ea801e97870efc1b645098a12143444c4bc183ea140a0e9c1d3003d) (ReplayFast.packedGroup 6 0xf1c0a0840b038e29d40c28a7888ef0f1c538418588a206120e3c40b078609f41af83d107920f1c1ca838d08fa2edc5d98b1b0c5a0d0c11785530ec61da43c487750daa1c1c62c815508ee043c08a8127038e2b7c5598453012611ec08585f3185511de1e883d307922ed41e3839707260c7c15a818508a62b7c61080f51566022c0a480bb08ee1f9223ec47d1299253e112822718ca2d024a6c3c90d230f4c3798bb888fb114420583c9078e0e541c6822f08fa18dc2a987630f121b5462c815502fe1a445fb89668d230f0c1e38bf714e218e61e983c915c6308455b463787a60f241e3862d18e62ef223ec22f08160f4c1e483c7072a0e345908b1f0c5a154c3b187890daa11f40aa817f15862fdc4a7447d88a20f0c25280730afa0eaa205c3d507921a442074141806a0f4c1e883c9078e05045d98bb9163a114404189fb030b0f0c5384141806a0f4c1ea83d107920f1c1ca838d045e06142a987630ed21e243ba86d50e0e25341e1840b120a240c53a8a79145e1144633834102aa31bc508812718420c6c50e83050282042c23e80990c7231e2205c3c3071a0e5411785530ec61e2436a83d107920f1c4b1896f12e22c6c4fa86390c6e25a40878115024e2b7c559845308f6102c13cc2790bc925a61e183c712d125965fb8965156527d61e483d116360f0c1e381c712d32fdc5598c5902aa259602b8c2102822b7a4b1c3c3071a0e5411785530ec61e2436a83d307920f1c228896314e225924b3c115024e2a424b2c3c717ee2adc62c812702aa05fc6108ae292c70f4c1e483c7163e319c0aa817f158631bc4a7ca9b023630824a6c03507aa0f2420780350d231a44379c3c718e51afe4da8ac3023e3142348c3d30792018a23cc08313f9061601a83d307aa0f441e483c70c4e1a441e1818514ea29e42288c7e830b1a44313803507a60f441e483c7030a31cc5da41c7821e045423e845315bd06161e1822f07a60f2413e83c7072a0e34228818508fa11e458f810f029205042018341156e2b8c046802d18b2039c0aa805904a2308436a87890ec61bcc35f8551051e07fc01e8241019e2d0c0e380a48d23189c01a83d507a20f241dd869114ea114420684788d2300d41dd862707a60f441e480ef04fa0f1c0c2806380c627f2207c989010628ba077c9f901062c6a031c083163d00d601a8b7b00c62dd41e58b790d222ddc3158b7f01de132c20747fb88da1b0e3a0873081df00d45ba83cd07962de45bd80630d222ddc3158c5316fe0f3c52c8b7d129a253c1e3840f02ea2e74039806f0946115c07746c18eca1e2c3984691806a2dd43488bfb081f022457f418598ce06142074691806a2dd404389dc87d71e2c36043038f0a1b0a0f3c1bb03cd09e629f83aa830f150429f85e4806b018c31383c707d600d45ca89f5045e18b40c38b930429061e5cc83c3078e1144261847908fa100c0878147029205045868aad15b20d040468187005a3164073815500b2094461086d50f121bcc35f828f03fe00f412080cf16720ae40524187898611441e38a6707b62e5c6338653030e127a01ac063078e0f3c1e683cb162a1fec5cd8035011230a201aca690c4e05d4039806f006e00d4181863312d2259c5d3827917510c0e0ba896312ca2e7c5d08279986e09e426586530d2206cc18182e697372e6c3198ba298532c4c3198b0e962b0fac5fd8b14962f11446144b1587d60f0c1e583cd079e018c313827d078e02245898a2d162a2c44630862d030a103c58b4c83805a010263fcc670ca611f423c849f0282061e0658187065e10ac348440f88a2130c3298479093e18241fd842b081e1a441ac82cf18f30eac35ac53b0a7217921f5c06307d61ad404389f4973b05d46204a698c5a18bc5ce49f5972a18cc5c847fb94da18cc53446b593e218cc4f643eb80c60f1c1f587fb18f21ad4313839707260e3422884c508fa11e40878145027a100c4fa89eb155a2b64010808d18fe01424fac3cf174a27d263fc6ab0d5e1e243c286d50d8603e418a80a68ff70f1c3fd8c79842a31e45c9cb9307b231cc5334c79879631e23fdc3eb0ff632445d2c3c7167705d462c47fb8ff6021c4f847fb879e1fec4fac087130d1fee031862d079a0e841e38175010e27d462089f287d7320c0438089136508560338b9707ae2e4a033c3cd07962e92031c3eb16ea324c1f58c7f1676019c1ca838d172a299c2a9806107b6018c1ec87630ed22e5c5c987890eea1b543a28bfb1722325456c813b00aa116409d816d078e31040848641042a1fea64ac39707260e340918c2101ea11cc5568c4f8116100c0a18c4e99270fac0338c9193d601e45334c8f88b20422646c1c1044531062658c408cb319642524c8781d6083c02245cf8b9e17643214c818ca6161a63fc06707d6323403e8a6698f709046024a998376078a033c3eb16ea2a641f583c700ce31fc5868127025e3202033c3eb15322cec0338c7b190e0f1c037801915b231f609d8c7d00ad31ee03383eb167603cc631815502ea31ea033c3c700ce039e016807080cf318c0738c8d06820fac59d833900ce09441ca838d12c22e544ae8ad90aa605fc0bc876517261e2c1eb86f5172e0a3c13b81ff05ce060e078803c81cf318c1f58b3b191a0d041e3802d00e20ce412880f302aa0e541c68961172a257463d85530306)) (q (ReplayFast.packedGroup 6 0x1bee391839c859b1bf4166469f8df60b3200bc69f002d1a6e34d80168d471a8c00b469d8d3a005a34cc699002d2ab63038c168f1b181c3c64a918c0e2fba32dc6050cb5198630286608cbf181432f409b8566026a162c2ad0589141630385048a03181c2804a698c0e2f02281c6070a05141e303850688531824214427787ce09da4fac243180d25a6130816900e60e9c602496784c201c23a7c7750e9d25960238119011a30740284217803a085c0854963847630124a7c953044a06ec0f281e30bf20b124a6c03318e921f617380e3057e02d2439c1e30bf20632422c4f506e10eee26783ba90470844105816b0fff059c17343bb87762b6a3bbc033181d1dae3a887768ecb089413081bb043630141d38541061e01ca379c3e718951b8607681b48d23038434846d586a21ab6017803105cd1a4632280b68a4b13ec2924645803200f231bc23d00b515fe0dd84948afb0eec206836a892b14f4131821c88ef18cc2384115822a11dc01a8b850b562e241e38b7507a62e1c1e88b830b1a1daa23bc035079216b45bd4277806e09dc03843ed8be2190a1bbc17905cd045601a811506ee1bcc10ac21507a20f4c5da437787920f2c2d68ba2822b2e9401a83c707da19141e486ad06ee043c0958115024e04bc23c86d515222fdc3b24377806a0fb432283c907a61b842c683c70c6e1d141e483d30dc21a44356834104fa0d7c1e384770c82208c3f282830106211436a857f0afa014c43e83ab06ee125443944778d5a114423b83c30ffd18de01a83ed0c6e19123ffc0830da918de31b894c87db0f1c01a858d0ed60fb431cc0350c720f4c2d38bb88f73009415c80a68dff0b3438986fe8ed7194c3a243ed87da00d23b2cbad0b562ec236bc78b0dad1d1613a80ee8e0f14fc64646e198262ef236ac9fb0b5627fa356cb1d0b562c82322c645172a16d45d446458b5616b45cc46398c722e541e68ba68c7316542d68b9688f311640bf8478898b1e2c356447b855e2f1a23cc479020d0e5e3198552867f00b401e430f855e0cd4187407584ea01d20c2c39507260e343198184851f12ec23841c7855e0c3a0d8c2750a7a0872045c5410bc900d601a83c903620f1c04583d514b60f445c1817507a611ec5c341b1811600d41ea83d1079218e453a8a77036205b450e81c7021e047c08d81231312284453983c3098a114463641c787920f541e88a7502da28740aa822f072e0e541c9838d051e071c53986330aa61d8c3b487890eea1b543a28c2101ea11cc6278a10838f0f241ea83d114ea0a3c0b68a1d02aa08bc1ca838d0786051c58b86270aa61d8c3c486d51842071a147c16d143a05541178395071a262462885530aa218cc26f8a7307760db20d8c03507a60f541e4863914f20f4453a808b078e06c4087833f13120a3c5398123026a287462b8a10867f043c08f8131026e2874508864514e506c601a83d5079218e453b822f07a629e41e88a7501160f1c1ca8393071a06c44c4828f14e618cc2a987690eea1c1c3a2847109521bd419f831b063e0c1429e8657147e0ae43708a108deb03b40d946e1828603940d646bf84822fd232bc241056b06ec110428f98ce195a0d8c22f04fa0e5c1ca8393071a06c453986330aa61d943b4876b0f161dd43a886f50e0e1d14359847108e6014425484030042008c5088a3f01c206cc19f831b063e0c1415a80b90a7a06ec00c828f044506c61e38397072a0e34262845118ce196453d862d0aa61dac3a886b300a200840d88145142118e60458035078e31cc31c41b1836206b417d835a8d2308bc4a7463987a60f441e483c716762ed2266c3fb0bc9022e01a83c901160f5452d83d30de62e1a0c2cc6b0aa5050612782750a7a310a045c03501160f441e483d514ea0f4c3798bb4811700d41e4808b07aa1a4453b40ef8a7a161a045c0ef028200d41ea83c9072a0e4c1c6822f030a022c5398633025e154c3b487750e8a1306239847f880606661df836a811706641e4817f011604540978adc811706640bf8155078e31cc045428f807a09440ff828e81170d0411783d307920e5c1ca8393071a2ebc57186330aa61d8c3b487890eea1b5438387450c7203d418f847301160ad420180e9017106661a0822f07a60f541e483c7072e0e541c9838d08fe318c482890314e629e431985530ec61da43c487750daa1c1c3a2831f063611cc23882b5060a100c25484bb14f6194c25284a3075211642118a1d098209bc13982e7033203d40458c2101e202e450844c18b16088c0e081bf0a0911fe0878115024e04bc56e8c57156106161178141006a0f4c1ea83c9078e0e5c1ca8393071a2c645178b1f0c66154c3b187890daa06140aa817f1586048c63b447d821a11e600c806e830b00d41e483c707aa28bc1e9847b163d03be01a83d1079203bc0a0803507aa0f240c284790106262223cc035079205041ea818507a61bcc23c447b84ea01ca205c7570dc106161e38395071a2c7458c8a2f045e18cc2a9802d00de05540bf86be828300d41ea83d107920f1c1ca838d08160f0c0c28141176e2ecc53a8b1b0c5a08bc2a987630f121b5462c815508f6043c08a812715be2acc22980930822042c23f80bb0bea30aa23dc3c307a20f244b24141898205020e3cbf71421064e3ff81930f7106162668141806a0f4c1ea83d10792) (q (ReplayFast.packedGroup 6 0x14a4296852f04c6258c59b802300162b540b581670272024c3c280b70f26100c5c4862b08e5002e131895112aa03dc07a83050022002c0478c5b00ca006c191803d054e07fc38081cd09ca1c323d0c6ab0d622f9c5c2857d17021dd41dc80e3167604cc0aa804712a6255c2bf839b0ea22b54131816d02ce2e0c3c28793171218ac644479386ae16ec1504163970a013c2be81630eea0ee40718b810cb22aa4070895312ae1e4c08781ab0f370d2c1a887958d5a00fa3c9c3b90cb22aa40708bc08e0b1c143c946598266008402840e38462038c5a4416382c61dd22c2c1390f2911a627684f50bc90d1e22c865882c71acc253804f0afa2e045c283b9008e038c0b1852904c6258c59b8347021e04840998ad515522ff41d284e70aae18ac5ca8529170a098c4b186270c56151c2348b8906ae16ec34b88a50b0a1a9e2f684d709ed179e313862b17120d5c2dd86530d250d1e02383b91702038c0b1826307361ac45f386b3094e09e41a385570a9711cc26f840306dd0d1e4a989570c4e18ac5c483570b761a4c0d982a10caa0c8606e878484f312a45ce847082c709f435984a7086606444a889550aa2154c2f3862b0c522e241ab85bb015a1cb41b383650f421e942e483210d4e0d1a056c445088e19645c1404f8afa2e045c28b87015a1dd429583b9008e254c4ab8163021e04840998ad5155205ac0b38093009e09e407087850ec600f42a8803110fa139c59b41638a9614ac1dc80470afe1d8c0b1855100a2137c010802315522cdc070820d007a006c3ccc23b03c9188e3b585768aff0554009827915a9152e0aa852b0772011c3558079169209e456a8121002509e64a9895702da05ac0b38b830f0a111c37d836316ea069e019804080272f4c226801301e9058e29583b912a6255c1128237166e08340dd81e509be15343158b8906ae2e9c14d80c301d60ce412e82e6815b1dd45c28b870afa2e044a98957015a069c0b18279024204cc56a8aa9012603840d580b7016a0d2c1a885fb0afe083416142798772254c4ab827900a200840118aa9166e0384106854a84f3254c4ab8237166e083413c80e10a9706ac1a5857e84f308dc59b81bb044a07940f185f9129e063407581aa82c709f429583b9008e06444a889550d661aac25382790aa2154c26f85e70c5618a45c4835709962e0c22386fb06ce0d942e486a702c604840998ad515522ff41d0836c82c71e5c3cc8163068d09e6359876b0a5609e4128857909922e0c3248b9484f308dc59b81bb044a1aac1dc8047180a086c1d4830504f22aa45fe8ad502422f4c22680f90027004c37d4279846e2cdc0dd822504360c14602862307520e8c1d386b117ce1aac5e984a90772011c4ab813303522b54083809904f213245c184470df611c42a584f50f3506a6226808d01f1069e5c283b9021e069c0d48ba7178301440118ba4975313ec15e4ba7846e2e9659b820d00892e8e3b5871a83532e145c3852b0afa2e041dc86b3094e06a42a98b9d8c562e562688b8883531aac0d38b85046e2cdc0d48b7500662e7a0d4cb85046e2cdc11281a9170e14ac2be8b810772011c1b186fb088e2e0c26585bf12d3083415140ad92d22e1c5ca8b75170a0ee40878b9d006602b4028802100462aa459b8ba181c22e7e106803c973b2e1c5c2852b0afa2e041dc86b3094e2e742a9862b17120d5c37a4b9d815a2e125cacb850afa2e045ca8968973704840998ad518ae2aa25cac3b912a6255c0878b95015a0144010802315522cdc070820d173502b64a98957044a08dc59b820d0376078c0f285f9015a2e6e0d9803d0dab0d2c36a4b9580520d8c29583b9008e1acc355876b0e2a1bec2238b8309f615d41bd86470832128a5c9c5a716912df60ba8b8307ae0f445c38b7b96ea00e46384b7998b2296a5bbc0eb03692cee0aa817702d62e0c56a8b39889e1d422bfc1ab0daa00f2071c225046e15fc59b40d981b2038c1734b1787be0e0258aca5b15b70f9c62c426b84d60f9c0394ad9805a09f40f8820903de01c412783a7043925a607681ac92cb006c1114795812602da3c5c53d18b6311c10f47898a56095c2bc47878b462e223c2c20b04220b9a3c1c3e1007201ba3c0c225046e08c459b8b49037612543bfc58f170d1dee1b186fa8eeb01e45a4476f82aa05d43a8844f17051d861e3807300de09ac01c8b8707a62dd213cc2af04f11d7e0168bc88eaf011c6164751804225923a2c23b12d119661f18c408c9b0f8c32c45fd80963092284c3dd0ec11076300841c86fb17f4326437b86c60df207cc04b01f103de02580f686f30d8c1bc42bd86c60dea152c50b0a1103d602580f4842b0a9415e406580920192028c04700a1019e03382148e4f0f9c3a2447987ca11e2033c3c900cd1c4e1f18c668e0b1c4c38246d38e261b4a386c7870e4d1a7e3c3869e8d471c34351470b8e1a1c2a376c70d0dd91b7e38686de8d8f1c3436346bd8e1a1af2391c78b0e451a6e3c5869a8dcb1e2c372473b8eae1cea390c77b0e411c263a887088eb71dd43ca44d58f0a13521fcc78507f11a763c2869c8e971e143af47198f0a1c6237dc7890df51a663c486988e731e243b7472b8f121d2a2e4c7830b911ca63c085c88e4f1dfc2e444d58eb613521fcc73907f10e76394839c8e4b1c9c1ce47238e4a0e7237ec72b0739) (ReplayFast.packedGroup 6 0x80a050c52f0a5a02342268201014203d45e88064814306e40db8025011a11340c8815d02be037407c86dd0db21bac18180a1038a080e0e880a709be100c1b841c58606009415b82bb0dfe0b342e486a5080a035405140a18372009410181c5059a0c9c05040dd860a0a9c62d870104e609bc34f82e90d5a0b9c06e8213007908062978025011a113402483b50d461a6434d87490dc61ae4032815d02be0d4410081cd09be151c6348370802f00044ef83bf002614f41f183ab08aa115c5c2833f0a5e050c5548bf504822cdc01280c91692089409d8ad5011a002c2268049076a25444aa825104aa094c06c871d0e9209e416f81b7002e0d4436d815d01e90b7e1f1853d18b611ec0e385e705be2dd404d83f98066007a1a8c025011a1a6400b86e30db606a415387010d3e0adc10181c8867f00044ef814315522fd41208b37004a004c29e80c91692089409d8ad5011a002c2268049077e2e141da87230e5a1bec38b86df0d461d8c39f85fd036e0cfc13c8b831712194c251841907c60eac22a835116ea00cc213809b003d0d461bd84f906da160426f858d0aa10cfe1da862b0b56154a0d7c42d0701059e210837e81b3023436f86a3035206dc182822280272e1c5c2816701b2296c00089df0026043c62c839f00ad004e00089df002602b20b2c0ed0089004e00980d914b600044ef878316ea0d8c5c281af17020ed45c3852b032204ec0a18ad51552012c226808d0e5a1b7c07c816501e90c9e35280d482cb14ac1da8a5b0f062dd41b186fb0ec6154426f85530c6218a4192872d0d8e1c944a88955077e2fd41b88403054e09043808703166e102c01284e301461c3405f83f9083605920d7c00117f6277a06ccb87035e0362135c73f08d906be5c281678b2a03245a440d98002277c06c8163821e02b2082c6ad0079036606c8001015a277a071c24100a9036600089df170a2e1c00580c91692004c09d8ad502862aa40468257076a14ac1df8bf501b22cdc01280e306c62dd4019803f06da0dac06784df0806154405186c70ed9038e046844d076a012429587230e5a1bec3b886df0ec615e40d485fd0aa6184c193862b054e1c141be40d9800209044ef40c98002013c4ef40ad877e015a027c23d17e9004e00089df044a2fd2005c00113be2fec5c04001970a15f45c0800b078e00040098b87009e296c0ba8b8307a22dea027c013170e038c0aa839507260ee41ec8b8302da2b54090875115520414027877480270f5c1ed8b8302ea296a000c00b078e00042be8b81170a0ee40098b8701c602b45bc865915520f640828163170502b65c280010016004c5c3857d170202b452d826b172502b60098b87072a0e4c1ec8b830b4e2d240b1804f8d622f9c35984a701c60ee4027854b0aa9004e2ca83db16921d8452d400b8afa2e045c283b912a6255c05680c901c6002c32c8aa90026296c0b9816915aa0484028802304ee2cdc61780d9041e0cfa009cb85077215f45c080c901c6002c32c8aa9015a00042c6895312ae04140908ad502d6059c3ba80e10f0a00f4356835104c60a82005c0c9015a05542be8b810d56002c52d817502d22e0c56a8447002502b60648adb170a15f45c080010f020ee452d80ad0cb22aa40708105021e01e45a4878706ae06aa082c0e100a201e40118ba5169102b60648b850afa2e0400083b912a6255c3588be7015a0e6c2a28445021e04840998b9b15aa2aa45c18bfd0126116c22e81050612038405b80b5080617ec23585e5095212b40e081af1712007c1aa86ac888b15141cd83b908e211145c183e30a5216342d185a717122d2432982630b0d111625484ad171203b45c9832386ae06ca056c6b117ce1acc25386ab01922e142be8b8100021e041dc8047064602b45ba8445094215542a4840308e604cc20a8aa88a93137c1b744a1970a0ee402386ab0afa2e040648323015a2dd422286fb000e005435986eb00021e042a480330b4e2d2402081ff041a073459b4445888a111c5c184c9094102b60238b85077215f45c080c90d5600041b186fb015a1e1a191c3e307be15fa064cb850efe00060008a5b01920f1c5be80c9078e00045bc40c9970a000452d80c90afa2e041dc804d12a6255c3a2815502ea05a45c18ad5088e048400986ab0ede0144554802306462cdc5a4802d01c200f456c820f185d032611880c91691004e2be8b8102422e141dc804d008e2f4c00980f70a560c145c3827518b60f9c3c5801b18951d160008a5b0afa2e045c283b9008e316401683e507ce0f840368b83170e2dd412884470a560d8c37e876b09f615da2f3c58b094613e420c837a8aff2e0c5ba84470ef50c8e0118b37005a2e82064c237166e1d143b240018afa2e045c28001072a0f6c1ea83d9170e2dd45c180c90ee9058e0878b9a8193038c1dc804f0aa61db42198659129a2aa2027c62b0bce132c5c440018eea2e1402780e30772058c005857d1702196455480e112a6255c19183b90cb22aa40708155008e254c4ab80510002000c0038023166e083401e8019019200c42bf8ad502d604e443e457f889a03d436d86bb073a0194294825112c5002e2be8b850d661aac35886eb17ce1e84554877501c22e044a9895700160c8e0908ad502d6059c047c7850089002e0aa86b701c22f4c07183b9008e254c4ab857f0736)))) (q (q (ReplayFast.packedGroup 6 0x130e26181428dff05b40d6414387c6050a37ec13902da2ff2376c357054518a6376876c8a9714bc2958628857713cc1248371056e159a10bc3f30e321cca0bcc08d057502de23183f28003152c05b8179021e0004580802d00ae01541d083c3170204a408b8aa915aa024c10b46e38a7a03220f0c5f903c10f1e29e83c68c47188c37e4179816e05e4363c3bf00c11a9611e826100b201c41d1801b04391a8e22b84550b911a7e25386fc8d3b0f94037469b803600fa330c033183118a638c872483c30784161413f827e02b230acc590672039a2bfc3df18f1085e10b801e82df0f84019816e8a1300cc2844533811a14ca13bc7550e5105e605b800112a6255c1df857d170203e42a5802d00ae01640a685e717062f0c020803f03ba0bfc2bf83e704ee05e4109457f816e2f0c1df805909be00045808225170e15fc5a48615048a2e1230ac3b50a6a30e414545e787ca05fc62c454b94b602dc1df8001160201f42a5445b88ba116c2e4c4eb09de17922bfc113016d152e02c823d1691044e11e805881e30efc5f840b793be000458080f1024a2aa40898ad5012604b45c0810f016d03c607885c8884f10cc02840f1873e01844ef8001160203c4213857e8a6b14ac5ec4427884e296c0c1c02d12cd05f61de836d06d613ac15b8535054d05e6016806f008205e40be878481e3179c2be80011602109c52d83e517062e04257844713be0edc1d3839f01f211b43a484330305037e07880df05cd060e4ef854b0046109c52d802d00022c044a9895700a2020c1128b4904c2087c036821d061205e40df82e70f0a060a2f3caa915aa179c2e4461397a609aa2f3c08d084e296c0008b0107ca2e0c29986d90606109c52d839f13be152c011802d06d6100c05180cf007d17264ef842714b600b40008b01010601c41308b488aff020c5a443d787ae1bea2a5cb37084e296c4ef80011602020c2a28b488a9303c416245478376090c0f24545805a2f5a145c4af051514d622e83aa83b3076400f453382b2113c07a40b3877a02ca297c3d317510dde0be83768a5b102c1d5442793be000403b8b00883f0ef403040b7882203a405b4401883e100216fc1bb0f3102ce27982de80b7087411081f1066609ea000c0010166109c1e2824500b5128618186d8893f05843a8442781da109c016803e88d70be4109444584ba0872213c42714b50c3e30d830e884f03b44ef800107320ef41b684ef0166109c3ba8045007e084400c82c30169109e4ef8aa90afa2e041db877513be02cc4a98957008a00fc108801b0d5a0d2c0d58b3b066a0ce4112821a884305d41f28c5888370f9c13b8c2f18b10de61e984fb06f1102e29a85330bc9101604681190bf907ae1de84f3049208341b881eb03ca17ec00d803d01c203ac16243c784ea088a1cec3bd07550e661de84f306d90e5629b823f04390c9e22d85e485bf14c412482de81670004059819d878a091402c416f87061d7c1c040b3800202cc4a98957064e296c0b7819c87270f9c638419d805a00fc020819d01d601b4136821282df00b4130816f00d902ce12180b2864f277c3ba80010a6e08fc08a83bd12a6255c1b6836b0afa03b4030840909d600fc0a885e500360c9a0b7c02d033a05cc0b787850079092e1258bf4871b13cc1b843518c2a198219fc3370c421982193c30d04410ba620a837085bf16e42b342cd8db60e7215dc44f0e5a1b7c07a40b3877a13cc1b88537037604540f481e505e602ca15bc5350a660a9e20484130bc90a2e223846c84f303ac5ea425584be0b9a101c3bd0066051c1b6836b008213ac534842d070908061868150839b0ccc0e34115877a13bc2b585f306e102ce05982c480c310541b5400b8be618fa000c00113be02b400583c700c2296c5be811500150186005800113be0e541c9838d170a2fd41128241047a2cdc5a484e70b4e15443b18bd300c208020e2c3fd0135051e019803e822b1d843c181151691050e329849e802b0f9c639400b8002277c00580ac8027023408e80f48017004c0058a5b02ea2e0c0b48ad5089e00044ef8155170a051c0a1820117022aa41da8ad500961b6c36e86eb077e2fd4112823d04822d2459b8025038a0e74101828b00290716294852b170e0f9c13a83ab00e225940dbc625061d005600a84e70399002e00089df015a004c00581c502aa00044ef813b028606741008aa917ea089411e8241169206dc013803e836f2e141da83bf02aa1b6c35d8ad5011a2cdc01286d900920194128828304ae2e1c10183990d3a06dc62d830f0b9a1764129c4f706d9080e36e84a717950806087813b02862b54554808d01e90716226844715aa05b45c1416385ba084a0afc019007d005e11e84948027004c58a800113be058c00b40d989ce149a00bc00113be005c05640c987c62f8a00bc00113be0efc0098bf50192005c013802916ea0f7c1c1836d008200fc27f81dd17b5005e00089df17ea0efc0098241002e0d8c5ba83df00660e0c27e80bd86da0dac050c5f709ed005e00089df02862aa45fa8241166e0094009853d00160efc07c80c91692089409d8ad5011a11340248b85076a06444a9895112aa255c19f852d0a5e0284128825504a6005c06c8b830e9217f413c846d0db212b41818b89014e03b40e281b3007e02f40188c3681f3100c1b540dd804a) (ReplayFast.packedGroup 6 0x314603d8a2685e30ab41784c4f84c6316a625c4c7028503be13180ee989318b41a2831e988f0abc158822295bb04dc08f8adc979318ac5e44ba997521aca2a4c5f90a9131165f38472988700cc1c24b81837608ec5c04c418a5616442a646918a56163c2a646058c0a160a0a2c1450d212f262c88bc8987304c40284bd780662f5a619c20d02c928ee11b8239147530be29585930aa530b629585930aa10c9e26f8554821b0c9c0864789826e1e22615c2690caa160a147c62b051d022e11187070115106e257853281d700b4075841a985304cc31587608d971b2c0684c25855a02e2610c083163930361e68c0c8a83150410e42f185e20b9a60ec08515f1305e016806c8c4714ac3114c0d8a5615da603cc3907212e560aa8b95091d30162688c488d831b041f944a38c1218142514bf7845e18cc1c84bf189f6149a554c633024611c2382c3cb0e0903ae0758aa897df0cb41ad4be38c0611025ecc52b07a61bea5eac52b07a61c8a5e8c22f0c661c0a198c3310cbd13760de84dc977f012c5df4bcd845e18cc5e4c52b0aa52f1e1208c3c978308bc0004bbf889a16725d4c4a7072105e60258178812b025400f4ba789722d8a0edc1db13bd2e9632984c70d290826107820905cd030e06182e6974313ec44a4b9d8a0222525cdc071074e0f9400f822300da04060628100857f083c15f416f971205ba01cc3e100710e5e117839688fb0f940bf847c8e0714ac2ca87028e171c2c3b64b958c8e1c9a5c7c011014d2e361e88b8b8e7e1dba15fc2bf03c5040619a810103152e260168c3496070ab415881e8953b04ac09b8b1892cf054c4b3814e87532fa4028438787420ea42b440398c0e182401c8386952f2a7409b8133152d2a7658181311539099e133817300d92e1629b823f0acd2cae25584b716552dfe096828a94b70e7c52d4b53879a16641f94b498a6e098410f4b0b85660abc0854ad7896612f45df4aa9841e00f2193c45d064d29a60168c74839b08840e6821c8ad707a43a2856a92cf024c08642c38bf20b0a4aac60901960b9a45fc4fb0b2e192445f47898472259a3c0c02512a9127e227849e8b3b0ec43c044d5879a167222ac5950f110cbe1b384d483470cbc0d1440188aa100232cc3b70cb10d1e0b68346835304740d442b58a6e0ad22abc2f50aad29962f6860c94b70e9c2b449e98a6e15a2246c4470919256e256876492b331d40708139011e1b5452d473d981a1602190c4d714d1023e047803f06420102047c031005e09e4047405580aa2e22206c02d181d015602a89e900f629940438b53081a2c2c4ad89590e7a0984554473d805a1cf2206c055010a27a202acb8912b6256402a8a65005a00fc0768b0b059602241cf811316a501562068b4900aa2b5c02583cf00fe02045858b8516a603b45c5824b007e11345c6801b004e00cc5bf854b002e2e3a206c3af081a2e2a5c9c14d01592d26000805507122dfc1df857d00c2051c05680ed029901565a48a6500aa04ec5c98b0a80ab2d2402a4b9380fe00025a4cb4916160004352808916a514ce2238470822304442994b878a7a087a5c2cbfb1615015602a8a648dfb0ed43a0879108da0e6c2a843d186c6111c1e886fa8b13116437e43bb88a604f41dd438d8a6e08720dbc3bd0719040e08181b680ab0004040858900a9103620681988b1308f45a943d7888e0f5a297c3890a5d0bee295858f0aa1068e0d182fa8b0716241d385828c2b12ac3c0873f0c291d7e131875e816317ec05885489707032c0c74751876e11343a84b81841a07925bec33b0cbd2dee5e681ce96f30cbc1ae478f85ee0b12377c2f70bde0b0a1bec37d0f1e1bba5bac3b900a12d260b4813b18fa015c00c839f00dd2cee0b085fd17a21e4a344c1f504250f761a1862f0d110b0617a82c082cf0f740b34b378612086a3bdc3af0ef52c56014852e96030e8c1104ad98d8611c256ac23300a11a9611e86a48a03135c2804aa9805a08441058c2f00d9296e0b581aa93bf0bcc16040918122036c05c49678c6614ac3b042b584860ad2352c059073e1a923b7c12f095e185622383b508ed0b2e01680e781ce18543b740d78376086a068c0d7059603424b2c0e90885079e0f3824e85f70bec1ae496388d20dc2488c911057224ba43ec47b0b0d155e058887c8a9f11ec2c543918a9e0e442ab4417882e233c04088e6882f01e404389048177051420b80ba92af09bc13982e691af253446b4955840a0ae40e84953810226024a8c5b70e49253e4f2807b14c1235e49d88fb00f6235a4a6c94d00f2021c481494d91c6020446548a5818e007a43ec5fb058d1e963d089d7131e02044fd47a18f422d7403d8a528f43021c03c8a768f330ce419a8c5a8f2700a41ea80648f0f02045a643a587520e943c1c6070c0a16023c0c52b079a1bea3bfc65318891dee22383cb0e451dd601f804103e22f6a3b7c03f008207c406f47658c92123a3b0c3b918660142009c44d00251d6629b82208de71aac02846e1807e010406187848da70d5c26886e08adb00b437945658aca0e8c2b641958da61d6205fc0bf032a035230cc6170c320eaa3afc53d12c51d5619581c6886300cc1c08431007d1d162fa861b038e0b4419989f505851c9629885688e3b111c644454b86c6152a382c4ab07e5167625b859d07e51c0e37d87630aa5)) (q (ReplayFast.packedGroup 6 0x1b4138826d04f200fa0dcc1b906a217145b08199178626945b9859916ae1404192435196c22bf44a3894b00fe295c1a4c3e705950c961c48ba085db306c52b41b996c22bf404289da82bb0114020803101bd012e0568bf5021e089402a804b0c660d42025cafd11da2a9c1df844d075e25244a284c105720234012804b0e8e1cfc3a186eb0e122f4c34c8303063a0c7c00981b901ba0c94176834902ba1be21a8c24516e10cee19d8350860f0c9418347f58ce622c2243c30d01151216242882b0fee122c41a4485890e1fd424287f8890f121c244882e9183221446088f3110526960198147008210b41908c4292f300cc0214973825a0494555492d89a224b2442c647110925a61d88c2c92cf0ec46174705875e1c124b0c4b9165517a61db8b7e88ab0f6c22a42158bd20852493c44f124d185647589728a970ebc30a42bb877a0aea1e9c3d30a95253e000894f077e2584530808102262d3a4b0c039169e02242068b06929f27944a7808700722d3a4a8c64f0b01161607284150b0924b61aa8b769257164c606492586c62f623bfc3e30efd1e1e000878713c624945a6803900f6297a492c0010f0e021c4f141af86da0dbc1cf81ae8f0f1e1c52f8039169a000404489248f0f000402787868dfb1bf43984925881a2c12491c36b07be06bc0a3410387ce040a34fc52b0d3e14d236bc36d09be0dac2aa84030dad247e27682a682070e4c29e827500360eac039810318b524363198054921704cc5f5865891f704dc56a487390e625a247ccb15174615de2c784fb0a560f4c2bb40198032010247ac8f31182231e47988c6910b221446088f311e9221633586730cce221247bc33904f5231e33f88c691e71a0c33788f291eb19ac332888091e719ec462429185220be45f7413b878a04ea249c36d06d617dc249468789ae0a9a2cac967191d14fe01983830642010226dc537092714fc27b43978a560ed42ca839683ef07dc26d8504842b0bac04f8214838b071424988770ce622ba249c6710d0e221a0e2c6830d0219ac43d40fb93c2266c08e89a48157031407d80ab0389124624984910755079627981e4812b079417982090d5a025231dc3c10c76254204dc3ff018e026a05bc0b70eaf01ec47c81198476131205bc8eb046e113c2d284e700f6234447983f911fe0d8c1e488f7016e1d5c4838119027a23d247bc52b0ada2432468c44f082a2342476c3bf06a523ae5c488eb1216020403d8941009e23b2475c4d511d502d615682b301c202d2475cb890b96235a229c3e3190104f609e845291a30384612484d877e04ee09d80568f9b14dc62343c785620abc1e3475985620abc3ac477b848218fe16d82d905620abc10d82210a7a09ea2e5c5370c7d113e22780890b9518fe15882af0c7d1bee18b8313109918fe12282208b9730d4227802d010223da227c44f0c7e172c03d807f009e234236bc39b08e518fe01c844e8b97113c47b8085009e232a2cecb0100b1091e12384c4839f00940e7456d85620abc62745458492131226ac2b1055e08fc3ac44c5841a315a1fcc2b105660fe2227cb89089d11f622c847c88a7114c585444f91f601fc48f40098012003c2ce4427976212bc5db44018c3618fa1d3c3af0ef61cc438240998132100205bc13300420ecc02386590ec21aac26286fb0e6202da0acc3af09a904460ac8111089e1b5a1bbc53707390b96213876c85c70ed45e442cd859a004a133c2b91891062e2fa82c88073151401c41838042316201cc56d04ce00e40c1840d1259060e13380390ada0b8c477808512f100e620682e304ce1f340c58039192623aa01cc03911be00b41c484fb11a6181c2598183007e222c1cf843706d50b8e13385d70b96248a0c5c7cd04ce00e40c580851249062e0c587cd04ce060c1f280851255062e24087cd005a099c01c82e305c20b5c172856d030609841d3806d031613ec2cc8389010a0ddc64c47cd84ce175c2e587cd11ce248e1258253877e094a3e6c2670f9a324c4b847cd84ce00e44b084fb04ce24a4240802d05c20b94303818304c20e7c036818b191a2d2411f80fd1246000409587cc991b175c2e5825284cf00b461a82668e6b1cd41f94267805a3234133808e991b00b41308b9b0382323264fc0ad007e02bc0cc4b49847e2d22646c183073e09841b6836b191a028256ac02315a932762de8b8499371b7c3a94c99808220965488895052e20925f8c38917e1325e2be89f6992b037c01f4c8989ce32220e7c2b9039d2dee09882b916f60142649c3e503052a4e13083948daf1b5c3a6848e8d8b1b143744935897212ac4dc42c185820112191c0ed09a20c8a3bec77d023e04dc549491d893a1a521bbcc47123a0dda491cc6f1269247648e823312453236016806d047e2d2419a86e0991308dc295858f0ead31fe00881ce98fb14ac3ab4ad789722b5a63cc4bb175531de0968ab098cf319c518812b14b931ce019861090e708340dd8873170131c61ab829e966f097c59b4c6f84660002636c07b00ee2a6a3e9c2b90fa531ae03d8077163931a60428a3498cf04b409b8a2a875304dc1d4862f0e3904e63178474816b04e405a40db81b604123b2c3db089e05843b24c63810a01ec5154c618dde02e2629c26518a530961598c2498b304940284c57855a0ac40f14bed8a7a2fb2629c26905cd) (q (ReplayFast.packedGroup 6 0x15a20a4c50b077e0d7455d84c5157a02040568a170ada2b2427383b10b9617bc5628149157e040c5468acb0f0218a429a45ef9232245c2558ac70ba70f9416545cb8ada2b241d8835d1576139c2628abd0102285c0b78ac1079200b42d983f30e620e4c3c88535159516761d787fb07e5142e28589a286bb131455e86bf06b915b62628abd033a0d722b4c081142d142e26280871579131601c8a17158601ec02789a286bb021c4d142fd85fa3052084c35d16f20cac084441d87020002061c33901850fd62f7878e878f17bc17b82c6819b033445240d381820fd404f841d0d92034a16dc61d181615a2159c63312cd0ac629583db0e59094e1fc895c8233044c05dc2af11a2046410d82af0072240c05d896b076e011c01182b11236048422684d50ada0fe430a897712ba08dc12942b1920602d415840bb855a0acc05d82b180ee249a157c0390436142c10d8039055e30cc2be891312d604cc489893309aa15b430a8c8912ed0abe227892700ee240a129c9250de5091e26f80048437086c02788e28437013c123821b11d6150c2f085d304a6086c4758543016e17842e988d509ee16941c484e71121086e619844e8227086c49782af0f66044a10dc1130b96070c3bd413d910a23d444441139712235a05bc0b7044a1d6408980b7044a0f1c2e0411389aa02dc09e822505620abc089413d827a185410d80b6848f0fe446e41139602044a10dc21b046e08e4498421b91aa08d446d413d816e089426240b785b600e405b82db027a238c11e80b7027a238c15882af0b3904f605b890305b604f408cc119126504f616d84d50c2a0004011821b0b1a0ab4159878912d601dc493813d123602ec08f8c89122502de475821b05b6091c3ab83f9016e232c46e84e7059e307c4b440b7816e01ec1c488fe8eaf1d5c2278c3311a9091e16d824711d6150c3bdc5e10ba6094a167c0290a5d086e16d82b1055e086c167897702ca113a10dc293052e086a2eec4af09190b6e16785c1059e0b6c16c87cd171209ea1e3c3c70c7d0b3e1678b890ada235a285c44f00f602dc1c4877711fd0f165c4894c859f17842e982db05b20b3c1fc85050bba150c12583c50b6e09344758059182a0d6c0008213126624ec4bd855906860814407880b0a1620322eec5dd04fa17842e98b8917861dec27b45dd8ada171c2f085dd0ba60ab42dd89411276113c5fd893f171223b449b86430c661dec27b892f1222139c42f40cb893a0cf4065865d0bb610a2260c4ef09811fb601880408f8f1fb43e3482b95ee146c57a47f980fe260a26dc4db132e31b450544db89b625f403f899e89b731b40428a10843f136c10f47ed8fda248404389288fdb020c042893c8f9301fc4c047c791a6236404488e68f7326dc4fb807f13151df663b8a9a8c27020c3094735810a021c03d8a288c2702145ac451f877a0dc228ac5150f8e142c3e445158a2a147c3f642f585ea17e407482c48a27000424b80890a25146e25784ab15e5144658d8af7010228ca152c2a50a21146657a8b19010228c2289c4970002020451544a58c2627da196c01d04450bc61cf83a1094907e619681f905e103ee28980fa8703318c3dc40d78476035a1b0cc4307020f7c1b042a5854a146c44b85191129148e4dd851d93f601fc4c745138a2614744ca81231341147608d89aa8a2704c43be45118a3a14444598523116914462898511116d1476449888f0a1e224228dc51b0a3a22ea01bc1bf006e2e6a35ac0870001184e4e98081131515be01b806c83df07cc0f74497892e15bc6078aee892f00040168a49092e01ec4e644978ade2bbc49c893717f62d2c056884d11da043c5668aa1011a1cd452480ed033200fc02284030826102401887f90d6a125c3c386130001125e5e18bf503ba1e9c1df84c907c6110410983ab092e2fca309c3af089a17f425586128ff32f0c26f856f15de1ddc5a383630e6a29244268acd17ea08945fd8b4b16a2000441587f9129d20ae5df876312d11e9e18082128e6b20ac2b7c56f0afa2d2a2b7c0010322118403f8a49010a2734417816f168e0f24056810f005a12e41d78939126e320c1a481991786327c01f8b5108060c840a685e70f0e10dc14587a711161cfc5f383d10ade1cd2417c16f07122d1a38ec62b0e3920ae2068aee8ff301ec0ce89cc8fef30242c147b9936201fc4c2474584c62e1a31ec61b0e8a18f20f7c1ef003d1ece12086570746016230ec61d0cb51e6e20a89648df331fc05344a383e209ea234c46912c617942fd81e883a303b40b28211041607440bb817112aa2f8c3c241d181da128c3cd81b2839714dc10f400583a200140e546258c4a0732296c4e715cd117e2e68c00833721741888878832f177c2ec845e8327064c0cb819b0f6506e61da81b889831a8c296439d82e205dc10443518a620f8c1ce42ed877a0daa0dcc447124a2e2a025c1b913b6012c3638aa68097012c4ed81b983721034176404b837206445fd80ad109a2da40878ad300aa11345b083af06a22dbc2108a570332100c26084730c6603b42848b71007e2d5c1cc802706c6012c59944c18332100c0dc884d15a602340568055021e0efc02c8743060609043dc8b3286a306e45fd8b6916c212ac1d7884d15a6023422680ad021e251c4a58199080611b439f8bd3002617f40aa8a57005a) (ReplayFast.packedGroup 6 0x8340dd82df0476079426f89bb0a4a1f541d8852b11f20f4c0f682ef16a61a442ba82590c1e081c336848306f909ae06c803d007225fc1c489bd162a1c6439987170f22166427d804907920d8c2be8581136e2d4c0ac89bf04d626ec273852b08c61532135c3bd0b7a2e741b641df80c210541cf836f17da135c0fe883b0c21062e2be83bd083e0bb41b685f7132e26b44d882c902a6049c3e940af932e26b44d886bf02a6049c15c87f303161f7201ec03d015e1cd2073c41501d20dbc022815f03be02e2058c0e902be30ea057c0af07ce113c0588921059502c6043803c815f00f439a803d06c6036405787c7010e2bec295802d0766011c227857d18322bd40738a95073e0f94099836b15ee20ac201826a815f00f406c87c7010e2be457d838909f600b4227857d007e0bb40738041086e0f94548882b111500f606c8245007a0364469844f069100f606c8245007a0364469844f005a06ec01b8b9b04e2325201ec0d9135e00f44de89ad045614ac2d6838909f604fc27382050eba149a01ec0d911a6113c4dd803d0692091201ec39901b209144d789bd09f626b401b8507005a26c41f78bdd136208142d98805102200f42ac855b0a3e205405884391012204c15c8319132e02bc28a469985721f6a23fc961164d0b064ef82c087df08cc11389ae848b1cd44d7808112fd036602780d8827f0ec42d28bca81b3036434c813f0afa0204056810f17ea08941df8513048a2be4360847f0b4a146431983af0d4a0fbc1b686c908e91a9628c80810792216457d86e30d49216631989670e971d8c38a82ce8d4b144441584470b3904fe06c857d0a3228a40ce8a350b5a02b40878bf5044a0efc28986330482289c27383910ece1da43738aaf0d8204fc50582b9000a0a2418f469981b22bc40408a2c8c4b07fc00245338b5a08bc2964477889a2f42192c625044103663528015064a03645788aff08ee16b4056810f17ea089434c852d8c660bfa06cc57d06c62fd4056810f044a0c941d8885901b22bd424b863312ce1d8c3b48bbf17ce05242f3882b0a662bda06cc32517ea090442c8593005a00dc056810f044a0ec42a1885f0bce21742e085070a5a2f3431987670ed21d2c5f380d91113111c255847081b3164c57684fb0712081406c452d8b260ec4296878712d2111c27d87630f5e249242ec38910b9217e0568c9f029921762c98aeb09f6081427385270eba25a242cc0ad021e2fd41128afb164a2c242d686331082179c5948855888e0bfa23bc57d161d0c960ce8b2d15f211dc58980370b82141c1924841815a0efc360c06102991a6622684470292179c5884605846e08d44d845a18c0e18122c0c3af076626da261c6530b01114622884c288ef16b42d08b2c85e704dc23b42ab8c660ec42a981850d8105fe0aa817f00260522154c2a905561a62163c5fb05e60b1a41dc1f50f1915fe1818b8e88bb11742bf44cd8bee133241ac4970c6604bc1df805916b6089405484b9106a040c5b64835876a25a43b48be708fe11d2379c6330de5073e5c781ce8153137c5e140a580fe2942001c0a900060292161c2f303be0b0a2f6c5ed08260dba419c60b0d590bee1dc82fa8be700cc58b456b80f6292a21ec2350ad50d66304843c85c30b5c170835a82c70be41ac81dd02c5119e2f9878e84d7111c1eb826a882f105c47e88d900f624f2231c46708c61c8a417c07b1471203e2c989d8901701f403c89b48e3b274403b8af283e307c447b46bf936e18cc4d843c5804a203a15dc54505750d861e2811884db00cc1b0403784da00da346c3b50e3919ce339880a8bd70f7c35f438384860e0a156c5eb0d1900ee1ef803a812b0ab404a454b888e152a407c23316f520360108c289017163446347fb876e242a3eac59917e10a3e1da828e8f9b0d8c5ea40b5816a25623c0c2270f011ee60b081488e23186c38841c985f22fe410940df81be2e7a008c01103911d5e14b84948e7b01e453d44c1877a1302340c9f7136e1ee4044803913a5124e1d18492832b04c456a40d1832a0342338c5af0095049e3e68757025604bc09389a08b0307ec3c685808c071cf433888350cd620ca21ec603087919c6338868110811cf641d883f0cda20c2282c2dd0a0a1cf21a8c3510cab0ef41b6450f90b2143c42a4503852a0112196c2dd0caa140a0fec03303fa1412085c32d02150bfe1da81991786100c26f8c0708e5082e0ae821104161ab464a40c385fe030a01ec081007a00b44bf47cd952e1d5c4cb8135136d1e3e30d86428eaf1e3c4b9875713c11e3e54b89b08d1b1a3417e43ed8ac20fb23bdc2f9052a0d6a1acc2f9052a0d623acc7db06ea1f520fdc58103f6161a2b3c3bd09e6159a3abc129025e266a25dc1f7003d04e625d81388e5b089410e47258c122f8a379c44d024608d46038470818707c406146c989be301a33dc8a7115219ec43a46bf89fa30fa35ac4e707210dfe304860706fd1a8e2dc87248c2b0bfc180844086a31a8c1a845ef8ebe289a2e5c39b0a99153e0fb854e8adb0ed43158c070e39074626481d08ad708ac24b4569984e28a2285c30d0cad131611686b482932b0c0a48225098a2af40438bf5134513fe5e1891f03310e0e29b83bd056a06ec279856a82930524561435d85a209ea01dc03b09fe0e0a0a4c4c5157a05241c48ac102de))))) (q (q (q (ReplayFast.packedGroup 6 0xa7603f803c834306740d0427581da040c0b2803f006200bc10984290c29099603c8a1083ef16cc33841a18eee06820f1c23f053d0686039834b015d051635683ea81bf051c0d3803b17b502be0578c9116a902be05789870102273a057c0870ad501ce00a807306e602bc12681a1028a16e41248545041a0a74151826904ca037c49488e700ee241206fc20d01bd06860578073049a0dcc2a188eb007a01fc04286c9119e16e4124820d053a0a8c134826501bf078c06f40af80e60dcc0fb81a1015e0dcc13e8119078107de0398373007a01fc0fb819d0d9107de1b9854311d60f04057410388120bb2057c37300e6040c05781a1833a05120b4c5590ca9051632686c8815f0dcc05d85b9077a14c40574103877a01840398373007a01fc0818089010a260c0568513149e04bc25c838914720ef41e48531048e28340a682b90192294422381990caa214c2018437086a13ac2c0850f0b3902be131823f092a0454351829f03ee0704057868b0b05040e1de806100e60dcc01e824b083a0214340812f071201fc4c084db02a6091c3e940b3841a0512039c39903420f9c298827502060e4c039801b02d202cc2ae847a83430dcc1a581a0824304dc0908a18812f1ab404b801e804f009c6074247877a0b242fd84ef06e1065615c8195078a15fc35741a1833a0682113c02505721e0436280a683430ef4030824703420f241b9822713060e242d982bd06a21cc4372853913010d461d7870509860fca15ec2470a4e089e0d0808113320af424b82470342235c20b813506a20e2404083c906e6089c4ea42bd8342091c0408532848f0ef40d0807b010e091c0308a0c848f235c20b83510342021c03d857d149e04cc1c483c906e62944113c4ab088e0ef40768165007e0dac0af81ef005e100c20487a70852167422085af09a2012a0d0c3bd00c2091c4cf857d094a235c20b800103420e3c09a89c513a20ef41b9836b06da100c20484df01da059401f878102be07bc1098351005e1ba42148be70c2a12a426885cb08dd0686123899f138a0ef44e882050afa129400083830e2e089c15c898900520f5446b841703420af427c80ed02ca19540af89df03de1e9c40e850f0ab2215a0d0c99f000204d44e282b913a20ef41b9836b06da104c20484df09d603b40b2803f05921e042c0815f03de084c1a8802f0dd227e42148be7088e1d6430a81a10c41091e1de8061077a15f41238a4d147e29cc50882050452196435986af0dd60c0c00880008c4303b40b2815f06d607bc109840317e612a42364247800215f403c8b59076e18840998b2f0c760ae456a86b30dd6059432a81ff048d11ee13a8727072611ec64246c98ad2103c360c08900791afe597807d15d11a96551807d15351936405871c8c7701e41198b2e8c43267c03c8aa28c23008c0108a9e8247048c4d4460f82b61ee22fbc22d000117c60bb864c8bdf12b44ff4197832e0eaa1f5c093003d0e0e1f586e5002102562798383048606ec15a83090129116e22d83aa8943128400945cb8c5e27fa2dbc2390462125a2a6c3ff0851047e08f8a1e882310241b5414588220512272c6450171050631884e50a99040601c802d03762b6c632801f0202050204ac09503d1160641d81fd0085156e2268aa88a77045c226828e8987195429884b7097200f4206845713260f8c2db84c28a73195426f83bd00c2260c4be8781130914ce2be89d28a4f15f44c54525807226421e0c3c10a6216e4131823f170a0e34351863b0be207dc0e080ae8a3f00e452345158072298a057c2630e8a02bc3fb434b8b72098c11f84950e8a0a7c0fb834b06ae2fb42c183e30c42197208dc08d0236029a241c3b1075e2802036c23f00d90c3e01c8a428617100c176426184fa0464047406d96922a4c130801b00e201b452d8169061d087e11f830b043d000e15c8131000505ce0b98c1688af10344c6431d85720c7221cc44d0a650fbe22682fe87a718cc42a43a580722912192c1bb04820efc1f18a710a7a0c921becbf502ca07745e140dd897200f2008c025026a089c15c8011044e0ae406e43198a7a098c3bf42f58456089c4a742df87c6130a0fcc3e305bd078e00d802f03f2078a177c45918950b7e22b853b0755062e31985cb03150ace2d6880e84d714e41534259846a0aca0f6c43d0566125a0c5c63318bd04e61f183a5189902be1f18619015d03660978138816709d410e40af87c61e0c5f283aa807b036401e89b3015e00e403d8a2c80eb2e5403a40af81b200f44d9808715e100f606c803d015e01ec0c580b303da28d42be807b0bde01ec51885a50766139c11b841d18ce18cc103cba915a907b601c803c8167036401e8389031602bc01c80b300f6289c1de857d00c228c4176836d09b617dc099841d0592054c3e941e5846e04fa0c5c0d9007a00e41c480af00f628dc27d857d1462062c0f2820d03760b7c11d804505ea078a0f2c07b146a28dc2cc8c5100461e241c0418b8afa0ef420f836d09b6140409981530fcd02be06c818b137616940f2803d07120f242be89b70ebe26b427381ed137e16ec0ef80ae83db1d7c4d683b1096e18ac1f987310f2218141c8418b81b200f40f283890166062a0f2c0d9007a00e44bf802900920e2413e83c9137a13ec58a85990e2e1c6c38c87910ed61a84399826b135a) (ReplayFast.packedGroup 6 0x2ecc2d387870c6608bc41e806d167e093c10284e7077e205c45c82c310c60ae40308ab280db2eac0368b5b1766169c3c3822f0c6620f41208b5b13f2034e4b880eb066501b65ad8b1b12e225bc1a4807d14e9002e331800b00da134c3bb83c480db198c0e481730016198c269839900da0ef4039824b0002103c324866309a6071459e89f70b2e08cc069883f027a0a540b241c58c9218bc2cb88c482e70e640368073175e2d0c0e282dd02e507161cc807300da2d0c5d781c50cc6072600584d3095207220e2c06d00e6092c0b9c9fd000204861db8274801715f40398663001606dc03681210c920a1425284ad02e6302c0f08bf5038907862b08654838b198c23f883f045214dc2b38b3c82e7198c2528073036e143c1de866300e600041a181e10662231429b86790ac613cc461412180e6198c00581b700da2d7c5d7854d088e04840b982dd13f905ce31380730a9a2ebc1de85f70ff620c455b856105d104860398663036e07da005c24b0afa01b43318073001619240908c0b02e611fc256896d0576165c59e823f18de20fa0b9c073001619242cb82848243002c324806d077a198c039812108fe12b44b682bb0b2e000459e823307510486039823f0241002e03683bd0cc601cc4fe8baf0a9a05cc16d8121038a0ab43018073001631bc5a141c58cc60a8c0e2400b8cc6002a0b9c3b700e609240008275168504862b284ef077a198c16d8121062a0bf418941218aca13bc1de866305b605cc09082fd085d05ce1de866305b6159409088b109de19dc17e88ae80db198c036854700da10ec0b940d38c92198c069836906e6140445f443b80e6080c26783c58cc601cc32a840d07d211ea036c17305ba01cc258843b050a1924036855903d30e640f442dd978615845fa41d98206172432a4173887601b4258866300e605cc1af8547062905ce258806d039102ce1de866300e604f432f83c502e60b7416883e90166084c0d341c98cc60e640ec81c902c907de3318285062a191c0fb83128ab30af40b7803d010a02244ec443b80da198c03981b680db01b425880730b5e10ec32482850cc6151e2be84d2887701b40398435849613c2217c6670cd622b21d4c23f0751103e198840f0a8d0a1633188ab0662302c14240d3881e1bdc21d8435085e21943e088a101a6228a1b4c43506d1151e1de866300e6151a036c23f00d9151e09e83c50072151a18ac663062901b6331850f077a01b45c2857d00e611ec2a3c77707d1143e1de89e8862b0c54142c40f0509048609087f510f113c6278808500f600e451b44f189e226f2151c6d1054513ce27782fc89e301fc29244c3963627e40418b5a8803021404489d483c3198c2cf88830cbe0cfc30e81e0878b187432d861f07550ac60b7803c803b043400e82b083c3302c168828703c2158a1d4c2db107d05ce32f8b7d02e50cce03c8a7485a720bc4e042c580f6276213dc33f16fa072a13ac02304660ea20fbc5ed05f907a63bb827483b301cc0db81d9027a197c16e82d1042605920ecc073081e0c5421a82ec836f07dc287400b836e159c30b800a816713cc03980b3056a090c4fa8333094609ec54c854705a600c42fc81d90986024c16241c5838a0f140f486850cea230a0f4c3c5038a220c336887e816707a4059824910e507a620081e909e5100627984f108020ad22a6cbaf095a2ed22a2c9fd0a7301e453c453391322274332889a89e7090c279450f8b2e16c45af44f389e61592207c65f0cb60b442e68c1485e7143c2074141876a05020bfc3b505e505d60ba817e82c70a540b142b18bb60ac2090c67f024114c61da855a899b1824266450f8102202a075cb8901d513e62dd8c2a89070ecc24144c38bea18f225dc3b50dad121e1da86f28563175424340d385d6034a152c0490561031e22082a5018e12ea048c43f0122153405c439d81da0e720f4c2b50e2207a21cec4c9073a06ca25ec03d1619025e10781d5012e082225ac0ed08810a1e1a1828687ff0ffc066c0cd085112ce0258283084f1cf44ff43c1878212cc25a8c7916350c4e453831311510f061e08427164112d625a84ad163112ce25e896109622c8a252c4a5095a12dc5ad44a596c612c45ac4317905612cc5d34315915622a4334887486271994455428d894a0002143c86910a20c5444042858cf60a14456868310f10a1633f867d0cee21da090c6670cfa21ea08fc07b0242047a141c04b0102021c4c9427f85060a1c142827f10850a0e141881b05022082141c28d050620620cdc313033621aa189c313062e0c54433431390960c4c42742bd857a0916122873501121fe224ec955170612740fd43118df6218c188886c83d306ec12181e88247048c0004339867a0ce42c344a5894a27dc09a899e894b04dc0988ab082472b7409189f688ff27dc2f789f888f7157c30c8a8e883b194c2658694878b07145ff88a70cde21d209ec885027a23043398677110d0f0656b847e87070224097849686e3125c15c8a0c86a30ebc444434b810a00f2173c089010a273a039c01500e50af6326840f0ad1036e06d82e68343319c56a8a2a80e701cc01983bd124501ce15e81a100e60d2c5338b5500fa2c321a5c073034200f415e829d0112292a14fc07f053d0af612581a100e60af453389eb00ee2c3215ec24b007a0a7414fc085130d)) (q (ReplayFast.packedGroup 6 0x30e203ac18f0202074c4d7849713a61dbc39f872b0e8e129c223812f062e0f2c122802d02de273c03a8559056606e40f6879d1382039c0a941d38e6a02141584101892e2d644e880c115e61dbc09b8047057a1d240b7843316aa2b540dc8b2f02022d7a0c7c1d5031e1ddc46c81d2831f125c2db840d00f6293c2238633095616943fd818f13320e2463a8033015d07563bb893d03a704640e4c4d101da059401f869b006200bc0318c37180a182c0da86ad042605ac0738150835b163c3c4418f949e260c04bc633026e025a082c799031d03560e28a10818b03b4268892d035a06d41a786ad020a074c062820880c7110c031844080b70e8c02d406387f6033201ac063006a1b0401a80d500c607540e48081129e02b4087884d11da02ac5228a151446023406341d580c6035401a80910d81018e0338062837b31cc1908c3e80c7018c06ac03501aa06f40ea8bfb0d81075606a81bd00da00d40e483bf0b5a06642048bc3017a136406686c1077e02f42f085d71786117c0558061033221340768165007e057c16381ef180600bc10982d105f20b540e38c0500aa197418888830ffa122c43841c986fa1b020dec06701ab00d406a86c101aa00d40b7824481ab00d4043840d01aa069e040852681ab01b401a840d0eee12ac2d680af050613441c4888c812f1c143618350806b00d404b80d5163a02ac03e8a7681bf00cc1fe83fb04da007a06ac097006a02b4476884d021e2ad45708001011a0df45a080c783322f0c20184df044d025e01a89fb012e3082050c39f06d5025e01a8091881a1e92031c16f0f49010e59e82b9156100d62d380630afa03b401a884d0eee0df40cc8bc3007e059434d840909be00c400080cd0f4e110425484d1168a2ec42438ae4806b018c3bb8bc101aa0db41d1809700c6103404880df0812104c01a8b03187a20dc02181bd09ba033405084b48087031c413403581aa0db41d1809700c603b42068091082a037c3928409082600d42f081bd09ba033425a83f50086079a050c0ed01be1c94021c60d152207d4107803f07460e7c076802f0d5a0ce4602403581aa025c03180ed00da1034048841501be1c942048413000200d40dd80cd096a0fd40f3860d11ae010c1b683a3073e15f406082a7014227dc4c489eb088e18cc02483630e0625444fe40a1882a15f403c803f142229cc01780210f12028453c404383fa2ab402140d59782018c076809709da15f42068091082a037c39284090826035431f81bb054e061c146822104021f3a06ac06301da075404b40c187720ed44fb40a18c16193c4ab8582812f018c206809101be102407680a5012e093c41b8827014214842868807018220e2063c5210a1a201c55688388183185434440a1885610a401780c6812f029404880630142135c26c840d082a037c20480ed0322033425a83c7049e20b441387b7103e20e406082eb06ea03541c587210d9d0246031877700c6025c07380ed081a109c268879b0dde024204bc36f06d60e8c1cf806301da10342be81a709da160404b80df178203b4221843f038606441fa81c91052207c04f86cb0429072600081dd03ae03342ed83ed039218cc44d88bd0a2e205a0eac1dd0089072607589f6812f03b43dd80df0f7a0d6421f85170f6a07740ea80cd0bc6025c282805a834f0dbc03180ed081a037c21f84430bda13dc2ef84d90199037e268842680c7169c0314067877e0dac1b68bf5034e019c4d2406380c601b45fa8225015a043c2be86c70156037c03e8519088e072206fc1e114e502ae5e1819917ea02b40168c83007e07745ed877503de02ac2b7406380c605bc179406783ba037a031c2f3171205cc0168b89050a01b4033806306da04961cf827480c715f420a80630a56169c26f8501024a111c1da8249178214d43b1804103ee077402387a30d3d0a1614282f2852b1e3441d87ec850b0dac1cf8b8904e904964fb8b1915622ebc118812518f909d63e382ca84930294295853504921d8c0fb81330ef90926052852b0a6a1d8c3b6843303ee18445ba41f793d613ec3d783d083c3111c5178a110252072617f8633000107162018001032b04c40ca41738f8e0d220b1c36b06de0e7c3538c3e81d701e453940d38aae0b1c02140a5845608c44e2406d80da03ac5b585a501a60294056884d17f6043c5688bf516c61e1c22682250a5902965b58af7014a2bdc41a857d16c5034e4ea80d3081a01ec52840eb80da02040758163081a2a120b1c06d010203ac0b18bfb015a2134087878702e629f421c8a2082e7103407541638102021c22b409b806610b404d8bc512f100165fb8629000903ae03680eb01121442075c06d02de1b02069c40115ed01b62be806d17562d6c5d980d30b9e1e1c07589f9077e02f45d98b5b17561e1c07589f9077e05cc30b861b0cad03ae1cb876d086608bc0418659163601e45598a6914e9034e5d58b5b1766169c06983bf0f0e18cc1178397107a1d9c18186e704822cfc10284e70022205c45c8ab306a62c6c0b183411101034e4fc8b5b06661034261406d80da2ed45ad8bb30b4e1e1c11780d3167e300c27388371786093a069c97112de071458d80d301d627e20e2c08313f20efc03e8a7507ce18640b9c6430e1e2112075c3bf0b9e14f432b81bb04821e3c30d85d108d101b65da8bab16b6) (q (ReplayFast.packedGroup 6 0x10c02580af0b52198c32083891135012e03c89d101820154043804316b203b40738165154618ac33186410b6e1efc41e804b03b6027c43140878b46010a03cc07900861034052862b010e069a052c777081a01e402185ab0cc6190444d8389015d01e6076815f00aa321c0b280e7081a010c2d586630c820004146822f0c5a0d0c3f9883d110205440ee8361082e067c1ad8bef06120dbc383841302190156021866300aa2fec32080a50b5201e424b862d019503461d882ab030a0e6c56c83f28197019c47680ad0cc605940658bc3058229942648c23027a2204604831080f3010c02a8bfb0cc619040528bfb015a043c476884d01da103401f8165058200c403c40cb9786198c0b28a6501da1c94220808b027a032c0d940799786198c2d48bf5044a1904235821308be0b440e38081050e286403c83ef14b902965fa8225015a043c4268bfb0086000431680a516b22b3c22685a305fd029602180010c5a198c2d5834311020b84045c0ad034a2fd40cc81650826102434d82910ef60b64195808a80ab15f406880a5081a0b4c070843d01a2010c2d4805481c3103402180d10b520294331823700f603ac52740d18afa010c2d180a500862744597823701a10296052840d01c2254c115810680db0f3c1e5898c80ab198c02a806c820f010c2d580e10afa10340528663034e03ae315806c81c3021c052c0a5008616ac2be80d18cc60004316806d849e01b205fcb3117f62d94331894f0c8223b43178aa505820ae442d40798c5618b452e406d8c8220f202ac62b0c5a2782025c1330c56196440686b107363112021c06d008602fc03c804b015a043c4268bfb08420df407684c90332059401f840917861c940f987a7088201542a188eb0426130424d8bf280ab01540408a83144a10e4545407980da01e405fc04300da10841418043017e150c475806d077a0db427582ed099603b439282a70ca218d434786930c160d3c3ca40bf80da108405f84170096132c08980ed02ca00fc0af81ef005e301461b81770d5a182c48e8614817f01b421087a500da108420b80430506020404388d70b5a03b42848165007e261c0af81ef005e0e2461b8c0510de0e740aa8281042607dc0eb40a3889a023400981a908e6028c053830705d61c0436680be818f293c03d89d2818b038420a879b01ce057c630404380da010c062804b00f3067403c40c5808606740218bfb00da10840628bbb14f62ec41da8049015a21344768067021e2b9455c8b9900021134046836307aa2f445de8325018e2d12062c04300da01e62658bfb06fa03b40b2803f178607cc3d38213180630c2021c0c5008615f44e88b59076e0ef41cc865500c22cbc30884df05da0714551404380da010c062807313fa166c1de800100e627f428483990caa01844f589c5048e14040f4899e808715f4062806d01a2000403984210a120e6432a824709be1404176840301d601e41db8b910086166c0f340798c2201e451f8195142103ae3088baf16862adc1db819481a3107c062c0c501a215f45ac40d1818a325c062806d084201e42be8a72818b01b421081cf01d601b4062810f020e27445af8b5d000204e40688aa2827300042848b5506c60ed42108a4d0b122b3c22682a508662b540738b2e820f03ac03685090842000408389fb131227ac4fe839704ae1d8c39c8576820f0004062810f01d601b4210822d02860edc21081070272078403c8a1101ce28fa083c4210a710316083806d01d62d7c00089d116ba0314068c0210359031600089d1026e2d742db893d02261324076848103220344062824e820f0004075806d099214240768421020e27ec4c489eb13fa0ed4117863300920f541b18703089a1bfc4d44107800203ac0368421045a041c0a1c6590a7204e635984a7072e1e92083c00101d601b428486390a1210841328589015e0edc023842106c601e453b8a7908ee2872075c10700da03ac0368421039d03ae29e83e30842194c1a3845303f609cc075871302721142075c9f701d62d62083c06d0a121084083804b068e050a083c1f1013a11840368421020e05441a38426820f01b42848421020e109c0a1c3e303da09cc137853d0992194c0fa83a105e2050c09cc8d702e2132409c83e3093a30dc0fbc60b083907d629e82df06d9041e26480ed08b205b41a381070be23044645864483e301b421081f1133e099455141f180da132428480ed00c210543cd836f074607c42f682df182903463e587b101a212fa0f8c2f7060213920f6c53d10fa1e2a0f4c2b903cf13ec430406d806a067403641e1804608a402841d7908e07c440041cf884e012a036c035081a12cc26881e8806b01b401a804b039e075457c8b5d00fe02ac52941cf806a01b45ae89d7183a00d4036807593ae10343d0406d8afa0784036807503ae00d403380ab007a01fc1d88bf5044a02b408783bf149e06640308bc30806283426f828b0e8e1d0c37583030482125c51c802506e2073a0f0c57d03ae00d403a806d01562bcc5ac8a4d00ce2d540ad83d9009212bc1da8447015a043c0cc8bc308060a2c39f86b70e5624943c9848f16be094432382950b05075e03a8035009607565fa824100ce13440768165007e1a6c01887a700c501d601a804b00ea01b20dcc9a506d901d62be8074831f181c1c241018042) (ReplayFast.packedGroup 6 0x1e341b640478016074a003c57d000d00ae005802a801306e41b54007801202840038039001600f430980ab0d01002605080070072002c01e80090112021405589d88013001c01c8009015600e4005802d0f8e025401b8bde8013001c01c80ab0142001c01c800b007a011c0428089070600b44eb85930b8200dc27d80090a0e1fbc0dd814f07d6054a023c0a1000e00e4005803d05ce001c006c039015500260038039005a2f7a003c00700122a04040807b16ce013c5014009800e002405080470016003453f81eb120e2424021400d801600342958a5d0016013c4c583b3018a04c408f85851425011e01e8089010a293c0278680801301ec004800b0176001c023824b03d623a40214047800e00240058047009e002c61989c6808f02840038009008e002c02789e1140214ac07f40478016013c4f6400d98662902003c0a1000e150c475800d008e002c0f58055121e010a02ac00701420034023800b049607ac2a188eb00f623bc0214047807a0a74044843514a90036003854311d60ebc050800d001607ac0238097010e032c25480ed00a9021e003800d008e02840058087012f07ac2a188eb1202010a023c00d0016001c0f5824b079a150c47583bd075e0284023807b018e0b3c25b871b0d42025c4788042812f08fc2de8c9d0dda137c0ff87d4808f07ac03d804680ab1c9402140478496150c47588df008708fc29b81150caa0764130825f043d0036003800d0057067415e400d814200f404280070012092c050803d130e13ec1c4800d083e136a006c985025e02740a986550a021f9a004c0a10539001e0508009007a002c003800d151201ec0278a08801b001c0508009007a002c05d800d14de145401585a50712025c0e88a868057028401e800b0a4a03c4015851e801b028401e800b00f600ac027800c80570284005802b009e02ec4f38633046a16941c484e70722129c39b870503a2281a015c04f13e5009e26880b2801b30cc4e540078142002401e800b075e001c0068a6d015e253c09b802715aa00aa013c0270d5500ae61983a4801b002c03d804f079a0ebc4f880c7017612ac0e88a04800f0284004803d001602ec003884d077e03c424981d1017a0fa40cb4007801a0284004803d0016001c0158c33008e0d8c2c9852b017607440218055026e152c011830e80870d8c02187868057002c0508c33000e0e2427d89850b2626040b282351049001e4c38a59008e18cc02a8239026e001c01089670a96283c3b18a6b0b122efc50d400d801a0284004803d001630cc05d802b095202ce0768c0f0e4a1a6c249808f0daa097c37a8335044500ae1e683af018d00360508009007a002c027807b0142002401e800b186600f405d802b11be02cc4ee863304b21da45f38531134e02d44ce813506a20032015c4ab001b07444f740098142064425c800901120af403f8bf5015a294c52a8a4b044a043c295859307120aac28940098322002402784f08013013c0048593010a1472004c04f079a09f425c83af014201fc04288cd1192261c28e852b09f60e2406587310e6e1cbc39987910ed61c540a0892b0aea14bc1bc8329001a00ac00483f704b6112c378870d09c20cba050c147021a14fc4d280a0821b00cc0d7410782de019c12241038a82035c3aa829a82031ffc0d940ff846a1d2c09f40f584720402075c08d02c203d464d876481c308dc11c8b3481ab18240c740cb87122d4a063c599059e0e2410b40c5804608dc17281e4814b0ef427780a4817f10dc3eb40b3809e270a057c04f131d0296205845a813f0f2c255848c812318cc09a823501a1022e0cc8bc3077e059c0fc868680f308f43a2863701fe29c2031c23f039501562c98788809711642ca404387120e9a005c7770086002c2e0806302d22fd2021c57d0016010c03980b701da134403c865307c601541be8bc300960a542498c0306aa182c2bd858a80f3002c02184d101da1c9405b81d5039101d6010819480c7002c02180b700ab03b426887250afa303c34d80c5006200bc61b8c05036a05440b6816b1066018a002c22f057208142738004809700fc02280310425010e2e380730b89002e005804b00e6080a005c40d009606742be80af0016012c039804300ea01e41c48055149e0564043c72f004f1c54013852e80ab0e2403d82cf13a61c6439981588017012c03a893d012a103402a857d00ea2cbc025804316b2002c4e883b70046195426480c505da137c4cc8403032a125a005c00b16b501e61628a5480eb103402583990096150c03a88eb00e6010c33183bd01da195408182ed09de00fc0b280310c1a11ac10982d705a20adc251827f0ac204f405984910982126425a407580960e6403a804b0afa103451f8a73033a26241db819d1312008c1de865500c20bb426f80d480eb01d41cc804a80eb012c02e807504ae01cc0218663036e00041a180ed007e0594018846b04260d74421407580e606742a24055833a012e2be804b00aa01e41be807480f3012c02a8b6516ba010c3318075129e190405f862f07e2032a02ac57d00f20df402a4079808601e42da804b00aa02043318641129e1034065862f14fd01e602185b10afa012c4ba80430cc62eb402a894f0c8218bc1a1808b11010156048804b80aa0df42be80790086103402580870c56031a043c40d0eee)))) (q (q (ReplayFast.packedGroup 6 0x1e0498031000e01b4230804d00ad01b603680bd8afa0382049c03b000f00c402680730afa01b409b81470316001c04980d502922ce41188237041203fa049c06d026e00c42be80e102660134039818b00ba0af40a9800101ea08e431986b30d62129c3848be709760e841d1826302161d7c182831d016901b603b8031806210540cc80310afa00ec02bc14f016100ee049841501d20dbc05c82c3008900c602b80730bd600c41df806d017900c62f9842508320f7c61f837303b617ac019803b06fe15f4039805d027a06bc0ac81c502d604a41ec815b088e001c2ee874d0e820a3c14581a708060af45eb8431192a058c01840578afa08f406683bf00e6077402c8057044a043c00081a301fe051c0c580e1042e0f4a0d1c001044a01f40bb816f020e18cc223876f05fe1d1c2c68709048200d413381e08337142c27f40cd8332104c2048bc3077e01cc15780f11726015c1648001017a300c14a85d709b2082c06682d104d213e460a83c109a611040cd81eb044d066e07e81a3033508f60ff813d035e15f40b5812900e607143af80a102a60b0400084e705721f643198c030fbd07ee21181fa844701dc25e42058446000200ac53d04c608f400a41eb82ce08140b4419f83d611cc0cf844b089209da0fdc6530b760f8c2c381fb18a60d343058ba483eb07d4000422d868218cc18d422b80fa05ba114c049089a055c166422789a60f04424805f1005040e03e818a81ab03540814223845e10f4062421f801607fa10bc58d0b5600d20b3c62d0c66059a10ac5a30ad9084e3af826301420a842738235057218920bfcbe902fd083e002800084131d7c05a420780fa05c2102c62f031d080602681ff80ba0af20fec461076e001c0e240d582ae03520fbcbcf05f50306106823b037603040a2cb37057e0512051c11d014507b626a81ec800b169c002406d87f201b20dfc1bf088907d61da8b8c83e70ed415241f18d2a0cec34b41ef876e23ea0f6c537047e0e34222825483d711d41c7846e83d3079c56a80008207183c0a340f5877203d206dc23916e903560ad80d4818306ec11d82bf0182097c12e80da818306ec11d8102800f001c0604123800e048a0f3c00705190796003861083c3001c35f41dd800e1a920edc00704a50766003877c83af001c54e41d5800e2ee20e9c00712e900060038000839f001c47141cb800e23820e4c00713f9071e00388e4838b001c4fd41b9800e257a0dbc007163d06ce0038976835f001c4da41a9800e26a20d3c00713fd069600389288343001c482419f800e12fa0cbc007168106560038bb2831f001c5dd418b800e2c720c2c007156905de0038b5c82e7001c1c54171800e2d7a0b7c00716b105b6003893c82d7001c4fb4169800e2eb20b3c0071761056600389f8828f001c58d4143800e2aca0a0c007156d04fe0038ab0827b001c4cf4139800e245209bc007153504c60038aa2824f001c5da411f800e2eba089c0071779041e0038b5a81ff001c57940ef800e2c82070c0071631037e0038ae081bb001c57140d5800e2b7a068c007172d032e00389ea818f001c59f40c5800e2cba05ac00715d102be0038b3c8157001c54f40a1800e271204fc0071685026e00389d0812f001c4734095800e2842048c00714f1023e0038a2e8113001c53a4087800e28fa042c00714e50206003890280ff001c4c4407b800e29da02ac00714f5011e0038a4c807b001c0058af2806316ec1a6832d0d29005e00582bc802b005c2a78744800f005402a80310016113c0038073020e00f404489430692294a00ac0310016041c01880470062002c01e808900f6015401880150156292a00ac07b0062002c01e807f002a001a03fc0ad021e2fd41128055006215f40cc8bc3149e100c26f84b907920ec42d283890dfa0fca03dc031001600f404480550062002c227800702e6260a036c3df187e13f401980d5162e0efc5e1819909ea133406f845d0d8e026a02ac07f0062002c083803c8063001c039803900da015403d803118d1015604080550afa01b41d980390b4a01ec0428777145618cc5eb8a3b144e139c5d481a0810301ec02a80390afa00cc0368085181e28c202ac06d00aa001c3af80e101020ecc01c85a500f6296451e81370c66139c1034055810201b4042803d000e098c3af8461017601cc2d2838901da059405981d10d36134424a8c5b0c82015414b8c09113614cc486408180da0d2c03d8007017600e4039857d01da303c0b28c3312121a6c0178211011e1b5462980b3092a316c2688297066e2a0c3208055027901ee03d806d80da1d7c003406d809e00c401c800700e6148c01880390702001c0398039006215f4340806d010e17ac05e83a10be61064284893507be18cc048812f028e1984218808102a61faa048c5a5126a18cc4d689b90122139c24387630ed205243958be7013e0d440aa810f17fa049a043c03d07120a7a036c007007215f4018868100e6120c043850900da24d431985a507e61cc43a0879101221dbc0c584e7139102464d686050d69021e3198039000e00f406e812f010e077c2c680d1046a1f22043c03d00fe136c4c085a5012100c63bb80308103300c0864031986600c202ac5ed0c1900c600380bb00e6098c0768c0f02ca02cc0e8869b0062134424a8c5b052e30240778583073e) (ReplayFast.packedGroup 6 0x3c24480648097001c02581d5004e072403681b700ce04ec06e406d800e081c003804b03aa009c12581c88097001c01381c9009606dc03e804f02e1012e003804b013e019c06e80270392000402781710b0a00140a0404b800e012c003802701e20722033c00700da034404c802703922f5c033406d800e01b4093816107b202740a0808d023a026401381c906c62cec128824d03aa0ed40bc852918f501b6003806d013b001c01386c703910266003802703921b1c04c404b8016012a04cc0070282023408e809f0132049c2fe86d90606009c0e480250332100c05382b900010266003806d81e6009c0e4846101622e4a02fc7b3178e317407e85f90a9206343c78192805f04640278bc3033202640b684df0806104c0c3819b018a0094017404b840e06da00cc0b1000e118401381af039202ac04e81290a12032c00c81c50732195428084fb00d9006602e80b1057a017c013850901960d8c0d780ab0252027400381c907b6025c0e784610a860ed42958229035202bc00c8a9109f611840008153009618cc3f484670fe101b60a9806c80bf009c201836b075a14240658363015602c40d7800703920f6c17681c50a5608a40d4836f09be04a404e8097039e1184024805d057a02bc00c80b300be13ec2c785770c461dc423287910d21006600c815318a902ce01380cb107613ec0a987c2815f06040bd878502b902ae013813d0156107c0e240ab800e009c0e484610a86105428480cb09f6163c05584c7034e16fc315836f0a02190445e40ab882a0dbc00380270392032c27d802906c6105429583b507b6012426f850101d210fc20c837b0e2e1e443e6869108c6119444f408b84fa002a017c3b5000208143198135057215543b383030dce1be2013c027000e00bc0a08093018d01de030839f082a06f41b7402f805e19840178415083e0184049836f075a137c111857d015e022c024844700ee062c492876301de0002045c0c1011602ac06f408b805e022c04980b2811700bc055808b06c6198411140ab812600ba045c02f0cc2022c20f802e8117088c00080290afa0f6c0eb81ef0d561c5405e8c6b03de1ac45f380290092008c35582a90d66129c2198233076e009c31980ef05c607cc27484e30892112c394873b080e01dc0cf402f804e31b42be8027027e0edc06080ab03ca04e4045804d01da0594108803f0d3600bc0f680bb0309030603c80c1011609f408c8027047606ec03b8137034a05140a440c1818201e40138c6c8183022c13e81190182022c11d80f3037617540e683a300c1022e0058200808b03a420a808b008903d6223895a81df0edc295823917c1036e2e08034817b17fc300837b0371009e05e8399004e036c06fc0770169036e05e802700ee19542be84df05da015c07040d580ea000205ec02718d6001c01380bd018f01dc0db40bd817a00840d68000817b009c059c57d015f01dc07040998812026200ec3bd003a10442f2401d8b9a1764186801c80af000420183b700e9009e005802700e60174101807901620fa4076869b02ca15f432a827d023208fc021839506ee17543928293070e13445474027804e015c00583b90042027402680790afa02cc05780bb83ce02f2059c0b100f20ee40108133016602f406340b3888e04cc03c827d0232008405984a90176000202bc00b04fa04640e981d101da01e42be8261032a1a6c249819702d2015c1db80df093e097c3964027804e001c0ea4027800e002c0d981d100f215f4093809f023e139c11b8133042a009c08940cd84be07c413c860b0201032601180bd846e139c0fb8050817705fc06d40b981060282036c13d000202841238698806306dc1cb818a800f001c0588007012601cc03681950062037c00381850172071420286db0afa01e43588169032e0edc0f440b9800e013c005406d800e01b4058c00b01760742036c00700da024e072841502ca022e1b7815f058602e2036c57d00da0134018800700ba00040a882390246000403980ed0016303c34d808b005e19040b387d10a0604140d5408b8da6002a03ccc33001501b6003800b000e01b410d84c900e61d7c059406d800e1ddc003806d01ca05940ef869b0ead01b62be8031000e013c0b581a902b204f407d816100261b745e986eb0e7e1a340d383570b76084c0004031800e00c40054057877605a40e9827d023205944118323000204840c7403b84fa046400a4031800e1d7c03980ed02ca124c34d8263043a316c14b83090b42098200ac16510461bd2003c007009a00ea003c03100ae06bc0d28007124e0efc0fc801501fe01cc0c5806109fe04dc10780b480af015c0188461108200ea02bc015000e00ec1df807d023205b402b403b802a07fa018c0bd002a15f41154015800e01cc00a8031031615f407083190ebe03bc05a862b0b46000411b81ef09ce2ea2018c077002b001c13e811907c600c40d281af011600541df83e300f100c601884610076210401d803108c2001c0d4814f00da02c409e406d82ae01cc0e2801317a61cfc18c853b034d00ee01d804f000e1164018846100e609f408c81c5012e04f40948057074601b40d3862b0b46054c0008641068a1fcc3f2829902120b440ae406d83f60bba02bc0c906d607e41354031806215f4420816a8063001c039857d02d603c41df84930191)) (q (ReplayFast.packedGroup 6 0x542578006801f0064007802307ce00e406d400f801a0064005819d001e146c083400f8032002c0078003028d003e00c800b002200141f08073073e12a425784c5001e090c0dd89f5056a01ac034833f090a0ffc00f400f816a003c20183b70caa018426f80d5026d008e00c866308c200761e0800b801a002a00cc3e50009003601c800480070004002802d0072000c0c88019171206ec01b8b9b04e2325400687c68033001401c80c5003a02e2001c57d0012011400e80030031007600680048033003c2018005005a064400c813d0bce1a7415c8025035205540184003800a00e40228613001e100c0f786b117ce17a43578303001e100c002802d171200fc06780030272174c0a1401980320014016800f038605ac0ac84af008a04f40a982b9007e034c05f4019825604bc0b5401788b20f9402983ab043211f2003c007011d00560038088802704cc0ec4011835e12bc0ac400f800a2e2401c800b033204941b54005800a003c00580a9057900160038005010e0004008807b001e011c2d3800b011e004c003822f0482038c3d98059021e0c141e1808517ee1c2c1164013801e005a002c0070002004403d800f008e15f40428005008a0252008c02b001f001c027807f001e01ec1de8655083e15f41cc84df012a02141b58057010d003e00a80070022021c00986b3009e01fc1dc800f0306039c04a4015800e013c00a807e8027001c027807f0026005611c80008027001c2538011010e013c03f875f1702024426f82fa8023001c008857d01090046003804f00fe008c11b83b9001e04b45ba86b30d62129c5f380010c661dbc044801101220c6402a80d9051e100c1cd832706dd0046003804f00fe003c09683b90191003e003800f010e08340b2808e801f001c047800f000e0154008807b0afa001c125807f01020214000812103a20222008c00700aa15f40008007010a001c11a862b09ce168c1c8876d086607bc008400f800e023c2be80070126003c008c04f00fd003e00381a1010201341ab84d10da600540a84009801205bc003803901090026003827d010a002c0708613001a05aa003c0070afa0044070800900fa003a008c00917f6022c0048007001f013c0b74009804e001c2be816a800f004400480f308c2048c009800f003a00440138007019600a400c815900120584223804b07b600bc3a980f5034e0d5c2de80330db61aec032825103c500ce013815902c203dc1828537047e088400d8c0e805f0f6c35e86df00ca03dc128830500c5004e007801d0022009c00380cb00520d8c00c815900120584223804b07b601240e281fd0a5624943e681f30ec61ae43a686df00ca03d40098251034e04f41ab84d101ca06d4087800101ee18cc18280d7014208d42c78552801f00740088027000e032c1b1801902b200240b0844700960f6c02e81af095e045c017813d011a004c0758b3b0dbe069c00781f30b7a0712017c011004e06bc00380cb003205640258049083e071429581f4803b004410f40078096009c0088007038a14ac0fe801902b200240b080f307b6118402e8661027a03ec0bc87770312052c3cb400f81e611840c884af0312052c08885710f89001e0038202801300440138019001207140d48097039e001c02e820307d205f2004c027002200640ac801d035e12bc0ad844700960f6c02483b50a56002401987710ee61de4391874f0d7a003c24740098022009c00e81af00320564025852b00920ed401780270022001c1b180cb00120e7c2184033804e004400c8159009600740d7803b0c960ed425781cb038e001c019836306ce0d9400780cb0d7201dc3a087a9027a05cc094871f083618c435440338022009c00e81af00320564025852b00920ed4017c3d7005d003e013815902b60f6c0038363001e032c03280330ae600fc02087ab0642043201dc04b0a560ed4013801100320564257815b088e025c0e783db0092123c22a874d01361f3439180cb0f3e1eb4019833d0dc100760088027003a01e4050401d8022009c0d4804b0076094412b8011004e026c0088027003205640258049003a07140fe852b0b1e017c3b183d10eee032a00ec011004e070c00c8159012e073c025800708c214dc11f805b00c60e54000827b034e07043248585022a04f40f3801d05920ae407e87e08077004401381a9009600ec29581c50086002a02dc537004e134404b81cf000e08fc1ab85bd037e033411f85bd18e100ee02d8011004e002c1ab84d1012e00ea02fc4e70aa208d4000405b804e004400c815900960f6c0d3864900b607140fe85910c5615e43b8879109ce310202dc011004e069c0258597004e004400c8159034e12b4025864907b615e43b9875b00020f7404d80270022010e0e18097039e010a018c4a1023500be39f876f000100460278045033a002c000805b005e00c417a87670ed20c0c3738aaf020618cc03e8137026a0ae418f83bf05120042017c131000205dc5fa8461001602b40a6804b0a5604d407f802f0345016e005800108c2019c062805b029a038a02dc0010016019c0bb8633018a03fc003846100ba09040dd80e300b2016c02f406780621d8c3b48be702061ce40258257076a14ac319807d08aa04dc09a8067028e14242bb84bc80cf1adc1ed804900cd00c6003807d0061019e22383d708e2) (q (ReplayFast.packedGroup 4 0x240228001033a007c0018017007a004c32c801d001b1aac0168bd3006100262be80088003002c2be8001001a05ac01780e080030004005803a8003003401b80010086020c005803c800318ac01b85ab001a0004022800b0006003c0d7802100261d842958011036d006e001800e802300cc00d802a801b2fd4000c57d006e198c00f8011033a00ac0008641008e008c00483430c5e002c00640118afa000c00f8225008a198c008804b016201040144011844a0114008810f0082002c00ec57d0cc600740018147002e00f40708659076e111c35887fb17ce18ac236830b007500462be8003003e089400880b1005300a40168017007a03840a481550ea100462be80370cc60074000804906861f8c0058010803b15f400e404b8afa002c26940418afa02c40a9403f8082030c01f401388c2004a007c00f006d012602281e6808f304c01b403f803e00fa020c01f0081010e022813c807b011409b403b8006062a01bc003006d005e00181ae801f13140d74005802e0012006c00d001d00e600680da806f003401e4035801a00d2019c1b1000900c60ba8004805f0034309402d8d3a0012015c393000900a623c8004804f01c4002402587ce0012011c00d0b85007e0168004802b01bc0024011801a0d7a007c35f1101001e00c800b001e) (ReplayFast.packedGroup 3 0xc0038001016206bc056857d000202c400381af008a05340028bf4800f15f400080b1008a013400f800301c200f400783b700260084006805080030004022819d0012000c0058927007a051c0d280170026003c0108659088e0edc35586af0d622f4c1818be7077a00441b682ed000e100c204846d014a028c0a44001800200e400f8025006a02dc01380150006002c0d2803e802315f400880e1076e00f41de839905da0db405a840309be01d2003c57d01c200f432c86b117ce0edc00c839f000e051c22380f908d900460ce81ae8003002c000819d0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21110 : (runProg 6 (evenMask 217) (s21110,get4 s21110 0) p21110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 49] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s21110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5273 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,Z7024,Z990,Z990⟩,(R Z2112 u97 97),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u8 Z363 8),Z5748,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z7161,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2382,Z3281⟩,⟨⟨Z656,Z6136,Z656,Z656⟩,⟨(R u91 Z1429 91),(R (R Z7436 u94 94) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2641 u116 116),Z3593⟩,⟨⟨Z766,Z6887,Z766,Z766⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z7706 u94 94) u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2853,Z3840⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z7063,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u108 Z2201 108),(R u121 Z3144 121)⟩,⟨⟨Z480,Z5813,Z480,Z480⟩,⟨(R Z1252 u72 72),(R Z7227 u94 94),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2430,Z3326⟩,⟨⟨Z680,Z6304,Z680,Z680⟩,⟨(R u27 Z1559 27),(R Z7467 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2663 52),Z3656⟩,⟨⟨Z807,Z6911,Z807,Z807⟩,⟨(R u101 Z1891 101),Z7786,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2869,Z4239⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),Z5507,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨(R u85 Z1127 85),Z7089,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 (R Z2274 u100 100) 108),(R Z3208 u94 94)⟩,⟨⟨(R u27 Z522 27),Z5869,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1354 u94 94),Z7298,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u108 Z2462 108),Z3413⟩,⟨⟨Z706,Z6482,Z706,Z706⟩,⟨Z1620,(R Z7543 u104 104),Z1620,Z1620⟩,(R u101 (R u85 Z2746 85) 101),Z3743⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6947,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1939 101),(R (R Z2908 u104 104) u116 116),Z5053⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5643,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u85 Z1177 85),(R Z7125 u94 94),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2329,Z3263⟩,⟨⟨(R u68 Z602 68),(R Z6069 u104 104),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1389 91),(R Z7374 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2542 52),Z3465⟩,⟨⟨Z739,(R Z6572 u104 104),Z739,Z739⟩,⟨(R Z1658 u94 94),(R Z7666 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2797,Z3799⟩,⟨⟨Z927,(R Z6986 u94 94),Z927,Z927⟩,(R u101 Z1997 101),(R u121 Z2943 121),Z5126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5347,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1018 68),Z7034,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u108 (R u98 Z2145 98) 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u8 Z373 8),Z5752,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1218 8),Z7170,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2392,Z3288⟩,⟨⟨(R Z668 u69 69),Z6148,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),(R Z7442 u94 94),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2648 52),Z3603⟩,⟨⟨Z772,(R Z6893 u104 104),Z772,Z772⟩,⟨(R u52 Z1824 52),(R (R Z7711 u94 94) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2857,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5477,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,Z7070,Z1107,Z1107⟩,Z2222,Z3166⟩,⟨⟨Z485,Z5848,Z485,Z485⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7240 u94 94) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2435,Z3341⟩,⟨⟨Z684,(R Z6320 u104 104),Z684,Z684⟩,⟨(R u27 Z1571 27),Z7481,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2700,Z3666⟩,⟨⟨Z819,(R Z6924 u104 104),Z819,Z819⟩,⟨(R u101 Z1901 101),Z7795,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2873,(R Z4563 u100 100)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5570,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,(R Z7107 u94 94),Z1134,Z1134⟩,(R u37 Z2281 37),Z3219⟩,⟨⟨(R u91 Z555 91),Z6029,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1358 u94 94),Z7304,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u108 Z2468 108),Z3432⟩,⟨⟨Z715,Z6491,Z715,Z715⟩,⟨Z1631,(R (R Z7635 u94 94) u104 104),Z1631,Z1631⟩,Z2764,Z3749⟩,⟨⟨Z904,Z6954,Z904,Z904⟩,(R u37 Z1959 37),(R u57 Z2929 57),Z5083⟩⟩,⟨⟨⟨Z345,Z5659,Z345,Z345⟩,⟨Z1183,Z7139,Z1183,Z1183⟩,Z2345,Z3268⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z6080,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1394,(R Z7403 u104 104),Z1394,Z1394⟩,Z2559,Z3493⟩,⟨⟨Z752,Z6592,Z752,Z752⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z7677,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,Z2803,Z3814⟩,⟨⟨(R Z934 u66 66),(R Z6991 u94 94),(R Z934 u66 66),(R Z934 u66 66)⟩,(R Z2009 u104 104),(R u57 Z2956 57),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5408,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1032 68),(R Z7045 u104 104),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u108 Z2156 108),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),(R Z5775 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,(R Z7180 u104 104),Z1232,Z1232⟩,Z2411,Z3313⟩,⟨⟨Z672,Z6186,Z672,Z672⟩,⟨Z1501,Z7456,Z1501,Z1501⟩,(R u52 Z2653 52),Z3619⟩,⟨⟨Z777,Z6899,Z777,Z777⟩,⟨(R u37 Z1876 37),(R Z7770 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2861,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5490,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1111,Z7076,Z1111,Z1111⟩,(R u108 Z2256 108),Z3175⟩,⟨⟨Z501,Z5852,Z501,Z501⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7266 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2443,Z3376⟩,⟨⟨Z688,(R Z6358 u94 94),Z688,Z688⟩,⟨(R u91 Z1586 91),Z7509,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2729 101),Z3690⟩,⟨⟨(R Z827 u72 72),(R Z6935 u94 94),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1908 37),(R Z7807 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u52 Z2877 52),Z4906⟩⟩,⟨⟨⟨Z272,Z5604,Z272,Z272⟩,⟨Z1148,Z7113,Z1148,Z1148⟩,(R u101 Z2304 101),Z3240⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z6042,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1379 91),Z7338,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2480 108),Z3437⟩,⟨⟨(R Z722 u94 94),(R (R Z6501 u94 94) u104 104),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1649,(R Z7641 u94 94),Z1649,Z1649⟩,Z2776,Z3756⟩,⟨⟨Z909,(R Z6974 u104 104),Z909,Z909⟩,(R u37 Z1969 37),(R u121 Z2933 121),Z5100⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5728,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z7144,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2353,Z3272⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z6100,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1421 91),Z7425,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2585,Z3539⟩,⟨⟨Z757,(R Z6612 u104 104),Z757,Z757⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7686,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2815,Z3820⟩,⟨⟨(R u91 Z967 91),Z7006,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u8 Z2030 8),(R u121 Z2977 121),Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1077 85),(R Z7057 u94 94),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),(R Z5783 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,Z7193,Z1245,Z1245⟩,Z2425,Z3317⟩,⟨⟨Z676,Z6236,Z676,Z676⟩,⟨Z1519,(R Z7462 u104 104),Z1519,Z1519⟩,(R u52 Z2658 52),Z3645⟩,⟨⟨(R u8 Z786 8),Z6905,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u37 Z1883 37),(R Z7775 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 Z2865 52),Z4147⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5499,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1115,Z7083,Z1115,Z1115⟩,(R u108 Z2265 108),Z3196⟩,⟨⟨(R Z509 u66 66),Z5858,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1324,(R Z7271 u104 104),Z1324,Z1324⟩,Z2450,Z3384⟩,⟨⟨Z698,(R Z6452 u94 94),Z698,Z698⟩,⟨(R u91 Z1596 91),(R Z7531 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2738 101),Z3701⟩,⟨⟨(R u1 Z833 1),Z6941,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 Z1915 37),(R Z7815 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2889,Z5010⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z5614 u100 100),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1168,(R Z7119 u94 94),Z1168,Z1168⟩,(R u101 Z2317 101),Z3257⟩,⟨⟨Z592,Z6056,Z592,Z592⟩,⟨(R u91 Z1383 91),(R Z7362 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2523 121),Z3445⟩,⟨⟨Z728,(R Z6530 u94 94),Z728,Z728⟩,⟨(R Z1653 u94 94),(R Z7661 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2792,Z3764⟩,⟨⟨Z918,Z6980,Z918,Z918⟩,(R u37 Z1973 37),(R u121 Z2939 121),Z5121⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5736,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1194,(R Z7150 u104 104),Z1194,Z1194⟩,Z2376,Z3276⟩,⟨⟨Z643,Z6114,Z643,Z643⟩,⟨(R u91 Z1425 91),Z7431,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2594,Z3572⟩,⟨⟨Z761,(R Z6624 u104 104),Z761,Z761⟩,⟨Z1786,(R Z7700 u94 94),Z1786,Z1786⟩,Z2830,Z3825⟩,⟨⟨(R u91 Z979 91),(R Z7011 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2086,(R u121 Z2981 121),Z5221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5296,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1000,Z7025,Z1000,Z1000⟩,Z2117,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u8 Z367 8),Z5749,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1211 8),Z7162,(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2385,Z3282⟩,⟨⟨Z660,(R Z6138 u104 104),Z660,Z660⟩,⟨(R u91 Z1430 91),(R Z7438 u94 94),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2642 u116 116),Z3595⟩,⟨⟨Z768,Z6889,Z768,Z768⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z7707 u94 94) u104 104),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2854,Z3841⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7065,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 Z2203 108),(R u121 Z3149 121)⟩,⟨⟨Z481,Z5834,Z481,Z481⟩,⟨(R Z1253 u72 72),(R Z7230 u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2431,Z3327⟩,⟨⟨Z681,(R Z6308 u94 94),Z681,Z681⟩,⟨(R u27 Z1564 27),Z7474,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2664 52),Z3661⟩,⟨⟨Z809,Z6917,Z809,Z809⟩,⟨(R u101 Z1892 101),Z7788,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u52 Z2870 52),Z4355⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z5538,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u85 Z1128 85),Z7090,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u108 (R Z2275 u100 100) 108),(R Z3209 u94 94)⟩,⟨⟨(R u91 Z544 91),Z5870,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1355 u94 94),(R Z7299 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2464,Z3415⟩,⟨⟨Z708,Z6484,Z708,Z708⟩,⟨Z1621,(R Z7544 u104 104),Z1621,Z1621⟩,Z2753,Z3745⟩,⟨⟨Z883,Z6950,Z883,Z883⟩,(R u101 Z1940 101),(R Z2909 u104 104),Z5068⟩⟩,⟨⟨⟨(R u8 Z310 8),Z5648,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u85 Z1178 85),(R Z7126 u94 94),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2332,Z3264⟩,⟨⟨Z603,(R Z6070 u104 104),Z603,Z603⟩,⟨(R u91 Z1391 91),(R Z7375 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2548,Z3488⟩,⟨⟨Z744,Z6578,Z744,Z744⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7673,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2800,Z3810⟩,⟨⟨(R Z930 u66 66),(R Z6987 u94 94),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u101 Z1998 101),(R u121 Z2944 121),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5367,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1021 68),Z7038,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z2150,(R u108 Z3097 108)⟩,⟨⟨Z406,(R Z5769 u100 100),Z406,Z406⟩,⟨(R u8 Z1220 8),Z7171,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2401,Z3294⟩,⟨⟨(R Z669 u69 69),Z6158,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1488 85),(R Z7443 u94 94),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u52 Z2649 52),Z3604⟩,⟨⟨Z773,Z6895,Z773,Z773⟩,⟨(R (R (R Z1840 u4 4) u34 34) u44 44),(R Z7722 u94 94),(R (R (R Z1840 u4 4) u34 34) u44 44),(R (R (R Z1840 u4 4) u34 34) u44 44)⟩,Z2858,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5481,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,(R Z7071 u94 94),Z1108,Z1108⟩,(R u108 Z2252 108),Z3172⟩,⟨⟨Z492,Z5849,Z492,Z492⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7242 u94 94),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2437,Z3372⟩,⟨⟨Z685,Z6332,Z685,Z685⟩,⟨(R u91 Z1580 91),Z7482,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2703 37),Z3668⟩,⟨⟨(R Z824 u72 72),Z6926,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7803 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2874,Z4655⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1137,Z7109,Z1137,Z1137⟩,(R u37 Z2284 37),Z3225⟩,⟨⟨(R u91 Z557 91),Z6030,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),Z7305,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2471,Z3433⟩,⟨⟨Z719,Z6492,Z719,Z719⟩,⟨Z1640,(R Z7637 u94 94),Z1640,Z1640⟩,Z2771,Z3750⟩,⟨⟨Z905,Z6957,Z905,Z905⟩,(R u37 Z1960 37),(R u121 Z2930 121),Z5095⟩⟩,⟨⟨⟨Z346,Z5691,Z346,Z346⟩,⟨Z1184,Z7140,Z1184,Z1184⟩,Z2350,Z3269⟩,⟨⟨(R u68 Z608 68),Z6084,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1397 27),Z7405,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u98 Z2573 98),Z3495⟩,⟨⟨Z753,(R Z6606 u104 104),Z753,Z753⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z7679,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,Z2804,Z3816⟩,⟨⟨(R Z935 u66 66),(R Z7001 u104 104),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u8 Z2020 8),(R u121 Z2973 121),Z5176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5409,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1037 u116 116),Z7047,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 (R u98 Z2157 98) 108),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),(R Z5776 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1234,Z7182,Z1234,Z1234⟩,Z2416,Z3314⟩,⟨⟨Z673,(R Z6202 u104 104),Z673,Z673⟩,⟨Z1504,Z7458,Z1504,Z1504⟩,(R u52 Z2655 52),Z3620⟩,⟨⟨(R u8 Z782 8),Z6900,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u37 Z1879 37),(R Z7771 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2862,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5491,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1112,Z7077,Z1112,Z1112⟩,(R u108 Z2259 108),Z3178⟩,⟨⟨Z504,Z5853,Z504,Z504⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2444,Z3378⟩,⟨⟨Z689,(R Z6370 u104 104),Z689,Z689⟩,⟨(R u91 Z1590 91),Z7511,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2732 101),Z3691⟩,⟨⟨(R Z828 u72 72),Z6937,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1909 37),(R Z7809 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u52 Z2878 52),Z4935⟩⟩,⟨⟨⟨Z293,(R Z5610 u100 100),Z293,Z293⟩,⟨Z1154,Z7115,Z1154,Z1154⟩,(R u101 Z2311 101),Z3245⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z6044,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),Z7342,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2485 u104 104),Z3439⟩,⟨⟨(R Z723 u94 94),(R (R Z6502 u94 94) u104 104),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1650,(R Z7642 u94 94),Z1650,Z1650⟩,Z2777,Z3757⟩,⟨⟨Z910,Z6976,Z910,Z910⟩,(R u37 Z1970 37),(R u121 Z2934 121),(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z5730,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),(R Z7146 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2354,Z3273⟩,⟨⟨Z618,Z6102,Z618,Z618⟩,⟨(R u91 Z1422 91),(R Z7426 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u98 Z2586 98),Z3545⟩,⟨⟨Z758,(R Z6618 u104 104),Z758,Z758⟩,⟨Z1765,Z7687,Z1765,Z1765⟩,Z2824,Z3822⟩,⟨⟨(R u91 Z970 91),Z7007,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2032,(R u121 Z2978 121),Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z7059,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2181,(R u121 Z3138 121)⟩,⟨⟨Z455,(R Z5784 u100 100),Z455,Z455⟩,⟨(R Z1248 u72 72),(R Z7194 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2426,Z3319⟩,⟨⟨Z677,(R Z6262 u104 104),Z677,Z677⟩,⟨Z1524,(R Z7463 u104 104),Z1524,Z1524⟩,(R u52 Z2659 52),Z3649⟩,⟨⟨(R u8 Z794 8),(R Z6906 u94 94),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 Z1885 37),Z7782,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2866 52),Z4167⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5503,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1122 85),(R Z7084 u94 94),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u108 Z2268 108),Z3198⟩,⟨⟨(R Z510 u66 66),Z5863,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1327,Z7293,Z1327,Z1327⟩,Z2451,Z3386⟩,⟨⟨Z699,(R Z6462 u104 104),Z699,Z699⟩,⟨(R u91 Z1597 91),Z7536,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2740 101),Z3713⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6943,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7816 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2894,(R Z5017 u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5615 u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),(R (R Z7120 u94 94) u104 104),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u101 Z2320 101),Z3258⟩,⟨⟨(R u68 Z593 68),(R Z6058 u94 94),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1384 91),Z7365,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2529 121),Z3446⟩,⟨⟨Z733,(R Z6532 u94 94),Z733,Z733⟩,⟨(R Z1654 u94 94),(R Z7662 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2794,Z3769⟩,⟨⟨Z920,Z6981,Z920,Z920⟩,(R u37 Z1974 37),(R u121 Z2940 121),Z5122⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5737,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1199,(R Z7151 u104 104),Z1199,Z1199⟩,Z2377,Z3277⟩,⟨⟨Z645,Z6122,Z645,Z645⟩,⟨(R u91 Z1426 91),Z7432,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2600 52),Z3575⟩,⟨⟨Z763,(R Z6626 u104 104),Z763,Z763⟩,⟨Z1788,(R Z7702 u94 94),Z1788,Z1788⟩,Z2841,Z3830⟩,⟨⟨(R u91 Z980 91),(R Z7013 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2093 121),(R u121 Z2982 121),Z5233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1002 52),Z7028,(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2124,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u8 Z368 8),Z5750,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1215 8),Z7164,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2388,Z3283⟩,⟨⟨(R Z665 u69 69),(R Z6140 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,(R Z7439 u94 94),Z1447,Z1447⟩,(R Z2644 u116 116),Z3596⟩,⟨⟨Z770,(R Z6890 u94 94),Z770,Z770⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7709 u94 94) u104 104),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2855,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5468 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z7067,Z1095,Z1095⟩,(R u108 Z2205 108),(R u121 Z3150 121)⟩,⟨⟨Z482,Z5839,Z482,Z482⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7235,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2432,Z3337⟩,⟨⟨Z682,Z6316,Z682,Z682⟩,⟨(R u27 Z1565 27),Z7477,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2668 52),Z3663⟩,⟨⟨Z815,(R Z6921 u94 94),Z815,Z815⟩,⟨(R u101 Z1895 101),Z7789,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u52 Z2871 52),Z4539⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),Z5540,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨(R u85 Z1131 85),Z7092,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2276,(R Z3210 u94 94)⟩,⟨⟨(R u91 Z550 91),Z5871,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1356 u94 94),Z7301,(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2465,Z3417⟩,⟨⟨Z710,Z6489,Z710,Z710⟩,⟨Z1622,(R Z7545 u104 104),Z1622,Z1622⟩,Z2755,Z3746⟩,⟨⟨Z885,(R Z6951 u104 104),Z885,Z885⟩,(R u101 Z1941 101),(R (R Z2910 u104 104) u116 116),Z5069⟩⟩,⟨⟨⟨Z326,Z5649,Z326,Z326⟩,⟨Z1181,(R Z7127 u94 94),Z1181,Z1181⟩,Z2335,Z3265⟩,⟨⟨(R u108 Z604 108),(R Z6071 u104 104),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1392 91),(R Z7376 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2552 52),Z3489⟩,⟨⟨Z749,Z6580,Z749,Z749⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7675,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2801,Z3811⟩,⟨⟨(R Z932 u66 66),(R Z6989 u94 94),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u101 Z1999 101),(R u121 Z2945 121),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5368,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1027 68),Z7041,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u108 (R u98 Z2154 98) 108),(R Z3100 u116 116)⟩,⟨⟨(R u1 Z411 1),(R Z5770 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1221 8),Z7173,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2404,Z3303⟩,⟨⟨(R Z670 u69 69),Z6162,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1493 85),(R Z7453 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u52 Z2650 52),Z3613⟩,⟨⟨Z774,Z6896,Z774,Z774⟩,⟨(R u37 Z1873 37),(R Z7731 u94 94),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2859,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5484,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1109,Z7073,Z1109,Z1109⟩,(R u108 Z2253 108),Z3173⟩,⟨⟨Z497,Z5850,Z497,Z497⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7257 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2438,Z3373⟩,⟨⟨Z686,Z6344,Z686,Z686⟩,⟨(R u91 Z1584 91),Z7486,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2706 37),Z3670⟩,⟨⟨(R Z825 u72 72),Z6932,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1905,(R Z7805 u104 104),Z1905,Z1905⟩,Z2875,Z4671⟩⟩,⟨⟨⟨Z247,Z5594,Z247,Z247⟩,⟨Z1140,(R Z7110 u104 104),Z1140,Z1140⟩,(R u37 Z2285 37),Z3234⟩,⟨⟨(R u91 Z558 91),Z6031,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),(R Z7332 u94 94),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2473 108),Z3434⟩,⟨⟨(R Z720 u94 94),(R Z6498 u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1641,(R Z7638 u94 94),Z1641,Z1641⟩,Z2774,Z3752⟩,⟨⟨Z906,(R Z6971 u94 94),Z906,Z906⟩,(R u37 Z1961 37),(R u121 Z2931 121),Z5097⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5703,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),Z7142,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2351,Z3270⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z6090,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1399 27),Z7406,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u98 Z2577 98),Z3496⟩,⟨⟨Z754,(R Z6608 u104 104),Z754,Z754⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z7680,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,Z2805,Z3817⟩,⟨⟨(R u27 Z941 27),Z7003,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u8 Z2021 8),(R u121 Z2974 121),Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5410,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1070 85),Z7050,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 (R u98 Z2158 98) 108),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),(R Z5779 u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1238,Z7190,Z1238,Z1238⟩,Z2420,Z3315⟩,⟨⟨Z674,(R Z6204 u104 104),Z674,Z674⟩,⟨Z1507,Z7459,Z1507,Z1507⟩,(R u52 Z2656 52),Z3642⟩,⟨⟨Z784,Z6901,Z784,Z784⟩,⟨(R u37 Z1880 37),(R Z7773 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2863,Z3890⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z7079,Z1113,Z1113⟩,(R u108 Z2261 108),Z3186⟩,⟨⟨(R Z506 u66 66),Z5854,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1307,(R Z7269 u104 104),Z1307,Z1307⟩,Z2445,Z3380⟩,⟨⟨Z690,(R Z6372 u104 104),Z690,Z690⟩,⟨(R u91 Z1591 91),(R Z7513 u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2734 101),Z3692⟩,⟨⟨(R Z829 u72 72),(R Z6938 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1913 37),(R Z7810 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2879,Z4948⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z5612 u100 100),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1156,Z7116,Z1156,Z1156⟩,(R u101 Z2313 101),Z3246⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z6046,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z7345 u94 94) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2511,Z3441⟩,⟨⟨Z724,(R (R Z6503 u94 94) u104 104),Z724,Z724⟩,⟨Z1651,(R Z7652 u104 104),Z1651,Z1651⟩,Z2778,Z3762⟩,⟨⟨Z913,Z6977,Z913,Z913⟩,(R u37 Z1971 37),(R u121 Z2935 121),Z5119⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5734,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),(R Z7147 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2355,Z3274⟩,⟨⟨Z640,Z6106,Z640,Z640⟩,⟨(R u91 Z1423 91),Z7428,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u98 Z2587 98),Z3546⟩,⟨⟨Z759,(R Z6620 u104 104),Z759,Z759⟩,⟨Z1773,(R (R Z7697 u94 94) u104 104),Z1773,Z1773⟩,Z2827,Z3823⟩,⟨⟨(R u91 Z971 91),Z7008,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u57 Z2067 57),(R u121 Z2979 121),Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5433 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z7060 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R Z2194 u44 44),(R u121 Z3142 121)⟩,⟨⟨Z459,(R Z5785 u100 100),Z459,Z459⟩,⟨(R Z1250 u72 72),Z7196,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2427,Z3321⟩,⟨⟨Z678,Z6296,Z678,Z678⟩,⟨Z1525,(R Z7465 u104 104),Z1525,Z1525⟩,(R u52 Z2661 52),Z3651⟩,⟨⟨Z804,Z6908,Z804,Z804⟩,⟨(R u37 Z1888 37),Z7784,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2867,Z4173⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z5504,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u85 Z1124 85),Z7086,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 (R Z2270 u100 100) 108),(R Z3206 u94 94)⟩,⟨⟨Z512,Z5864,Z512,Z512⟩,⟨Z1331,Z7295,Z1331,Z1331⟩,Z2455,Z3390⟩,⟨⟨Z701,(R Z6464 u104 104),Z701,Z701⟩,⟨(R u91 Z1598 91),(R Z7540 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3716⟩,⟨⟨(R u65 Z866 65),Z6944,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7817 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2900,Z5047⟩⟩,⟨⟨⟨Z300,Z5636,Z300,Z300⟩,⟨(R u85 Z1175 85),(R Z7122 u94 94),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z2322 101),Z3260⟩,⟨⟨(R u68 Z596 68),Z6066,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1387 91),(R Z7371 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2537 u97 97),Z3447⟩,⟨⟨Z735,(R Z6570 u104 104),Z735,Z735⟩,⟨(R Z1655 u94 94),(R Z7664 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2795,Z3794⟩,⟨⟨Z922,(R Z6983 u94 94),Z922,Z922⟩,(R u101 Z1995 101),(R u121 Z2941 121),Z5123⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5745,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1201,Z7158,Z1201,Z1201⟩,Z2379,Z3278⟩,⟨⟨Z647,Z6124,Z647,Z647⟩,⟨(R u91 Z1427 91),Z7433,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2632,Z3578⟩,⟨⟨Z764,Z6884,Z764,Z764⟩,⟨Z1791,(R Z7703 u94 94),Z1791,Z1791⟩,Z2847,Z3833⟩,⟨⟨(R u91 Z982 91),(R Z7014 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2100 121),(R u57 (R u27 Z3012 27) 57),Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1010 u4 4),Z7029,(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R (R Z2141 u34 34) u44 44),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u8 Z369 8),Z5751,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1217 8),Z7165,(R u8 Z1217 8),(R u8 Z1217 8)⟩,Z2389,Z3284⟩,⟨⟨(R Z666 u69 69),Z6146,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1469 u21 21),(R Z7441 u94 94),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2645 u116 116),Z3602⟩,⟨⟨Z771,Z6892,Z771,Z771⟩,⟨(R Z1817 u97 97),(R (R Z7710 u94 94) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2856,Z3861⟩⟩,⟨⟨⟨Z88,(R Z5469 u100 100),Z88,Z88⟩,⟨Z1106,Z7068,Z1106,Z1106⟩,Z2214,Z3158⟩,⟨⟨Z484,Z5847,Z484,Z484⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7237,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2433,Z3339⟩,⟨⟨Z683,(R Z6318 u104 104),Z683,Z683⟩,⟨(R u27 Z1566 27),Z7478,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2670 52),Z3665⟩,⟨⟨Z816,Z6923,Z816,Z816⟩,⟨(R u101 Z1896 101),Z7794,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u52 Z2872 52),(R Z4561 u100 100)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5547 u100 100),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,Z7093,Z1133,Z1133⟩,(R u37 Z2278 37),Z3211⟩,⟨⟨(R u91 Z554 91),Z5872,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,Z7302,Z1357,Z1357⟩,(R u108 Z2467 108),Z3420⟩,⟨⟨Z712,Z6490,Z712,Z712⟩,⟨Z1630,(R Z7634 u94 94),Z1630,Z1630⟩,Z2758,Z3747⟩,⟨⟨Z898,Z6953,Z898,Z898⟩,Z1958,(R (R Z2911 u104 104) u116 116),Z5082⟩⟩,⟨⟨⟨Z343,Z5656,Z343,Z343⟩,⟨Z1182,(R Z7137 u104 104),Z1182,Z1182⟩,Z2343,Z3266⟩,⟨⟨(R u68 Z605 68),(R Z6072 u104 104),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1393 91),(R Z7400 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2554 52),Z3491⟩,⟨⟨Z751,Z6590,Z751,Z751⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7676,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2802,Z3813⟩,⟨⟨(R Z933 u66 66),(R Z6990 u94 94),(R Z933 u66 66),(R Z933 u66 66)⟩,(R u101 Z2000 101),(R u57 Z2951 57),(R Z5152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5370,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1029 68),Z7044,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u108 Z2155 108),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z424 1),(R Z5774 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1223,(R Z7177 u94 94),Z1223,Z1223⟩,Z2406,Z3311⟩,⟨⟨Z671,Z6164,Z671,Z671⟩,⟨(R Z1496 u94 94),Z7455,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u52 Z2652 52),Z3614⟩,⟨⟨Z776,Z6898,Z776,Z776⟩,⟨(R u37 Z1875 37),(R Z7732 u94 94),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u52 Z2860 52),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5487,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,(R Z7074 u104 104),Z1110,Z1110⟩,(R u108 Z2255 108),Z3174⟩,⟨⟨Z498,Z5851,Z498,Z498⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7260,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2439,Z3375⟩,⟨⟨Z687,Z6354,Z687,Z687⟩,⟨(R u91 Z1585 91),(R Z7504 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2708 37),Z3689⟩,⟨⟨Z826,Z6934,Z826,Z826⟩,⟨(R u37 Z1907 37),(R Z7806 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u52 Z2876 52),Z4693⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5601,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1147 u94 94),Z7112,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u37 Z2291 37),Z3239⟩,⟨⟨Z565,Z6032,Z565,Z565⟩,⟨(R u91 Z1378 91),(R Z7335 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2474 108),Z3436⟩,⟨⟨(R Z721 u94 94),(R Z6500 u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1642,(R Z7640 u94 94),Z1642,Z1642⟩,Z2775,Z3754⟩,⟨⟨Z908,Z6973,Z908,Z908⟩,(R u37 Z1962 37),(R u121 Z2932 121),Z5098⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z5713 u100 100),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z7143,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2352,Z3271⟩,⟨⟨(R u108 Z610 108),Z6096,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1403 27),(R Z7423 u94 94),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u98 Z2584 98),Z3508⟩,⟨⟨Z755,(R Z6610 u104 104),Z755,Z755⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z7681,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,Z2807,Z3818⟩,⟨⟨(R u91 Z964 91),Z7004,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u8 Z2029 8),(R u121 Z2976 121),Z5183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5413,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1073 85),Z7053,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u98 Z2161 98),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z447 65),(R Z5780 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1240,(R Z7191 u94 94),Z1240,Z1240⟩,Z2421,Z3316⟩,⟨⟨Z675,Z6234,Z675,Z675⟩,⟨Z1513,Z7460,Z1513,Z1513⟩,(R u52 Z2657 52),Z3644⟩,⟨⟨(R u8 Z785 8),Z6902,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 Z1881 37),(R Z7774 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u52 Z2864 52),Z4123⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z7080,Z1114,Z1114⟩,(R u108 Z2262 108),Z3187⟩,⟨⟨(R Z507 u66 66),Z5857,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1321,(R Z7270 u104 104),Z1321,Z1321⟩,Z2449,Z3382⟩,⟨⟨Z691,(R Z6450 u94 94),Z691,Z691⟩,⟨(R u91 Z1592 91),(R (R Z7514 u94 94) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3694⟩,⟨⟨Z830,Z6940,Z830,Z830⟩,⟨(R u37 Z1914 37),(R Z7811 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2887,Z4962⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z5613 u100 100),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1158,Z7117,Z1158,Z1158⟩,(R u101 Z2316 101),Z3251⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z6054,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1382 91),(R Z7352 u94 94),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2516 121),Z3443⟩,⟨⟨Z726,(R (R Z6504 u94 94) u104 104),Z726,Z726⟩,⟨Z1652,Z7659,Z1652,Z1652⟩,Z2779,Z3763⟩,⟨⟨Z916,Z6979,Z916,Z916⟩,(R u37 Z1972 37),(R u121 Z2936 121),Z5120⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5735,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1193,(R Z7149 u104 104),Z1193,Z1193⟩,Z2361,Z3275⟩,⟨⟨Z642,Z6110,Z642,Z642⟩,⟨(R u91 Z1424 91),Z7429,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2589 u116 116),Z3564⟩,⟨⟨Z760,(R Z6622 u104 104),Z760,Z760⟩,⟨Z1782,(R Z7699 u94 94),Z1782,Z1782⟩,Z2829,Z3824⟩,⟨⟨(R u91 Z977 91),(R Z7010 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u57 Z2076 57),(R u121 Z2980 121),Z5215⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5439,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z7062,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u108 Z2197 108),(R u121 Z3143 121)⟩,⟨⟨Z475,Z5797,Z475,Z475⟩,⟨(R Z1251 u72 72),(R Z7207 u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2429,Z3323⟩,⟨⟨Z679,Z6302,Z679,Z679⟩,⟨Z1526,(R Z7466 u104 104),Z1526,Z1526⟩,(R u52 Z2662 52),Z3652⟩,⟨⟨Z806,(R Z6909 u104 104),Z806,Z806⟩,⟨(R u101 Z1889 101),Z7785,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2868,Z4227⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),Z5505,(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨(R u85 Z1125 85),(R Z7087 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 (R Z2271 u100 100) 108),(R Z3207 u94 94)⟩,⟨⟨(R u27 Z518 27),Z5865,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1347,(R Z7296 u94 94),Z1347,Z1347⟩,(R Z2460 u44 44),Z3412⟩,⟨⟨Z702,Z6470,Z702,Z702⟩,⟨Z1606,(R Z7541 u104 104),Z1606,Z1606⟩,(R u101 (R u85 Z2745 85) 101),Z3742⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6945,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7836,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R (R Z2906 u104 104) u116 116),Z5052⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5641,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1176 85),(R Z7123 u94 94),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2325,Z3262⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z6068,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1388 91),(R Z7372 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2541,Z3449⟩,⟨⟨Z738,(R Z6571 u104 104),Z738,Z738⟩,⟨(R Z1656 u94 94),(R Z7665 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2796,Z3795⟩,⟨⟨Z924,(R (R Z6984 u94 94) u104 104),Z924,Z924⟩,(R u101 Z1996 101),(R u121 Z2942 121),Z5125⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5747,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1204 8),Z7160,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2380,Z3279⟩,⟨⟨Z654,Z6134,Z654,Z654⟩,⟨(R u91 Z1428 91),(R Z7435 u94 94),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2639,Z3579⟩,⟨⟨Z765,Z6886,Z765,Z765⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7704 u94 94),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2850,Z3837⟩,⟨⟨Z989,(R Z7015 u104 104),Z989,Z989⟩,(R u121 Z2106 121),(R u57 (R u27 Z3014 27) 57),Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21110 ok21110)
