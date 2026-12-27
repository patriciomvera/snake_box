import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s37534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743073) (lf 103363622961166) (lf 57349)) (node (lf 3154452519) (lf 1035935128356700206) (lf 3154452519) (lf 3154452519)) (node (lf 103915996946589) (lf 837761897184313384) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008067021611234) (lf 1044933529236733964) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 900803497552822404) (lf 3359007) (lf 122055723565076) (lf 900803497552822404)) (node (lf 59927477723149) (lf 1117019164512288870) (lf 59927477723149) (lf 59927477723149)) (node (lf 56630687899719) (lf 9150485875051465343020) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 108863664357446) (lf 1925227) (lf 1925227))) (node (node (lf 5838675991) (lf 3277145) (lf 129753378816036) (lf 5838675991)) (node (lf 7583834161) (lf 8264898035527627112476) (lf 7583834161) (lf 7583834161)) (node (lf 16040714439) (lf 9150620990736868098106) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186161) (lf 8560081958509419560968) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12819095707) (lf 878307490654584856) (lf 122052099637316) (lf 12819095707)) (node (lf 4362543129) (lf 9298167905236374257692) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 1117009263874408532) (lf 6376087579) (lf 6376087579)) (node (lf 141303956185273) (lf 9445525676248111906828) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 141304359002305) (lf 9530179598) (lf 1597587)) (node (lf 57727112224777) (lf 954870335869190202) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228341791) (lf 954855487496159272) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 806241100255068180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3375413) (lf 8560081968405024210970) (lf 1171471)) (node (lf 103915728511117) (lf 774702706307989528) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 9298167914032467279916) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722662957) (lf 135805658841176) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10330573011789929414664) (lf 3424615) (lf 1062946276330995760) (lf 10330573011789929414664)) (node (lf 1482931) (lf 9150359765465805717532) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 1008911877164236864) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1152996279988027400) (lf 2023651) (lf 2023651))) (node (node (lf 15101075615) (lf 954870333855924252) (lf 1071986461069115460) (lf 15101075615)) (node (lf 11585104751533025091634) (lf 9372080982320913285148) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658228184424664121374) (lf 9298194964217533874272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 8560181039900245147660) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 84672327663636) (lf 10000375941)) (node (lf 128104984289445) (lf 954873085252239432) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806208975238779568176) (lf 1134999473396514856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 57731273269289) (lf 1071955128611618852) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 3277117) (lf 1044919782925336602) (lf 1812111379)) (node (lf 16040468655) (lf 900803495874592792) (lf 16040468655) (lf 16040468655)) (node (lf 876623) (lf 9371846805035894243374) (lf 876623) (lf 876623)) (node (lf 1067481769849749676) (lf 1112519965414375528) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 85232590957989897477251082) (lf 3457393) (lf 130853695766576) (lf 85232590957989897477251082)) (node (lf 6936804533563976614036) (lf 8412526031313100505116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 8412670170690432434248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 8707908112678497615880) (lf 8389566549) (lf 8389566549))) (node (node (lf 1351717) (lf 1035935127282958366) (lf 9445804931310846591046) (lf 1351717)) (node (lf 33539064504349) (lf 9371720695450234617886) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 1144050653250650224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653501) (lf 9445732841830971326476) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13356032135) (lf 3326223) (lf 8560136008302017871892) (lf 13356032135)) (node (lf 15772115117) (lf 1035945575126450262) (lf 15772115117) (lf 15772115117)) (node (lf 141300197695665) (lf 7822257251347178405932) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835916005) (lf 1071960077420576828) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 103365099356196) (lf 83418980840616371454885892)) (node (lf 35737416622125) (lf 9372080980121890029592) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167947789) (lf 1135006070466281524) (lf 5167947789) (lf 5167947789)) (node (lf 140203773452463) (lf 9445372551661757775880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1279055281468424212) (lf 3391869) (lf 8707755018878469062716) (lf 1279055281468424212)) (node (lf 1564851) (lf 900805694897848348) (lf 1564851) (lf 1564851)) (node (lf 66526426882121) (lf 9371981927318366765128) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040503) (lf 6493992581253686394892) (lf 1040503) (lf 1040503))) (node (node (lf 99517413531813) (lf 1135014319756378152) (lf 129757942218856) (lf 99517413531813)) (node (lf 106115557187765) (lf 8264916056523206393896) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 1112516660436992008) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 738668408778031118) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 155655) (lf 70926889590881) (lf 8781496933888400261134) (lf 155655)) (node (lf 11745435815) (lf 1144021519413788718) (lf 11745435815) (lf 11745435815)) (node (lf 7084401006900703232156) (lf 8412580081105698816040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008066820260004) (lf 1112518859728715788) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900812294652502148) (lf 3260709) (lf 140747421515796) (lf 900812294652502148)) (node (lf 12685025453) (lf 138551552344176) (lf 12685025453) (lf 12685025453)) (node (lf 127008023060679) (lf 8412670155297269645356) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1112516664597741638) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3318163) (lf 8781695104366632828964) (lf 10268893319)) (node (lf 106114751783081) (lf 9150341751067296202780) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714383) (lf 7822320312737077985344) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132188991536) (lf 7305757404690416893960) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12819095695) (lf 1035935126880305176) (lf 140746079010884) (lf 12819095695)) (node (lf 8120639513) (lf 9150611967044938924060) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 9372062998708729348180) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 103363488743436) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409359877) (lf 141304224751841) (lf 122055320911886) (lf 1409359877)) (node (lf 89464347790445215167578120) (lf 1135014320964337722) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12953575611) (lf 9150548923247225389096) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266164902) (lf 12013699092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988614) (lf 3506485) (lf 7305757414586021543962) (lf 95668115988614)) (node (lf 130304812884133) (lf 9150395792063801491480) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166948361) (lf 9150611975841031946284) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016824881924623630630956) (lf 16577790056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268893333) (lf 3342697) (lf 108863462883376) (lf 10268893333)) (node (lf 1482805) (lf 7084333436405832597532) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1026926275673751616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 8707754990291166740488) (lf 2056403) (lf 2056403))) (node (node (lf 15101075609) (lf 1035935127148740636) (lf 1044943972181147718) (lf 15101075609)) (node (lf 12685107355) (lf 9150341752166807830558) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862875) (lf 9298276029010826690656) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 9395961868) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 90169885884436) (lf 1006706695)) (node (lf 101716705222793) (lf 1117002671837872200) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806492703664705568816) (lf 7084333445201925619756) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500738633) (lf 1112497971423395888) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 3440961) (lf 130852219371546) (lf 10403111059)) (node (lf 131404458762415) (lf 8412670144302153367576) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 1008901981559586862) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 1112519965682810988) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 3391859) (lf 9445732861622180626480) (lf 120409073901723)) (node (lf 9002857884217955877012) (lf 8412553052910864777244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 9298113886230101524552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 5460875833932270125068) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528894308389) (lf 1144021518340046878) (lf 15972810840) (lf 55528894308389)) (node (lf 68723570860061) (lf 9371846796239801221150) (lf 68723570860061) (lf 68723570860061)) (node (lf 193522637217880) (lf 806234502379896840) (lf 193522637217880) (lf 193522637217880)) (node (lf 1153060609606975676) (lf 9445795892225754628108) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4899151881) (lf 3195157) (lf 999880487445495828) (lf 4899151881)) (node (lf 128655344107682) (lf 1144031966183538774) (lf 128655344107682) (lf 128655344107682)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 12013207620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339658901) (lf 3342663) (lf 11006410788) (lf 99516339658901)) (node (lf 62125695688745) (lf 7895918118056491204636) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906480269) (lf 7822320309438543102010) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 8781316786604770230280) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537361549) (lf 3359103) (lf 127555966140476) (lf 10537361549)) (node (lf 1564823) (lf 8265096193911231774748) (lf 1564823) (lf 1564823)) (node (lf 53332287332377) (lf 9298276015816687157320) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089207) (lf 738667310608580620) (lf 2089207) (lf 2089207))) (node (node (lf 125906229469349) (lf 900827139401121836) (lf 140753327095916) (lf 125906229469349)) (node (lf 103916399665325) (lf 9150359772062875484200) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 1112492471449255948) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881521099734106302) (lf 8191093037137563779086) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1106053) (lf 70926889394241) (lf 999877188910612494) (lf 1106053)) (node (lf 15503515811) (lf 954870335466537012) (lf 15503515811) (lf 15503515811)) (node (lf 9298010295745849426076) (lf 8412616109902717845544) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029942616135) (lf 1112479277443743758) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3424553) (lf 9445804903823055896596) (lf 1155085)) (node (lf 11611185293) (lf 1144052856904466556) (lf 11611185293) (lf 11611185293)) (node (lf 7896134315035445444742) (lf 9371900847131911159852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 2023512) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3514795) (lf 846773492874969136) (lf 10671546503)) (node (lf 97318457409704) (lf 6862963500321660567580) (lf 97318457409704) (lf 97318457409704)) (node (lf 123159128408264) (lf 7896161332227578953792) (lf 123159128408264) (lf 123159128408264)) (node (lf 1007699) (lf 8560136001704948105224) (lf 1007699) (lf 1007699))) (node (node (lf 122606218043535) (lf 1144021517937393688) (lf 15972810820) (lf 122606218043535)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 9298167937122211463254) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 999876089398984716) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 1157564759124410592) (lf 140747018862606) (lf 2483134469)) (node (lf 97318121824421) (lf 963877535526600768) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 98416626171930) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354310790) (lf 3424567) (lf 84668301475866) (lf 927837191354310790)) (node (lf 1433647) (lf 9371783742546483036184) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 1116987273641852972) (lf 15638012103) (lf 15638012103)) (node (lf 110016824881924623227781164) (lf 15973376110) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12416393365) (lf 3309933) (lf 8781541988576371720240) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 783712104586002460) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16376307922) (lf 1116998268758130752) (lf 16376307922) (lf 16376307922)) (node (lf 1728691) (lf 1071931485487562760) (lf 1728691) (lf 1728691))) (node (node (lf 123158188507288) (lf 1144021518205829148) (lf 127556637229126) (lf 123158188507288)) (node (lf 16845856923) (lf 7822194193255813709854) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862863) (lf 9150621013826612281444) (lf 140202833862863) (lf 140202833862863)) (node (lf 114852675792889672658419772) (lf 1152998479011446796) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 7305703368091958116372) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 1008922877850550356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744817) (lf 9297942734051098345516) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642281) (lf 16577331248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29139004497941) (lf 3547567) (lf 6936768495413189017636) (lf 29139004497941)) (node (lf 12819226767) (lf 9371900836136794882072) (lf 12819226767) (lf 12819226767)) (node (lf 1794255) (lf 837768494254080052) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 630578719186059272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983818403986) (lf 3424633) (lf 9445795912016963928112) (lf 981886983818403986)) (node (lf 516119) (lf 9297996768450533867548) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 9371909869724328706120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 9445372553860781031436) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274378863047984037892) (lf 878304193193394216) (lf 1153049056546455640) (lf 88255274378863047984037892)) (node (lf 35738221912093) (lf 8412724190796216795166) (lf 35738221912093) (lf 35738221912093)) (node (lf 2105569) (lf 135798813392904) (lf 2105569) (lf 2105569)) (node (lf 2089087) (lf 81373390077966) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3424537) (lf 1153002877057794068) (lf 92919001325703)) (node (lf 26941055082509) (lf 1135030264486920288) (lf 26941055082509) (lf 26941055082509)) (node (lf 1859779) (lf 864785693971841068) (lf 1859779) (lf 1859779)) (node (lf 128108474212521) (lf 135804584968260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136348821) (lf 3244363) (lf 8191246171619522560036) (lf 117110136348821)) (node (lf 3288703017) (lf 9150296715071022415900) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 8486457139288823463994) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946281) (lf 738665111585325064) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861589) (lf 3473791) (lf 8560289152679581302844) (lf 12684861589)) (node (lf 2023575) (lf 9298113862040845713436) (lf 2023575) (lf 2023575)) (node (lf 66526963769417) (lf 8412679184486756958292) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 8707601870102859120652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125906229436549) (lf 1116999921515298860) (lf 9445795942803289505896) (lf 125906229436549)) (node (lf 139100906021037) (lf 7084333443002902364200) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304034852) (lf 1112497969007476748) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 2105473) (lf 9445471634152094990350) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 70926084087873) (lf 1152999578522910734) (lf 1204359)) (node (lf 8486285992611741450374) (lf 107214464221236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592303) (lf 9371846801737359360040) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 1044933529370951694) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112160656171140) (lf 3359023) (lf 8781388854094412939290) (lf 112160656171140)) (node (lf 15906218125) (lf 7822176175558769311768) (lf 15906218125) (lf 15906218125)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 2056427) (lf 135805256138840) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 3457381) (lf 96762929381424) (lf 1253401)) (node (lf 434227) (lf 7895981168451274506268) (lf 434227) (lf 434227)) (node (lf 15034056904) (lf 9298113881832055013440) (lf 15034056904) (lf 15034056904)) (node (lf 2007267) (lf 9127362568) (lf 2007267) (lf 2007267))) (node (node (lf 12953313437) (lf 878300893853155356) (lf 1153043558988234820) (lf 12953313437)) (node (lf 12416524441) (lf 1134992876326748188) (lf 12416524441) (lf 12416524441)) (node (lf 52232909938719) (lf 1117010363386036310) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599019) (lf 1152998479011282956) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 1157564758855778496) (lf 8781713106670514438158) (lf 4630814725)) (node (lf 128104984289447) (lf 107215269527616) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325167) (lf 9298185926231953539112) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243913) (lf 98417297096740) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288440841) (lf 3391803) (lf 891797394520850458) (lf 3288440841)) (node (lf 91277957943850287122137102) (lf 9298023787849274884120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127556839325832) (lf 9372062976718496792620) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 1112516666208354398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 3260783) (lf 1071953475720118320) (lf 1269787)) (node (lf 134702591025317) (lf 6862999529118679597084) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154714497172) (lf 9372062987713613070400) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131109) (lf 129751499767816) (lf 8121131109) (lf 8121131109))) (node (node (lf 1351843) (lf 878304192522305566) (lf 9445732873716808532038) (lf 1351843)) (node (lf 35738222026797) (lf 8486276979910565527582) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 9372063007504822370404) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14020102025498824900668) (lf 130851279847436) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 8781442893991406600212) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 1117009268907638868) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953559217) (lf 8486313016404165951532) (lf 12953559217) (lf 12953559217)) (node (lf 108807456308923179341512744) (lf 135802303053884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83417800140907063963435012) (lf 3260741) (lf 96768029491236) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 9150593950447406153752) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 8412616116499787612212) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332299202606) (lf 6051171642093026263048) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 33537051025429) (lf 3539321) (lf 1044938474622844988) (lf 33537051025429)) (node (lf 1564857) (lf 9371810766343270563868) (lf 1564857) (lf 1564857)) (node (lf 48934106603545) (lf 9150611991234194735176) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 6936669403027247153164) (lf 16443547861) (lf 16443547861))) (node (node (lf 99517145063587) (lf 1026927928699289640) (lf 127558247841886) (lf 99517145063587)) (node (lf 68723570810925) (lf 9298275992726942973982) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789603) (lf 16577003528) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 84671925010446) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110511187370117) (lf 3244315) (lf 9932832788) (lf 110511187370117)) (node (lf 59926672416781) (lf 1117018065000661092) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 135805524607044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 1062939679261392932) (lf 7822230218758660702340)) (node (lf 7583703085) (lf 6420223628153316507676) (lf 7583703085) (lf 7583703085)) (node (lf 1827023) (lf 1008908578629353530) (lf 1827023) (lf 1827023)) (node (lf 62129856913457) (lf 8707601867903835865096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 52228882915343) (lf 878294296514854936) (lf 13288128580) (lf 52228882915343)) (node (lf 3825639465) (lf 9371909845535072895004) (lf 3825639465) (lf 3825639465)) (node (lf 103971162662587912732344344) (lf 1026937270790029396) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643749955258445950812216) (lf 792710506137124876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8412526037914533249156) (lf 878307492130979886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472885) (lf 9297969753449839362088) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 12013633548) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 8781442890692871716878) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155653) (lf 70927023743041) (lf 8191201123528620867598) (lf 155653)) (node (lf 6912548903) (lf 107214061568046) (lf 6912548903) (lf 6912548903)) (node (lf 139100905971885) (lf 9150422822457658785832) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 1112516660705427468) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 900812293645844612) (lf 3178789) (lf 127553281785876) (lf 900812293645844612)) (node (lf 11068316686594672459788) (lf 1135033563021803622) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 98531217821735768226848834) (lf 9298059827641410191404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 135802974306374) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3162463) (lf 130852890460196) (lf 5838725143)) (node (lf 91882494649641645491191848) (lf 8412471988117571960860) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13893165199) (lf 1116994970223247418) (lf 13893165199) (lf 13893165199)) (node (lf 70926084153393) (lf 8707655911099364409352) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14966579355) (lf 954870333587488792) (lf 127550328864836) (lf 14966579355)) (node (lf 8120705081) (lf 9371954881531346681884) (lf 8120705081) (lf 8120705081)) (node (lf 6107586587) (lf 1135023662652325972) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315284712) (lf 846753700323491852) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597603) (lf 141304358969569) (lf 1044913185855569934) (lf 1597603)) (node (lf 57727649128457) (lf 963877535123947578) (lf 57727649128457) (lf 57727649128457)) (node (lf 8523341883) (lf 9150539916047970631720) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 98416223354900) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3154370575) (lf 3391797) (lf 8707655920994969059354) (lf 3154370575)) (node (lf 130304812916909) (lf 9150359763266782461976) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964745) (lf 9371954890327439704108) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 14899634270) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330573028832560988180) (lf 3178857) (lf 1071953475719954480) (lf 10330573028832560988180)) (node (lf 1532083) (lf 9297933718055750565916) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 9150593972437638709312) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 891787498916200456) (lf 2023635) (lf 2023635))) (node (node (lf 12953297049) (lf 963877533110681628) (lf 1153051255569743940) (lf 12953297049)) (node (lf 94905178124558541550665754) (lf 7822176178857304195102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424395685918) (lf 1117015860944175200) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816699) (lf 8707754992490189996044) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 9445426601454356086804) (lf 11074117765)) (node (lf 101716168319113) (lf 1026930679290298440) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268288241712) (lf 1144006672785473576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642341) (lf 98418102403120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3350935) (lf 122056126218266) (lf 10134659219)) (node (lf 97318524477583) (lf 9371846792941266337816) (lf 97318524477583) (lf 97318524477583)) (node (lf 876635) (lf 7896161322331974303790) (lf 876635) (lf 876635)) (node (lf 1135037413930401964) (lf 1153049059969204328) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 85232590957988797898440714) (lf 3482023) (lf 140749300564016) (lf 85232590957988797898440714)) (node (lf 9002857885867424759972) (lf 7084387479601361141788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 8486457146985404858440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 8781695088973470040072) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139809902627) (lf 107212987826206) (lf 14898937944) (lf 29139809902627)) (node (lf 68723570860085) (lf 9371783745845017919518) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1144052852273938544) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 8707908114877520871436) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7305658333200028598407) (lf 3375377) (lf 8707709960891962720276) (lf 7305658333200028598407)) (node (lf 102266259734690) (lf 117660831318102) (lf 102266259734690) (lf 102266259734690)) (node (lf 17248559289) (lf 8264979109117012951084) (lf 17248559289) (lf 17248559289)) (node (lf 128108608659657) (lf 1112519962461585468) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371656237060) (lf 3227975) (lf 8560136017098110894116) (lf 83418980840616371656237060)) (node (lf 3288719405) (lf 6198817663272125448220) (lf 3288719405) (lf 3288719405)) (node (lf 7315496973) (lf 7379562422871689527354) (lf 7315496973) (lf 7315496973)) (node (lf 140203773255855) (lf 6493920521460625080328) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1279055281468424204) (lf 3416479) (lf 12617187388) (lf 1279055281468424204)) (node (lf 1466535) (lf 9150485866255372320796) (lf 1466535) (lf 1466535)) (node (lf 48934106505241) (lf 1117002666804641864) (lf 48934106505241) (lf 48934106505241)) (node (lf 974951) (lf 6936714439023520940044) (lf 974951) (lf 974951))) (node (node (lf 95119098552453) (lf 1144021519011135528) (lf 130857453863016) (lf 95119098552453)) (node (lf 106115557187757) (lf 8412490009113151242280) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430971973) (lf 1071955126732570632) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 7305649321597894688782) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 286727) (lf 70926889590849) (lf 891790796243107854) (lf 286727)) (node (lf 11342766215) (lf 878304193998700596) (lf 11342766215) (lf 11342766215)) (node (lf 9298023808194401697964) (lf 864783494948585512) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 1071955127001006092) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 106507) (lf 3309861) (lf 8560289130689348747284) (lf 106507)) (node (lf 11879686285) (lf 139651063988336) (lf 11879686285) (lf 11879686285)) (node (lf 127007083520135) (lf 954857686519414828) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 1062958375723958342) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3342687) (lf 8781713118765142343716) (lf 14429659287)) (node (lf 106114751766697) (lf 9297915703657241051164) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101190345) (lf 900825486107148352) (lf 15101190345) (lf 15101190345)) (node (lf 1007733) (lf 846751502642413576) (lf 1007733) (lf 1007733))) (node (node (lf 14966579343) (lf 107212585173016) (lf 14898937924) (lf 14966579343)) (node (lf 12953526453) (lf 9298185919634883772444) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 9372081013107238862932) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 891789696731480076) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2483101701) (lf 141304224751809) (lf 127552879132686) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 1144021520219095098) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12953575599) (lf 8412724196293774934056) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 1044933529773604884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113260302033030) (lf 3522869) (lf 846761398247063578) (lf 113260302033030)) (node (lf 130303739076749) (lf 9297969744653746339864) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 9371972904725949218860) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 15839158380) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84122774184073) (lf 3178861) (lf 8191246178216592326704) (lf 84122774184073)) (node (lf 33538661720085) (lf 7822203199355556839452) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 9150611986836148224064) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 9445624753240890982408) (lf 2056371) (lf 2056371))) (node (node (lf 105563720745112) (lf 107212853608476) (lf 1062958370959065158) (lf 105563720745112)) (node (lf 16845873339) (lf 9297915704756752678942) (lf 16845873339) (lf 16845873339)) (node (lf 123710025195679) (lf 9372063005305799114848) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889607277) (lf 1044912086343942156) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 8707601874500905631764) (lf 4764803079)) (node (lf 128105521225897) (lf 1135017070347386952) (lf 128105521225897) (lf 128105521225897)) (node (lf 11806492703664571351088) (lf 8264925065921484406828) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 66527500738601) (lf 98418102566960) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3473729) (lf 140747824168986) (lf 14161207443)) (node (lf 131403519221903) (lf 954846691403137048) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 1116988373153480750) (lf 1794253) (lf 1794253)) (node (lf 69826572574823) (lf 1153052358504087662) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 837756402579759250) (lf 3252619) (lf 8707908134668730171440) (lf 837756402579759250)) (node (lf 516153) (lf 8486340029205837201436) (lf 516153) (lf 516153)) (node (lf 1108007568553951382) (lf 9371900862525073948744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 639588117464072204) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894341157) (lf 878296496611885096) (lf 17180917848) (lf 55528894341157)) (node (lf 35738221977645) (lf 7896161313535881281566) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821471) (lf 1112479277041090568) (lf 17248821471) (lf 17248821471)) (node (lf 1153060609606910140) (lf 9445804899425009385484) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 4899282953) (lf 3227925) (lf 1044916484390289428) (lf 4899282953)) (node (lf 128655344124066) (lf 1026943873429831776) (lf 128655344124066) (lf 128655344124066)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 16576610372) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 3490121) (lf 1062939679261229092) (lf 99516071190661)) (node (lf 4362477615) (lf 8264852999531353325596) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 9150485882748046737466) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696787118) (lf 84671522357256) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12684861595) (lf 3383707) (lf 129754989428796) (lf 12684861595)) (node (lf 2023615) (lf 8412670146501176623132) (lf 2023615) (lf 2023615)) (node (lf 66526426865737) (lf 9372062992111659581512) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023655) (lf 90169349013516) (lf 2023655) (lf 2023655))) (node (node (lf 125905424130181) (lf 1008913530458210348) (lf 140753461313646) (lf 125905424130181)) (node (lf 103916399665309) (lf 9297933724652820332584) (lf 103916399665309) (lf 103916399665309)) (node (lf 107598678076773038304280644) (lf 98415686483980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099733975230) (lf 8560027918612425900046) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 70926621089889) (lf 1044913185855406094) (lf 1204357)) (node (lf 11745419399) (lf 963877534721294388) (lf 11745419399) (lf 11745419399)) (node (lf 9298023808193998979228) (lf 8486403086197690269736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214782563847118798886) (lf 135799216046094) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3020136461) (lf 3457321) (lf 7305649328194964455450) (lf 3020136461)) (node (lf 15906218149) (lf 6346382606463792283672) (lf 15906218149) (lf 15906218149)) (node (lf 8486430125394151096454) (lf 8265105209906579554348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 122057803939928) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3375461) (lf 103365904662576) (lf 14429708439)) (node (lf 105564995961004) (lf 7084324429206577840156) (lf 105564995961004) (lf 105564995961004)) (node (lf 13826097352) (lf 8412670166292385923136) (lf 13826097352) (lf 13826097352)) (node (lf 111830139851395718072385586) (lf 8707709954294892953608) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122608365592719) (lf 878288799225069596) (lf 17180917828) (lf 122608365592719)) (node (lf 12953526441) (lf 9298194926834138529820) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 1026938370301657174) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 1044912086343778316) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 1157564759124410560) (lf 8560289127390813863950) (lf 4630618117)) (node (lf 92919941079177) (lf 1008913531800387648) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819325087) (lf 8486529186987256873000) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498697) (lf 12013748250) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739465) (lf 3473719) (lf 10335322138) (lf 1006739465)) (node (lf 61026184060943) (lf 7379562404179991855128) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 1135001672419770412) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639781) (lf 16577839214) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101715094446217) (lf 3162479) (lf 9445624775231123537968) (lf 101715094446217)) (node (lf 103916265447589) (lf 9150368772665060474908) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295908500) (lf 1135012667536048192) (lf 14295908500) (lf 14295908500)) (node (lf 9224480056518695862450) (lf 1152996279988191240) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123158188490904) (lf 878294296917508126) (lf 129755660517446) (lf 123158188490904)) (node (lf 9224227824150620029082) (lf 7895981169550786134046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 1117018059967430756) (lf 140202833862815) (lf 140202833862815)) (node (lf 14020102025499227619388) (lf 122055186694156) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 96766955749396) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 1026937276360065108) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 17248559295) (lf 6862999537914772619308) (lf 17248559295) (lf 17248559295)) (node (lf 62129453998121) (lf 999897535378866224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190542357) (lf 3178821) (lf 792723698934480932) (lf 46731190542357)) (node (lf 16040583343) (lf 8265105198911463276568) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 7379562419573154644020) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567834702) (lf 7305541231908302716936) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 981886983952621714) (lf 3449251) (lf 891816085010546748) (lf 981886983952621714)) (node (lf 319511) (lf 9371783744745506291740) (lf 319511) (lf 319511)) (node (lf 53332287348821) (lf 9371954905720602493000) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 6493920523659648335884) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044026257412) (lf 878307491728326696) (lf 1071986461069115480) (lf 88255274414894044026257412)) (node (lf 68723839311917) (lf 9298167906335885885470) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 891811141637423112) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 8781316789903305113614) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 110511187370119) (lf 3490073) (lf 891794095985967124) (lf 110511187370119)) (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 55531042054213) (lf 9150449846254446313516) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835670185) (lf 127555362160708) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 8707755005684329529380) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 9297870667660967264284) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989263) (lf 954865383100809274) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202605) (lf 90169080578056) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12684861581) (lf 3539327) (lf 8781695117560772362300) (lf 12684861581)) (node (lf 9076653869361316282518) (lf 9371900838335818137628) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526963769369) (lf 963886876006727764) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621024345) (lf 6936768482219049484300) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6641602578041397330052) (lf 1135014320024813612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021021) (lf 8264925063722461151272) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132963) (lf 98415686647820) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 792711604306575374) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335431) (lf 116061638510497148659695712) (lf 108861181181966) (lf 1335431)) (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 7896161319033439420456) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 1112516660839645198) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112161729912964) (lf 3440943) (lf 792718201376342042) (lf 112161729912964)) (node (lf 103915728511141) (lf 7379472332187444281368) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 9371909854331165917228) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 129754385449048) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 3539301) (lf 11811717168) (lf 48929945346057)) (node (lf 483379) (lf 8264916049926136627228) (lf 483379) (lf 483379)) (node (lf 1728595) (lf 9371900858127027437632) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 999873890375729160) (lf 2007251) (lf 2007251))) (node (node (lf 15100797085) (lf 878304192388087836) (lf 1062977062656868420) (lf 15100797085)) (node (lf 16711622825) (lf 1144000075715706908) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 1144031961552912470) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599003) (lf 891789697939456012) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 1157563659344150720) (lf 9445804900524521013262) (lf 9463472261)) (node (lf 128104447402121) (lf 1116999922857476160) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114325151) (lf 1035920280788975656) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243881) (lf 135800692441124) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 149536802717708) (lf 3440955) (lf 108861986488346) (lf 149536802717708)) (node (lf 11879702695) (lf 9371810764144247308312) (lf 11879702695) (lf 11879702695)) (node (lf 647245) (lf 9372080991117006307372) (lf 647245) (lf 647245)) (node (lf 139104127393965) (lf 1071978769118249054) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 3285391) (lf 122057602613296) (lf 32437673631771)) (node (lf 103915996881045) (lf 7084360458003596869660) (lf 103915996881045) (lf 103915996881045)) (node (lf 16376307860) (lf 9372081002112122585152) (lf 16376307860) (lf 16376307860)) (node (lf 8121131093) (lf 130851011411976) (lf 8121131093) (lf 8121131093))) (node (node (lf 15235063971) (lf 878307491057238046) (lf 8707908146763358076998) (lf 15235063971)) (node (lf 35738222026781) (lf 774706004842872862) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 1117019159479058534) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768189) (lf 140746884644876) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 9445525680646158417940) (lf 11208351879)) (node (lf 11745468579) (lf 1135023667417153620) (lf 11745468579) (lf 11745468579)) (node (lf 141300197728433) (lf 9297969755648862617644) (lf 141300197728433) (lf 141300197728433)) (node (lf 108807751456828358694338600) (lf 12617932860) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83418980732527781374738436) (lf 3293509) (lf 8707655926492527198244) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 9150611964845915668504) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053962173398220994) (lf 9371846808334429126708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110621361574202983892762670) (lf 6936615357632695353352) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 33537051025421) (lf 3187075) (lf 1062952873400762428) (lf 33537051025421)) (node (lf 1515687) (lf 7822320292945868685340) (lf 1515687) (lf 1515687)) (node (lf 53332287348809) (lf 9371972920119112007752) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 7305604284502109274124) (lf 16443547829) (lf 16443547829))) (node (node (lf 125905424130211) (lf 1035935127954047016) (lf 129757271130206) (lf 125905424130211)) (node (lf 68723570810909) (lf 6862963506918730334248) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 999897532694511624) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 8781343811501069385742) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110512261111941) (lf 3391773) (lf 1044916484390453268) (lf 110512261111941)) (node (lf 33538124849165) (lf 1135032463510175844) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681115941660810297348) (lf 7896107278036934131756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150634525732254580904) (lf 130853897093188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 1071946878650351652) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 7084306414808068325404) (lf 4362477609) (lf 4362477609)) (node (lf 1958095) (lf 9298167921729048674362) (lf 1958095) (lf 1958095)) (node (lf 70926084202545) (lf 8781388844198808289288) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10551960982613777399822) (lf 878297595049787416) (lf 1044943972181000260) (lf 10551960982613777399822)) (node (lf 3825639449) (lf 8412724189696705167388) (lf 3825639449) (lf 3825639449)) (node (lf 103972048106303450790821912) (lf 9150611997831264501844) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643491687329514818043960) (lf 96766418878476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557073053) (lf 7822257249148155150376) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132901) (lf 9396215820) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808625) (lf 9445525677347623534606) (lf 70927023808625) (lf 70927023808625)))))) (node (node (node (node (node (lf 286725) (lf 70927023611969) (lf 8560136005003482988558) (lf 286725)) (node (lf 6912598055) (lf 1116999921649516590) (lf 6912598055) (lf 6912598055)) (node (lf 139100905971869) (lf 9297996775047603634216) (lf 139100905971869) (lf 139100905971869)) (node (lf 1062977070778040484) (lf 1062926485121556492) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 129752305074196) (lf 7379454317793297612932)) (node (lf 11068532865974057410572) (lf 1144040762276560998) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 98530627489893313900199942) (lf 9371846803936382615596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 13289021510) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893331) (lf 3211615) (lf 140748495257636) (lf 10268893331)) (node (lf 97318524526761) (lf 8486258964412544385052) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040845519) (lf 1135009369001164858) (lf 16040845519) (lf 16040845519)) (node (lf 111225898279995991999184944) (lf 8781442887394336833544) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10671546511) (lf 963877532842246168) (lf 129749620555844) (lf 10671546511)) (node (lf 3825541145) (lf 8486529180390187106332) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 1144030862041284692) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 7305757406889440149516) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 873787397950718084) (lf 141304358969537) (lf 1062927584633487374) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 107214866874426) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4228243487) (lf 9298113868637915480104) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 135799618699284) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044522893318) (lf 3424565) (lf 9445525683944693301274) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 9297933715856727310360) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 8486529189186280128556) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 16577708126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10330573028832560988168) (lf 3211625) (lf 1153018270220582960) (lf 10330573028832560988168)) (node (lf 1466531) (lf 9371720694350722990108) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 9298167925027583557696) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 108860778528776) (lf 2023603) (lf 2023603))) (node (node (lf 15100780697) (lf 1008913529384468508) (lf 1153052355081388100) (lf 15100780697)) (node (lf 12819341499) (lf 8264898036627138740254) (lf 12819341499) (lf 12819341499)) (node (lf 105785658223678075989245982) (lf 1135030259722092640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 16846119099) (lf 8781541968785162420236) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 738671707312914452) (lf 11074183301)) (node (lf 128105521160357) (lf 1035937878545055816) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806492703664705601592) (lf 9298275998224501112872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454227529) (lf 135801497747504) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3375425) (lf 127553684439066) (lf 10403094675)) (node (lf 131403519221927) (lf 7896161310237346398232) (lf 131403519221927) (lf 131403519221927)) (node (lf 99740291233317385855844362) (lf 954858786031042606) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9298226494919463764140) (lf 1153057309863182440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590957989897410068490) (lf 3539313) (lf 8560289146082511536176) (lf 85232590957989897410068490)) (node (lf 9002857885867424759956) (lf 7822257242551085383708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 954873079682203720) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 8781713103371979554824) (lf 7852564565) (lf 7852564565))) (node (node (lf 29140078370853) (lf 1116999920575774750) (lf 15570108504) (lf 29140078370853)) (node (lf 33539064438813) (lf 7379562407478526738462) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329689) (lf 9372081032898448162936) (lf 70925010329689) (lf 70925010329689)) (node (lf 1153060609606975724) (lf 8781695091172493295628) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1122313) (lf 3440913) (lf 81369766592532) (lf 1122313)) (node (lf 128654538801314) (lf 1117010368419266646) (lf 128654538801314) (lf 128654538801314)) (node (lf 17248559281) (lf 9150422824656682041388) (lf 17248559281) (lf 17248559281)) (node (lf 128108608659625) (lf 108863664209988) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516071190675) (lf 3260743) (lf 8707709969688055742500) (lf 99516071190675)) (node (lf 35737416622121) (lf 6346391615862070296604) (lf 35737416622121) (lf 35737416622121)) (node (lf 1941709) (lf 864793390553235514) (lf 1941709) (lf 1941709)) (node (lf 1144045712696983758) (lf 6936642379230459625480) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1279055281468375052) (lf 3441021) (lf 1062952873400926268) (lf 1279055281468375052)) (node (lf 1466519) (lf 9371846795140289593372) (lf 1466519) (lf 1466519)) (node (lf 66526426882073) (lf 1135017065582559304) (lf 66526426882073) (lf 66526426882073)) (node (lf 974935) (lf 738667309266403340) (lf 974935) (lf 974935))) (node (node (lf 125905692598437) (lf 878300894926897196) (lf 140753058660456) (lf 125905692598437)) (node (lf 106115557187741) (lf 8486276985408123666472) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930430971941) (lf 1112519958971924488) (lf 59930430971941) (lf 59930430971941)) (node (lf 140203773386943) (lf 738668410120208398) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 70926889525345) (lf 78071231709198) (lf 286739)) (node (lf 15503532199) (lf 878307492533633076) (lf 15503532199) (lf 15503532199)) (node (lf 9298023808194401697948) (lf 9298023796645367906344) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 1112519959240359948) (lf 1892455) (lf 1892455))) (node (node (lf 122891) (lf 3375401) (lf 8781695095570539806740) (lf 122891)) (node (lf 15906250925) (lf 1135043458626453624) (lf 15906250925) (lf 15906250925)) (node (lf 127008023044231) (lf 9150539918246993887276) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 1071965574978715718) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3440993) (lf 9445804912619148918820) (lf 10671546515)) (node (lf 864788446912544936) (lf 6420241642551826022428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101173961) (lf 9150485886046581620800) (lf 15101173961) (lf 15101173961)) (node (lf 958563) (lf 103363220307976) (lf 958563) (lf 958563))) (node (node (lf 14966841503) (lf 1116999920173121560) (lf 15570108484) (lf 14966841503)) (node (lf 12416622761) (lf 9371972895929856196636) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 1008923971792142422) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 76971720081420) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 141304224555201) (lf 129751902421006) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 900827140743299136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953575583) (lf 1008898683024703528) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 806241100657721370) (lf 1908841) (lf 1908841))) (node (node (lf 113261375774854) (lf 3359031) (lf 103364428267546) (lf 113261375774854)) (node (lf 130304812884109) (lf 9150422813661565763608) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745161) (lf 1035922479812231212) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630434348) (lf 16577822828) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893321) (lf 3195245) (lf 8560181059691454447664) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 8264925057125391384604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 9371972915721065496640) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 9127526408) (lf 1859795) (lf 1859795))) (node (node (lf 123155906789528) (lf 1116999920441557020) (lf 1153030364848652358) (lf 123155906789528)) (node (lf 12819325083) (lf 7084324430306089467934) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862871) (lf 9372081019704308629600) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 1062926485121859596) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 8781388850795878055956) (lf 4764852231)) (node (lf 128104984289417) (lf 1144024269602144328) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953575613) (lf 783720900679024684) (lf 12953575613) (lf 12953575613)) (node (lf 57731139051561) (lf 135801497911344) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7748434236364146507923) (lf 3506497) (lf 8560289133987883630618) (lf 7748434236364146507923)) (node (lf 11745419407) (lf 9150539907251877609496) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 7084387492795500675124) (lf 1925325) (lf 1925325)) (node (lf 62129856897071) (lf 1153057310265835630) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 981871590655615122) (lf 3375481) (lf 8781695110963702595632) (lf 981871590655615122)) (node (lf 466983) (lf 837755300114546716) (lf 466983) (lf 466983)) (node (lf 1108003719927611542) (lf 8486466154184659615816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 639588118806249484) (lf 16712114405) (lf 16712114405))) (node (node (lf 88253503491431971867082756) (lf 878297596123529256) (lf 1153043558988234840) (lf 88253503491431971867082756)) (node (lf 35738221977629) (lf 9150539910550412492830) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 846775145363636232) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 6936642382528994508814) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 1062930883168206868) (lf 40134926082057)) (node (lf 1417261) (lf 123158389456992) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 1466436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108257235077) (lf 3162443) (lf 1071946878650187812) (lf 117108257235077)) (node (lf 62126769446959) (lf 8412426952121298173980) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 9371846811632964010042) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712428351662) (lf 6493992579054663139336) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 103914386186389) (lf 3408255) (lf 130854501072956) (lf 103914386186389)) (node (lf 1368215) (lf 954848890426392604) (lf 1368215) (lf 1368215)) (node (lf 48933972287513) (lf 9372081006510169096264) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023639) (lf 8191093036038052151308) (lf 2023639) (lf 2023639))) (node (node (lf 99517413499013) (lf 1026927928967725100) (lf 9445804944504986124382) (lf 99517413499013)) (node (lf 139100906021045) (lf 9371720700947792756776) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 135799081828364) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881518900173848766) (lf 8707601871202370748430) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335429) (lf 70926621089857) (lf 1062927584633323534) (lf 1335429)) (node (lf 15503581351) (lf 1026927929504596020) (lf 15503581351) (lf 15503581351)) (node (lf 1564735) (lf 900812291967615016) (lf 1564735) (lf 1564735)) (node (lf 108203214755541699262988326) (lf 12013649934) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017453136196747268) (lf 3522857) (lf 738675007189975066) (lf 81000834017453136196747268)) (node (lf 12684992653) (lf 6346436649659320827928) (lf 12684992653) (lf 12684992653)) (node (lf 8486466154191170060422) (lf 8412679162496524402732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 135804584968280) (lf 1958123) (lf 1958123))) (node (node (lf 14429642887) (lf 3391845) (lf 8707709976285125509168) (lf 14429642887)) (node (lf 105564995961000) (lf 7379472334386467536924) (lf 105564995961000) (lf 105564995961000)) (node (lf 15034073292) (lf 954868681635692608) (lf 15034073292) (lf 15034073292)) (node (lf 2023669) (lf 8781496930589865377800) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140077751713934) (lf 878294296783290396) (lf 1044957166320730180) (lf 8191210140077751713934)) (node (lf 12953526425) (lf 9371981903129110954012) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 1035945569556414550) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 1062926485121695756) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 8707908115977032499214) (lf 2483200005)) (node (lf 128104447402149) (lf 1026927930309902400) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325179) (lf 1026913081534218280) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 16577151002) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288457229) (lf 3506487) (lf 1044919782925172762) (lf 3288457229)) (node (lf 11142112670088899641358) (lf 7822284261949826400280) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128106595147913) (lf 1144008871808729132) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 17181335680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12416393353) (lf 3211631) (lf 11811881008) (lf 12416393353)) (node (lf 103916265447573) (lf 9297942725255005323292) (lf 103916265447573) (lf 103916265447573)) (node (lf 134154714497172) (lf 1144019866925006912) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007157) (lf 122054918258696) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 878297595452440606) (lf 130855172161606) (lf 1335331)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 1144039658134306916) (lf 122610245099679) (lf 122610245099679)) (node (lf 14020102025499227553852) (lf 127552744914956) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 8560081965106489327636) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1035944475614822484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500509225) (lf 1112511165563125808) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801155093) (lf 3195205) (lf 7305703376888051138596) (lf 46732801155093)) (node (lf 16040452239) (lf 963853890657894424) (lf 16040452239) (lf 16040452239)) (node (lf 1794243) (lf 864790092018352180) (lf 1794243) (lf 1794243)) (node (lf 110620845065368920025317422) (lf 630578720528236552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286173) (lf 3473785) (lf 103359999148092) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 8412580074508629049372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48934106603593) (lf 8486529204579442917448) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549845) (lf 6936642381429482881036) (lf 16980549845) (lf 16980549845))) (node (node (lf 88255274414894044227608580) (lf 954870334661230632) (lf 1153051255569743960) (lf 88255274414894044227608580)) (node (lf 68723839311901) (lf 1026907583976079390) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 98415418212360) (lf 15504023779) (lf 15504023779)) (node (lf 70927023726655) (lf 6493947546356924235790) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 110512261111943) (lf 3162395) (lf 108861583835156) (lf 110512261111943)) (node (lf 33538393350157) (lf 1035953271707844708) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115943860034904130) (lf 9298023798844391161900) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020816129425608) (lf 135805256138820) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 8781541981979301953572) (lf 7822122132367603810436)) (node (lf 4362477613) (lf 9371657643955939688476) (lf 4362477613) (lf 4362477613)) (node (lf 7449731087) (lf 9150539925943575281722) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 8191093033839028895752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 846763051944411276) (lf 3309953) (lf 8781713131959281877052) (lf 846763051944411276)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 66526426767385) (lf 9150548947436481200212) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950943320) (lf 792710504794947596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8412526040113757855906) (lf 1144021519279570988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557138605) (lf 783718701655769128) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108474425509) (lf 135799081992204) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841393) (lf 792711605648752654) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 8707754993589701623822) (lf 1597575)) (node (lf 26940786647049) (lf 1135014320561684532) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523358271) (lf 8265096200508301541416) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 1071955127135223822) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112161730035853) (lf 3522863) (lf 7305703371390492999706) (lf 112161730035853)) (node (lf 97318390243469) (lf 7822194189957278826520) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 1008900882047959084) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 135805524607064) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 48929945329673) (lf 3359079) (lf 999895880608284720) (lf 48929945329673)) (node (lf 417827) (lf 8412490002516081475612) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 8412679173491640680512) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1044909887320522760) (lf 2007219) (lf 2007219))) (node (node (lf 12953313433) (lf 878307490923020316) (lf 1071984262045827140) (lf 12953313433)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 1026943867859796064) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 108861046964236) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 693635711039127572) (lf 10000343173)) (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 1581121) (lf 9150620980841263448104) (lf 1581121) (lf 1581121)) (node (lf 66527500755017) (lf 12013830180) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 149536802701320) (lf 3506491) (lf 9445624763136495632410) (lf 149536802701320)) (node (lf 12819243183) (lf 7822320290746845429784) (lf 12819243183) (lf 12819243183)) (node (lf 745549) (lf 864786793483468846) (lf 745549) (lf 745549)) (node (lf 1135037413930598604) (lf 1062977067421630568) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 85231410240267290920763402) (lf 3309935) (lf 127555160834096) (lf 85231410240267290920763402)) (node (lf 134702859460773) (lf 7379508363183486566428) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 7896161336625625464904) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 140746616209416) (lf 8121131061) (lf 8121131061))) (node (node (lf 1368227) (lf 954870333990141982) (lf 8781713137456840015942) (lf 1368227)) (node (lf 68723839311931) (lf 9150359766565317345310) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 1144040757645934694) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180221) (lf 8560289126291302236172) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 846758098370002964) (lf 13355835527)) (node (lf 12550791341) (lf 1144030866671910996) (lf 12550791341) (lf 12550791341)) (node (lf 17248559293) (lf 9371756731943835041836) (lf 17248559293) (lf 17248559293)) (node (lf 108807751488355205487591464) (lf 16577429564) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83418980840616371656237074) (lf 3342661) (lf 8781442902787499622436) (lf 83418980840616371656237074)) (node (lf 1450033) (lf 1116976278525575192) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 639585918440816648) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537050976269) (lf 3219847) (lf 1071960072789721148) (lf 33537050976269)) (node (lf 1515671) (lf 8412616103305648078876) (lf 1515671) (lf 1515671)) (node (lf 66526963769431) (lf 1035937872975020104) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 84671790792716) (lf 16443416757) (lf 16443416757))) (node (node (lf 99517413499043) (lf 107213658914856) (lf 130856782774366) (lf 99517413499043)) (node (lf 68723570745373) (lf 7084324435803647606824) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 1112511162878771208) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985967) (lf 6493992582353198022670) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110512261243017) (lf 3490077) (lf 1062930883168370708) (lf 110512261243017)) (node (lf 59927477723173) (lf 1144039662764933220) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681115943859833552900) (lf 8412616112101741101100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129196200) (lf 135805658841156) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230220957885309060) (lf 3490135) (lf 122056797306916) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 7379454319987958022172) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695887) (lf 9150611983537613340730) (lf 1695887) (lf 1695887)) (node (lf 70926084186217) (lf 792708305771692040) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671579287) (lf 878300893584719896) (lf 1153030364848504900) (lf 10671579287)) (node (lf 8120639541) (lf 1008892085954936860) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297449857048) (lf 9298185950421209350228) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141303956283625) (lf 8191147079233580695564) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526040113757855876) (lf 963877534318641198) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472877) (lf 8264979106917989695528) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705812644005) (lf 16577036300) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023808609) (lf 7305757407988951777294) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 90119) (lf 70926889590897) (lf 8707709957593427836942) (lf 90119)) (node (lf 11342766243) (lf 1135014320159031342) (lf 11342766243) (lf 11342766243)) (node (lf 139100905906333) (lf 7822284270745919422504) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099005867797004452) (lf 1062947927746248716) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 900812294652502150) (lf 3227941) (lf 130851816718356) (lf 900812294652502150)) (node (lf 11879686309) (lf 136352529055856) (lf 11879686309) (lf 11879686309)) (node (lf 98531217785703672605851654) (lf 7896161321232462676012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 16577511494) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562903) (lf 3277151) (lf 8781650068370359042084) (lf 10671562903)) (node (lf 106114751783085) (lf 756690506821730332) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972559) (lf 9298276008120105762874) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132323209264) (lf 846751501300236296) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14966579351) (lf 1026927927625547800) (lf 130849266401348) (lf 14966579351)) (node (lf 8120639529) (lf 1026906484464451612) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 9298276022413756923988) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 846753701665669132) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 1152999578523074574) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 1116999922454822970) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8523341871) (lf 8265105207707556298792) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 98416223518740) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911367) (lf 3473717) (lf 846761396904886298) (lf 96217938911367)) (node (lf 103915460010125) (lf 9371720692151699734552) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 1026915280557473836) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016824881924623630630988) (lf 15570722920) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573028832560971784) (lf 3309929) (lf 891809489148756016) (lf 10330573028832560971784)) (node (lf 1466515) (lf 6862972507520915324956) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 9371954901322555981888) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 8560181037701221892104) (lf 2056419) (lf 2056419))) (node (node (lf 15101075613) (lf 1026927927893983260) (lf 13288276038) (lf 15101075613)) (node (lf 105016045559963) (lf 756691606333358110) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 1144037459111051360) (lf 123710025195735) (lf 123710025195735)) (node (lf 9372081034554964132026) (lf 9445624755439914237964) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1105927) (lf 3178761) (lf 738671708655091732) (lf 1105927)) (node (lf 128104447385737) (lf 109964249923656) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806492703664705601584) (lf 9372080988917983051816) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 62129454227497) (lf 891811144321777712) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161191059) (lf 3408193) (lf 129752707727386) (lf 14161191059)) (node (lf 105015240155279) (lf 8265096191712208519192) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695949) (lf 8412724199592309817390) (lf 1695949) (lf 1695949)) (node (lf 1135037413527748780) (lf 1071986465699643500) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 102815008792731) (lf 3359091) (lf 8781650074967428808752) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 8264979100320919928860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 9150539933640156676168) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 9445804897225986129928) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528357437477) (lf 1135014319085289502) (lf 15838576728) (lf 55528357437477)) (node (lf 68723570860077) (lf 7822320294045380313118) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337444088922200) (lf 806225706286743560) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 9445872513900345131196) (lf 9445777877827245113356) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2751668233) (lf 3490065) (lf 9932668948) (lf 2751668233)) (node (lf 128655344124076) (lf 1135024766928781398) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933595545776) (lf 9297996777246626889772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835915977) (lf 135802974158916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108257235091) (lf 3293511) (lf 90165859614756) (lf 117108257235091)) (node (lf 3288719401) (lf 6420178592157042720796) (lf 3288719401) (lf 3288719401)) (node (lf 1679501) (lf 9150449853951027707962) (lf 1679501) (lf 1679501)) (node (lf 1144045712696983726) (lf 81372987424776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537361557) (lf 3539325) (lf 122058407919676) (lf 10537361557)) (node (lf 1564839) (lf 7896161312436369653788) (lf 1564839) (lf 1564839)) (node (lf 66526963769429) (lf 1144024264971518024) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 7305649320498383061004) (lf 2040055) (lf 2040055))) (node (node (lf 99517145063557) (lf 878307491996762156) (lf 130857722298476) (lf 99517145063557)) (node (lf 139101174472891) (lf 774711502401011752) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731139018789) (lf 1112485874379390988) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106334) (lf 90169483231246) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889525313) (lf 9530015758) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 900827139937992756) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808194401632412) (lf 7822320299542938452008) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61029942616163) (lf 806234502782550030) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 221195) (lf 3408169) (lf 9445777882225291624468) (lf 221195)) (node (lf 12684992677) (lf 1144050657881211000) (lf 12684992677) (lf 12684992677)) (node (lf 8486466157489772093634) (lf 9298113870836938735660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 1466456) (lf 1941739) (lf 1941739))) (node (node (lf 14429642899) (lf 3490145) (lf 846773491532791856) (lf 14429642899)) (node (lf 864788446912544936) (lf 6641602571436743295004) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123159128408264) (lf 9371846814931498893376) (lf 123159128408264) (lf 123159128408264)) (node (lf 1007715) (lf 8191201120230085984264) (lf 1007715) (lf 1007715))) (node (node (lf 122606218076303) (lf 1135014318682636312) (lf 15838576708) (lf 122606218076303)) (node (lf 12416622745) (lf 1035913683719208988) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 9150593984532266614870) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523849851) (lf 9395798028) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 141303956119745) (lf 130851414065166) (lf 1409392645)) (node (lf 89464347826477860678565896) (lf 954870336271843392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114341567) (lf 9150593959243499175976) (lf 17114341567) (lf 17114341567)) (node (lf 62129454243941) (lf 135800021352474) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113261375897743) (lf 3408183) (lf 8560136011600552755226) (lf 113261375897743)) (node (lf 8707709976289488437388) (lf 9297996766251510611992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532535098123534344) (lf 9150620983040286703660) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110016824868412175078228012) (lf 15972810803) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268876937) (lf 3244397) (lf 8707755012281399296048) (lf 10268876937)) (node (lf 93091568025198314593337364) (lf 8412499009715336232988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 1035933474928508992) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 1044909887320686600) (lf 1859763) (lf 1859763))) (node (node (lf 123158188507292) (lf 1135014318951071772) (lf 122059079008326) (lf 123158188507292)) (node (lf 16845889723) (lf 7379472335485979164702) (lf 16845889723) (lf 16845889723)) (node (lf 123710025162911) (lf 1035953266137808996) (lf 123710025162911) (lf 123710025162911)) (node (lf 14020102025499227619436) (lf 1071933684510818316) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 792714902841458708) (lf 4765048839)) (node (lf 128105521160329) (lf 963886881576763476) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575601) (lf 9150368781461153497132) (lf 12953575601) (lf 12953575601)) (node (lf 66528037642313) (lf 12013928496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3522881) (lf 9445777885523826507802) (lf 1220629)) (node (lf 16040452263) (lf 9298113859841822457880) (lf 16040452263) (lf 16040452263)) (node (lf 1695939) (lf 8412553066105004310580) (lf 1695939) (lf 1695939)) (node (lf 69826572574767) (lf 6493884492663606050824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981886983952629915) (lf 3408249) (lf 8781713125362212110384) (lf 981886983952629915)) (node (lf 466967) (lf 9150422815860589019164) (lf 466967) (lf 466967)) (node (lf 1108007568553853078) (lf 963880278936961096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 78074720927756) (lf 16712114389) (lf 16712114389))) (node (node (lf 88255274414894044227608610) (lf 878300894658461736) (lf 1062977062656868440) (lf 88255274414894044227608610)) (node (lf 68723839311925) (lf 9371909846634584522782) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821471) (lf 1112492471180820488) (lf 17248821471) (lf 17248821471)) (node (lf 1153060609204256956) (lf 666610814739972110) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 79791760605869319544422404) (lf 3408153) (lf 1071938082557165588) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 1117015865977405536) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728707) (lf 8412580083304722071596) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 2023492) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136316053) (lf 3195211) (lf 108862657576996) (lf 117110136316053)) (node (lf 7583703087) (lf 711654510547943452) (lf 7583703087) (lf 7583703087)) (node (lf 5302181903) (lf 8412670162993851039802) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 6936714436824497684488) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10537312397) (lf 3441023) (lf 140750105870396) (lf 10537312397)) (node (lf 2023591) (lf 9150539909450900865052) (lf 2023591) (lf 2023591)) (node (lf 66526426865689) (lf 8265105231896812109908) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 8560027917512914272268) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 107213927350316) (lf 8781713156148537688168) (lf 125906229502117)) (node (lf 103916399599773) (lf 6862972514117985091624) (lf 103916399599773) (lf 103916399599773)) (node (lf 107598382910851810972958756) (lf 891811141905858572) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9408965512754617893054) (lf 8781388847497343172622) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 70926620958785) (lf 1071934784022282254) (lf 1597573)) (node (lf 15503515783) (lf 1035935128759353396) (lf 15503515783) (lf 15503515783)) (node (lf 4362592315) (lf 9150485872852442087464) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777123) (lf 16577052686) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 94568470126724) (lf 3457325) (lf 90170288537626) (lf 94568470126724)) (node (lf 15906349229) (lf 7084306412609045069848) (lf 15906349229) (lf 15906349229)) (node (lf 8486466157489704943750) (lf 963864885774172204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925347) (lf 127555362160728) (lf 1925347) (lf 1925347))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 891809487940780080) (lf 7895918115861830975622)) (node (lf 105564995944616) (lf 7822194192156302082076) (lf 105564995944616) (lf 105564995944616)) (node (lf 15034073288) (lf 9150539929242110165056) (lf 15034073288) (lf 15034073288)) (node (lf 2056437) (lf 891787497708224520) (lf 2056437) (lf 2056437))) (node (node (lf 10671595673) (lf 878297595318222876) (lf 1071978764487606340) (lf 10671595673)) (node (lf 16711688377) (lf 1116978477548830748) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 9371981935014948159574) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 1071933684510654476) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 1157564759124213952) (lf 8781695092272004923406) (lf 4630683653)) (node (lf 97318121824393) (lf 1035935129564659776) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 9150611973642008690728) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642343) (lf 1112516661644951578) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288457225) (lf 3359035) (lf 1153006175592677402) (lf 3288457225)) (node (lf 11142328850567662002190) (lf 9150449835259330035736) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 15638012041) (lf 9298276000423524368428) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 17181892736) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 828746454143238280) (lf 3244399) (lf 1062946276331159600) (lf 828746454143238280)) (node (lf 101716973625493) (lf 9371729701549977747484) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154714497172) (lf 9298276011418640646208) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389599349) (lf 127552476479496) (lf 8389599349) (lf 8389599349))) (node (node (lf 11208532131) (lf 878300893987373086) (lf 140750776959046) (lf 11208532131)) (node (lf 35738222026805) (lf 8412490003615593103390) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 9298276031209849946212) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020088513050675347516) (lf 129751768203276) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 8707655917696434176020) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 116561319690324) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953559225) (lf 7822230229749414133804) (lf 12953559225) (lf 12953559225)) (node (lf 108807751488355205487820872) (lf 1112519961656279088) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46732801187861) (lf 3227973) (lf 792723700276658212) (lf 46732801187861)) (node (lf 131403384938639) (lf 9150548914451132366872) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 7822320306140008218676) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567638062) (lf 76974940848136) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 15944730714125) (lf 3506553) (lf 12617023548) (lf 15944730714125)) (node (lf 1515699) (lf 864776897878818844) (lf 1515699) (lf 1515699)) (node (lf 66526426882133) (lf 1026930673720262728) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 81373255860236) (lf 16980549813) (lf 16980549813))) (node (node (lf 95119098552483) (lf 1008913530189774888) (lf 1153052355081388120) (lf 95119098552483)) (node (lf 33538661785629) (lf 1116979577060458526) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772459235) (lf 12013600776) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747998) (lf 6936669404126758780942) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 92919001325701) (lf 3195163) (lf 9445624759837960749076) (lf 92919001325701)) (node (lf 59927477755949) (lf 125357412712548) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926090784102505085681668) (lf 9371810775139363586092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117020816129425576) (lf 129754385449028) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957885309074) (lf 3490133) (lf 11006574628) (lf 7822230220957885309074)) (node (lf 62126769446957) (lf 6346436651858344083484) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695943) (lf 9298113878533520130106) (lf 1695943) (lf 1695943)) (node (lf 70926084202601) (lf 8560027915313891016712) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1302559) (lf 878287699444989976) (lf 108857557303364) (lf 1302559)) (node (lf 4362543157) (lf 9150548916650155622428) (lf 4362543157) (lf 4362543157)) (node (lf 103972048137830297584173128) (lf 9150593983432754987092) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943288) (lf 7305703363693911605260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8412490009117514285188) (lf 878300895061114926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557138589) (lf 810740299420041256) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 9395658764) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841377) (lf 96766553096206) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335443) (lf 141304359002337) (lf 9445624756539425865742) (lf 1335443)) (node (lf 57727649128485) (lf 1144021519816441908) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228341807) (lf 8412670153098246389800) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 1112519959374577678) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828892453707908) (lf 3309873) (lf 96767358402586) (lf 918828892453707908)) (node (lf 130304007577765) (lf 7895981166252251250712) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 130853897093208) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10330428896601853558792) (lf 3408231) (lf 1044931877553078320) (lf 10330428896601853558792)) (node (lf 417811) (lf 774704905331245084) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 9371909865326282195008) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 1071931485487398920) (lf 2056439) (lf 2056439))) (node (node (lf 15100797081) (lf 900827138327379996) (lf 1153049056546455620) (lf 15100797081)) (node (lf 1531963) (lf 9372062967922403770396) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 9298185957018279116896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 8191246158425383026700) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 693635712381304852) (lf 11074084997)) (node (lf 97318121808009) (lf 1144021520621748288) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862567473) (lf 1116985074618597416) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500754985) (lf 16577232932) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3522875) (lf 10335485978) (lf 1204243)) (node (lf 11879702671) (lf 8412616101106624823320) (lf 11879702671) (lf 11879702671)) (node (lf 876621) (lf 7822320302841473335342) (lf 876621) (lf 876621)) (node (lf 1135037413930598572) (lf 1071984266676387944) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 85232590831888008332066826) (lf 3441009) (lf 129754184122416) (lf 85232590831888008332066826)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721031) (lf 8265096218100487585864) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 8560289124092278980616) (lf 8389566565) (lf 8389566565))) (node (node (lf 1859747) (lf 1026927928028200990) (lf 9445795924111591833670) (lf 1859747)) (node (lf 33539064504365) (lf 9297933719155262193694) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 1135043453861691504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719037) (lf 8707863078881247084556) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 103364025614356) (lf 13355901063)) (node (lf 15772016813) (lf 1026938375871692886) (lf 15772016813) (lf 15772016813)) (node (lf 12953526449) (lf 7084387488397454164012) (lf 12953526449) (lf 12953526449)) (node (lf 108807751488355205353373736) (lf 1112516663926652988) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980840614172431630340) (lf 3162439) (lf 846766894463025188) (lf 83418980840614172431630340)) (node (lf 26941189365801) (lf 9298275989428408090648) (lf 26941189365801) (lf 26941189365801)) (node (lf 7315497029) (lf 1026919678603984948) (lf 7315497029) (lf 7315497029)) (node (lf 140203773485231) (lf 78074452492296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478020865789331144716) (lf 3375485) (lf 108864268189756) (lf 10478020865789331144716)) (node (lf 2023609) (lf 8486403079600620503068) (lf 2023609) (lf 2023609)) (node (lf 53332287348761) (lf 9150620998433449492552) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 9445426597056309575692) (lf 991351) (lf 991351))) (node (node (lf 125906229436579) (lf 1116999921246863400) (lf 140752387571806) (lf 125906229436579)) (node (lf 95507501207548606221221916) (lf 7379472340983537303592) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8634112179769926238370) (lf 1044933528968298504) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887647) (lf 6936714440123032567822) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 756688309476966532) (lf 3522845) (lf 1071938082557329428) (lf 756688309476966532)) (node (lf 59926403915789) (lf 126456924340326) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 900814490990870572) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 140754065293380) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080579607) (lf 3211609) (lf 127554355527716) (lf 2080579607)) (node (lf 7583703081) (lf 7822176177757792567324) (lf 7583703081) (lf 7583703081)) (node (lf 14966972615) (lf 1035930176393625658) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695729) (lf 96766150443016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579279) (lf 878304192119652376) (lf 720964) (lf 10671579279)) (node (lf 4362543145) (lf 9150593952646429409308) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 9371972926716181774420) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 8707655913298387664908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 139101174472861) (lf 8486340035802906968104) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079461) (lf 1112511163147206668) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808577) (lf 846754801177296910) (lf 70927023808577) (lf 70927023808577)))))))
set_option maxRecDepth 524288 in
private def p37534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dce38c87270f994dc63ef86eaa6df1d2c3e6536d80860a4404f536b88e21cca9b4c69509b54d9e14892aea6cb06e40f9536389ce02629aec16926ba02629b0c01b26894d7e0288518a6bb132c0a6535b8ba214529acc01101314d5e1489292a6ab172c28a48c1927623029a9c27704ea3e8a42cc8c310b14d4616a80aca69f1a54135802309b54d3600880aaa6970b549a4c695255d4d1e02880aaa68b1a541354bb98eda1da42dc4baf975e12245dc510b8bc6179c885534386c61cbc3125341924e11e299fc83f11b54cf616580aca67706e415753398316060c7ec5337837209aa3dfc7df0b7d1eee3dd87bf0e654cd614781b903ed4cce14d830ca66305c407a446388a6118c1b9532f89924cb619383250049486690c86ac913f242444f449588da483c1b98493092a081c27f80250a4a152a995c18503120dca994c20323e524c6271802f012a486435545c1921224c22dec5c109a216f2993c10f0a954b3e3b48435259d1fae3b487eaa64b0e6c12b53238f1e1d843fa86cf0fb14c8619080e9071e0d1298fc5d110754c761ae835903294c6e21784668f0f1d9c3c3531987ea03ca93cc76724f14c5e7fb931581663bfa977c0b31e051e2e3b3878a92d34bbc4b4492d92ba24b2923c767248d4c4e1ce924687470c6c09d83a2a6230c6c1d1530f92d625a2986c58102f204fa985c85d11ab257446a5309827e21d442752798ce649e2983c85911862372467c8cf11a2259a452c95311494c1606a832e916f25ac45b5303841a189a81ec8c708813f3e834903d02f23f3a980c5f30e654bfe06a906aa5fb4b7c19752c98ece0e6c9644947928e0cba97dc7670cde1e1297cc76725914bde39487c8a5eb10e437448f98ebe1cec909877b25de23e2455c757068d210e42188aa865f0c6419752f38ed21e5c3f348f592c623d2978c32107f20e2c3ab8344a5df25ac4a652e5870e1d7c97248939286224a976c8c912a3254c4a852eb8ea61f22974c0a324fd049609292e79082255a1a4c32106914b96116877b25c7224c4a18954a5c30c841c58344a5bf228c4a752dd8e4e1f1296dc7570f914b6642188cea5af175430052cba5960492438c95310e14b563b3874d25a20d6c3c252d38ece1d441c88784928f4b4c0914845908a251c38952d3914621ba968c5d50c4d228e4b188a2a59f1e8c3f548ad908a22b41aa52cd919222464a98890923b25ac48e52cb90e2254c46452c98e961e124a0c94312814b1e3958372a58b1e5c39952c38eb60d1a960c8c508814afe3b484390fd61fb439592bd858a0dca95dc2a30f9121ce08b83729083210443952b986461da43d1873286870c841a1434786420d1a95bc79307430c6c1d052b592d623e2959c7970fd14ac634792af83720992956c86d01b54aae0db821890db23643e7c93b10d90d0619083408f971f3c38b87caa5531d9c3a68ad6a5471d9c95152a78eaa1f32613c767184d182e3b582110bba1892302c6050e32182a952c52d1fa14a8e1cd874f0f114a866938da7102a36aa94fc35906ce095294ecd311b7e1fe46e0529b818a053294cc7590c014a5e413842f0fd54a561cc8256a527010c90b5291826e4a3e0b7928d80820262945c46108a20dca944d2670bc6249e46d8659107f20fc4935287855613a4021809aa50b24bc46bc94b11ad4a0e1b38466a5030e5c3c548ff91aa257447f527f857249f61aa889b12a622c2249c46d092549ee3b3927987361e2a56ccad906d21fb229dc393073206c2299c5330e3614ea93bc7170e5214c293ac29d013530be1cc8327020a483a56cc7690a961ca43f34259841a18a2129c25306b6096256bc39b0f112b1e5638acd15ae154c56c4c29873a1e2a613c39d0f1130765698c29185e154c6114ad395a6309c2ab8c1c95a715742b38c1a958f49cc5698557158d49ce2ae8567158949c62e685c0a4df08542ea8624a4db1d343c145b7822616dc21d854b0e521faa935c399241d49a616086e8a4cf11a426f85e3005a11e2932c4df0bc61aaa931c4690bd211e2930c46909be17a401c8478a4bf1a2426d525d825e03ca92dc4e50a29496646d888b9212222a92bc5850e650e9e1d381810295495634486c0a4a70a9490b525189ee144a927c4fd0a2549360d28516a497005491d524989f61ba2923c74b0f0d491600a92438532485a920c039043e179c0e8523f89fa48e291ec12f010148ee1459216a4730afc05652378036005491ac24d010548ce0bf80aaa4630e64128522f89ce144a46fc95b11bd48b600d8015010548ae37a86aaa4530d54450896b115946b624f91aca44f08fc0415225848e020a911c4e5244313ec289521188761e5c908521f853e1b0242dc95b10b54876096837290eb256c43a521b90ee257442e52199262242442b521789ce026a443c8531296221a28cc4fd0159145e28b84c70a3148561a783510889243e488890ea42714742a052118ed216cc40f87eaa41f1dac1068372a41b10d43d183b281631424058520b83b607ac01252098ed21b84903c2150c5548169028dbb0c8e30f2902c62f0c6a30fa901c62f0c66358a900c20d0c4947fe106866b0912189a8fec62f0ba617b28fdc3770632072c1e5832ca3f3042c2a551f7849608e41b951f586ee0edc22151f38ba6184a0ebc1d703c600923bac75f0ee92aa61bb83811551) (ReplayFast.packedGroup 6 0xa7c9aa545582fe02baa29c83b107251463cb87eea89f10d43d187eea60317e4980544d8baa1892a25c4c72893134c3605447a65602ac0578059058e0dcaa22c0ab00b20dcaa21c51f0a954d5601f823f06224f0c18b82c526aa487609a921ca8831214a1f8476a877179c24e943aa87f237c469543d8bce12ac23c543b88f2184446988df090d50e62fd86c0a86f10c49cb54358b3e241c47254338eaa1f22423c8df108d50c6021829d012d50be02b8080a85b1f7c2dc542b8f4a0eca088c10d02220092a14c0c1027d509e3ac8608a84b006404054238e5a1822a10c28b03f9123e30c848ea83f179432c541d80ae0092a0cc0432831506e9e0807ea8330a4404b54178516025aa0ac2c1062917d60dd85f4a8270b04375541188ca06c2a07c16725355036394854ca8170af41b95409849a0c52a03c1b7004950162328314a80722fc4b9530d82ce4c32a00c01504c94ffe2ea8602a7fb04b411b53e1808a4f829fdc28703ed4fe649e86d4a7ef03040a153f58c22121a9f9c48727e31b549f7c93d11cd4fa601f93e8a7db08fc18b53e9847e01fa9e3c44f278d4e76097939ca76f160456c53ab857e0c529bec43726e30aec1b95355a78e01fa30bc12902620dca2fac5f50c2e177a9a0c2cb26771424057532989a60992986c0c501e94c260048144a513186c10c52738d2a4d1499d8266a4e318642494237846e09241b952138a060174055520380ae11b49ec51f588d24d028f9c4f926f924c6045893095b300bc98448f98aae23e24bac4ab251125ae14393e892c713ec9ad49618a0a4d524aec50526e11efe28287be8fcb14143f2495b811e4c324a9c7632651252e27c927092871da456c493b8ae649ca499c76323e518563b186148c271d8c309447788d211da23dc46908f511f6234847c88eb11a423a447988d211e22a0c7650a8124663b292128ef31d7c3bc47778ebe1dda3bdc75f0ef5150e3b285428fb71d843ed47d78ec21f5a3ecc7610fb105160478144827b023c09e4143811e050a0a0c08f0281120e2358482890f11ac24349178c62480a09fc08f027d0cb618c832c86630c6419840a5811a0292242c46b0909244620b91f4812b022c04a48d18a124eaa45fc8d1117d2276468889c912b234444a487f91a221fa457c953115d230e4a9891690c3230c43048ed92ba23b2442c95d110923f648888fc91ef244447b48eb922223aa43ec91110f9219e4888866922b250c48c48979286225a389c9630e2524264b189609207258c48a48b992c622e243dc96310f522664b58898910325ac4404901921225d2479c93b1201238e4a588e29167256c459400f92b6003a478c95b126523be4ad8902898b23c426248ed91de131245ac8f3098922ce47684c486ab22d41aa48b191660d52457c8b106a920f64578354801f20f4007534388d212ac2f1802d264f137c9db53138ece4c4a991c42726454c0e3b59302a5f7149499352b38ed24aca96ac39b25f5198633092d4a5a31dac96852978ed24a5a2dbc7690b6d49b63b3926ca5031d9c9404ad78ece2b5a937c76b24dd09663b58258a4cf12ac933449788da125a247c46d091d1f9e3b487e695530e0c55447ef8ed21fba3f4c7690fd114a623785288f131d9c3c447858ece1e123c1c7670f051fb63b487ec819b0c9c066434586420d12313c76b0c4d481e3b592068c571dac31546238ed6188a8fdc74723f548063b592008c4b1dac31246298ed618a2248c46d0921177e23885dea3ff1db48ff51f98eda47e22a4c76d0a9115463b685508a971db42a5454f8eda153a16bc50905ad1c963929342a7d713f49a352b185264ac2954c66f25514fa615f817f015e134c95753e780ba140c91c46d78dae168449c89079276241a984c08b02ae03049848094a7cb0a1c95753e38ee6197a9f0c37302620cdc079484991aa21229efc1f30eb64b829eec50109b54f6e3e98dc0a7b300fc9ebc1b900494f561248237030205f41b953d3826a092403f53d185860dca49ec90912794f3e14382bf0372098c95784d30d320ecc05753cd8fa61b5a9e5c1c301b14f2628482cb0dd14cf6284933ca77704bc9dd53c788be4f029e2c04503ed4f0602993c0a787113c1648314a78301541b953bba77603d29dfc6830dad4ef63088656a777006403f53b9851602729dbc479276b4a1435553b380760262426c8c3109902261268087810e004404441fd8d2a0b0413241f583fa00540fa42d780b60b5c05653b187160e5407953af8a42163a9d6c24f06e54dbe41b936f107121de4ae8876a7570b549c253a98cfe19f42ea862a90a3257442853a79cb639741b9520d86464832770c0b91dc14e967d9815b21854e8e3d087ea988f311461887fd188d4e861688372a73f01449cec03d00fd0ece191843307654e6e00d851898531d9c614539989ce14529cbc32307654e5616a93938d2a09929c8c7ad20614e3e148938d837209a29c5c5bd271316142a6c76d0a9924864a98920a70f06bc0d6839508cd252600893808e27252438953858d2a1baa9c1c01b03ed4e0600d81f2a6ff054c00c80aaa69f0b549a7537d8fbe132c26687bf26e21b940c3821508c521a6424895d10d121ae4a5886a921b2544486537b837207e29bcc46306e61e0441d53778b12053a3dfc5cf0f7d1f963f285bea6eb00fc09a82430111)) (q (ReplayFast.packedGroup 6 0x152c5634b13836e135401f805500490f5e1e883d7078a3332587cc5307762c3c1db8b128777314c1dd83c118a9304eac78c170c6e304aadac29f2a0d317e63f8c7d0c863202629cb1118a60f3462f55b3a1ca3dfa62bd5b3191e1d0c62b55b38e921d0462d557faafe3ddaad8d5b118ea316c1db8c66ab6356c462f83c318a956c61de83cf18a535266a28d490d4631e22a0c5950a8156be90686eaab5b040c47c558b81de562a8bdc4a9094645ea358c48123510426084810500491aa635484bf0d6156ae9e08024ab530b3c1698372ab4f18041498606a7b313549ec55a5843e0cac0ea52e786f6035407f92e6a4c7498cad1d3070129568623c9259a4b20752acfc10f00495676a86951f0361562e3ae8346a22b562c7b950d1850209fc86850e5a1ca445413d90daa1cb09d413890e4ab3709bc7b84f6f9ede17a47e15599886e10cc9a255978f1e54743d9890912d9078e0f18250ab03013427780a496832e2c5a083c316913046ac08c109ec709e413982771ec5533639e94ccab2b1d0c1ed832f0f72210c4b355938c7e2e3aac8c8b712bd563e328863b1abd30f631c864f0ca630f2ac6c76b0ed21b92ac5c27d1ec1562602f8492ab0f01140795585818603ca6c7c5e30bca38e2563cac71276157e6c7855f0ab235da6c7cd750ad2363a49dc56f127615946b755838cc64b42a6fc04501ee03d419094deab035604ac186530c8a30daac1d581187e19346d955818c9e19543248c3498233044ac08d570c96358aac0c6470ca23562608cc15182e190c608557f9efa14fc7bc557d89f6143aaa5c16b2a9555ee0bb85baaaf309a41328431059e0dcaabbc057092155d6026848687630eb41d887e8a46302040418209246155ce01d9252aae31f4c2d0556f89f21452ab6c39904a948662719219012955ae15f8459062555a60c68187046d559e29f9565809a1212ab1c19f0a2d55862c481830b75557e3478268aabb139c947555b8b9a145aaacc84f0129555e3e98b82aaab04bc01e844f08b2117ca4693c1018651629a3c17f268d554e27e9232aaa30a5404e554f86b604daaa6c17f27d5552e26684cb07520544aa4c01f04d1551e0258484aa8b00b4254945caa8713f4a5b5541818a54fe1d4815095af014499e46c78ce62b5a35fc6bf099a1b1aa9ec2150c4954ee3cb95398b5a4a5aa9bc025265a083c1b952cda59a1122a9ac7990f36136aa99c4270fb154c63188932aa5f004400d81faaa5b0b64a95c189015d54a625a80570555549e41c88370e962b5aa92c69527c9548e3cb881f0f89548639e877aaa3f10a49cb545f80ba517aa8ec78f0fb1546e3a08381079e4c12973c73b0ade048c9738778aa331d5c3ce939706b210c49588342aa2f106c2225515880a4c82a79c73b0ade1ffca798778aa27159c3bc551181fe15bca87c0d5024554360a383b2aa17106ca84c80b07061de49768444aa0f1a2436155058f2e1faaa81c4e50a1d4f3e28284da8cb3196441f88e692d725ac9e755018f3a09a2a7fc43b0fdd53f6459892b0d5949d60219274a9f71a2435e54f99126229aa63d4c7253553d611394f50bd953de26c86c0a9eb240c44754f3a5da110aa16c505285953c60b38183253553be3b38676a9db141c0c580aaa9d70ac405754e9823a036aa73c465062d539649686aaa9c705540d952418072179c920925908f14c9e23485e30dfe4c9a931c4df24c5538634486eaa99f1d6ca67547b8d2a51eaa6fc0c306e553763ce9396a97709cc34188b52975536e92c81d0a9af0a2ca6b4191832202aaa6cc01901f1535e15f809b015a1334a6ac01b04c922d62e088b4a9a700e42f4847ca9a3238c26254cf83de0d0aa66c37d0eed52f601d94bca997137c23b54c98f4610d43f454c788660542a62c9090f61530e47988e4a8c321dca3054c18a7e353aa5fc8e310f152f6145809aa97717a491554b98226153a915c683245552de0289238a96b11dc47f8578a75b08ec9d653d181564f4405654b3871e0d12a48d491012952c60dc829303ed4e8616693a0a7a310dc9e854af8a4a15329fac1df004904fe2c0813ea7974f2c00748fb89da4fd22a0c51d0a8214bc47a88faa95b04cc9e054ab803607e2a54c8ad111a08b29eec46d27b9529e01f8080a94b01841b954a38d061b3435553fb83724fea2efc1bf0bbd49c61328269041210c416d42ab8a0249c204fc4e90556010c04f53dd8d124f72a50c4e9054a0272a4fc7cf10a952764358878a8e31d44a38549b82f22b62a49c53f292535363088d4ca9330e4c128549781e61d7407a54958316141c9a3549389da18442415491a60e11e29edc77327b5523e062948d81e603d43ae834286931d6c1a4548b8182055c4ad548983e607dc2ff8344a90f007c05f81f30652037aa42c2b10c1a1ba2a41c83f0cbd520629f8484a8ff0a34360547d8c922c22a3dc2d504d551e64768904a8ef1894396854aa87713b4a1d54758ee6206aa39c58d07620542a38c3910f0d4f1600f81f681fb4f141a240f781fa004c07b546f8d1e0a34132546d8b161ccaa35d34105960b5c0c48185265651a68fb845f0629519e48f89030bd951960bf940ea853055ca14521f8d12487aa31c4e900760a6404d5461920a167aa2fc503015951762968476a8b71274a2b53518a124d42a2cc23700fd515e2f38478a6ab) (q (ReplayFast.packedGroup 6 0x233a1ebc4eb2be50eee1eb83baa9371604a4d551186f65442a85c7372a1550ee01c943aa46b12dc91a567389be5aa296fc37d25bd4d6e273935aacd71cfcb39563f8b9e58faab3c8072cd545ee2779566a1a312b48bd4c3d84f24342609cc3d182524ee08c893aaa271ceca89545b8072516aa1ec02b287950e614f9438a69f14249a756a785265a9ab70c4b7246d59ee2a9967a926718bc499566786fa599aabac4ef2ae9593e211964eac031cf4b00450f89f2143aaf5c28f2bd55b7e273809ca9a7137ca69551987da5462a90c37d2a4154b6284952c92a718d44a953b589be4ed423c566587f25992a00c68f28015b7641493128bbf1a5c2ef558b871e562aa8ac7572a2917d634885f4a5f71db497d52d58e9a4b52b6dc4d30d855b6615d82bd24395b5e22c831681fb03f40fa56d58932145ab69c49d11f55b4602b84b3244d5b2625896c8ad9f13e492d56cd89f2173492d56cb89ee12cc28956c989ee535ab63c42b05b55b1634786c2a893535c14f9448ad87091c04356c189ee12cca6b56bf875255240a5417d818a0e9c22c81672a820ea414484d92d0e09a4204826702fa006c00a83352a6d5af63ad8600ad770b0418956b9807a04bc98652f5a5ea1b92b2fc03f2cbd596e25b8089049a596c28b56b78baa199490056b5818a054494d8433007a04bcb069458ac0f0114b0356b389861aba1d3c16b074d4ff6b59808127fa020ab59c05500a6487411b8086ad630f9c1f981aaad5b060cb5656af85120e9415e8262ad5b16240b5814c90f350a4296887911ae57b291ec03d24795aae09793e8a44f00fc91356a98a5a534a912c03f24495a9e01f824703725a962fd81f6ad470e743c356a18c2247d29ddc03d27755a7e27b8490ad3b053426880aaad3705fc15f9402ad3303940125697908a257c3d9536b88de4daab4ac74f0f055a4e34a92688d271ba4373843b0d265a462d987eaa9e31624a78542b829250aaa6dd4db08f14ee627393b8ad1f067c040568d894a23eab45c6830de21aaa288c4f90a215a26159921aa80713f405744ff89fe141431146ed88461e541d094030fb11b9e37684d30dcd4b7eb3392df29994d369b184fd26995a1e062814aad0b059c094817d2c39501e2368061280d52062759480ad07057478646e38fda4b3c217840e8dbf1b7c37184daaa4b0b04a9256818f261ecab3fc73f0f261a7c3d8567d8e8e0cbab3dc595024d59e63ae80ef296524ce10286cd126559de39c864b2ceb0e1c3bb567387b2072c196501587124052b38c7370ef159be0898194a59703fc1c092cb2a2d59b608081228d8f1d3c363566b8e6e19443bb56698e860cba467c3830e6e0ef43c98445119e1ec2b33c73d065959961c596638eae0d0ab30c82b072e491ab2fc23f03ed59763a58782acb706a418b565988721fb23edc78f0fb5595e33386e4acab1074a845653910e074a81fc15b02ba40faa84c7372a11594621c9504ac9f1e543ed564d871a1d6c0f48346ac931d44b2452cd86fe4b34113564b87220d12b24c3910f1123061c88751068521564608854ac8f1f04361564589c60252b21c46d08de570a412c397104a4c6ab20c17f02d24d7404c8019098e02aab1fc7e3031a16fab1ecc2924f6021a485c8611215486e0bc895b24365602b1dd279185201fab1cc03f0666090c0f95637807658228add15b04ea3e52b1ac37327420e941315633a41a16f2aa0c16d2a811bbe3779344ac63010c153809aac5f140c02e9213092205dc29e859e8a231734288562d871e0d02b15c057010558a61d68262ac4f013447d5625899a09a2b11c4d700495886165945eac3f09ec04a532985164ca2b0ec0c5281e162cb0dd4970a6203d29c1c0112705586600d860b0925585e27695e8a7e313b49f895e8ac2b00fc9fd523b807648eab09c4f70966015c24956118baa188a434c06f10d20362423c84700dd1bbe96786eeac1f00ec90b560d819205f40a6560b871a0d02b04c173012d581e19d81f2ac0b17fc2fb87328daf02ac056817705621b5ab01c19b242553de26594f6ac030df419855ff89ee12e2afec38f01de04da30ac5d30c2957ee1fe87caabf30ea413354d789ca144aa00c29327194ca615f94010136004400a93290159500615f84c7099a5004a6b55f789d20ab404e55f3894657caafac4e724e957ce025853f286a1212af8c295242d57be0bb94eaabdb13840198476aaf714f4abd55eb83720ea413455e98096121a25dc4c1097609fc35555e78372098aaf2c0ab0362016402d8462abc7147caf0c1130a95577e26585108a1f13942e5850eabbb062c909550f91ae11d222ac455047a0c5a1a7c37b2a1d049e08189188243049c1a78120abb7139c9d954a580be5292aecc7d30da5575e3b984a71a8d57562768484aba7007c00a80f8aba3089cae7d2e30ef557360dc81faab974dec15755c9a9f20cc2ae3c64b25c9571602e85030921123e280848eab87042c2a654ab802252aaae0c01f03f156fea55807ea9b300f4a6c807eab7b13f428a556589de5592addc71d0e2a4cac9f555b98a7e126c69e55b789fa02aaac7c3050a31041608280cca02b15bc39d8778999b1d543e24c558b66314e21d87ec915f22bc7f08feb0bc63fb2457c8af0bce17a481a48afa02a179480940ed8ebe0e2407f88ae81cf03b40738024982f) (ReplayFast.packedGroup 6 0x138434d88af08f2237442c884d2056174404a81550366046401984e11fce3b7c11097709b975494be2803309c2372c2f1847911b620fc2e08de504da178cbe28465062e086cb9257ab820e06bab92d02f0ba24de634186f10cbe1a9c3b787a910753f6e27c81870a2a06c4265810b0b753796a928de51b953bbe3408683201257ac7ed4de59dbe40bc6f1c6830de24d0a6e5c23920551eee14d97248beb581c80442398472151625b97c084735eac2fa84652f8608e46f1826d04fe0a046e58dc91dde1744be08313062e0af4339866b0ce247dc41c883b0bbe1e5c3dd87ef0a8a13e42c281870b75378ebe297c10472119401984e11de617a493088db11a623742e0885b11be216404a81550ba206cc0d7937902ee041caba95810562528c18a8de31bca19cc8fb843b10714de62588f24847311949bc82392f8b1264be042398ba2119401984e12f8a3bcc93088d311ba216c46f88592aea02543068155036606bc0bb81072b020ac4a0286e7043608e412587690fc2536c1b981b506464d12be2d6ef1e495f0e2fa8edeae035c040a957c18ba2145abdfc4b52c555ef690e941aaf770a6c18b57b9850e4fb2bdbd43f29955ed61448312af6719fc33e85d50c115ec630b94deaee35dc4a6d57ab88ca5eaab77c5010c325a4ab2bcfe529023fa22fac5d10a2e12c405985f520354de613696ba8beb02cc2fa90208fbb1834b4945f5a6f211942e8851709f6258c26696570fc21f743ef958d099602cc24c803309c25ec4a65926108f214ac9528fe70bc238542fa8241062a5e4c16287810efa185c1b987330362044cb7757b191a6237cbb99028acaf595c41c5379816611949bc826d04fe0c5c1208fe6a6f3174428b849908ca4de49308fe72f570904bd557af842654dabd6c4cf099214529bcc5d10a2e12c480d85d108ca00cc27088dd10b202540aa81b30232213428b8499009601bc10d83152f5a3f9c2f4902f0ba2119401984e111ba216404a8155035e10dc0d981070a2e126434197751c2a385c3d482bb26f15eb623297ab850e0c5a9b8ce151c2e4dc2bd4c05d09215e9e796849b1e4905b619d816c9d0f4dfc74354878026521aaacc1572f2e5562bd2d1cf0bce43e2bd1c6830de24992b74c4e10066178cb7457a189c200cc378849d2d415e7e275970a837711c40dd8024af3b0854314579b92d21f622c1c5832d2d5e6634c8264af2b05fcbca4e538fa21692716c38b06e538867298e2d276e3882b4ec8d524c10a9e02182a6ac835a74b20579789e25c2aa2ec03728b9031e0638530af2b57ac1d4816b09b2053abc9c6e10ced5e4608e94b4ad3b0044009817f02d25a72bc7c0ab003203cc1c581aaaf1b0cdc07b578b85aa5beab04d13d225218448a042a7854e5822bc4d70b11a55e1e3b687690b795e162818493242618740c481852f074eb490e8086af0309ac13282af07c60fbc0d9577f90424acabbec53f149d5dee209825d08195c1601f81352e095de61048250aeef10ac233577589be11e494286aeaee7012ca405771801601babb7c39f02855db634184ed11655dae34184ed11d95da614a920caecf100c07b57658afe16fabb1c6830d59519e2e994670c255d860dc828f066607eaba3c6830dea5d5a8fac4ed23e94fe60999746a3eb18442f186f50d06137c23c93b523ea236c16f93f8aebf236c2e086a8a9b717a4a6d575d85e247d2badc72d0c015d660648024a5c74b8c3bb5757807217a413993b4aeab0c8419281f8a96b00dc29694b4a8af00e4a2b575386420c9438e872f0c0207e2ba8c03d0256030c07a574f8186561aba6c24304660dcaba5c00b29015d260838372ae8f0cdcac356078372581aba2c43308195d0e46f88faae83009406193a0ac0f0a3cb03573f851e4d2ab9ec7d1277d5cee34193b4917300fc12188b8ae3f0a3cae6537f8a065c7a0c7c507031e4dfab9cd2fb004953f634186f529f95cde00680e0a97711a4a5d48b9866e07ca41ed311117220f20b6c0c502da561ab85c08f2e155cd61d4840eae6717a413986aaae634eb40435203a5f6480ab97c2d528bd5cb6028803f26595cae028805d09714fd60f893f4a78b004c9e2572986420c940fd5727a40e12c4312419180b20642b92c33b02e25c6622c8412a88f0114a2381f52a5e07ec118823d2e320c94a22544786420cdca23836d2e47016c9e8572180ba484c0c293d0ae3f1dac3b6805d092d5c760bf814eae3745b40ad90c8a60f05742968095260e11dab8cc2c7031202a2b8bd1f90e624872b8ac4592e2711948b757119c5214b4747570f825e4e7aa3fc68f28fd5c363b58496adb7131cb6d570b8b0222cab84c04b2da55bd611e96f4ae0f0c84191841090ab0c9c191815087bf025442a83de9b2f1f4c29f8d9696332b9458c859b16495c16121807eae071844b0b57018b1a51b2b7fc051247950de134943704c95afe34796beab9b011419d95ccadfb1394911867124a95bee283818b015d5be630893f0adef005c01181f2adeb0ccc0fa56f38eb60d0ab78c7170e4e181aa22d32b28895bbe0868528addb1db40898372a9df1daca7756eb87ce09a29e6c4f127995ba624e8478adcf1f4c65a56e58c221bdc3e98dbcadc71d4c30356a989fa587625b94d6a9b700e4a6d55f382ce5872ad2c0352b4953ce1c194f28dc74bcc37148cf9016)))) (q (q (ReplayFast.packedGroup 6 0x3cf4865812f007a0924a474e5b847219e46f295410066138488684bb272211e446e8859012a055446d85c101665bbcbdd86fd0d561aa434087ad09f656347868e5b2aa95eee22f844f02aa3cdc097803d291a006419380c300fe555490783092e4b1da437356ef847219e46f2954100661384886939108f2236c41f85c10d361814b7786fd0d525054694821b2e37202c32f56ef847219e46f2954100661384886939108f2237442c809502aa236c44580b321fe505410d81d529b60ca40da8f37025e00f40d981ab01e6173406180c52b320652aa0c03309c2443425d939108f2502c637c8db0b8231baa05c03309c211e446d85c126e2478c983c6fd0d521eb48b644bba21a138422c84bb260e3cc4882530789764e44886869b0c0a4c1c801c6fd20054c1e270845921fe3cc614482c103fa0c340da9306897700cc270910d272211e446d85c1016612ec637d1e52f4647aa25dc03309c211e446988ef11b617040b884590d3618149b8910323c61bf435586a90976130c79881b30356170c2e6817723ba0a242d087f918dd3cc60978c291e620a243b98ca8a72317a49bcc5e321fd443613f828121c209fc136869b0c0a11640b88fdf012643fcb5d9037970e1bf4378910c9fbf178c707c27f21fd05f6aa084d502f9379633c869b0c0a08e401988af1c1e1164b92900320621a6c4578de51fbd400e1448ca69c1f00cc270869b0cf222bc23c88db0b8208e4707900320621bf481550038d523fa67f4939122dd3fa63d690009fbf1bf49b890369c1f09fc1408fde8cf3383c33c826d2cb63fa413f96569fd309b4b2d82411b960a047f446ad86420c8c20446799c1e08e480186ad26fa00cc270824d096e596c28b8087025a04bc09a81a9281219e446e8859012a3f8c144916e9fc7057484446ad80663f8c35696570bd24dc49bc46ad9fc600cc270824d096e596c28b8087033e0694096812f026a06a4a0482b10cf2236c46e85c1127a216404a86ad277e0a24b8d825d029d4efe26884cb0a251ab6379868309ea4efc68587f90d5919e601984e108f2532c2f0971129de19e410a940a9fc71a6c01984e1257a3f8cbe292610166234c46e88df10b20254b7797bb1e195bbe0ad8eeb1e5a53c479a96ef22f63c92be2c69b257a595e0598ef29fc71a6c95e97bb1fc54af627d824d096e145c0439221025a04d40d484cd2812563495e871d0f0e5eca9f0c2892e694c1e10d94daa007383c11c930720064df60598f3ca60f09046e58e0f04721a6c01984e12a4a400c98387cb26f23fa434186f30f5a3bdc6b286ad016612c44958f2d1dd63c9446f94f122f63cd29bcc0b31e754c1e1208dcb1fc5400e143965a9fe303149f04fef899a14527f1cfe31fd302cc7864fe381663b9c7968ed9806613849834e11850e09a2707c23920063f8c136827f0502596c7f88e0f1c223f7c22c8de506260c5c7f782b1057a47dc37986831fb63fa43f687d3279a359c49b84b111c63b627edc5cd1fb53f8e801823926fa4de276cced91fc6012cb2b537980663f9c8189379205d4df69be824d096e022428b81a928294df6801823926fa4004bddc4591bc94df627d93911dbe00ccb7796930c1a3f9c2f492612eea234c26088df2bd2406a801c2411b96400c1409000a007400c76f84b726fa5e860978088aec717a4baf9260ad0b1eb40ae9218a6fb093401984e120424a94a6588dd10b202546e59684a00709046e5803309c2400cb42809510a6235c9be9020ae771bccbb15685a00205747e8537d80664a94a655003a04209046e5937d20013ff67fe977320054df601984e126fa234c46e88df10b202540aa815b008a385c70a8fd92d0a53c406290292ee6406c25884f7280e144c9f084cb0302503a9bec241008a00cc27084790bc24fea9bcc5e926e31bccb9d4feb82ba025277bc7ad02b648626e5c4592f7508e6be28dcb0472119401984e10ba25f042598feb1dee09b413f93ed062e0c4c10d807d056250440bb90ff0bc611e446d88d30b8220fc42d93792b020b0487a4ef788ca1744be397c12f5a00cc2708ef70bc611e446e8859012a0554bd581b3035e04d4039807d00f24cb49be83149def3bdcbe084b30ba21194bd0807d062a4dc415885d10066138404a90ff02aa49840d788d302ee46c442d9580af8f1d9c3b48838af43119401984e10366055404a937190a6235c93090fe9fd7372cbe084b30472119434d937104da09fc9f6831706263fac7f188af04360b04bd08feea6e308e434d803309c25f1c457847911ba216404a81551b96174423281af2f8206cc03e8315086e04d4bd59370af8f3bdc6e557c38e421802bdcc17701495ed6b1c97bca4d748740d94efb8512322277bc4652f71372e11c8dcb2f6a5f14232803309c21744059926b04da09fc18b83131dee086c16085e31df611e446d85c1107e4de2935c5d108ca00cc2708f370bc611e446d88dd0b82216404a815503665eac93284fb12c613346eb82c1280a1ba494f926aaf6b5f1411c8dcb2f6a5dc2bd5d7ab03655ed62e885e30066138423c88db107e170423297b504da0c5c059821b2a4a4de479d57b58bc600cc270847911b61704059952524cb49943418f3aa4cb49943788f3aa57b4f0c95e577181663cda6f2c2c12f69372e6e58de52e4b09fc7f34de588ca08e4be28dcb0066) (q (ReplayFast.packedGroup 6 0xaec95f8e611c323acc758921c9cc33a94751921c9cb71a6c3e58f3b1e6a3c3437987d30f5a5a1477b92191b863b9c775815518aa4a6a707cde11c1d386637987d3279a361449a847329c9383e22c813d0932145c2e684bb04720a24b2d8313057a1fb470748ab881e22ac2044e0f9e763cd437996e69bcb16dc96781529bc304f425480b3204131be46c87cf01c519ee304867a897731bc25d862d04da04f424c869b0372379401f823f244e337c9ba81f3010e01543ad812f068a5abc6f04de5827a12ec2558ddf894e3cb2637c13d0976129c13f90f68cf3006c00a808089770a0413f826d027a126425d867921c606e46378f11007e08fc66f808703e604bc3ad94b298df02cc8024679850209b409e965b22c612a478644bb8cf2116425d8e0f04da116434d81b918de5abc6f08f368cf304f422c84bb0beb12a40599022897709fc136813d2cb60c5c1208ef3095202cc7f241438e521f1209ec2390066138425d85f5027a050c33c85e308f2236c46e85c110b25e8c04a9525206d19e60a1813d0bea19e484191691db2471266fc23f2c29050e25d952509760a6c22c93ed027a050c66f80b3006613842f1847911b617049324cdf8066138409e81430bc611e446e8859012a236c2e097a3076a17d425d823919be3f4c81d81570dfa3bbc9da4cdfaa4a12ea199d75f08f1050e34d867909760a6c0dc8cdf2d5e11646378de12ee104f62fa84bb0cf2050c09e83332a4a0a0401984e10bc611e446988df0166396c8b64333850209b40dc80b31e2200fc11f965f03e61d6c97093ec827b00cc2708ddf0bc611e44698459028609b42fa84bb0cf208e434d81b92a4a5abc6378de1066605540b580b31e761a6c34181b92d5e11646378de12a4a21d427084691dce3bac0609797027a3cd2199c69b0cf212ec13681b92d5e050c6ef845918de378401984e10bc611e446988db0b8202cc1994de1807e08fcb2f81f306420cf4be18de0866754942f1826d09c211a479d845918de06e4b5786830d5e1ea4b839719081e0ccc1d48dd91dd60dccbcb97ab0b9a3cd26f0c03f047e5ed26efc4bb04da116433c814318de06e4b57826d2ee200fc11f96391d4e3aa4bde469d9bc2377c1b941438502400411c903119be1bf401984e10bc611e4469887511b61704140826d0bea12ec11c846903725494b578de50d3a38640aa816b1fa240bc7ec80c12f2e40a409ec4f90b9a04f47f78e10827b0e7c1d5813d02861fa40bb97649c331ea40dc96af2a4a1164b8c840f2e0e0ccc1d48c6f1c2e40bc7ec83732f2e5eac2e690289bcb54940dc86a70d5e130c3408eef1fa638440ab80c12edd31be11882bb061917d625d8679047200cc2708de50bea38642f184791cc254946374e618066138470c85e308f2237442c809502aa236c2e086fd0d521ea43d68f152a4a0a1c7304f1585360cecb8c4e19aa4a386270fc56f0ef5386670c8e1f2816479270fc5e103720a1cb2f97709c335494019829b02e20cecb8c87a91c321784bba80b30d06386c7a14e19853657322facde5097608e401984e10bea337c2f1847911b61704bd195252012400c81d4cdf8cf240aa2facde5097619e401983b508b20a6c0b8833b2e3210243d48cdf0bc65dd434185f49bcb12ec33c826d0502379470c8e1f2a4a3982731d3c727d139867ef845f089e00cc27085e308f2234c02280b31e6239847318f15025e08fca0d4fdf806613842f1847911a602cc79893ed1e293cc646f8e5b9e1a5b44b13915e9c3f0a048b44e1b808a04bc11f938127d1386611c84bb08b209b40b8833b08125c643ce869b2e3e1d4c3e24de58502400401984e10cf212ec1408cdf0bc611e446d85c104da11640b8833b2e3210243d486af0beb54942fa46af8d061bc435345f586460cec0b885f51c3e08f411883a50d5d337e70c8e1b200a06e4b03817106765abc11e82310d5f185cba78372897719e411c869b006613843028de50976396c9c8847911ba216404a86af1e62116422f8341211e00cc270847911ba216404a88db0b821bf43548cdf0f5a417c06b85331af13cc6357803309c2396c9c8847911ba216404a88db107e170434d86051fbe3cc4a0a821b211a423e7f1916ea11b1bf4354971b1a51400e37e87ad0d513cc672d93910d5e3f7c270869b0c0a3cc480191049fbf00cc270847911b61704bd188dd10b202547ef9037a60e45bc0ae90909fbf00cc270847911b61704bd188dd10b202548f581550dfa1aa43d4908702ae4f8486446af8066138472d939108f2237442c80950d5e1164841815d22d11abe72d939121fe138405986af05821a5427d94150dd6563410d8f3729b606d49a28323259e10d47ed82368d5f00cc270847911ba216404a86af1fbe4dc48b7815d211d3f7e846815d22e51abe01984e108f2237442c809502aa236c2e091e30d064dc4357908f0f52055c144840f0752433a72dc27f0502396c22c90e09cb70a0413f90e104da5aec270869b0c0a09b413f8fdf006611e487f8093016623643e788d310ea216c81b816b1de600cc8248e3d1c7e425c060948b21fa173472d81b102ee061c0c68237010e0c3425982b12b0243ba72dc11901b614b487b44bb847219e46f2803309c2443425d939108f223740598859012a0554aa08e5b22de056ca478f3d1d6a3adcaaa548fa82a) (ReplayFast.packedGroup 6 0x13f405785190032004477b831504960c4c11c869b051245bc3e583b3099a098428985150ce2067c0cd948d220a0d047f185e916810ece27e80af031205fc28c805b00363a2413594450e3e0eca77bc23900661384b8a81991e463f8c93191049d7309047304e8986460c941354ad78d06178c37893b48beb0a0413682391fa617d24b5c465062517d6b8a8312847304f42fa82391d120b2c56b896a9d1304f427e94b7027a08e42fa896b027a08e424c85f51dde0b0c27e95dd24260174bd48493030a51da4b5d45f1ddd08e609e84fd296e08e2478c58110f108e609e84fd0bea1fc411c82cb05ae54b4a2f96fb0d2e133437486eb0c4e1c9c3f546978972488211cc13d00663d0c11c869711e2178c37e8f2a91e304f427e85f51d7e3b047e98519015e016c995823d1cc11a9e0b38ff08d2f08e47a1813d09fa17d401986830de64dc42f18697015e05fc77b87f1027a3d0c11c86972df613f405781890fda146402d801128be00cc9b885e30bc217d49c19729047a511475c87d30972321234bc03326e2178c2f086f3027a13f42fa87f10d36138423482c711e23cbc3f68697053625ac3e587ad1b861f4c8ec469785621bcc0458fdf015605fc3538e890f5a511c34b4fdf8fe24e0ca97830925a631c465a87ff19611a9e1588683011605fc0c280a71d12511c7ef86a69d131bcc3418e891d7238dc9e685812ed624d27efd6f508b2511c9e8869706420c8c3d4840a9e5f0b1c16184fd29da062c2e680112f0e3cbc11e83052e525112478c2b100664dc42f185e10de61a0c09e84fd0bea1384234921302fe23c477bc29b12d63bdc862496b80664dc42f1916891e3484c0bf937f2bba1a0ca2386970f5223c43d686a691e34dfc22c96f52e420c84191840a8d4f45c4857955920c11a5e37986832e76486449588f1279a422c0ab90cc84733d0c2fa813d04da08e437e8696847309b47a1813d09fa17d43f8803309c21a5c2f1847911b6170441f82bf0a325bec057801b00b601640c487ed0d364f9411c86810d4d1a5e15f8fde847325ac9f2823904c6116434b821b047a0c8c32f96350fe6202c38a86011a593f7e28c805900b6006c4b5823904c608f41918ea92c693f4e15f813c9e8717d47a186f30dfa478a7a1cf430bea04f401984e11fa6396c23c93b511b61a042e086a90f5a0afc28c801b04ca0a248b64fd380664e449b84f43827a4f9c13f826d027a13f401984e108d23d0c2f1847911a63f4c87a82bf0a325bec057801b220e05fc13284eb21321a04b854fd391be13f42348683057e1464b7d80af008e05fc47d90932f2e43c27a1c27f0bea43fa798c23d062938fe1c395d091db13f447645f5827a17d471f93e71e4f5e9c254849f234d17d62fa82411e4e04f2797c4fd29da062c2e696fb0322004400d805b27060b1cbaa81f906e60c1c1c781b09e574ed434082bf27c93c9e6e5896a9cc325ac707c459266517d63f8813d09fa17d4476c2cb268223b426692210a2a0684349866b062923b616596fb2a5a563473086ea8beb04f471f85f5006623b42f4926126e2234c8e48f3b11be383c8ee977327ce46d2476c13d1c7e17d401991031de61a0c9b886f30bc223b271fc4b727d6558c04448eda1ee440c3f884e1011611a471f90fd09e21f4c2e28f2721de5dcc29f88e12f2223b4824857f0b02519484b4f2789fa12c4bd489431acd38fe27e8e3d1c7e53b40c585cd2bba5bec0c8805b21de0ac4163837323ee4fc422f860d03620e7433b4f2388b2117c0ce948c9cc351ac39587ea9c1f0afcb7d45f5827a09b42fa8241047308e44b545f5850209fc136813d2ad6438225dc8d528b908e622c82bf061904f625d85f5027a08e48f284a7239512ee2fa813d093208e428b85cd097613ec91084cd1c3218726f2cde51e66126c7954de5895246b230ed1cb093646da25dc13d0932145c2e693bf0bea12ec11c803309c211a48e591eb1d6e3ad48ef84a909361a0c79e91b701125e8412696130352069484497bf0c3a5024aac8013243a10c40a890ca9bbf3cdc059902a8beb17d4a928dde9bc3228c81e4ddf9bc204f424c85f524424e4434d86050a2e17342e184cd277e13ec25d823909c239847888f151bbe015cb1e923d092214cc29e8de50dfa471481591d9210613ccb39852d11a6383c6bd88ef0ff6201cb59859c9bcb4bec24c8ca71b6635e42b59021238a41e48e18c1129360c1485f8de50dd517d609e8de10bea3c446ef96d11e2b3c54253849d234d3c568e2849b23613c4625584a923893bbe7778f11094e12747914f119dde3cbc24d8f269ddf12ac254849f235117d66f084bb027a126411c85f50a2e173434d8605093213846ef8e611dde58f42f486830de636cc355892b1c1e23c42b59021238a470c27a863d2bb13bbe8f184a72391398687f84a721ed377e6ef8f369cb717a42f191089c1f00cc270892f11ae534c9bc847c8beb378409e84ab0be937866f095251c1d378609e84990a2e173411c869b1bc2383c27d9221257a1334bd38e198c32123cac486e525ea152c39487ea9c1f383c6f0813d0932145c2e693bf097608e40198e5b011206a470c4e5b9e761a0c72d4e19827a126470c86831d663ac479d80892db2502270cc13d0932145c2e693bf097608e401984e11cb60224bd09409025a04d429982b1057a))) (q (ReplayFast.packedGroup 6 0x143426d8f0f04be0c52243d16b02b6431a082c4870cfe18b40828f0a9df3100407c44879ffa3c2c33f862d0c0a08f409e9101090e471c2f3813d0a663bec5aac52d2109121e22c84e128ae442446988df027a0a2418982c11df108f633f848716aa3c2c7a3823d04da3fba70dc23f007e06e49ef8cde847b00cc270813d0c5a181411e8f1308ee234c46f85331c36179c13d8d4109663fb48b084fb0fbb1f74aba423da0c609ec11e4fed89c209ec8b08ecb22e93d1e7858b55090e09b433f813d09c200cc803827b1fda06e4a928cdf007e08fc81c85e103e611e43ad88d32966237c9f4804700ae23ec80e4b558126121c136867f08b23ff478593ed16a93be68f3962723652d5677c813d1e2611642998b5502d6431c01984e1027a3c4c23b88d90f9e234c43a862d0c0a0304a4580db01c23ab4755910123b604640e285e70b9a06c4ab48c1e96ab18b43028b550bce4402789c52d238d3be609e90849d970134a1d4b87830617340d74b558a662daa11eccdf209508c611e823106e51b8e15e9628890f121c7fe826d0cfe18b405986e31de9121e33f8ffd027a13840598b55170e386ca2b827b11a6237c884916109de0134a1d848722ea18347654e1b827a44025c3ce1b1df12d560498ffd0cfe18b4302826d027a13840b884591e1604bc84891092dae174493d910128ae179c4698b551712237c5c388150c6e55d48df4ef5827a3ce270dc0b304f63c4a371ce1b0676175a33fc67f0dc63bd47a384e121065dc4b6691c528ba234c46f96c1220d3bd633f902a9de305acb9a4d4380ae12ccb4f46e3a0c219fe84686e30be7093427284b71cc2535c9118517010e134c33f85f30bf2151409a81a90f0e350ca04467f89ca1af4b6e867e9a87481c33e46e3a11a3d1c270803309ca398481e80b3219e178423c88d311ba237c42c8d43012a055477396831e4a1b8caba4edbaa6e084c1b94d43a19e42347a3903d016609b401984e10bc211e446988df0bf6139473096cd0a663b9c8868d432dae3b6c792827b009a3bc4a408ef49a875b3433886652dfa535cbe096db25e635146a58d430d963cea886c52d1e59433e845908ca07b3b7c27080332116178423c88d311be40f4810508d9e8e04f42708f0b210a12dc28b85c3049a021c08c8545026a04b42e6819f0352471c8ed8533281214b4a5a92bf178e166c6a5500982ba45aa7a3c03309c240248468f47219e422c2f0847911a6237cb6691072213015c259923ca20f47648d8917b238943d6a809436a19f3d1cbb8908c9e8f40248678f468d171afc3609255062e0c443459661240e19da7a3d009211a43d427284e100665b3473090e308f2234c46f8f25009a441c79646e3ad9a0a8c22c96d70ce219bcb7e97c118fe31a464086e3102a3d1c6425107a9023cd287ac0b3211943c63a587c8a11b402484690cf2055438e2f0908aa19f00f412684e5096e48d4bdf922129ae021c28b8ef700aa4ea426996dd219b0a3436150af807a5d4407d832706e5426612682a32dad4236846902aa12757fc28b508da11a4082848c17108b206ca846d00909c200cc76f908b0bc211e446988df2079422e272947ea07b1394b6690291cc25dcc80d50099e1604f47ff91e09cc704bc73195549fff12dcbd04ffd827a40b2787c03d025e4022785c13d207a40b2784d58d1e853b6e84584e51cc25b34270803328fe178423c88d311be3b6c78480b31e1e45ec7854f0981663c2276dcedb1ffa3ffa845c13d200e02cc7895061827a47827a3c6cb1e8d40f609e80b31e7140de095941aa01301fc9e38316a00b1c8c2984ff18d1e03dca8c8269003e3fc2801c4f50b0205e4ab84ff1802a03d22ebc2870bad3fbe11f803f19be06e40f9875b1fcb4b8418b45d7847e00fc7668cdf037207cc45c875b0c021c8423887270bae50dc13280c5057a56aa7efc03d010652b40434fd3a8e21e1c3a681f89e870dcc76283151e6310bc3754f2f896e4882762c2c51d89041614d81049e571c743c34ef78ed61d9c33e4ecd86420c940f94105847e581c0824ecb89f65a4a19ec4b32c55041611f803f19be06e4b57963903e60c8419e86010e421cb423885d728364f0401295eb02093b1616483729d8713ec3754ec189f6136a75cc4cb0a29398625892509cb7170c28b4e2d864238b25a0c2c1268923b616093848767237c4274239905251c209ec13d1fa64d7c09e8fd328be0ecc24c82392f8237921d9c13d07663f4c9af45f582d606aa1d9c13d07660b2c28482d72a5a517cb7d85f50d2e133437486eb0c4e1c9c73087ea8beb04f41d982cb11da5f044b194050cd613349e443b3847204f401984e1076613f47e9945f2df61464057805b031217d45a084790bc6396c75f8ec11d863cc4a224b4191a6237c5a08e6189725f025a0cf47238247b4bb991d68beb13f405781890a32016402d96fb16823b2c766946928890ece2fa8239027a1a6c0198ad71fa65bec1d984fd0a3202bc02d81891d863b14730823d1d7225ac2e8829b2f8e511439594ff26dd3986730813c9d8b04f411c80330bea2b5c1d98fd309fa02bc28c805b1d860624b7d831504aa0e6c76285d128a53b160198ad723c93b0e232845f1d733b0c762932a876704f47e996fb09fa02bc0c48b411d720eca5a0c4652f82174418a867328a50ece7e985f5027a) (q (ReplayFast.packedGroup 6 0x8543b584b3098e015c248910908fe13340328249075e05dc1a082ab243a0c8c19282688557015c04381ab06120e4c16d82ab04a12ede04381ab175f0c245d6c3932eed0d0629984e506b210ac21c843111560d040d781ab077617442e691f922de1f2c38d8c570f0e23ac58a8c5d192232e4642837d095d2c563fd880318e523ae6388cb30ff232d2124c4cb049210dc218814e8493132c42a960d2b5644242999613042a1dac259847f09ca01941b9921d06ea021c1c9839b04920e340d982db0ba21b24370954b0f96315c58a88eb18e22c7c6598cb507aa10743fc9596962b2c5c54e8c7918d632346478c910aea0f54b2a48eb91d631cc65c8b21196e0f54407841d2b2d23ae2578c69162a320c54d8c8506020f5420e94f2895f193c2b584af0ef623ac4ab43afab56442429996130c1a12cc26380570922139426683af23822eb415586e10c0a5f0428b963d0b9a22acb378bb1175e2f045db8bbd17761fec321923188e6467a455c359089a10c44554badac26085416d8361089a0e945d68268a383584c10a876b0966015c248965b08b21ab491896192d5e487404391c1035548c61648517243a1734b3781aa875f56ac88485332c2612cc2638057092213341d7965b042a133426382c12c3218943939436875f584c10a876b0966015c9f083af08560b6c90e82ab2932021a1d7d61309664f8410a876b00ae2eb4a1b8269075e0b6c90e82ab010e06ac0d982510b9a4c725d6d613042a1dac30684b300ae005433c9231010648743348437177a5f045d88bbb175e2eb440a95cd8ad6472aad5d613042a1dac25984c700ae1244a4a93eb295a06142a5872d0e62487404393ad05aa189223ec03308f93dbead58f6e88fb11f404a55ab8bc6179c7b85589994a31f431e8ca8aae302d4809556b807a57caab4c6172656115c0d95379815602bc00882130c2e5e3ca2246dd8dba08549bc555f8f82541a2eec2110bba189aaa7c1b92e8150d6aa1867ea7af13cc29f94352ac92fb63d4954f19725a54969927b185249b46488c5d17da2a9c655856d27ad553e40391d10ae215842b585751946326c6488aa70a3e17348fc554181a25802a72c6512999536e1cb874d27f320bc3c353d78bc2072434f81f50d7e43e2802c37b01aa0cc25a1cb4304ea09c486f4b43a21e09ec869412b8a6603149fc8b3b167249dc01f93c1168603bc09583732e9a06dc0fc80250eb24daa5a1c533018a2cec59c9277292e4dac9eb4b3b8e2a401259cc7310e3a14c2587c52d22ad0efe5cd8b970ffa2df21ddcb0f07760efc59c83b916750efe1e583bf168536aea6d94e51a46200c6d54d8d95aa36342b98d98a9cb200440c8d38a9b7205440987fb1a4d52de1dd8c4b02ae417a625c3bb1f112fce6258be105c62fca625c2e705e2312aa5acfa91f663d3c8bd8f9ca9670db4aa754ad815a10dc05554938f2a0e822d8c5b10b52136aa47c03f03ee0e34ba693c12eb15236273956e8a4b149408780cca8f71d3c3c34bf1a8f60c041778bf0a8f72fd41758c0a9d9b0a1c766440b8f8a102aa3bc4cf015951be02e8503092551a6191832702fe059c0a554618e3a1cc419083270a6203ea92ec03d24b9511e0b995f6a83b00b401b8dc6a76705a49d9541586460c9c0bf816b0295502e192832328f54ff603b807100494fc614b93e9864a0c8caaf53e58d7218229f0c36306c20c94191826304d21a5416d4cd1879e0ef4668429d853a3b325a0c32506462d029efc29f1d994f461928323051a557a766c23f1d994f26192832708da50720c7c589031d4e169338fb4a7030174281846d2f525864b9c53798bb618929a0d4f906590ce619c85fd03e9000656b97a300025d0c495533384b2584430581f6a00f401c473468b848217ec3454c6f98de11da23ec47d10a54c1e025968ca5ef0afc79152e189da14fcbb987d3258f2394483859ca57b499ca1f97088cb3184437884a50442179432c9616908f12940258221108e23ea932c387044d498e27e922ea4b311fc86884a11e3949463b98656a44f20fc32e52198b025184a1451ed89da1f4c2e2853f0b45475e018961ea383044c11b51bb8942524a8d6c5e517c527964f281c913d93d1e2f28f468217042c2a751a9850209fc86f5175806200bc822517382ba0cacb298094926f24d449b88d511c611e400088faa2e3179c8f041918a0e06428b0d1611f42129c7cd5161893a126c7d5510d857e51ba883c7d31b35433e23884c909ae1b0cb7186c09d9b00fc76650ab8bce5a8223ec8d708f922263e78888a11b58b40434be3994a2f8c31f8ca8a0c7515c2f39258a0c3055c8564ec99d8e3b241b945f582fe17d281fc71b25ed40f682f815b208140e681f815721554026961840aa00f24f43694ffd8c0e1d6c3ac95d299b333645ae80d71a813fbe8e7849b23753fb62d7854a9e8f09fc34186f1126119ee3b3876b0e2a1c8433d4f2385120992787c71f258d3c2e2e596ce9df70e6498e81aa982b304c6b18d5d0c7e305211ec7590a621cb430341059e16041411e867f027a13840198efb1e1e471a77dcefb0c5a175a77dc13d09c200cc8e38efb1e1f2d5423b88dd10b2025480490849df704bc01e813d09c200cc880945711ba216404a8155090e5ae406295f3292e523479181810a620d7c1ab824903664ff423785210a16) (ReplayFast.packedGroup 6 0x334e37f8d930c0a5c149d04ccfac4e4fbc5e24cbb8996131cac0957b2ac932ae44f80c8994f00fc99780752ea50326205803f28364f0410480c92e992f1637886110d0613b436a4aa182f24f5a44fc3710e461d9c59d8bb9182d043628b849909ca139c0868fa92a8604148bf410da26a139427384dd021a3294a4a954d2e1e4fac0bb8fa920f2471c5e291c28a7700fc03f805505b65634ad4833729b24dec94c87590e5a14c2086c517096e12640eb84e509ce133426484c7056201d403d807d04124cbc205889f05b6563406495a92e9a14ec0bb810d194e2a82086cf691f1a3e6c7d68f4d24c24c2cac040c986ba09440dc8025021a032406181b1035a05d41fd83e587ca09a2550c21b05622a8465580b5201932ae26e8303016a408a44fc51700fa102c03d8075265e12dc24c81d709ca139c26e82b127d606146538cab238e329c8bf821b238a0c0e01986ff0bc611e446d88dd113e21641818095087a538a655cf8d1f363eb47d5800105aa3eba653cca71bea3eb4ba682731ed1329e13c82711d3a5d3487c4ca5a26a2eec7d44c95a13644740bc8ff2990714b48c94c7f84f2526a63ed1ab093a473a55bc53315522ada639c0b5223531a690382150e5e0dca55bc6051ede45846a04571820a04f42538fee8ab72adc2ad8d3d0ae235d22adc55b0aba351a62fc75325ba182262ec0130032020a61ecc3d21c923c68d990c723b6421424d88f098af126cbab4c4b8a5a4a945f6c0b520a52f1685f8bc384f24eda5ddc0b520412d667c6900d016a446256dd00f016a3e3a55fc27104f2440255dd029227602d47d94ab79ade34fc2b08d76956b2cec59c974c95633e3c554c52d1ead2a8605a90248d631cc42a644af992a562465286b118f9103e9c897a4881710ac21b81b083af12cc0eb851685570b6c218826883af075cad59613042a1dac25984c700ae124488484e509ce17442e6840f010200fc20581a708560aaa205d6130966131c02b84910ba2173462e84e709ca44243b5821503ae103c040803f010e56ac299847f00ca102c55086052c7a12bc5ac8aa915622ad4ae686491af12ad62998ab4956314cc321864f1a822ac455f4aa98a662eec56d8d591a8e1a8455444af8c0a14cc2578abb1776200c68b8ab71a1a34ac239856d0d4246125ddcadd1b0236cc6b1856d08e63e348c2827f21cd2aee2998db91b8236246b586a108e6463a257c4af0ffe20546da8d851576359a257c4af0ff634546858d29157715ac62b44af9a5a34d455d8d0f095e346a56dc5330c8a35ec6418ada96b343fc7e3827f23e12ad66a28ac1156315bc8e54aa9a31e2d548ea4a9b95c22ab494e440b80ae12cc040803f03ae09b41b48359086e10c420581aa881f09b409a81a503525c5c8fc843908621c6c39487870f8a103c1a283bb22de12545548aad15362d62556cae115592aa61368b9b1537024c625449584924a745708c7e84931fec40187f51a6d075eb09876b0966131c02b849109ca13241249225007e4dd40408083265e04b424a842b087210c428b85d1034a1734b1e92fb23f2075c90580250e361ca40ec87c508260eec5dd916f162a23aa1d0c72d23f1092625985170492139c27284b31536021c18282af2b56584c10a84c700ae124488484cb09ba17442e683a1089a069c155c1a105550e861d78087060a0abc1da825d00ae02040098533042a019462f840702d610040cd8bc306b2105421c82d303c65adc3168669156a2aa455883a1253a31a4556c80f1b890e8622288c5116e2ab4a4983a10f263712556c53315592ac65708ab1088a23244628951116e53343bb94930e72333a570c8150ffe2b8255acbed156a31fc69a88071a752ad62998bc52b9a346455a8d14978b334c5e28ab325ce342255ac5332b9a2ad468985750d3e47525f6c5331a62345c69c8d37156e34343fa8c829787021c299821505b62a8436486e10c0a58f4128837517862fb46988d3919ce34dc3fa86ec97db2fb46398c7f8ff61fcc6994c738dda4794671864f19c92fb669a8d3b1a1e346c4038bec978714cc0328c7318fe2ac440a8ae19016370a558cab1082e111446488c512a222dc1d0870b0f261de4570856f1b152ac65588ced178615d49654c7f883a1ffc22283410dda2314987951d06023412639d63d0a6631cc63f8c690dda2ab667a8aad19d6320e2b691ca98ff37046b586451b7131ce89e91e506024a72634c8032539317e0d581511df610dcb764a9b8492584c10a876b0966131c02b8491221213942738135249a145c2e885cd03525c5c8fc84310e361ca41a387c5081a0af415743419f02429482d8ffb29364522124c4b304920d041b48359085610dc218924d081712cc26380570922442427284e7099602040d880130ba217340a9854b02ea1c6c394834708150d0612495ab221214cc25984c700ae1244b09847f09ca01941a080870a2e17440d385cd15421814b1e8a9b154e3176370894295430854126861905b52a6e54d8c73196232046468ca9100619149184a9b9536322c5508c7f194e15d462bc64908e6460a54dcb1515362a7463c85750c9e474254dcbed1536317c2b791d097db193c2b591d0954f324465a8c85154e32ac65c84af87121d142574bbb996a321465d8cab1972190c5f643af86ca1cc42a5434189664932124d5ab2c26))))) (q (q (q (ReplayFast.packedGroup 6 0x471c064850d0816021c0cf8adda7d612be5dd91348817102c064850d0ba2139c89a84af016a4084aa68051247a05d48e58701163e40e481e4adba7d60144b4744af89ce12bc6524ac1874a4b3c37282da895f0824205813f019214342e681d709ca131c9f58051295a061416a819b033e0684a5c80810d5a00fc748932b275a0e6c302840f04b212ba23ac12f02e206aa205c13f019214340eb84e5099a09b42058ac104f209fc1408e4d1c96435c23a9110958309b474e8e9b226e09d4138916521f211d60dc8269007e4dd41d293c10102020c104921c8817550cb2d813d058b31f4082413fa2fe032428685d1058a04fc0eb84e50816550c23a8ac1233e466c37982c123392b0615884a1158240648d18ccf05824692560c6fd231d11d62e8963d0b9a04342998bcb15b62b7429f9068821b04bc23a810d0ac21594560440b8ba258f42e6840b019e14cc56a8bcb15b7320c56d918c97973514250918c95ab2b548cd91a30e0644825dccb6d1a8a36040d285751595102eb1e840b15aa2b7429f9195233241a43b9810c95ab2b5488f86fd22492b76b1e847520d641c456dc7730942358a56ac7010dfe467a23ad23d00a6153c097810d15aa15d46a7440bac7a466c8d1912120da1dcc381810c858b13948c7917f027e032428685cd0ba2075c27284e709963e3c8c591930a7e11d4833840b025e446c04382790e02091c1624475819217348c584e71f1e143426584dd08ea446c0449543049a596c0d2819f201e3174136889f829a526c85944758996075c064850d09ce3e3c09f85cd231614fc067853308ea17448c98701113e353c05a856d201e2b540cf93ea913f52e49f58ada88eb17448c985cd08ea446c3808d73016a52e429dd3eb201d11d68c580892a8609340d2819f0216403c62e814d179605e4859440baf420224aa1824d20d2388c7129071025a04d40d2819f0216317429f92bf1d8a05348378fcf0fa62f3a162d23d00a6153c00c803d025e325c56a8d4f055e15d40b8810d28e203ca09fc1d722f104366b1812f247a2b7402985630a9e3662064c1d7027e45e45dc813f08ea043428b84b703ae139427384dd01925254aa693eb2a8606142a78177058a446c8c590b31786419a162c4c700a252b4aa184cd09961324097803d273e102c44f82c5265a082415791a9288a0e4c1cd838d03662b1c93b92a72b3a56c48ab42c5aa86014426684cb0992131c65397051955032609f900f177204fc23a810d0a2e12dc24c84c70562032442d88df016a45ecaba8cbb0c1a44748ca8ccf2d26465a064cbb9027e11d40868517096e126427284e7099a132c26484dd098e0ac4427918d1cde39b46679191058a419c097840b22ae032487491d702aa02d40d9955522350b1601782c522ae0a047f542c5858a09b413c827f223643a422c93ec858b00bc7368e6f012a02d40aa911b08b20b14164926a881704bc01e81710816227c84881b328c2115c655977928350326097840b099a13242638ca70bae03241ae82430a752ee609f818789ca463a09fc475021a145c25b81d709ca04fc0c38571227e02d481648f1a25e02d480e4187827e11d40868517096e075c27284c72a9a4fac8d99495297205dc0c28051295a550ca4a8ead23b6478489f88f11d5614fc097939f04125d34a22860522020e4c1cd85e71b1a0c0468e413f88ea043428b84b70932075c27284cd09ba131c158813d030e5254aa693eb00a252b40c2817729722ee467388db127a04fc0aa8ce319d6334c190835706c62ce471990af02ae38a2675d58d1d522f147594ce3856247645e282d523b9334e09e949502ee0614673813f11a6237c275853f0906338c2f18cd305aa5822669c05119a5338e0aa8177227a431413c93b702b6420c8b482cd2ad104fe019813f19c5339eb748ea91d4e339a09fc8d311ba21d446f8859290202540048279027e427a673d26128ba5ba487f90832e9a5c3a671c03323b244ecb7482792b452ee609e8033236244a413c8ad705aa46d20c3c475027a075c0c3901b060702d4894418788ea043428b84b709321394273813d099a132426e82b1030e0c0cb7488db11a624f446f8bc510be3fdc70b8e15205240bc13c94810016011c16982cf248248747f397050191217e8bd80b52275061e09e81870bc60c0e89e80b52055061e26584c7177204f401984cd09ba0ac423c88db11a6237449e885b10ea237c42c8cbb1fee40ac70a86ff04f22f149da8095205e130c16982cf02aa487418181ad0436087c0bb9339030e3f9ca14853b1fa111d60868517096e12640eb84e509ce133426584c909ba131c1588f8f1f6a3edc7ce85e319c63d3c6678fb911c611d437f86fd1ef63eec16284650fbe50b47ed86e50f7f1534396862688eb0ac47da85e311c63e747a78ccf1f7211d442f82c11ef511d62dd853d2aca238446a8475155204bc3df81b091c73d3c7ce8fb3296a238447488d510c211d4ac0852b155205e4b5c8f5c8f7f3ed42dd87bf0a7a3eec94095650ee6238456e8da311aa15a423a485f9bf237f41588fb51f3a3d3c6678fb905a60b3c90e82dd0bc605dcac0885d10be2354471926108ea52d47b5852b1552061cba680c9066e5362671c4e709ca3edc7c78517096e3ed42f181d71f3a37f46fc810d292a4fac0289543030a52e47d98f7b0a7e) (ReplayFast.packedGroup 6 0x4fac02894ad030a05dc0cd819f034252e4043820904ea0aac167885f2bae0d041b4912d1c8e39249d643698e0246ca1a0cd45159615d46c042cfa17a41dc89991bf178646e2155c39b2b761e1a13ac087093609d46848b5b1a8a0d0404983010ece58f471093ac84eb126c2968b5521124204829853f0e02353a124c533099a132c26484dd098e09d41558209059e09241ae83590736153c16d86c906d20e9424d8c4b06810da60099424849319e4104853304920da402982db01021b24009803f04a2102c25783a590be0e92257c6690f0e1b9438b87ea874b0e9425785610aea158c6c08d75297215240a9871b0e5218743e287eb1b0e1fd46c4456195962b342b08ac5297215240a9871b0e5218743e28807159d12be96783a90c3a12bc2ba8acb0ff62b42257cd811b121fd425783e71b0d0e961da88f1157a351c1d2856504ba34f46a494b92d61102e10482db0066126c6258d45157a11dc46988dd11be2164205826918f24b3c56082f91a96183433495751a8e1fec7fd440b8d920ed4136825d012a05541d29471248e19a43c3840d0dca1c5c94b43a59a8e0e942b287eb1a7a1ca42a443a59a8e35146a58ce90ff61bb2124c2090a66153c124842b05b65634ad4871d2e221e1c742849b0683351c55e85651a790926104834102d60554104840b0cf214cc0198249248e312c1d2826d012a214c46b95ed0936187433ec67d10ce346c4078d8a90cf1fd44018d188cfb360c68a87f91b090926104840b0a9e09241d2c20904d24f841d2920f158109260aa803304da101c04a824910ce126c30e4249849223321a0c1ab086e0d02167c209025a04d40d281a9033e01c403b83410862053c16782d3851e4e32167c4311156096c01280cd0e361ca43e2834708190aae29984cb09ba021c62e812d026a06940d4819f029a0aac16796dd28e25dea167c53305a6085433e8605182247941678c4b2cb22ad2169c533099a131c205834106d60b4c62593a90c0a2ad460891e4956b575c8f093911af212bc6bf43419e1e0b6cac695a906420c8c38e87c508190aae043810b034a04d4096922d007e3f4c041805506820aac205c4391e1e1faa1a0c61d0936102c1368341154f02d4818461da17a41dc899901f237e31fc8dc42ab8352069408c85c30556126c30e885f8a5a41d230ec28f0352069430e84af1916024c5dc461d9922024c5b944af8ff6200c68b42ab80662334205840303f2178423c88d311b20aac4798d4b1a8a1fec2be440b80664e0c56e85e108f2234c155809316b50aae46f852d254a217c83a42758a661f2c1558087245a317409a81a50352067c085814d095e187401f8fd3081609d230ec2af187a1874296903d1632420230ecc8b18f2324463588030c3912be09a812d0ed210e43f687eb0e5656a2155c20905561da421c92cf0fd61cac90e8679156a09a402994a7055d0aae5d682090f960194257835d06d2014c09682db010219e4372803f05560abc1288c3d0cca2a9c13ac8cd04e92a9e3e5849b0c3a125455344af975a1f2c2a784af003e006c00a8679026a06940cf814d156e126c2058767185251c4a9b824708620abc61e8c4b2b622c5ca5b90a8956f1f2c13a88cd1852091c1578c3d189631e213ad08f04e912be2a78bad0f960aac2058ab7119a423a205c7cb04921872155c2092c7a19a412386e5055e0aaa124c495176d043633a81e3027e032428685cd0ba2075c27284e7099a1374097923d007a19e4043801900a2014c257854f021a102c0aa81a702e21f2c55b8bbb156a18741248bb697775e842b84bb7953634e42b08d1e956f1f2c0828275119a2ad63b48439259e1fac134872b2e9a0aba13ac1050066219c04a827522dd102e00c803d025e03cc07a838d081509d6140827522a1219e42788df2062217c8db467583c604fc064850d0b9a17440eb84e509ce19d4433812f247a00f45db80870032014c0d38171060a12bc3e582af021a4dd412381e122c203e459d8b39156a56a421c88cd1f923e0437a8fca919b125454d8d0e90cf14cc55488e31a8a219c1828fbb1ef61c047db486780ca021c607812d026a06a40cf810b05fe34245e38d3d017a0dfc20d957f10ce4afc4668d4b10061122471c49b1f3919d60f1813f019214342e881d709ca139c33a85331552238c55b849b22c23ddc7d18bbb191609cc1788f67048e308255bcaa91a8a31e417c8f7a91c7596c55b823f27da06a4043467583c604fc064850d0b9a17440eb84e509ce133426e82b1025e48f401e8679010e006402884af021a19d41c6840b2d7203d40b888e306861c5ca1b4bbb9eee3e9c3808fa295bb31e4640855718f5238e11f824711c63f0c7e487031efd238e8b08fb50bc6238a205c321025e2cec078840a8ceb00f409780f901e649dc0b88167286d12bea38839b28f603e20f1c4e703c63ea2205d3c1085610dc0d541e3827e13940f1813d238d078e2058add176e14cc09f80c90a1a17440eb84e509ce131c25793eb00a252b40c28adb033e068401f8087055e082412e82d51d222eec2068c5f03c6093c20790791e2a33620f1c20903c631a4923867497770c841c6932a976f0324286812f247a00f4a308bb7010e006407a843701e62cec1c693c0976f032428685d1025e48f401e81ab176e006498c4add8192066c56e440b89ca)) (q (ReplayFast.packedGroup 6 0x391a130c38f04c20d0c38b951f2c5a03a40d4819d2536332e2688eb897db085c7234bb39e3a177e059901287bf268c4ca89a1135e26b43a0855725c90986130819d07be0394075838f0852177c7168f0f2a3e4d746fe45df84c206741ef812f03460e3c0dc832106de177ca8f941917665e649d082bb15d12ecea0c828704ba3dcc574cf7b1e9e1e8e05b8ed68bbf0dbc19f8321253613543d2858b15d2391c39981ef042e177a130c1a9033a0f7c07280eb04c21e8ca038bed29e22ecca06951e97db0f7c0d4819d025e09843d18f35016615448144bb3a9e258ca574c4d509b2391c10992ae8f4710a471697871d4909865f681a9033a0f7c19f812f034610a40dc859115d209842c9815b0f4638b46ec8e35253613440498bb304ba02bc0598e168f47164c0ad8cc50f4633260498bb28f470cfc19081ef0f45331672384cf09aa02ac66247a386de016c10b87a30f4a331694d8eeb16f302cc7ec47a3aa3e4a6c2ef946c84c310a41908769241a1e8c7268e2d26d609741308f7f1c8d2ba61ef81a3033a10a43b68e911c59164e2c98ae916ea166c5c14ae98b2e16545bc459395d62ba42c98af497db0f7c0978f0d033a10a41c793a70aa22c4e05990008aa3016cadb42c380b60b0c05443df834606740d4838f085206e41cf83450e2a1c5c716951f28322c4c13681e103da0a1c12e93871996132c0a68019043206747b9838f068a1d4438d81a92cf210f4194855107be3dec7a780b71dae020c7a68fa9198a30721efc4dd07be2d665f68fd087bf00cc1ef9113016a40022a8c38f068a1d4438c871b0e2a59e419080190432332400c8219033a3dcc0d491f30c4215447c08b589e973dd47a580b71da13eae0598ff29f033074662911a9eff006410b814d09a21624374944e9ee7016c05443df82ba0f7a7b4c4e31f1d332609b833d1991332e1c783450e2a0c8421481a9033a068c5898287270e09740f681e11c5a1c640dc81372782086419e8963199315143114cc585fe0b9c6628cc90ace332a7a6c4890a993bee05c8f0c962710a41c783450e2e1c54a8f875b03720c845898021291e04da753d15b04ee09e47c14e9d8d9a519a589c19d03460e3c1a284290e2a38b438b951f029a2c4c09b4e9181d60394a0385510e52148c94d951e9c9b10a41c583210ed2513c71681bd2b524e4a725d3f52de539261c7832106e608dca59820b040e391e07596989b17082c6c54ac1916e2b02714d53d092d21262f3806f109211ea712c12f2ad5388e37b87731b81388635a87ca9c23138423c4df58d1e0a4ca0081b90d821b0c2ff85f721ea1e749b587330b16136a6e2c78324da1d2c35e4db989fa496a6d6c1e118f936362b2966c9b17081c0124d898e72190c3bb4d7f85224e3c266809a9aef1e7c3f345778a7e17142bb447d8bd211f26b7c20905b5353693e82b49a93142492f47e38fc610dc2df4d47a42602ac02c854e83ab1cf4a6694c5129d073e3478266800b075400281ce977334fc86c8bb91de534fe69f913d043a3cda69fc21f04423bfa696c5e90bca4632695d277275d34a68bd943f24c1347e23684b89a3b1cb4393858e9a37424c28a4d198e2e1c9c3044d178e5a1c642984d0d8e76019c2b792e4981318ec3178c089a17549c18a4c378c7630da674c46d19d130ce6198d0b186a18c461d4d0b8c9618fc6d74c338ca218dc3218c3299d713f4055801d2a6933a627b84da99cf19a49814ce39dde460c8688f1c99b34bec012848d022a153a4b8c6cf0fb31f64383894112e124fe3668707127e24844a886130e1a1dda669c6eb0dca08543134cab885a119a566c17924312a665658a990ca22b32653c0c102b2036a652c0c1006e055c95695ec9937126c8bd4c9789ce1442649c4e5049132462e6956e88fb09fc23e4c5f879e317a16cc01f02a502c616c80b099174b3c9a24c83924224fa640d591262131fe10082e700d608b263ec38d2cc51ed63da870b0f7131ee21c945098f3198ca26444b880607844604447903a4bca1a5c44b0696111a635c8031b5931a639e92fd2999317e22192ed29992f063ff8803187d2ece5d98c93176a166c6514bb398be2ecc2c98bc098bf16542cb8c9a95c3125494e8ae11a69312e8b58f63187a3dca5e7c68f0d792f2e91388e6977708745dcc22321fd12563e8849488fb138423e4bb78702545a5d6c49b24b1000624e800096b711acbcf4b19852e5afa22ac29b08a924ee10a9726919f105c467455f9276157a568c4e724412b3e06294c6958b1d248024ac18846524a19cc24506712af60199174956f06e47084ab5870e559a086c1130219043e08794ae8daf13c436b48f1806a4f2a466c1672d6921a60148868916b1e7c26d48ab893a0412433c16926c5212e41f884a908f128cbb9467589ee0b3e27382ce8c3b00ac423416f8a7e12846a6404182de0104a0b4575899616ea2b1c4b10a2d15862e6948c895f142416b952d2889102e235976c874b091cbdf43698d0622d4915434184e60742167c4b70a250aae37292f5274509d693b9432849313ec28a41e38e5a1c6429a41d784da2b5a09fc4fd26a21a5416a801b003a136c057942b268904362d79442819313940eb813f03c619d40649543027a041424d91b281930434299867503c604fc064850d0b9a17440eb84e509ce137426382492a9a) (q (ReplayFast.packedGroup 6 0x2fb415c86cd17210ade07e81a303ba0efc460838f2de62e24b328b9d0aa6067457880a304c22d3c21082dd044a2e7c36782b68aa726b444d889d124225cc499932317222e7c5f68224877f0efc232947116ce357c0d180fd03522dfc2a98b770eda59e4130838f03ba0cfc4d48e5c96cf0efcb3c80fd03461194a3881a9071e077419f89a916de2da42ae8b670eda33fa72ecd5d1c9303940758307085639226afc0fd03460efc0d485570ace2dd43b6838f2cf203f40d181dd067e0efc4d48cff81ca03ac130844f1c5a06dc6af8024968b2d145a78567168d26a64d096431346155c2a989ad27f226921dfc3bf0382077407280eb034603f40f682dd04c259e41c78cff03be533c0f489a9004a06a40ce844f1aba039407582131c9208943b697870b263a524d4c9951342397439d8d011c7e080c4d44e5d932e265475289a0877f077419f838f077e11943c343bf83ba03940d180fd04c20e3c4d681a9089e06742328b7f15e233fc7258d5f044a38b45cf97870b2e0efa67fc32103da07742278cff01d64fea71bc677097133fe1208e9904610efe8e68801077d0f7e490861283bb0e3c09b8b13071e0d1438d80cd0eb61d4438a8d9d03464bc4b1680fd03da0b74b3c832100ca01f403c8073089e3fec90e830703ba07fc9558f4d07be0092589c261162603a467f4b13871e0d143a887170e364bc407e82610352113c0ce81a308ca4ddc3f591f90b2630548ef40fd84c20e3c1908155162603f471b962d068a067438a875b089e08c472e4e3781fa05541308cff833a5a1a07ecb1302aa33fc07e8b131b3a07b42278f8701d603940978d1f1c92397c71b815b1c0539261c78e2d1c925ebc1884e5dad0e052c9e2962c99ff50c404b80eb2c592de60db81f6890f37f472e815b1c6903f65bc815504c20e3c07e875b2de617ec1a28cff033a5a1ca188dfd1cde04f42434cff871e2de407e875b068a5bcc0ef8b13062210ac716821303525eb47234b79871e0c8412083430e2a113c8fb40fd96260e3c19094ef16f219dc3a888c101fa51c40db928a96f333fc589c1551626139c79f4b13871e533c13081ed0352113c0ce84651e860c2c7c39471162637f47da8e2d0cee5eb45f64b1384c206a4227819d1e863e1c097838f1626056c71a8eeb1c5a0b0c5bc4b13a74e3c341618b129f0f40147c3906120793e1e8028f889e870554665cccb029d3cfea18928d2c593a961009265070e1cecae74de99e7e02cc8194db1962e2d141e38b709b3b06a428b4d9395da028c5974d5f8426357614395e699ff34041884cfda2ae32be3d6918e98572e645ce87fb174130561df8b5f101a1fd45c14b5f973a204c5c0448d891a2b4a0f6c62d2c9207b2320c64116c22bf44cf863b17da2d7a320cc1513562c1c5f68641171d30563298639132a2fb45824c139bd23054609863d0caa30ea5ffc6210d12140411286ea97cb2f945ff8b050c6e2c1a5ffc6512b252f965848b970c762e425eacbd50c7a19545824bd595fa18fc5af4ad38a521e9c39942258ed210bc71641ed833a07b46ae8caf1b622f9418881ef071e30dc0ee8bff042e2b4c723822506892b4e4ec865114ed08966d8838f067e04dc6d8871b03da35746578be5062207bc6088c3717fe07fc0e082dd2cf201940d484651e9a2b4c1c38651044a35e46c98bd51b3a223495a967a95a730d46158ad31026472a5ffc76b1aad122e07281bb1c8e11b4313406380e6122c031933b0c512f966578d5d1b6209841c783070856340461b875b068a4c84072943119fa084c7168be50ca218fc67f8cad1abe2e3a5f2cea50c6e2c145f28d5f17fd3a965838c011abe2f9a67eccfd1d4a18dc4ee93f49d4b276c7254cfd8ca218fc53f8e4a995f357467e8d01186e1d6c9908cae9a0310ac3b582151c5932be6d8943119fa10ac1838d5d0c5a0984b3c838f06421d6c1a280e51d4a3d0c1098e2d035234046578be90c7632c2680c76d1f0e3eb431d8b911abe34027d6cb971abe340a7c3cb09180630741e280931f0d3d0e7a18fad0c76277c9fa4fad950e4fd27a1ca8127e93a963b58ec524dd37a660a8c131b76190461f4cfd9b6209840d18cfd2bcd36de5b18b090c822e4267ecd5d03da36c4316838f064207740f7829f14f22e246088c371b661dac67e8bed1c8e01cc24586270c52018c34885091e8533f60f6826119fa4bc46db83c922d61bf4b894d5d9b6209846ae4d5f81260f146f441ed9b6209840f68d5d86120c2c0ec8262922f245c7d68d5f0c863572748c5e11d4a3a42802d0051eae05647ae500582ba40f20f6c2611b6207b42668ab69ff70e3c1908345026e1c5490e81b72cbd3f6e57e864b16c507b60d1819d089e17846d88261071e30dc3b58e2d042a06dc10b831103da3ae426784d117da00940a78fcf868a1c6c0664faf82ba419a75cc1a90a2936c61c783430e2a3ae46abc44f1c5935566aa8d571b5e193c6d84d578c7a18e46d94d559ab2355431b8d569f5b19143248dba9d730e3cb1680e501d62304b7982611d72362c5f68c369f032e4431a8b0896a72d1c5a787fd16a52e2e5c58b49078e2c725f6c21117d93ae601184d71d723dfe184826a9e1f06a4bd64eb9986e085426b802304d53a96325864313b93a464ef8a870c8e29e261bcc33240a36cc61b8db09c9b0e3c190846d294a) (ReplayFast.packedGroup 6 0x59240f6862d1856068c1df8b670aa6089407e838f00e2027c26384c9099a018c725848b0dd60e3c312860b0e32391c1a24063871e59e41308225090e0dac5b38c2b077e068c0f683c701fa01c404f84c90996133403b862d085a154c15b848b00c62d7215bc38f16ce068c0f68553056d01de31683210932355c5ea875b1c964b442ea848c80e318b41c78251252a01dc038807d03d207644b6899f0c9226b4012499f934e00924b6c99f00491f663258b2f15da16f605185bc8f332ccc6af8b090b7b0b9c7fb448b89163e045c4448b89162c0c3188b04891718fc3258b84856f1d6c15b96f2813f2d9c04f81a303da2f94316855301fa09841c7848b06861c64312862717fe49ca245cb67034607b45f2862d071e122c1a287190c4e04dc01f833c891707b431681a9025e346a1e3c0fd16ce068c0f6838f2cc64bc42a98757056e0f1c075862d03b24a54038807d09162b4a1e3c553090e2d9c0d181ed0eae0e3cb3192f1056e30445f280eb0c5a10b403181b909150ade31681e917ca4b442ea862517fe4b5a0f6c38f056e1d5c1e381ec88a71b3c17787d8878f20ac3c341ed890e0dac1908463056e06a4978838f2cc6027c0d18b67090e10b4112812f0f964b6c27287290e4e1e6c3cc8ceb19d20924ae1862b0b2616f40f685fb0d8236b433b42b7acf209841128487085a2d9c0d1838f078e533c0d4896d056e114a57ac56722c5114e5a48aed171a2dac5c48b7b0b2e36dc4b442b792da06a40d18b67090e10b411282612cf22c442298b53163a2bd415b8b7e96231ce43a28b6e88a725b40d48b11025e114a58ecba1163a2dc2229c96d034659e40d48b67090e10b42a9822501fa09841c783450e6a114c8e58b4516e62e0c5d08b1d968e2e044b48b9c9623027c24380fd08a6450c5888f3301723ec2588c48708a6068cb3c8b67085a154c11280fd16222dcc5c18b9c9623068cb3c8b67090e10b42a9822501fa114c5b9856717062e022c9c5910216164a4b6c38f090e0dac190875108c61e1a3edcb2b15ce2c9c59b8b35165e2cb43a287930b2e1fdc3ed896d12121ebc34f8b3095cb0abc34784e50d790f1e04f81a316ce121c2168553044a03f41308b1d17160f1c0d496791b621d1415c8b1f18962b945928b110b2e25a46ff8b2098971a940e7913e963f2d445d08b4712d237fc5ce43c784c2154c5b3809f034603f41128b1d17160f1c1718b1e92d3159c3fe8968963f2c741308b67013e068c07e82250aa62e2c1e382ef163d2e2e6ff8b8b16462c945888b210fe62b044af967f163d2e2e0e795e718952c760d18b670aa603f41308b8b163937feaf388c0963b444c1c78dff165e0b8c58e4b8b83462d9c2a98261071e2e2c6ffd5e72de537a605a9134961b19b4b2443c7964e2cd41e38b0c9b6f1cec3a08b9c973f0e1ca894aeb8ca259d204fcaeb0aa60e3cb3187572a2a027c3e6879926cd2bae5b38487085a154c11280fd2cf236dc0d481a315d651c45b98b83173a159c5c04b83a8e22e7c5c18b2d16fe1fcc8a182ef16f92e7e2b38af1173e357c3fb859720625bec8ef4b7396d22cac5b88b730fee450c1778b6c95d7068c0d48aeb28e237a45ce8ba1166a2e045a387fd01464734b7d90269bd351c46f48b83165a2dfc05187f3269a409a6f4d1cb15eb20243fb8b9e95d72bd45798aeb0fee472a6eec6cf05d21f625a3cb8115e6165c5d042b9968e0ae45c04db78642121c1b5846297ab2f546db4d5f95e2028c5994d579aae1934a3e4d57971219545814c2b890e10b41308c2b09b2068c0a74c2b834630aa4b4c77512d2593a5aecfdb16b935565bf8b7b0c962c02615c55304c2121c2169687266e58b2569c9171aa906ee19f80e501d60c8472381bb09aa135cb218ad296cf121c216855304c22d9c0aa962d283230aa67fd11320a6056484f4c2b82aa3e1c0a5814f003e13641354b91a226414c0ae8f7a96cf121c0aa842d0aa603f41309687025e55745a78b5f2226427c0ad8f7a96bf02e405b94031e9d2d3e7758ed702b63c32589d0c5217e1dcc86549a98ace20248e54973898e132c2df489da74a459a243c22501fa09841c78e2d035206740d1871506860d140759687025e121a2a9c0fd04c20e3c2158e2d035206740d18715068a03ac097842b1c5a1c541a2968706860894243cd7f090e0b0ebc3876d0b2637fc6ee80b91ca907b66f48fbc83bb10ac1098e2c81fb03f4266826103ba006c7bf8d9d01fa07741c7807308ca51c422784cd04c22adc19096f306861c5471694a5042e38da0eec0fd099a09841c782c303ba1c5458983bf01d609840f643bf871e03947e742c3956e0d0a0f6c44f03da38b215cc3c716350ade3f98b8281fb119407e41ed857606f4b11826a81fb113c07e81a3077e2304b3282b71b3a154c16182b9014206741c783430e361c540ee96f301ca03ac79f849903da38b40d4812f113a590c7a68d1b1b1619da44ec5930b7a3f0433f91988aa70e3c1df83430e2e10bc3f487eb0a0a3ae2161cc2b100e1fcc5cd42b9856e36741c783bf06861c54b3288c103463cfc07e849903da355c0ce82c303520ae42a98b7d113720245cc4553900e2d7a15cd0190cfe3d4215bc19d071e0efc1a187152cca2304b7981dd034603f416e8261135a2d3c5788b9717122e7472484211666028c2a982b703fe)))) (q (q (ReplayFast.packedGroup 6 0x2c6c4d48b22891b3bac05c8f5c8153018c03e8079266a018c1fa9637025e01cc03e844d033a06a41df809f07f20e3c19083470e2a48740548d0104c201f42468fb71ed646b425b8fb4891b02d425b8551115e2f8c81540a981520984245cbf3078e1234404848a891b2fa41738c4e89172fac1738c50890f20243fb8cb8878f40c405a8fba84c32afc13043bf88ba018a130cfb704e63daa11ac1bd2c4609a2119c4d50049083e7bc849b1eed082e1198b7883db0dbcb9141bb8a5a42fa0dbcc8d1846024c1788f7a82f73eec0ab908881fb02d47ec409f80c60fd41fc86be80ef016c055407181d604da031c38f04c203f403181a9033a068c0388077013e58b41198136813f59e41048f73040e082c06780eb01ca5a1c097809f02f60094264928d169e2ba4662815b16be444a0bdcd8b2c8626844c989a5135a268c6db85670206150204fc8c1046a592203bc06300e20e3cb3192f103ce03947878d8a80e30e3c07e806303460674130807100ee598c97880eb01ca027c0ce81a32d0e06a41b3836f02f6084cbd6953682f704bc0dd407780e20e3c07e806303460674130967900ee1d444608825068a5a1c097817b036e06eea0c8b5f169d06de0db836f042606ea0bdc0fd03460674130809e80ef0e3c07e806306ce06a423387f104c201dc0bd820f19f6341c0f68c04841f01c407e81a3033a09841078c03013e0bfc681420f8e8201c41c780fd00c60d9c23387f1034606740d48261041e2ff42b3809f18020bbc17c85c917de2f6c4878d01299e255c6198774841f03f40d1819d03520984107809f05fe33e204fd113013e04e40ad8cff2aba3dea107c0fd071e018c1b384670fe207b20bdc077071e03f40318367035201c423387f1033a05ec3a083c90f260adc889896512be259c4a888b710fe083c1a2875b07460efc57a8ba52cee2f421dfc0fd222606745d482ff17ad0e8e21083a2841f033c0978efb02c905ee18d807700e20e3c07e806306ce119c3f8819d035207fc1078da9186229c45e9875f0e760e1c210813b077e03ac0728bed1b4218fcb3a894d12aa247444088ad1126040c6c883c706860704a03822b24ca042c05b859102f50f1e38d875b0a9a367c23f8614877f0e1c1c7962d068a07043ad8d9f0c9659dc4aa889304560ae60328136841f01dc1c780fd00c60d9c23387f1033a083c5ec8bab03db159c0f68b9e841f01c403b81a303520674130813b057231142b3820f2d0e42fa15cc26101fa06740d1809f05725a1c85f856705fe36fa15cc261033a068c0d4820fac5a332ca0c8f86813f427cb43814b029e2e4400984cb013101de038838f01fa018c1b384670fe207fc1309679013e361c67b8c25070e083c1e28c8f299e35f4325967712aa224c4a08d8305fe089c38481c10d3601dcb16420fa2260bfc6c1409f80e20e3c07e806306ce119c3f881a3033a0984b3c809f179a33d4210813b07921e4c98890ad117e5a1c4b383450e6a0ada04fc071071e03f4031836708ce1fc40ce81ff04c259e439b820f013e192c31f865105720f2488982231e1a04bc1a2875b1af10ae6b3c838f144233bc678875b17da0d1204fc7f10e6e59d44a78909056e027c67942b787925a02107cba317f6108409d83c90f263204b40409f8e6e1fc41c3967505fe2554889913d112625041e483dd0a8a089c3848c61026e070434d8077aaba0aba038c38f01fa018c1b384670fe2068c130967900e201dc04f87a9041e2dbc57f87372cea25544a08b6d05fe444c3848db10d3e533c5b5420f871e03f40318367034606a404f87a900ee01c423387f1033a09846db82b9056e16441078af1172e2c242ca82ff16ee44f4be084b102150ae63d4838f16fe2df45808aeb05fe255488989410572533c5bd869f0e110ade3d48db70fe20adc5cb8b0905fe44f489d85610aa2151498b8f7a856f159c3ba890d0b8d083e2b3877503db255c48785c8813f01dc038838f01fa018c1b381a3033a06a423382612cf2027c5cc882116da2e5c5a68aef16fa2e6c39d859712d1027e03b8071071e03f40318367034606740d4846706de0984b3c809f041e598c9788821036e03ac07294070b260adc72381dd16562c9c5968b3303da2cda15bc99b134226c44d281ed1359083e0ff9679135e2cd45b88b9d16162e04109820f1b6e391c2b382ff2c5a070471f409f871e0d9c0d1819d0352119cb3c82b11ee6027c15b8af316e22e745858b810146159c1738ff4856f08440d1819d03520d9c1b792f110422fb4726899b134226c44d289ad0b2607b639d8968813f0e3c1b3819d0562119c3f881a3035207fc1b78321013e598c41092ab0dce52942c982b705de07b215bc6cf0d9a2e520f6d14712e655ba04fcb9d16162e4c1c382e7127d01de038838f01fa018c1b384670fe2068c0ce81a903fe0dbc13096790ea22304412882b068a07040db80770376077402d97c1161a07b404f8b5117422c2c5cc8795083e377204fc6e7013e2bbc2de8b06813f0bbc04f8b8d1b261b3c7fc41ed95ce2c9c21087da813f1a7c39f82ef1d3a2d2c5ca8793083e25c203bc1b706de085c0dd40718c5a592403880fd00c6068c0ce81a92cf2122c6808f731aaa1e643ec8af915c62bfc2b380a3204101c61c7806303461d6c1a2812f0c5a59243208be51a3e2fb2031c1ed0c5a) (q (ReplayFast.packedGroup 6 0x236a549d24b284126a6296811d0056517463788d911ba07143e7884d01b6002403749a7809650ea4b6d10d057e4e6a4b4c4e1287524fe24c94d68d170a7c345490d921a0bfc17d8b56921b2c1c1808afa91ef2bdc0338a92917f0114aa748af8632106c91487d891370e5c3c24881872e20bca3d487f885e4e8a389c73b0a3a1c4a3edc4372e911f663a183cf06591c463a796a28e17161c2dc452f8e161c4429747b38ea2592a3ccc75107220d1a08ac1152b3d1dd608480628e5f245445347258ad203fc1a746e78e8e0724ae4822a8d7f0fcca6e469d8e820cbc454884311ee259c29787110f6519566bb92f30d85185624c85128b2f165c02a80532f05165e040808304764872193c5c50b2d0a767368097812e0a7475543259b72067c05542a7893e19fa112c49f2bd1053e152944a812f393c153804100ea08946e3835706c60d941b0814f0d3a57d412a80970e5e1c7434d860909ce1cc43c492911baa14dc6088c370a5a3d3454c8d710aca35ea112c07506c6393c15395f506ae053c12a80970e5e1c7434d86090082139c3988365252214dc1128e2b1d2e14b408e8ac8844b1c741ab8789186e2d04392414f854e139c03a8e61044a053c254849f1d01089672782a709ce3984397871d0d3657d4304804100ea1cc41b282251ba6371c6e485e90a9a375429b852d1ae214fc2b08dda844b393c15384e71cc201d4020941d0082158426f971108ee234c46f8224854f1854727414f9ba6126c6ea4075864a01d43648e4f2a861cbc38e8327029e181c392961327a248ec15386bf012e195235fce0711563a2a32ac6f11b5e184409e8dee854f0a9c75e464989c23b2a0a7c3271c9e4f440a743279d9a393a192ce4f1d9a393c19293d11ced0c9603a86c90e5e1c7434d8609029e025c73987250de2584c6d786111cc9053e38e8e4f096e0934bd985170ba2053a03ac0751c9e2d0473d429da7a2393a03ac649053a13e403a94d71d5501d614e8e4f0e3a1cbc25b86550c0e01d42b08df880eb1c741ab84b70f121cbc1b184b30c4e1264aa1872b064a0c9c082867f09ca3c2c61b807b00ea588c36092bb0d79192614e8e4f0ac2185609e8df88b7b37cc24d8dee875f50fc64d429d8c2a192472783af1a86550c1b1836106ae0d947058e7b1c3a3a3475d8e9f0b7a0a74ab9849b11c23904b4e8ec88c93393c1d78d432a86192425b86550c2a39ec70e8e8d1d7616f47208ebf09c2238446a945a8c93393c75892210192192232ace4f27be08fc01f97528c93488426684fb0a2e1cbc39583610dd21bac3f58827062a0ebc12695772605190647088d528ad18565a08e4e8b7b39ec64d8e9e8b2f128c97045958cd6144a2c9c4b72ab5159e24a8a9b1a7515063138c368917068405543f9808635fa1e3c4ab02090a9e09e8e0084c300cc56b42259d463a3c4238e8483bb138c9db41b782e655420a7c71d06ae1e1a075c321064e4972072c8c70695025e9c88d8f1ce501c637487e880c701c403183f507ee0e3c07282a7012e03ac96140e5829e018c226819d08b206dc0318459029e11340ce80e4836f027c7168e5101723762072cf7b1bfa03920a7c12f0a660c841c7806307c20fdc0ce844d025e01c496181df03e209840d4845908ba0fd4b1b81dd07f208940db9143226a3dec829814f0a820f1a0a7c157213e4ddc0a793a3199244ea1e3cb6916ea155c5bf422586420e3c03183e107ee0674226812f00e24b0c0ef81f104c206a422c83f52c6e0774b268c1d0ace44d20eec76d2c864f0401292fb26ee14920dbc071071e04bc96181f12c9a018c1fa963708ba11340ce845904c20fdc19082f10ace07746fe8fbb2782020c25b8fb51f1e1dcc55481b683bb018c1fc83f707ea09840d4845d016a0674b1b82f10ace01c41c7812f258607c4b26845927d6122c1e38e1703ba020c25b902b044a1dcc95281b7836e2c822b3cfa9016a4fac81045538aa62c245b18653172d154e2a98afd0c9e2c1a2a9c6550ca22d822a0c541173a20345cb45419026226a29dd1611f25123625b8604877f13243618608841f083c7ba42c3885e1faa105c7a124ad01c603895fd00c60fd4038958b041603bc3ae83bf058638b21dfc44d00c50b0e391853481cb0394716420b807e082a131cfb71f1e17a47b54071835201c2112d11b017202d40ce853b1e3101c60388516813f089404f8efe84c31d44031838f04c101c6031838f00e21d44130c45d0f0d08d60e390fe844b02e405a85511dbd039676b80b70aa23d3a054d0db2722434a038c06307ea0fdc1c780a900e204dc0ce80eb08b2113404b8e511ef63bfc716809f816615447fb407180f201f403880a9013e018c1fa832101ca394411290d9089a2de490e4225a27e44d40979053096e446c696852d191101c605481a900e1039622c806280e3018c1fa83f7071e0394b1b8071012d03960ce806307ea0fdc1f080e500fa01e499a8225029e052c26c9548844b04bc031844d07ea0f841c78321068e1c5438d921d019a08d2072c063089a067422c83f507ee0f841c7813701d6039411a82251c5a0b0c0498de6846b08d40de821304c502a61df809f00c60fd41fb83e107f20e3c0d4819d015204dc075833b2d0e025c1308541091a2ed45d88bbf13522ef22a0cc6718c631844d48c64891b123409d8b171642) (ReplayFast.packedGroup 6 0x10cc6b58d0f021a354c40b8445190a0484a8a80e91ada20d4b2683d31ab645bc35283eb119e33b2090c4331ad6343c0868d53102e0e0c2228c8516de2b0c0d88573107204841a5916f119210144a896711ad904861e981471ad904362198d6b088a32145b78d0f026e356c08681a503362b0c5e48121076a0f2c1dc83d319b633b46b6838d0f3a1d5c3e6834502ce5462090c0ff08360e0c22088c9114a21c48fd8cdb071a04840af950b1ada101457e415f8ade352c3ae85348243033c07881230ade352a086c10d1a1e10cc6b58445190a2dbc5b283d10126112c1e881c11196225c141410d886635ac09b8d5b0e7211146428b6f1a1e078c66d810d0eae35b440583d30d4a0d2c46389090f7104360f18cdb071a10cc6b58445190a2dbc6878343068e0ed4067817116ca024c0868ced07da35b4405834b118e21ec0b2410d888a32140f18cdb071a0d0c1a3817116ca024c06783b5086635ac09b8d5b0e72343c1c18b6f082e110446488c712a221c443d810d02be352c09d8bc9033e2b0c2b78e1f024218b431880651ac2083412a41e3826e356c68784331ad611146428b6f079647ec45188c7089504de68784331ad60e0c2228c8516de112422588c9114a25444148cdb0e7a0cbc0678137034a2b0c9828d4b0eb214d45b48778826f343c2198d6b16de11146428449089623244a8882919b604dc39e8383114a0cbc06786bf1196225c5b2809301ae352c3ac828503c6180a142c69b050904de3168b69299904261cc810927fa04da414c4331ad6343c2228c8508922dbc22588c9114a1afc463887b071a5bccb2680cf02e22d940498164821b343c1c1958b158606ac6c6810d1aa11afe0e081e92cce336a225cb69069511261e9844b1ad910ce2228b6f1a1e10cc35f84488e7f250438446bf990a1afc6b686a507a6359c407834b118e24243da46bf873620a492344339cb6354a0a3c3b907a233b45b2814708661afa225c3b50796336c0f48c7c88934aa46ad444596de343c6b384491ad6145c1cd84450fe2203c9238d6c888b11146b6873f06962324452844b2c92336c5b5874306ee546c5b8473f87360ed41e78b6719b5112e3378d5b0d3e1cfc3348d611242230c49991fd19820704225834b076a0f3c4608cda8897231c484825d19da0ef4b3f444588965b744148cdb1586450c96492d506f60c143348d5b088a33046b088c9124224ca224cd6716de343c1c188150a2e11245b6844519b6232439e89511b121ddc6ad862d0c6e07943a986b927fe3582224cd0f1ace20541c1876f1ada20cc39b9143060a330420c844916c223246ad88a512a207943bb862d0c6e35842ea820d0c4a4b4428094e10c061d643ad8d4b19b60f3c5b94445889211145af4b73a02a2dc65908ac3034a2d925b7cd0f0602359a5b6c4031b59111620b8445076a0edc1de8cdb1b5a35b2224c2eb083211225b5d2a31a9525961c9830b08cd257e0d085168a6b159428fc5350a3e354215bc7f1076a20ac6b38d6d056e2dac64242b78e860ed41fd83e316ca33b415b896512be229445b966915d203445e4819d15852dae35187430f6a2594452966b065a356c0e292a918312da640a8d6696cf1d440f0834296c30e0c22492ed1b112d7e676825d19812d76366893319061c1a0b1c16101fa058a5a9c37b2cd12d4606b80d312f92d361c583f508cd018e094806296971dac10a837296931b9410a86ea968f1774313847100492d1620c820106fe52a25a0c6890dc91c368c78d2d21d117c6025811d00dd17be2f7870d0be12cde05a914e966b2cd42f380b522952cd605a90da962709b413248ff81825a223edc4d12bbd0cce254867e864b08243ed41bb8bc6129c19941579b4636944058d2081fb0c940ab80cf012205547c38eeb217e03f484f954308b206ec0d98517096e12cc03e90b30ae20a8c18b41bb82ae03f484f8091019e0c9477585d10b9a430c47f8b35019e42cc29981bb16252cd67c382892cb503f60ab83251dd62cd42e885cd218623fc71a8e33019e42cc29981bb162603f49af93eb086e067c0c297309627432c85f90c52c7a575a47fd0cb217e126425b84b3162642cc85d84e10376517447f8576966b42fc28b8499096e12cc86290b321761384a2e88d311be02d47ec935f292a032486191bb04924322599c49b28b92cbe2688514965b087c8554b2b8ee615da593c7d309e21844803930696470a3c9a44af195e2429a192c157064a02e484f432582ae42cc04880cf1f0e055c09e90c705465b5c85f821b02ae04f486396cd218602440678f8705461384017811d095214b4aa2853311a6237446f884d108e01bc85d80b30126011c27b8fd9064a2a72590c0d7065d041e083843b241d2c7e35986b709b52c7677c80f4963710a4215934496330e2c1c981f8962f135c0118b11885210ac13542ad89ae13241568b08961b132400b809a96170df46344b0995fe1b0a582c7550a612c0e3fa8a389603135c26486c295ff1ef43e1936a95fb1d5c1a245b58b6a578257bc7392b8d2bd60b58b1895e71a242728dc48d1739843454af1827a45aa577c28d062d2bb6139911295d743d43614ae98f260e8a573c69907560b4a571c4f90b0a136a569c5232c092b463b98d628927139492a406180c2188424943a5807e0e9255fc4b715a12a6e3b98a99a906))) (q (ReplayFast.packedGroup 6 0x1adc2f0809f077602c470888d311be145412484fd09ee082c059901b2e1240ba105cf3b1dbe589c79240b1813e082c1dd8405016200fc2fd86b70a2a13f427d84f72c2211141c280b3065d0e161c2900a888b3c6c78f96e51e2d101635b956e8777010c35c93e9080a37f41dd4405813e1adc597820b0162010c00b85fb0d661adc7608ce92c223ecc7dc96e51f39082e021820b1f750eee00b86b30d6e1012105c09f07a2126401f80270d6e17841058e1111a6237c79e84990166145412484fd09ee40ecb81901e84173c84059851509fa406204fc7530d721adc35983d127d211143b581eb002e142c26d95350f9258142c596d70416027a187c0fd20cd082e022803f077603f4844905304163b9a04fc1eb0ea61adc00b83d10a1654d43e486b92dae0eec0f587530d6e005c1e8850b2a6a1f2435c86b30bc24fa422296d709b61dacb02858b0afe1264022803f002a009c04f830f223602e478c430f9c22234c43a934b04d20f4c1cf8ee727ee3baa04fc1eb0ea61adc00b83d10a1654d43e486b9061e1acc2fd85f72dae136c3b593e92c0a162c01f80110c4a54f41b683670a32065404f444587a200fc00b80110bf61acc35b850b09b60d4424b84b8861f0f4401f8017002217ec35986b70d724fa4187850b09b612e42d3849687a3145c2e881eb07a217dc2fd86b30d6e488c9df8ce90c463714609443396924b44372440595c613e4a9a960487a300fc02185fb0d6e3ed428984fd1bbd0f2e415889a861f1dac00b85f70bf61acc35b84ff09b654d42c2960485c30b841878ca30ff6327a1c2c0b31e2d0cbe80890192dca405a187c801102632e2170ccb1196a1ff464e41f1816a3b82058c6b927d20b8424c87970ed21f440f88045007e07ac0218017004e00442fd86b30d6e1ae43a987a90bc2581457183851d8213442c5832f274621fc21d843901621f2418785150b860f2c1dd84e108f2236c48083d107a702e40598ff687a33cf479b8f2d1dfe1c0ca3a43cb9e960f2c76e80b51df90f2e2ef8fab04462fc21ddc03f008617ec7dd8ed71f6a3dec105c70304150cbe3e0882102ea3e1c90683bb062e243488942e1865e0b841c2cc7b25610b86170881f0d6e55f2170c32f0f2e1da40f881eb0bee17ec35986b70d721d4c3f583612c0a0e14170432f802e1acc35b85b1065e1414a81432f8d661adc00b87970ed2143c959836115c65812170c7970ed20114021801303820b8422392f329fe1fbca2787f10f822084b80832f02ea3e1c60983d085c30b841e543d196c60eec96f8b3c8797005c27d950309b6207c9d183b986ce189c97a438588720d9c00b849915c61954170862724910b8600885010922148c9ee420b8f7a1acc35c81eb04462f9c0f885f70bf6070435b875327d20ee41ff8c0b05c20e145fa843904150ee61da8bf7002e2c1c1dc8c0b07ce226c6008c3f2cce228445b83cb188610bc105c20b2a090f2e3ca87fd074630b40d08ba68417005c3b487e904164f3a1dccbe7087a0b842048bf508620e143f486df2a0a161495c438598861e0c5e043518eda1e6c569434f8c1651340fc434781f22c7446043458c0e0a7c300432f86ce1f84312432589da4fca15bc39906490a163cb874b103a1f1a141c0fd1ef508ae213845283d303545a941e79bc22c82092c7372a121de41a8812483c74b8c11741d9aa1e13120d8c5210a6105961c3837d17f10586216842b015d057e07f841b1159051e1c2822b29f22b1209bc37b01a21d0c1ed894682430e5c3c3410d865a1cbc8fe40e981d2343c6ce810c81d31d346ad875119b61d2c6b6843d06ee04843ec81c901d104860908bc90e9635b43a88cdb079e0ddc45188c71ace203ca8b4123901e0bf42214121aac604363a88cdb0e9e352c3a58d6d0e362b0c08687f1024604846874123821a1fc43a88cdb15860dec3a78d4b01aa1d346ad874b1ada1c5c39a882f056e359c6a9869f0ad2565434e8b65078633b4a868bc90e4a21bc47a89090a5e1eba090c37b01aa0f3ca8d88a9114621044638161176e48546a88bc90246051c2b48d52821b1d4466d874f1a962b0c3a58d6d021a343c1e7951b114e210c48a896702be1e2c090813682bf0d743a88cdb0e9e352c3a58d6d2a3622a448788410e3605846a8854b0b22057c5e481471aa615a440885c682c31564080834e828f044c7f641218ea21d3c3a5810d19b6352c5618d6d1a1e546c45188c7079e0dec0a38ced082e04820afc75119b61d3c6a5874b1ada546c45188c7079e2edc4078d66828f343c12e8cc1083204865b78440821b1d4466d8ac30e9e352c06a874d1ab61d2c6b68717250218b4086812112be2f22090ccdb1a962b0c06a8b53115221f442088a1116e1c940908d52826f18b43a68d5b0ea2336c3a58d6d0e6a321435281cb0bda1c3c3db4121834e2d94574816102ca33b409c80932a3e0f8c642410d86f60ed41ec83c3190a33b4214896504ba3064660820100ce1b9a077c71b2eb503a60748c1881cb0cbc45180e481d32dbc6878a4d088a32142198d6b070604346a988170242336c0748b65036606bc1e8834b11922544a898d4b2b1603bc0f481d903ce356c39c87790eee157431881091aa23584617818d25f5048640b83830e7a0f2c1a588c9114a25448fd832f2a261de46ad80cf1a9615743ac851e81d3) (q (ReplayFast.packedGroup 6 0x1ba41c98467041214d443fc1e504a118fe078862d0f3621c443d851f0c1a0f4453b8a8714721dcc1c9887f1cd218fa43fc0f109ae132426786c3151207943f996f104a22a2c1b3820900e11e6e26b84cf0f3518fe35c90cf0992133c57f8df48a3f147c31f8a8690f718b43c2886f072e28e431d89d290e318b426b84c91b8a21c231ac62f0c6a2772438c55d10ab18c43178a868abb10f41e880f110aa1572437c39b0f091576316846f150e171c53c87030c061ae47218e450ab9215621e862d01e211bc3b788150ee61ffc2e38a7715161ae43b48797219e39a4b0248398ed21e5c9b547d986ee1f6241ac0d5208920ae04d882996863e0c7ba826f1ec91ede23691230c22445a36fc46d22a618448ae45858e9a181a1e8c2dd053a132407885850f6e0a3486786df07a2133c6fa46df88da11c43118e671cea1b7c73e481d8046005c96992d503e51f3654087fb150918fe31f89dc8f83280c5028807140d1ede1e8858509ae1324267846d0f6e10cc3d790cc8f73135c26486c3060e171a3c2c4d709924be43c2874d0d791ede264947e8f5f1e5c97543d18b0a03c426b84cf07a21e6e73a879b2b1a39f23cdc46d1cce1dac36fc6110dee29fa1e8c2dd07a1161616e80f10b0a1b7c1e8c29d07a11b7e26b84c905461b0c3b387690dbe180c5458a870ffe28e236fc3e70dbd1de607892db11821e5c301475d89ae132423786c10dce1e5c98045c78b8e2a24543880b14711ce600e84cf060e02b2392c72514de29c44038a6c8e5f26bc4d5880713591c963928a8910262a32392c80d10122a1a387c5b113551ade3018a8b0ffe2a1a2c2c0f10d6e4f442c246b7802e494c00e923509ae1324a1c87670ed237b46e88e3b1cb209ec37386b70d7202cca77958f1c251b9e4fa89ef0ff627c236fc4d700460a3413446038c06200c40a8a8e8d7f1fec5044585851a161235bc4d70992133c35e86bf15162a243f986b7150d1afe26b84c90d7a133c35f88070fea1adc54746bf89ae132435e84cf15221fec54686b78cda535a34ec69d1006203c548469d95161fe45444603947e1fec51d45df80da263a2e3c5c7147a201c51d45c7902a203c54645b18b62201c40789ad034e28ea2d8c9af151a069c40a8a3c8b4f54149e1866b25e9161626b84c9004611bc36086c32a024c022aed0cf0f2e581229ac4d709922c22297c4c9099e144a290c07f1a3d147e31b863b13bd143e32889da8a0b01fc051819d13851316106862a88a71d5c0fc444794ee27643288a78888b132400b809b07f60262209c3050dd10f4626b84c905462c220f1c38703c507c6a3880f881e35eb40788f3d08da03c42e6841323263794237854903e2005c01083d10336067c07a84c5149e29044c1806713aa49e452c856523950f4600e84cf01560f447dd441383e203c400b955d26c606940cd81a7232611b46f284c514823cf44c189bd145e12e4033841b14ae275418092790ce229645b08a52880b1a0c9c893b487a302cc81841f18a0a3eec295801708de008429992770a621d543ae8445292e464c23680f11bca0074267844707a25eb40cf81a90156104c0f89143054604121e8c0f122de0f44202444789aa13242678021029a067c28a444581e205540b881672326101626b802308da13840198de508ee237442c8447012903c6237846d080a5eb42e685492396114c28285330a623e9c7e0844501e21d5429f8171034e284c533916f079e28c2229c46f08da5eb42e68549080a005c8c9845326c611147d38fc1098a5df2229d19308de11b4bd685cd0a92101400b801d08a60694527808100fe260c93c856514b11416aae853289ff005c00e963a88a73eecaae84c4880b1324267851508a64624236917d080a11c400b846f003a06942e6808100fe15248cc84b724f24c0c29f919f14c6299431b8a6088a71014264801d099e114c055819b0a29114e26484cf08a61452262d1cb0a5a4222229c405098a005c00e81a5010201fc24c84b708a6041411f82a3219d131601984e1080a055400b801d099e5eb40d2819b010201fc0558499096e13143e584530cfe08fc867826d012a214c46b94572209131600b801d00fe020424c84c508a6135c2648017003a00849e98105047e1af4b79823d01f113168b784d70992114c08286c304da422476c91ca88a72a9c8a1444784da50da202c4050122135426484cf00425eb46488513096e11140bd8533088e067c0a6844b81fa410a223c46f08da15242388017003a01fc93c9303088e472c2248a650ab22632224c5570ade2612223ca5714b2295431b91e4888b005c23780210889101600b846f00421014222c12f2c35101629989a12112464c29691ca87a3135400e84cf08da056c1e89031219621548c991b71d6e3f8c05a9143119a04f479e91e9093e535c33f862d09710f460ad801d099e48cc86543bb80ae014c2a64385a98615e21a8c15d23ad0b6634783a9052e0b64134432f82d6060c9bb420b8d123b0a063c4e5053e1b0a058c0f7018e03ca021c4e50085009e05886b90d664fa401387c100221adc27b8ce906a2125c3b58df4816317ec1e8803f0971027e0598fcc80871744ade4027808617ec0138fb5013e009c01f85fb1e6d027e01381eb002217ec35b86b9017202cc89e902b062e13f424595bc804f0f4424c803f004e) (ReplayFast.packedGroup 6 0x8be036966107a201b41fe879b024e086c35c80f108e2008c00b84cf08da19dc117862b29c210acbbb8b4d16320ab41a68a7d14ee10fe3fd8a78869b072487442ad9432286c3fd8a1e845f049c10d86b900da0ff443883d108e2005c010846d085e1e5c9048b4d08ce0ab41ca943301f20d341748a771432262c1178a56869b005c01080f913fe27dc4bd89fb045f072441a406d80da0a5c438843f045e049a179c023002e5a92036c43f024e21c4036822f93ce0bcc51c406d80da08bc1a688c10ad7171c078434d80da07bc26b8643045f01b4438843f024e143c34d80f108e211b435c8a3514720ba437d822f13f207042f78913123a254c51b92090ad501b614c8871087e049c10d80f109aa13240118017141a01b435c8a3503f228e40e482e90df63d944fc90ed04ba4d3c05a8fe080db135c26486bd087e049c10d80f108e2005c00e846d0b8e1d34ad396a30c2619b44c087af010a01b478b422f81e223043bc85c6845308bc1a682288ad751c42b5489793ca07140e38a1490e30f4488d47af947a03c4237846d0b8e28e4330880d0fea28dc5198a3f090215745184613945a19b42e3443f8a1e0f44078843d087e184c88f87af10e2210c2e3880f0cda292a438c4cf127d210e2e3866d148d1ebe21f84d70c87132435e45df8bbe292a309c2fb024d17ae20183ed04d110fe09383d1087e17ac9f88afe8bd70bec722443f824e0f442f583d101e210fc88d45eb85f6443a156c023002e17ec0fc412790e2049c3a587670c26005c2378021248e51c49898357073625e457f89cf076214c44e889d501f20edc06a905c824f184c4388127055a143c34d80f109ae1324238846f08da1ebc321920908721b0433b950504ba2db42c885eb0706205c40a8a6d242216b44e18a63020623e435bcb0514ad17ae2378a79150e2a045138a1b1032174c1bb83b70e8e29bc2f5891b108659f406786b714b21d5429c46b781aa2c844c681a51359190e07886130c861ada3d7c6130c8603c435b88710d720ab42fc84d708e2008c23792b904d1184e4388643055a03c426b84c908de274c30987af0ad61da43cb86c127d24c02309c64313a621c40788a390c26232c30146138c8621c44e98b6d141a1ae451a87471472049c287869b01e211c42369209087228dc95995050ba61b242f58913123a184c1a68353112e232c51d48978b2211bc4098a330b5a28c447c8b05145d21c643882ad01e2190c46785c690e3190c44b80f0824f190c09389d301e2135c011826b10e223341d889dd102a277a466c0f113c2203c4ee4127855a135c011826b10e2049c46783b18f3a43c2093c87109ae008c13592b10c860ab428780f108e211bc0938a3b0ad6483496792b9076216444668a3918fa1d544098a0d145e28cc1be92110b5a26ecad68a308ad7180c51c4127855a190c47a80f10d6e21c426b802304d64ac428783d101e211c423784cf241a4b3c95c83b10b221ba4466866b18fa1d544a38a19150e291c52b88170ad629b4a9092110b5a25344e18a63256a049a4a3c4d5102a20641768a1b14de443c86992110656503c82748f590e2135c011826b01e2133c4fc88f5141248341d88a030dd220543348a0491eb200c50148cf89ae132433786bc91970e6c923478593f20c04501464387a2135c011864307261e1446582971601233626b84c9099e1ba433286bc9197190c1c983d109ae008c58b88c388ce21ee1f383fd04d11ebe26b84c90cde1b02321c7af13c6190c078886f93ba1fecb3089de8f5f1ebc32183d10ed210bc2338aff07fa4fa23d7c64301e20d641cb89df13ba1fec40989e313ae1734a82464381e2278426b84c913ba1af4403880d13be536c4eb42ad81e20ab4321886f087a0e5c1c9887b0f5e2782437c0f10b8e21bc44bc9dd13a6203c4f04643855a190c28783d1223e39cc73a80f109ae005c267802115fe456421f887b0df64674372879725b650cc46189d3141a28bc1cc88971301230e00b802107260e544e789d512f2225e07c92fe90f727741c98a38855b0ab4078850f07a2447c7398e7515fe456421f92f910f628e451d86fb0c06204c8ce8797146621543f594330b5a28bc8c18557146121ee1e887b789ae008c3c2d7770f6e119a156c0f10f0a1c942e38b170a1e0f4488f8e731cea0074267846703420ab405595711f2521c626b8023052e09923dbc42904d5190e238846d2606189c1ad864313c203c44ee87850f5f201c4ef46438c1a143c1e8911f1ce639d40788aff0f5e456421f86428f5f11c4236876b0c4e2bfc3cdc35b2505190e238846d146e4c0c4e9463f88e211b453a930313b115762d685488a1f18b426b84c91b8a0f4407887b70e06390c316879b0c7e11c4236850f0b8e180c57f87af0a6a4c0c748855d146914d6540864314e9143e31683d101e21edc38186f7224621543cd863f08e211b429a835b0726189c2878a8090ab135c23884cf08da0ee229ac3d11c8603c426a80170042119caf88aff0a6a3dd43928b4d07c60fec2d881a902a203cc18747b781e218b43cd863f07a211c400b801d08da29fc981862713ba0d8c1ad8367042a1e145018e910aba28e42338aff0e4a06a403f898b05ce019c77e463f90e221ec42a80f10c5a1e6c438887b0a3e18341e884d7099e18fc38186371c861edc51d8a7925ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec35285b314310fae07887a903fa0fac2e38023002e1b7a1f5c0f100da33f426b8023002e155496a83eb03f5155607887a903fa171a042c4d7010a0ca41a6c06d0f96101c01183f304d1021604281fd0ad50bde23881c5038e287453d875b0c11021619485ef05ee02141a6840111810d360428a1d069a0e6c3c3806d0bfa29ec00b80210e9e296c2aa898f0e1e0d1c06a906d0bca41ac33990650ada292a2aac74f14b60e6c237846d0f16570c93c866914ce292c5418555090245da1a6ca1d00da17f453d834d13c11d7648e86f312a51ce63a785308e1f263c00b802114b60d1c41a45fd88e217f2042c06d01e211c400b846f003a1c3c0f792d50e9a28744f086010cda1a7454492b905fa28a41db96a30bbe0214783829b1df91c3e0118017004251c450e81f907361c3c538947b24f2296c52581a5131e03e406a856d20c91c3e07885f990322a2217bc5ef00da008c00b89f30bf21c3c53d81fb03ee4b4c1208a8905ee1a84890470f8046005c96a86dfa8e207ca2fcc32900da11c42fd85f90bfb1d3430445fb89ae008c46083eb87d609a22fcc5ef14f627cc0368a1d039643ac3508a888bdf0ca403684d700461f2c3a587c50f3a101c13445b3a1d6072c4f7432983fa01b4078899d0b6626b41948811100a26bc4d885398e961e5c3e243298b6626b4194947113310ca64d285b3135a07f44ce806d002e11bc010832906ee17e44bb80f30bde26bc3e5874b076a14e43e2952313421e744d88749260a266c56088a08bdf07f44ce85ef01e117e62d989ad03fa267407896dd135e17be40789aa8b6707f44ce80f1102a26aa29bc0f30a6d07f62d997ad034e07f403680f10f9633f44d745b383fa5eb40d081a7004213540a685b3085e132400b8099035217bc233838b01e604822f7d7ad034e008426a81a1029a07f42d9920d09ae008c13597ad034e008426a81a1029a07f42d9920d09ae008c18382688b6707f403687cb2f5a069c01084d5034205342648017013206a40fe806d01e233f454489af15223e1c3fd80f511022a32208ca8715161fcc54443f58ffa2a1a0fec06d01e2135401084590bde07f41fa83fb07c60ff40a885b3088a10440d4841102421cbc4cc89772236220438089a101aa41b2208c121135e20344d241fd8992133c2fd85f9002e11bc01081fd01f62c142d941fd89ae008cb7585f9161a17bc22c81fd00da03c420885fd13e620343fa89eb13ea1a5e2e692ce8bfb5c1c20883ab0bfa1c043518f75209e26bc1d480fc8bfb008c00b8e7922423e549b5827121d617f40fd45f989ae008c11745ef89ae008c2fc8643045e17ba321c4c9099e17ee0d385148bdf3c3c00b802101e6135c01196eb161a10441d485ee8bf3135401083f507f60f8c1fe81510b6611142f7c121135516ce0788017004203cc07d81a90e221c92229c023002e1d4c229452189ae008c43d450f80ce159457b450589ae133c245c42b1e61111e513880714510f9634f89ec8687132400b809883fb07f426b8023088e5bac26b8447004607f41f280f125021c9426a8021068606840a643d18b664b3a1a1c0f125021cbc39281fd002e00841a1848b07c20f42245c44709ae008c1344447a50207f407884d5002e00841fa83fb07c60ff40a887250e5e0d0c1e8c1a901e50d0e222812083fb135c011834303fa2ebc185826483fb03c403681fd2f5a0f448cd86f3050a46721e8c0f100da07f4bd686fd0dee4684142c4c9002e007423681a900fe1a5a0fec1fd050a455a0fec343051607f2142c34303fa0c1c185806d01e20f441428caf15110f462238f92850b135c23884cf08da0f4453f86230dd61e5c14287c70ea6049a223c34303fa0c1c50187390616005c00e90130a0a2eca0fec34300da135c26484710046005c236809b13de07f41328623061229fc1e8919b22b20a047c9434380da2b54223848b068627ba245c06d15aa03c42458caf0f962a22245c06d15aa11c4236879b0c4e29fc8ac83d10dbe21544b2444780da03c42648017013657ec67e8a8887a318d428f8a770e9a226a1a1cea71eea4484140910e849329dc3528a88824f3a442234121861e3e3a036c343024201b4093821b0992005c00e8249244606a42904343824201b443881270436143c00b801d0686404c05a80b71f263c74aed81a300fd0d0e00e9477024201b443881270436143c1e88017003a122c1a194012eee2eec1ca807f1e39122e245850f024239cc73a84d700460074267825d0bde2bfc91990f48bdf0974580448b80da10ac28781211ce639d41e884d709920b6c3cd8aff052e1b0a1a1c4d700460a5c13442f3803a133c24542df89ae008c1fa822f87c209a2090c06d09ae132411786bd0bf2048426b84c9045e1af42fc85fb00da21c409382f301e21c942f7834303520b7a2f7c4d709921b0c1fd83f501e21c9400b846f004206a40d080f30a720bfc5438a891432262c4d589c314ae15bc07f813685e701b41ca838b08ae0b7e078872509aa132400b8021034e06840a680f301323e1c387422f824e086c1e880f10992005c11782f30c860b7c1af835715fe20ac3ae42df80da5994438812707a20bfc4f78a1905be07145018e391c7617ba321c22f024e086c179887105fe01b41cb87672cca21c409383d113de286416f81c5140638e42f7caff2eed) (ReplayFast.packedGroup 6 0x48a204fc1a70042005c0d480f50992026426a81a1029a0bcc3b3801d1f0e1ecc4d88999134225dc21788250aba483406a82dd022e266c04b945907863b9404f8f5481a303c40a3856b01a21c9407888070352262a068c0f101a215ac03682dd012e051c403811f0e4a0d0c0b180ff13850d0e010801d0232113c22f81ff08221da41b9855d022d058e0a3838901a215ac22c80f1100e1d7c08f87250822270c0d383d1241a1cbc512813b06361e4c1e484211079047e0d0872481a303c42e380f101a2047c0d3872e823f1c9407840d181e2051c04281630e4a1d7c0d081a9045e09740d48155002e008419880f303420bcc2648099068627d44c88a1f012603447a4811f13910d0e2648c91259d047e4fa899107ba024c1c480ff023d0cc6214838b07c2119a08fc9910992005c0aa8099004203cc50f80d116a63d4c45480b71082047a117c155004213540a684d70046099421483e3169a119c4b2920d06ea278c50f89c91322282410082e7063203fc05184251a99058e0788147100e2894010815509aa0544078872501e2051c40381630342270a0b1c3c902762ba445e887d02c5051e042810109ae008c51d8a8f085e051c1c58331169a08bc2334331820228ec078815f020228ec22c8085151e03c44d683430e4a068417983d1138a4834513813b07923f5c7ac80a315e21ee43e0415f834e1c920a3ca1b020228ec0428a8f01e21c940d081a7035227144d6898d07b60dec0689669114222dc5748697144d021607887d1010a104408dc7fb0fea2a32042c06d01e2008c00b808502be13fc0a39471066228743a4928129b618b453d84730236292a198c0f102be13fc0a387410fea02140368023002e4a04a6d862d07da291c08dd2790cce07e408d414794b61fd452b411b8fa2133c26b86e500da03c408d8a7b151228744f08a8306f20724365895321f6247c29688a30661046e3e884cf09ae1b943b087f50f1e286453b89dd14fe0c641bc81c90ba6080c08d964314c6147442288a112260cb43d685ec823728641bc83190a561d8400b802101f2262c06a8ac5028e413482388a10faa046c456415f82be1fd43fb8a6c82bf2a244008a70810b040404280f0820303c408087d10d3904061e6815f152203c4238846f08da0d5496a874d0cc2278495c8a83069a2a241bf82fd040628a43b1863b0aba5a8c18d841714ce263c08088ad111a08b42ef866d07a90d560af806d01e229ec54484ff14b61d142398a4b07aa49e4316866713c251c4541837f05fa080c50e85d30392089ca7a875d1119057e078834d02be0f3427f835501e2203c036847108da1a7452b8a7707da15749048741148e298c53f92790eca147431a85d313ba51c450c831903921f6445088a7108a24543d585ec86ab03c4407843d08e211bc23692d50e9a1984b51869d14ae27744c58a7f0aba4ae43a0837f0ec6080c5318a250a3a04042ac831b082e0ef44568355114223f498285431432120442192d282bf0f34078815f0a7213fc34e80f1101e01b426b84cf08da31542d9856d0cc21ba22d9c4cf07aa199c349456d87da291a2aaca4d14fa11cc52e4539869a03c20afc0f1069a0f34078880f08e211bc34e8a03138613fc2ae841914ae298c3b281030a7229dc96a874d13ba5a8c95c837f04020b944c58a2506360ef40af92c08a7303c4407806d08e6291c93c89dd28e20dfc1008a19039222ba27fc46f0e7110d626b80231625100e21d969087db29dc2398a5687ab13fc68f43cd81e210f42e341fd96a22844068898280db03c403683ed0d3a0fb403681fd01e228fc042cb03147901b62aa8403010a055400b802100da03ec38880f280db07f41ea83cd141a28f4201808502aa01b4078847108de33f420692b90e9e10d451743d5880601b429c43cd880602140aa8017004215541e6871101f60f540428155002e15540108403079a1c4407d8a1d086a296a1e6c3cd010a05542aa8017004203cc1eac08507aa16cc8ab43cd810a05542aa8017004203cc0fe898f143a03441e6905d081a4b3cb56856c869b0d34407881114d91556a38840383fa03c41f685c687a31354010815107a205321f6c55500da0fb420187ca8aab15540428155002e008407d85ef8eaa11bc29845b3810a055426a80210ada0544b5692ce8aab02140aa84c9002e155403687cb010a055426a80212a7d15b60aa84c9002e15521f6c7570f3a0fb43e3440389ae008c20182688aab0264090443581ae419a200c4712d790fae21a826a869b17e4538432986564552042c329010a135c0fe83eb069a28f21f5c1fd00da0fac20086050e1a28d2200c0f100da0fac874856d19fa07f42aa85fd146a16cc4e981c9038e10022d9c6690ce628e451b8a2d101a1fd42408a33147e1574518440193ce100450643eb81e21ea40fe85c701e201b42b68cfd0f5207f451c880d0fea28cc51f855d146251c40fe8a3900da008c00b83eb15aa0a6c40e81fa87d703c4011801707d6184c516867303f10fae01180170f5e12040fc8669146d021619480f100da021467e83eb0802155414780f100da43a42b68811101e1ea4238846d0bfa1a745368a771432157453181c913ba49e42f78a47260616ca2f7d2790cd2291c2d9c48114fd15b623691788abb11bc236855c87d703c4407806d07d615542fe89ef14ee)) (q (ReplayFast.packedGroup 6 0x1c4316930309ae132400b84cf14fe0494543831b0d7a29dc31985e30bce291c68f823f2a8643cc08286111ee2442c209809a8637135c264847105ee1d340f2831a824b2a2404f87f108da11c408f80710c5a4c0c53f84d7099218f43188a4714ee347c032823f00fa1814303898b0d861d643ad83890616295c50c8125147103961e780d501c91066302860707121b0c3ac875b0616295450b8a37024b15bc1e78124880318b431c864f0c8a2a0417b863e87cb18b452286370c5e292417b8a4280e3047c26b802300e20e0e1858345861209920e3c3a300d901c626484cf0a26047c03886730b8e4c7c0784071823e01c41d181c6849309244f983e513dd092612486a30d4229ea0e3c46d08e24c0c26b84c90d7a133c080809f151228f453d8a8306160c244f98a070dd21a8436691ee80e3047c26b84c908e2133c23681c70fe2040404f8085147a2a441858309085e1b0c03893030c021ba438b87e880e3135c26782410cca346403841c7823e132426781c725522a1c29c8a8905ba11c4200830b060a0d1451c8a030eb60e0a200ca8909ae132436189ef0c0a10040e0856b14310e0e50c84190706317a0e3c52f023e150c2b681e5038d15b695484d7099211b436186050802466c0e0823f1dde347c5258a4913d2283c2b5c3d925bd150e08f84c9099e14e2297c11f0992133c29785398ce2144a297c69b08da181411f81e51a3e338c52586a313d11186364870488b720bcbd6441f80ce261a20bc95111222ad4116820315010fa64e783cf13a5047e08f83c5813e0e8e2e897ac85ef11c42c241c7851a181208fc9e105ee29ec1d181c7023e43fc3238a88823f071c17b8a7b023e2a344f081c92c9228720e3c3a305ee29ec4f084d70992005c00e84cf078a27cc04d86c5038e14bc24c8a890d4243ac7b8923902090f161d182f714f6047c546876713c2135c26a847108de0f140e48a1d06421d4446094710e660fa43d388232f590f1631683a305ee29ec08f8a8d13c20b7429786671506080c1e28a1d118251c422d83e90fe228f4514841725990f1616e8379077e22344478891123a240c464874705ba11c4237866715122a0c49991fd12a6281c37986cb060e03c45488a3d0efa4ae44888a28877f18b41138229040601ac541866714950e8e17b801727f50e66213897085ef047c54684d7099211c43a682f7068a0c6e361860085ef132408f8a8d03ef133c3368512823f278416e838703ee047c3f882f7140e080454483150622194422d8461299e2874a728955112625041168c7f00ca292c68f866315061b3438342f7823e1dbc17b83071076174408f42f7a9ce047a11ac8272f59047e0fb89e1070e1dbc16e847108de11b4078806d0202021404b8a3d15221da408f830724121c9454487b913e62a0c3288203046a49944468895116e256417b96f70eb6069c39992b9135e1e3451483c5074606844e342f789ae11c468c83bf2a721cd43ac8a670ef6155c52d423583820bda08fca07010a2a4408f94c91452107c18d8101147a10bc3f487170fda278410080f103ee0e1c3af876f05ba11c43928a89062231542d68651068a271c53380a3020622c493f88930d9a31fc5418663149507de26b802303ee08d408f8085152253241354235a80a07de4f08a7b0c961dbc16e847108da07dc3f8967712aa250411a81ff04062a0c31592090d922a244198705060e1a844f9423594f627843b7864b03ee1fc4b3b895511260e1c16e847108da499411681c700ca01ac4f98a4b060e20cc9048e3683ef29ec4f084710046005c2368101010a28f45488307241219dc4f981f704690dee01a837a81d703ac73141078732041a291c46f15c5147615196468a1f2b6c28b450190062ab2240c0331c2110f626f8f6887971d2c1e544298a4616d2030c50100c11096217977e813f1ea404f44118a0238621f0c1312f1d0f360179558877b00dc637437b84f645ca1bac03920c50d5626f94ba869b3bdc9d443438bb23ff2142c2871c3507f626f973283e311acbb5416384de56920a3d3df26a9047e04f8101147a021454882dd099e132428997ad0aba299c4f084d7140e1ba4100811f0cce198c5468a7b0a1e04de0d4898e823f027c0808a3d050a5eb2086c47108da339a07fc1c914f9034e44b89d9139e072c4e540d19516278c5428a7d143e1a7c1bc81c90219027e08080f1013e0344519880d147103460428101013e28fc068855d1462034c0d284ff002e00840f884ff145e06944c0855928e2283406a907881a7027c08080d109fe28bc0428a3f0aba28c403684c9002e00742678021133a034ca3896a31852067c50680fb0e9a18b4055809901ae28d47e88f5708e602d433f905281a7267451780170042260407a80d30ab241e204fc0d1010a01b400b8021072e5eb427f81a703520bcc07a809f08b2047c79580fe823f132400b809909fe0214a388a5d1362287c06b814681ff116422683b5034e008427f81a903420bcc1cb8767003a157408b837303fe04dc07f9471023d03fe27f947101fd04de26b802307c655e4a6440ff937225fc5058a211336288c07f8559026d047e010801701ea13540a6811f136e25f44cc8a110276034c820411f8042005c07a84c90132047c0fe814796b23d5a08fc31b1342264c4bb89a308420dec07f81e90eca) (q (ReplayFast.packedGroup 6 0x3440768023002e07e426b84c90d7a01c411590db1dda08b418d8067131e1a7c4c5422b81a203b4038822b05ee17a477e81230637278434f89dc85ef03b403889d9130e019c77f422b81da034426b84c90d7a01c4781822b045b107c4ec422b80e2135c26486bd01a23c0c076812303ef0f144f0412380ce07244be40d181da02a41da8071068a209411540a981da01c426b84c9099e07dc28982f70d7a03444f08a89143a29ec18d82ff039202a2068c4d7099207dc267851305ee1af4bd685c30ece03b4038847108de11b404f8823105e0d14727911307020e6439987350efa347c03283ab0c46034409189d913b618d434f914a8247048c51b8a0d181208b2091c78f013e1fc41bf841d02462314463930f121254743d886cb0d3e29d21d5c4d7002e0074267802108da2d245a386e48733135c26a83ab0f4d0bde33682f68703027c3f889dd14322a2c51c83790e861e3c20e84431192231c4528909065a1ec40e4869b0bfa29da1a2c34513ba0bec51c434585fe0c044e9422d868a1d0c1bc809f14ea29ac1018823105e08b40688a35112210744648122868b072434f90da863703b44f08a89143a29ec17f83790e8e07249a083be83ef03b4011801703f21d34264801d099e07dc2898d1f184e01fa0fbc0ed0046005c0fc84c903ed0436981810c848b27bc1ec8a1883c3286496f8a86823745ac61e959b2b6503b61e280ec82030404543810d820229fc3188a76820314d4317863714f103b607684d70992133c54481012b1a07841808a3d0856046cbd6855d104e04343958c91252d046e07684cf09ae040410484c90dca046c28941e180e2393c26784d702025634076820909925eb4289811b25ea1b942ae83a30219046e238846d07c90436104801d004203941c981a9034221ca080c4cf003a01c4076847108da481c5418a8902021b2c54884391ade02acbd685d118a90406076847108da481c5418a8900e21324267810106362a3431b83eb02022a24076820900e2132426782f9060227cc51e81e5072614e41284101951203b4104807109ae132400b801d099e1af408082f9060227cc51e825d07265b1c51480ab033226bc04c810d010a2a443f886ed076a0f0415781e114390436267801d01561da40868701046a03c2086cec726550406076847108da481c5418a8914f618bc26b84c90d7a0824038801d099e393c72b91312246453c8a682490bd2097486e8a29048e09140f08f05143a127c5258673151a040454884391ade4cac05541018236108c3ca979b299903b626b84cf021a1bac20980850fe203b418d841909ae1324076831b0d7a133c08686eb082601c4115838902022a2c5428a09098a29f2080c10d099e135c375841301da0c6c115838909921af404287f100e21e3c22d834514fe29dc10286d10202174c891914f12de178c1ef434580e2133c26b810d0dd6104c076831b09921af4115838908b61e3c04287f108da1b3c8989123229e1a7c1cc862d093a0d1428992a32c9201f41c0445b940628044ff86cb0ad508ae22d808481db043404284cf09ae1bac2098071099220cc41880ed0d7a150c1158a8b150a282453e82ef098b1b342b5422b8fe213143c7822b14fe29d417786cf0ad71a7c8a7422b840a1b44080896f124208ac543953114ed08ae080896f124224cc53c86370455150e04287f108332a245038a8314f60bbc3178b5c81db133c26b810d0dd6104c03880ed1512281c5418419151903b6086883100e203b2297c0a31ff103b63f880ed1412131626a84c9002e11bc010846d08ba173c0d381a10a9202644cb814d136a27f42cd889c81db133c26b86eb0826007405684c514fe2a1c54582050f1e1b4421381011d5e25bc0d481a1131603b44e144c588260bbc26286cd08323fe405181a1138913161778a850d9e3fe405181a11381106617784c9099e1b3431b83eb8a72453218dc66f06350436086802309ae0faa209c47108da1312200c20d07cb19ac31343898f0a0bac1778a38821b0f14086422faed209aa086c10d02770e8c072410d846a133c00e80ad00e2135c264813b151a04343748c910fd904ee0788a0715120bbc3e8876f0ebe1c940d381a9034216c41e889c7045e028c514813b1fa90c2e3a187371435095603284b8838f10c4a0041258992005c0d18098823f1d6c30341018da254ca072c101013e28f2042c09f010a2a42038c11f0436135c264847108da01c43169303024a071c12a8065047e10041f2807d01ca2a0c29a8a811312201c20c40e58c5a0b7426b84c908e218dc3178a8d131a29e404f86050c0e1fc436187350eb21d6c1858a591436039451d42558c5a0d1c12a86371a3e29221a3c4c9099e18520e3c12508da11c408f80710c5a4c0c26484cf0636071c11f8615068b18b412a862f1a3e290a12acd1f1489071e26b84c9023e01c4316831b0d7a04940e38023068e0d1408f80710c5a0c6c0e3812509ae132435e8347002e026c23684712606086c20083e507121b1c1cd82dd00420c4c10482552a8604147b78a7b070223049988798868f18b423684712606086c20083e507121b1c16e830b068d0e2603e8d1e868f005c01083470f320e241c08a7a871318bc2f185e71312295450b80d520950e0604f87f1130e294c51a8a150e8203961c080e4824b071c2368471023e) (ReplayFast.packedGroup 6 0x80c6868e3f01cb26442ab964314d1034e238846d0756188a068c4d7099211c4267846d01a21fc406980e502760c243748595260504ee282839300e2135c01188c281cb1fc4038842501ca059409d812482cb135c011887b175d04ee3f880e502761dbc038842507261fc40b286e707fa1eda0b2c2b1086904ee26b80230705049635f8a0281cb135c011838300e2135c011887b01c903b6b30807081cb104c038842507260074267977708ce02b42169661150e2a045478a05138a1b2c177852e81af148403840d380e2034c4f1842f01a21fc4a8284c91921034e068886f00e1034603880f1015320b4bd6409f8bce17a48a5407180e204ea042ca870aae298a038c09f05be027c1c5807107464c6c042409f81da03441df80e5013e0f0c05482ff05ce0914512825d140502a607680d1077e039404f83c307b227744e589d104ba0e6204fc0ed01a203941df809f0fe207dc31680a901a653344a7890911460d14038847125be070406b844502ca0bfc092897903d227540ea916b0636509c4ec41d5813e1fc434d87b482cb03b4068834500e207dc31683bf0152034c06b8445013e1fc407292df038253344a788a308e2005c237801d13ba08740e48a77024a01fc4c58dcd1b9e07a452b87590c121ccc34d878d03a9035e04f87f101ca4b7c0e080d702ca277417882e713de280c157869b04ba07543c98a2482cb027c3f892df03820be417f839913960abc34d825d03aa1e4c4e840e5939e0bfc50c40d788ba027a069c9df05fe2a1a068c0d10382034c0fb862d015203b406b89e113ba273c4ef830b100e0df43bb895512ae250442080e502ca0ed41ed83c3132a27440d1897908e21c2434d86091a321d64a8689d52a2226ca0b2c0ed13c2027c038845d222503960fb862d01da02a406b89df13ba278440389cf06fa0c2c3bb895925b208ac1a589d281af02a406b8a8d013e4c7c05480d703ee034c1a38a490cc62a04546809f0fe2286c1bc8a870c5a03b403884d7002e0074267846d01ca20c454786e50f1e1b2c8988165082e3c144b7807f0fae590c89c853f14c90596033813783522632072c0a901ae2a3411a809e81af02a40fb80d3068e035cbd685d101e1035e31687f10b8e1c9404f8085143a292c2ae873d0cc6299c54182030352263c033856525c9034606981f70c5a02a407680d113c22a2450e8a8d068e292c3318a8304064994447889511462564a6685c70e4a06a42d89541131d034606981f70c5a02a4076809f06161fc406889cf143603940f140d1813e1fc406881f70c5a02a407680d713ba277ca66873f12a9035e04f87f101520c2c06880d303ee18b4076846d068e035ca6689551126250493281ff040604dc5238461069904de31686630e1229fa06bc379013e1fc43168a871492198c5408203044e223c44a88a3128a0cb438283d907861b344f88a2704ba2812068c0d10746035a072c62d139e286450e8a1b00d62ad450789550cc6224c50b820324c9035e05480ed01e2027c072872513c2019c09b40d181da02a40fb862d01a2035c1e289e1143a2a340b282290e7a4d02068c34701a6178403881f701da005c00e80d12226078425b808283c303b403884c90046005c7768efd03e658c426f826d03c1035e06b81f906160f6c4e781e3143507e64f08a1d151a1cf40f140d782aa0ed43f887ad0e4a02141e88a8904922872068c0a901ae03c4068872e81af1a6c0fb862d015203b400b801d0fe2035c0fc807f045a08a444a8959045e2874a668a8c845f0c2c0f18a1b135a0f3c0d18a3a845b08ac0d1899483f303b4011801703e609b406985e100e23bf426f829103c33b3c091c0332921035e06980ed00e2005c00e8eed091a020a069c07101da008c00b81f921b2135c26486bd00e203b4069801703c2572c06b816901da008c00b84d709921af403880d303c2572c05480d701a207dc33b847108da048c4199209045d048e03881e12226135c26486bd01da034c00b95cb07020bdc781846f00420494116812313c2273c1e1832b13a2415ca8f80f90e2e14c217bc07103c2444c26b84c90d7a03b406980172b960e0418d82f7024a0dfa0f0c0d700e203b406980a903ee19dc01184d708e211b41fd83ef01ca0f0441940d780e203b406980a903ee19dc26b84c90d7a18b400b809901ae572a069c023002e07e426b84c90d7a034a06bc3b50046135c238846d01ae07844f08a1d151a072496f87f10b8e02141f183c1a41209aa0f0c3b509ae132435e809f0fe244fc18d869f03c1035e1da8023002e00740108a7714f629e450a899f100e2c2c06780d70a66294a0fbc1f7078a0efe07689e105fe2a221ccc2ff05de27320fbc071227a0e640fb80a9078a2a321ccc3c5151107de076865103ed09261e0920d088d08ae1f489e082bf147c4ed8a7f0ca22a02068c0f102be0392054c0ed015203443a68017003a020c03f866d184d034626480a9099e144c3368d1e815302a41da80ed00e2135c2648023002e1af40fc80d104560abc069c24901a6436a115c07101a203b4011801703f2135c26486bd01520074115808300fe04941bf838121b6434c25b9390870301c4076801709ae132435e801d00fe04941bf8083063644842f384b7229508ae115812502750c6e18d81c914321a7c50e437f94f628541e78a348457)))) (q (q (ReplayFast.packedGroup 6 0x3cc24696491a2e1502069c289052e44fa068c055043100c6136935f04be0b540688031013e179489040d1a1b6435486e800121a500c601880d110ae214c2e088d701a60354897912109c2516a06ac4e32d15034e8a791312dd2448a068c01727d605dc27e935f2a9a5c3c06484db0afe034c27180d1012a03f482c40d3a25e44dc851912120ae128443c40d18116138cb458095125603f4205905081530a2489e409b84ee437a042c27d15d901c603891e1227e1be48f3407180e244f4378914080e31bd437f91e280db3c4c5aa907c80470d7c1b584668043451481980b51f790076a69928503f9005e054809b147201c4011808501362a1c069862d074601b407880a9002e0074010846d0ffe2a2c41c835706c6025c5a382dd068a034443f810081a718b4238846d0e3a1d4c08680d281370214011862d074601b407880a900e211c423687030c06025c41c80d30ea64c0c0804085804618b41d184c9099e0f54289402381ae0e8c03697ad015201c406a8023141a28d404284ff2dba28bc4c08473145a49e41a280ed13a5021605480d70046283418c80d5146a02141d1806d01e25eb403884d7099e180c51d879724221d7c1be8127137628bc2398a2d0aba28c408188f90aae1644a9092f30fd6253420a843910aa4bd445689f90cd608044e9402381aa021406b83a300da03c4bd68071102a0c0404b80e5242220e409387350e96296450d8a79138a11cc18c8377083629242ae8a650eca040c07c80ff1502049450280230136072c4f8825d060a289c1db81e72226101c4d640239436008c00b81fb04ba289c1db830509ae0b4c889409b80e20e8c036809710721d2c53c8473099e0074bd692110156436433f809a824b081436692e8813729e403887970746132400b8439060a1fa404d89f124aa1a847b840ff88e211b420040f9810a0e8c078881500e25eb406b80d501ca48440368301012e20e43a589c514f2286c267801d015602a4238846d08a6277c0e490ff0cee4824502831501463f72072c301074603c4401806d2f5a02a4038860314fa287c27f96dd14ba15544c8927901da278a06ac08501ae0e8c03680f12f5a02a403884d708e2005c237801d099e0084236875301ca025c41c86030ece13fcb6e866125aa1ccc07c86e500fe1e7407f8803143e29744c889e3145603540af8067076e07040e28ee31dca346415189f481ff005c01080f9147e28345178981146e274c06a86cb00ce3ba2072c0710ea602a4238834506020be44f381e527c902160548a3900e25eb41d180f101ca2a1c3ff8a8b2422270c20d879701ae28641bb812714ae15745318085020623e4a90859112b24b3c3f592d9144a10e41db83890881039606b8a19074601b4bd680a900e213fcb6e8a571316039453b83ed148e49e41a289dd01db07240af40e580e25eb4b6e898b074613fc52b874b0ece035c50c806d015211c423792d5068a277404b815f0e66070407286b91a31035e1d180f12f5a02a403883210eae20e406b8a3915161ffc11c8a8681af01c43ab832110720e8c07897ad015208e430140d185ea0c044f740a989ae008c58880d70152132400b86430132034403884d500425eb4416846703420e2c07f814d01da3e1c4d040ff802e00849d840ed8eaa005c2378021035214da054c071015203fc078812501da04dc40087fb14dd04de1fa8a6c824b03fc16e806d012e01c40928755107203c45398a8b10265984547412581fe0b74036809701e203440388a5114ae20044098a5d14b21d2c41c40ff8992005c321809901a201c401080ff024e29744d083d1024a03ec22c8f8681ff03c407f87fb08b2132400b86430132034403884d50042049c52c89a12dba0ec407a81511f0d049e2f7807081ff0344038846f0d6d0346bd681a70a5601c409284c9002e0264068852b01ae005c01080fb09aa06840a68f871355039650c81c513dd03460389661024e18b406882ff00e25eb4416806d012e03fc072813b143604dc0afc067158a53e4114413b80e25eb42958125a5e2005c01081a7035203d2072c07101a25eb417f882d00da025c093862d01fe03c429583870e761fec09d815f0eae4bc4b32838b107203947528e3f024a07fc101842b0f9a069c3b597b082bf20b450f842f2a0a4844a9d859102bd04ee03897ad105a03c43fd80d105fe01b404b81270c5a03fc0b287530c5a20b410d813b085e1094a82953b2f2616440ea81a90891075639d95211d4a38fc4a689fd06a64ad448c4165905a03c43fd806d012e03fc41c813b81ca54844a788a3158a06a44c840e58ade039207fc82d01e211c40e09665027603fc3a9860910721ae415681c50dcd04ee0e08471143607240e28a7913e21d4c9f2412781a20bfc03897ad105a01b404b80f104360f2c06981270382599409d875301fe286c0e48a7881ff0704b32882d01e20e1c3fd80ff085e5414908953b0b22057c0e489bf2b5a297a0afc9b72b5a284a07fc0ff055904ee0e084711072181c15681c9087e29f2093c07101a2086c17f97ad105a01b404b83cb01a603c409d816481a711c4237815f024e1dac069875325890596038882d00da0d1c1e5809701e2132487f845310722a3c1d580d30f9a1b2c8a692751f8a01c4416806d05e619fa09dc2ff0436194439d87fb21fe114c41c80d30f9a) (q (ReplayFast.packedGroup 6 0x1f1434c849085b3028c36c42678f52073e34790cc837f0884a0f41bd851a073a00fd3f1052e1a3c13383a904d2007c0de81bf05b65b1c1b58359086e0b64b8084cb0f86402436244cf886a5592264d17b297e256a070c0c101c1131601f974d00fd12d63d6913e892b1844bae4491aa9251ca246c2b30276013430884bf064911c69a9916b04f23e121f4c5e907d104ee24e813a88df0acc228446d985251c493d926d2b7d118629f910688b756a459142fd88ae11341b941638922586417e40e189421bfc2f28163043e0384441888511be2494ab285570cbd114e9f786d8873320dc41d920d2c920e62228c4a1199d113e25385e30245112e01981ba88931a54ad79272888f184429f8d94888b014425a937f2f09110e93894b088833ebc8ab443fa2ae056c859443ba87e589a21ac8e910c2560206fc00d01bd10be0178fea885b4dfc733442584e609e47b2441b8d2a106a00ec6830039108e27594d1108d10861d78b32883f04546a7441d893634a21ffd5291f69052e1ff814a88370aac0ea430584be061412d8305038910661ad82da8683087c2f28340842f2b3c10b4417a972351a078c15d01e1105665987f319610efe1df8c6b1a49104e6bb87e70f420712200c53f1b350fd63ce92ea800b0cac1a888870009029627a81792006242c05243ef99621ffc63843839b560e0c1f78817100a37021f7c3831b5634d43fe8d30865b2e5c1968b5687db1a3c14986c287d7358c6b387f31ac9071e0e38d6e85571344155408585ba0212116c2930459035631680d482cb07840b243cf86460f3a1e5d26d07950efe40783be87bf128c1ef41ed86c607b21f4c0392b410b961728b448377137c0dd43e5895226a21efc0290be10f6e3af871283db0db40f643d5834a021a0cac11103290f4638c87270f9108ce1198528879f1e94293873287974b4c93d81f4878b13cc56642ed901a0bb20bdc17b08963d7a1e1cda71b4a1fe469043c183924baa1ccc39919ca33541e18d3285fb149401242ed9026206469b42e985d22d5c58382e516610ba617e82ed05d22bea17ecaf905fa2ca20abc157078236a440a8d248783203c40688071a450efe3fa880d1a4d0ec60d68cab03650eae6508c9f101631b21d1c43b01a50be63b6970c85d70bac17c82f505c632f2175c3a3189a0bac63843a386020bbc624439999a233841db8d04871310ec21b86ea870f45bc7dd815b21950e0e6d592a11b461ffc6904381892a159c5708501100e34e21bfc43b2a09070e0e1837286fb087c9f14379a7820c621a3c27b068d0dde16487e108a2342a1bac045067605c4094958486a70b24227831286975bc416f87eb086503c6195835106f603c442943478bce048e270812281c300d41958163111203821a2c21f04de0cac1ba432f83924b6a196c7ff173507f60fe831f85aa23449a8920d26c1060613d8ed8825700fc09796b902ce57cc0c0812a8457216cbdc409da88e02720e1c03d206d02762748299038605a404e41c389d208aa096c24d246e02249e18ef7025a04d490e8ec5038507f63449351052e006c0fe4115822a153a0c6c18d0fc90c76b788d1d0b1e1c6c303431b8f2e207c3e44319818a0092080c1010f910c2e3aa830983921f22182c02505ef149c06642f38032052a178cab11f510b7e1b392d125e90b4e140827922250b2e0d781b3056e0c4a156c23f1c1d0a4619d81712b0d09ae06b862a82db04bc0b6401380265702133c68f052e57e2132d0212a863cb2124c0c102b20382122cfe72a863bca092c2cb024a51aa11cc17f15e908d60bb940e8137015416d4085810a026a117d13f250e4362116c1b9024d08ae14c868f248a2baa114c27304de45aa113c0eb03650866bc694de842f5834353420599fa464a101c2b12e790806a64826683ff043c0a941fd85aa09920fdc2c916360c520fcc1c90b1d005e00b8b1e8213005c0844111802e04420fbc0171db507a600b8774822b005c08a41e7802e35220f2c01719b1078e00b88be83c3005cb9640e7802e039a0eac01726d1072e00b932c8393005ca9a41c5802e136a012c0170049070e9e092888383238446a848082cb005c02881b905264ac445c88be82bf582c84641518b022a8209dc039165904de14a813e824f1a3c57541258ed65c92086c42f10425412080c71b0b1d03fe0b3968681f31a3c135400f863a0c7c00740f190d65cda076d13500823ea2071d135223614b482940dd81c6000c06e40d7802e084410b802481ab304c9378c1081a7005c9d188b50fd502a601780fd012900c60188289051e2ee2018c289052a3dec6a180a904360a5c147828904da0ed401880d301aa035c55e905309c603f404a885311ae03b484e96e9213503b627180fd012a214c46b886b109e21d442b85c10116086c06080ed01e21264329864d010e48b435486ab02321d04261868101b22b649fb8379073e108495b826b117603244528511065a325424e9673224d03c607c96e901e23fca07cd0d524c2445a078c8df011611acb74804d2aca434c88c855911e103b610d80e101b60464043849908ee445c7f990d308d601340e1800e81af0a241478297043600c406b828907520cbc89a8ff7223644ec1d796e881cb1bf43b98db281af0a2489440d5851e0a5c10d80a91a8600f40b893bb273a04bc00c8055010e) (ReplayFast.packedGroup 6 0x37f46fd86830de210f4930840512ea236c469827d0c1e170441f88b31f121abc32f817d0f221dcc3b885831eb9053e1e581418dee4f6a093c47b00de12f42ac859c802b013c36480150282049c299814f016e403c8159021254a00b4255822302c64a1c94981d72059058e81586f905ba094c610414f8a663c647738f371e5a00dc29684a7029e4a1c94981d71e71053e79b86f905ba094c5dc8c208283013c00a86c91e9e3ed47ab8fa9016e0acc37c8ed72c2612cc6a1860d0c1614cc7c78ab1006e129c15a8cbf1ed6032401f851103c903b610f85e70cbe4cfc23d4015809e1b24076801520a63fdc89a913d2236038c01b84a7024e3bfc08e8049028208bc69f88488283499c56b88dd04da21349498bb900dd049e27384f70076015c25993b302c5005627b810f2bea4d6c04e801523c2463484191c51e6e479487f868309be1bcc9c8803709524ed413683e502aa5b7a00ac0152bea14cc3028127210a41e48248ee721121bc42f19267094e088454d4127abea00dc0938f2d238e43dc25584df15ae0fa4136916302e65b7a093c0372bea14b42538127023a050488091e90bce1dcc5648c291af5050629686f10bc635e2093d5f51de63ce456b826d04fa5b7c0b98f0c802b57d4273906721d2403c8bf8f19232600d4256811d00921bdc3b98535231e52849299447054a05a400a8126821f139cb6540ed809e13dc7bd8f4f1f6a3d5c7d485331f1e2ac425380ed1dae0474024810f1f6e496c2e88fbb0dee1dcc5658c291b01043e08e8037094e137c2f18ad7299609b446d88dd0b822134357806f0436043cb6b8f88821f0f641ee83bc81db13dc25996d129ae10ba027c0ed05ba013c364955d1e9e3ed47d48f9d029e02dc27a82b3009a1be430884a11dae23ec19288e711d212fc340893d10c21b64ac087d1021e17342e88abb044e3eea087c177025e1394aae8f4f035a059c7ae81791f6613e4291894b0b7e147c08783bb27b10006297800105c62f12076c29d009e03b4aae8f7b1e9e3ed47ce804d094223ec47088e910ee21840a096cd1f66089c7dd84650ba206f476b80bd03660b2c08c829f0c3a3daa113c4a1009a23ec472890711ce24f430884f50dee1f4c16c91ec837b04bc6fe8227017b05540b38f5d0b0205e405e4141809e55747ce8fb501da12847a7804d11f6239c41f893d0c2213d47bd8fb70a6e1a0c37884510b9a1b4c15887d109aa3eec3b993bd0bc63e3a05ec1412b020e7c15881bc809f013c05e8427086e406c05b94631e4910de94384371e2a11bc7e8902b20424a947f380370df2184415a446fa50e02dc23794631e6d11be159804d0df218442469627064a43dc82488e1097e12ea21bd00f016e518c78c4427809e3d3c7da8f571f523e7402682b30df218442509575064a238425f88d516663e3a15ac5e7043e249c23d40bd809e053c15a8f15084e46c480d91b320ea02dc3418037017a3c92213c42705ba1b240388fd1205a40ac01b800109be178c24a442785ba1b24038842723c21a0cbab935721fd109e159848d199e4d5c88042b5a2f2463480782b322fe11448c7414f9e9e3ed47db8fa908de3e7205ec2b5264d013e0278427017a02747ce40bd9e2a1a6c21b814f1fee414c89e80e3045e589c01b80bc829f4a1cab984b929ae053cb7894d7029e0a94b6d8753288e5f043e444379ef63d3c7da8f5709fe589c01b88e111aa438c23d4427809e45e47c7911b250e55cc78c90e920ce463421b917e809f14a478a8533084e013c8d89129234e46cc83a95f510be178c37880370c0a350420284b9056b09b4b07404f8a52109c2998f15009e478489e9083238a139cafa852d0c0a4e446a094bd0971013e29484271e2a013c842806d227e40b401b95f52c4e440405ec8e10bce0ad2027c001257a09b405e92932c1e218c7798899009d109e78a8f4f1f6a3d5c7db8fa91f3a2ac401b97b72c4d0ad646a847a809f14bc5e284ed0de2184434186d3084e137ca1d804d009e0ad2297c5e309be24da21dc43b28b914a629785370a52446c8bc95f5231e463478c865921d114de7bd8f4f1f6a3edc7d48f9d1f6613d422886830de218448dd82b111ce239449e89070da614c43e88fbb0ba2135229ac2210bca01bc425865e8a631a0c37991ed01464f32297c52f1f1e12e464b452f9f1e14a627394bd223511ce9bf8df0803f427c00f911285971194a7397c705950deea2b8fb481bb0cac12440d990da0922006c32b0066037406c8473001a0dea25ad113096a450a267c581099d149e9308f6a846f08dc18a442f9ede181427f842e88e311c47bb45259ec64452145c28b29cd147e28f8f6a8a43419c8438fd11d9641d228fcf8f1f723d3c7658f9c8a0b1a543774489891250b20e6c8890399106620c94888a03047465243ad82fe03fca328167075a13449bc43e1815600441f044ff95523ea2267c08d0d0651e4801430daf323574a8f830c898f0a1c0dc84c7099a2adc9579437241a0ac438589730a7a05dc26744e99dea3b5a26dc27d2ec50b1e163952a87d3088413e832b07d10ef6296811d077910be2998d4085030a0421744d7805600a48244415882a1fd43fd8cb689ab11946854491a7f65af49b24437823a1872204c11d070b211c29f838486d703040ac832b10d105ae0b5845905120ea477884090eae))) (q (ReplayFast.packedGroup 6 0x3602165d1b701665b2c79e424989ca1b248c6918b0492464a15ec2bd2d96595a0ebc4e5157a1b242e897c124b6126426984f70a3a0af40eb84e10cfe08042f3852122be217c07841d78d92419c8c6917922ae18440eb42bda09243f487490ef05771384210416b85160acc21e813d1a5a09fc833918d23165a2ca4d8f47125642cc22080b311be3c64052828902d612ccbe042a586663d0211bc0c9046d09f6b66827d05020a2c15986f305490ace8f081c3231d0a96341813d1a5a09fc833893102aa03f42208459170d0a2e880813d21d10a268bc813d23650a068c9813d23d109f6b6684652f82126408290e920ce46348c78f4702aa2e1c07e42498ee61bdc3e9908b051a49b432a8dc083af09ec19581d6848343bc87e90ff2dca4412117c85d11c232ea10bc7d3082636120acd56102b216fa100c04d287607620ffc0b51e0507a6969969501ed00360ae84e10cfe0d44a4f800c83b3126c33f41d7851a422cb08834918b1074e27182808387129c08241bd8df21a0c13b9342835b10d4052417d848200fcb6896e1096e48d4b61851700aa172c1a68fd30efe5a8a0b4c0971bd500ae01584a10a75058e16e8075047e00fc14381b909224d9418b83110e420e2c0f4842b28350566a6481fe817b126cba340bb87424802052c4a12c4d018e0dc82871172018c15e82bb0385018e0dc82870619005600a806301764d5c05290211fee55747f3900f254a007404e902c814b4d5c05280bd226a02dc79640bd817a02942b084e7013a39840b180f5016e44a488d841d227d0296aae84e72bb619d425b93b302aa325c0b484b7192e139c9d986750a8a55740ac907520a6420482080a52111056625b955d2bb605cc0af8c9709ce4ecc33a8545007602f4299817d02b2490c89f91b3218e47a4052c2b3009a02920acc159225245e442f801c82b3013420e911b216605648c9417da316459c8d7852d0656126c66b40bda1b202f405b8ef2817b557427395db096e4ecc0aa8c97017905a689a9079234e470c47f90be82c744ec05b8f3482b30acc052c5c5014902f686c904921fa425c15980c1243602dc87786751de502ee00a80632aba0b740d68561017a056480d8fd120423b7c81484a30a7e211c014811d0176238447288e910ca2354479884d12a20f7c80792a508f615e40b1857a82b302f42b081ad02b2469c8e1917f1e4e05a404e91c682d357d487b917f011a1a0c26f85e924c2236c46985c110b6237c2058b5b2aca55d485f859902d25604b6f826d2945056604e80bd0ac257d40d6955d01ea012426b8159210a46cc8ed918f023a128c29f8c9b00da239447488f3109a15e403785c504360a2c8f441598ac257d40d6955d02b205f483a9081083a419a0bed55d035a57d42b081590d0613d4046811d037a11a429684df095259cc2f481d911a6237c0be8c9b0b0242ec0b493b882fb4ee40aa816902fa430a0ded1792316211c47388e511d224f4483884d0a620f7c8c9821b0515056687490ef2092056487e40f59e6a3bcc7928f19083a3ce205ed5db096e09341ea851680c700547a78fa900c602f48848ed7096213d436485632f825b2473093bf2ab6170c7dd8fb709ba3e3c7d986f308d212a43e984cf1ace3d7462a940e818b5b247db40bd89623ea436497c12d92556c7dd8fb71f663e3c55885330de61f4c6c28d45128612a46a18ed680c73d3c00a81bd00c602f47bd87a31f3a3ea42a284b7007a04bc2c98fbb0cf23e3c7d986fb022a126ca6040bd9f3a3ea47ff96cd1dae3ecc42388e111ca23a443b890710c202f47dd832723da15fc2c08177281e3d7205ed6cd1f6637e42e880bd051a0b2a031cf9d1f52018c7bd87a31f6e031437a8683025e5b0c7b58c571f1d031625b87a280c73e747d48fff1dae128c7db868308d602346fc8dfd1f1e10f401681d30482372c02281d71f66211c21188e10afe160446a8f5d2996059c0628acf042e14acb0680fb01ea0d6c03181f70629075e2e68c9129e2131a0e9cfb7087a3e3c25184f50d923dac131841d24c23ecc46d88d309f2173464885c110b6237c26584cd1976551caf482b1294614f413685b912d608020decf9d1f523d3c7ab81bd1dae128c01480b71ef6074c7db96cd1f66211c47088d521c63e3c558847a83a73ea47ce8f57094602dc7bd811d005213d47c78ab1024e234c46c88dd10b6237c3e7884d108e551c1ef8fb30a7a086c27c85cd1922558465d8f5d0562329c18882891f1106f67ce8fa9002a1b242a284b71f76164c7c78ab10a663ecc24d853f0fa634f44a18d4a803b1bd400e41ad89ee12c4917417d806e14b406092ad08f5058e2e2967681bf09f419580df03a505661d78126829f053c76a8f8d093e3e6a0a7c14f094612a47c5414f9da6126c768412789be5512027c159049252744ad402ba2c23e2a00ac04f002a13dc36491092aba3b5c7a78fb51f5202dc024808d09ea3dec01581271f6e139492d96cd053e17447d98655029e3eea093d55d1f1e00b47da8fa9095a37e437885e3087a499c56b88db04da170435787a90f763e243d68fbb08ca17441658167073100aeaae8f8f1f6a3ea42568f6b005608842f381631f6e496cb6685c30ba23ecc7dd87d30dee1dcc32f8925124624a446a88ef109a049c1bd41639ed63ed47c785e7044200ac23484ad1bee) (q (ReplayFast.packedGroup 6 0x4ce11f84fb096e4894b618f2f00aa014c09984cd1e1107ee25b824d246e19ec0fd8fde838f13943478ce883073c9c78c416ba1d214b482441598b161634b0294f680c708fc02282870372581c03186e311720de204dc4e50135050605a80e2814b01142729401256206e421881c705b6581c10983190459026e01f868f05264ac40dc8183038e07cc2f586c280430a7c11f94e72dae0a1200fc0a1002a02cc00f809b02d5007e04d80a1002a024400f8021014a056411580b302810a16272940121160fd41f6422b89ca1a2a0a0c4e5053e1b240eb8f37079619540a08f3c82b302940508015013602cc79a409b814200540ac84e10066024400f802109ea1b240b1809b0d9213d401080a1002a024400f8159006613840b196a7014a02ec05a828a82c7139414f823f2dae4fb418882b1050a5aac09780472706021c2f08499045a11e4712822b11a505660ac82b481371a3c1499401256206e4938843101364e720acc0a1014a008400a8091003e05640b18c7283071a3c1499401256206e493884310831058e36480bb09ca00fc14f93df047e0d34a73933327da372c32a82852d564f1c7338e752dca39fa010c0a106f6060c050802102c6005405a80a125de070c1998f38817700fc1d280ba82c7058c01080a1002a05b605a913e804300841cc80a1002a02cc0b5c0a102d60052010c0a1003e00fc36482ad014200541cc801f007e060c26f868308d2029436480bb016a008407883a1075a178c130848105a6234c0b688df2f2e326c84e43ad8142005405a913c8743028400a80b509be0a2a1cfc4df19361084470839f20a903c6253849b2259008605a80a1004203c489588e1073f2354b7443998306028409e8014854305cc15096de83070ad4050818306f7024400a433d896e5b0a156c2470a8a12dc1d29225245a0ab205dc4b300ae350cb09833d017602020b1c0a1003e1b240b1834d847e5b4401f8545096e48d4b7082ada6ea01547e9834c8307060c0508c730029060e8c780a1003e5b4400a8183055a0a6c158965b06f5060e0508183003d0dee14484512319060e11f803f19be0a1c9b2875b2cb6175c0c14159a31602960508015016a028400a80b3014200542e6837b014a05640b5862d2daa19fa1bdc0a5056b02840d68014814b02842b080a4807300e415a40ed807203b21a8c46b084500a601494e8864b12748fa430da8d20eb2171c03f08d907a661481e885b3127429742ab89b20aaa165c4e52abd0af627d8b4083db0d6c0f642a589ca56d2133c4e52a0d089e272921e83cf13949ee417d89ca079a09dc6f9027505660d69315027a5b340e182a4814b005405a8015003e0294123803f0d92089c2e684f902fa12dc2a2833d2d8605648948119025e427c24d905301c63292113c6c902fa446a052c015003e099c01984e1007e1b240dc82bd2212089c89e91291e2a029447088d52dd211e489f85e105261a3c22142bd84921384113828ba0a644f48948f15087509f6b68911a84cf089c88d423589ca08b2113d6cd02c5085e0e487c483070a1c7f2936482b3060c2c48158821718445e5401f844e042c10b801f002a44ec98a911b09c215148a1823522525b2489f86f304cd08d62a291430fa6171425b84f51936108429f88e520a6241c80185a3277e08d484f401f844e09f400f801481e34514052912a803f446c01984e10d9244f486c913b0bce129c24088d310ea237c64d912909664424071853320a63504a4580f1003e181210bc227042e042c2c9827da62a0052133c03321b244fc341827f0bd24dc4355849b125e44a446b910901c6534a10bc217044f02d400a42178216089c00a82172d9a02cc7808f031dfa129c13f8260844f005411390d8849312ccaad4227a23644f427085e7094e515c46988df014a44a425991090a22038c29984e50c0a350210bc0b31dd9080629f86fb220d05ae05a8efe8217042c00a40898a2e02242f981a9236650240afc0c92d95042e100816b0c5a042c09e833303b219fc24c815f2d923c9c8778fff2132022483a915f023200320afc517236613a4b658089019206a4a04410ba31643a410b96c922f214fc0d696c921d23ffc25b9099049a0224833844102be145c8ab83d502160cac59f4217a31e10f413f81ad1ffe12dc126808918ba419c28b93bf07aa067c44f420182d65b342c9955b093204140d6c0b31e3105ae0b582170359075e2e897c12bfe496a0d6c1d7044e06b4270820104920ccc8d891091e6d09260d684e1040213942f384a70166120446d8901049209f416586f70ee61f4c2e28267103509f627285d108ca5f0492d84d32bfe13dc28e812f22be06cc0aa8346849346bc8848f34835b13d48c6918b0492174423297c124b657fc27b812f22f250440d980a50a7e05dc0b388e5035a42cc48382b10b02394c26a4227a1fa09f4882965721fe43f4884822721dd09f6874803309c243fc2e884652f82496caff84f7025e43bca0881b3193605dc0aa88e1035a2144158809504da25aa10bc16b2d9a075e14582b3087a04f4696827f231a5a2c49580b311be3c640529109051105ae13e853302d613940eb82bd049213841008217066646c4b658f36842f139416586c901661bdc3b982d905c65b2c7738f350a5a085a171c6c9235e217c10b42d989ca134c27b8dc510be) (ReplayFast.packedGroup 6 0x43440308bad1e2d018627d849924421334be080c90dd21bac2ee8c8a80af06b427d8e6f22f2462c8c6917b11ca23cc02b812f007a01848c985c507ca14acb5c81512165018616e829d09f617444b1846528220ddc26680c9046e1ba42ee811080af45e48c5917b11c2214483381d3050a455a024c02b000601240fd8c730166463c24c97c105ba3c648c6827d232658f4302870d01c90126015800303f606b488484b31a864bec29e84fb2f82488428b93bf2c7a133406485c30dd64b3c2db81530092018402b918e80c3465483583c521690126024919880af1bf45684049a0e20f1485b4031a406350a015c0031f1d003e22c829b06ea0eba001c0030166000c05b800f006217340158003095213ec64884cd09ba00b41318f9d08f213bc46988d511be08bca428224806300ac7db800f1ed63e7420e8fb280573edc00180b70056000c01881fb005a137c2548f6f08f2236c41f8c91099a0a2c7b58fb51f76088437e93e2806307ec26f802b000600b42548f6f0c0a11e446d88d311ba20fc477884d009213ec7b58f7b1f6a3ecc11084f300de5a4c16088ed0c1a1f440df865b0dfa15942b98fbb0b4617440518cc68057000c05b800faa4a3dea001c003001e00ac018807280a71c6ca114031800600ac09e800f016a4c52015c0031dae003e007802b0062014c05a829d025a44fa029c0a10ae205b2018c02b001e4424a9484b30a662d543028031094e4782018c0a1020a2cd46a0402b801e00ac018849b00a500c627d800f005600c479784cd01921ba430680b5027a015c2f490d880af04f424088d311be55d48944031827a01f43029391027a138427d848111a6237446f8859016a015c2e683f501e2014c277804d090a14f4ab090d904fe02a489e848111ba2164019827f2c8a055402684ef11a6237c242853d016a04f48a188db107e1bf43b9865f20a600c40f48ca880af4e4424080b511a6237c09e8053193644ea029c0b5027a44a2015c00f221254a42598605272200ac25380b500c100ae29980531a81003e7db800f00ae041c1fa85931ede00ac29388d311be1a5408195750c1a044e27d812b1921040e7d086ff0205041e00788e309f6044c2a284b71e5e133406486e90dd64b3c7449345003648b433c923d020e14cc5588bc7014632fa089c00f00ae3dbc34a81150a4e234c46f84fb0dfe3e74089957512c61834095c0c90dd1045687f8fa1083a3ef2089c8db11a620fc46f8c9b1eda0df47e041039ece3e9c930821f1535015e00780570b2600ac7bd822b1f39015e007829d09f6015c096802b2d26149c30688d311be55d47ce40579ec23ddc20e8f7c801f4424a9484b3045a10ba001c003001e015c039c0a1020601cc79441038142126c05a81051e0501ce0ff81c303f63d0202bc00f000602d409e8efe801f000c007952502d9003e001803f0372015ca92800f025e0a44095833d00e6044c05a80f185a6450c25a913d0dfa112a039c0b500e502368ec8c9b236101ce16980332252444c89d909f02b6326c1d99644801f00fc0dc80572a4a003c24d8302801f14cca9280b501c6003c2c985cd007e06e402b952509c213ec08982e32252414c277804d00e5003e01f81b900ae045429995250d2a00cc23484fb011a0a7407195ed11a603c431684b7048e3cbc77b92250b2e122c1c48d3d181e03240238d09178e1d940818cbf001e0b92078c03f0372015ca929129073e44ea03ec0b501e1018609e913c80a704f40a040039f6e3b5c0dc9525007e015c001820f005616f424c82471e5e489477b859726ea5b0c9df851718ba032402995991636116c09783d5029a3e1c174400380c204bc19e8061037200fc148812b025e015ca9280030b9a044c1718fb50f96178c26f8f7b1f123eec37f82770ee61eb456f86a91b5224bc2b4950e80073e747d98fb51936238446a8877125a137c2f184791ef63e247ae80030dfe09dc2c0817909921aa41e4814480c306e401f805709be549403e84b7048e3cbcb6185930a2e03242998ab100c206a45f882ff1a8901f60dc803f00ae137c27d8533156206347d985cd02260b8c7ce84ef009a3d5c039c03f037200dca2e88d311b2237c3e784850a7a5584563855f0ab601f40398025017e521c06d828f1f0d063626f8f9d08423d5a030cf531eee10847be405789f6015c25982f9063201849e483ad031a48721fac54502250fa664d94c30aed06362e687db03190a46097804502e20dd419d829128c203dc058801916761d54262844d2e8a11d20fdc4b103f63984be084cd082104b625b812c82b3070c199401782b2005a1f2c4a116550f7e2d481d487bb13943448493080e1af21ecc4fb0d120e841a582a904cd0ef63319222877707e40e243af86260c5c1648230875b350c0f29612874310cc16f950487330b0c183820a86f312c420840c789f6139434480c706961af2076c4a701d90d3605a9140863312cca1742dba3ce09e47dc42b58a5a4642145c5cb0516145a156c0b51dad07ee27d81fa851713ec3ef85cb12c21b942658488850f41d464d9080845713ec1158526850b0b0434a8f230bba5a4a116c49b094e0ffc7ce422b91a6237c3ee41fb89621864910848f099a1b942d68562822713ec3ef85cb12c225cc28b84cb099a2d24a1684b30dca044c3df4133826607ea109c52d1dcd))))) (q (q (q (ReplayFast.packedGroup 6 0x421cab996c11f720aec8da402b8006007c8c88003003e479c020802b00be000c00f9141016e3cea02fc003003e043c02f849b2369017e01d955d10ce57c4001801f26ae421c26f8003003e00dc296945d11b21f3c8b6910301ba4322020c003003e479c015804100be00ac001801f1e7601cc001801f210d01ce01682a12bea000c00f852d024e047446d88d911161f3c88185e901be45b202fd23b0057039402f801f000600aa02fc05f003e000c8c8405f81ca000c00f80a100be03040398b3680bf007c00180e5014201cc59b84b308fe017a039c0c301c900ae039802a81cb000c00f8fb881c304bc19e40c3827a0222051c2b5210d01ce001801f014201cc05140c1827a070c0ec91bc8147000c00f80b501663c12044c003003e0d32039c13d02b23d1202fc13d038602248f7402b81663c7a001c003013a000c2728c91000600ac649405782ce05c4080402b800600ac02f85d109ca1a2427d81c501ca015c155861b244619ac331849300e613ec27281c90d12563416e82a327860a7481f92db0c2e0eec0b380f680bf000c64980570006139434486bd09f607142e883bd0555015e00184e51922000c649802b000613ec27286890ba2015c0b3817100be1af481f83ba80bf015c01581670006174427d868900be0d2c18e81c680bf000c015805702ce05c411a404fa4460b74051829d0972013c911868909f656342ff85f7053e0a9418d8317075e1b948ff80c300be045a02bc0030ba200ac27d84e50d12015c24581a9001e030424986bd169a0ff413a80f6818313ec344848b2b1a0384b78823d05862d2437285d50181003e2728689001e124c35e8307021a082a007d223014612e40d485d101c2003cb7882c281cb1d540d840578006139434480a10056015c35e84930ba213ec076829701c903b600184e50d12028401580570d7a124c2e884fb033e03c496780ec81e3000c015819f09ca1a2405080570d7a124c2e884fb04160974076c0ff052e40fc0fc81d481c313ec27280450bfe02c419d81ef0782099a02bc5d10d1213ecac6922300ae12e407081ab071203b4b78823d08062d24372861f018103b627d86890712563402285ff28c202c40f781df04ce005c0ca40e1a446015c25c85d1025204c40cf80e101da4b3c07f804e81db1a2427d958d04161b9430f86070e3a56a2070c5d101c24b3ca0040e1808a518434484fb2b1a04c409495a90415015e2e884fb09ca1a2488480568197174427d84e50d12488405184b9019606ac07084930d7a0a8c072c32f061603da070c4e52442028c25c85d1001e100c1bf82a52de1032e16e829d0d1213ecac6812902623b143748313062a188414f956c801f0b7414e85d10d1213ecac6820b16921b9416486170c3e030493b8759047a1ccc152800f207d030610c811f01ed028e2e8868909f65634884814700f900ae00184e5192200aa046c4fb09ca1a240e2404f863a079a015c00309ca00ac02780739e5e0382027c02b009e000c27d84e50d12488403986bd0b4e013c001868900560de427280730d7a124c151903f0a92488424c84fb2c3a18b4299820b060e02347d98f8f15623e747dd853f07d2344440a8d72811b0284059867f1e3101ce00184fb09ca48843448663057a4bd4069402b809e01cc0018af30056023412980e51772030406587730e0630fa046c04f00e6000c27d84e50d125b2c1a586bd011a0f4466981d5259e541421c82ab0bba03e2046c0030d1201cc27d804f09ca5b2c1a58297092500ae001804f15e601cc27d807d2d8200ac046950511d9023603e96c109ca1a2413386bd2de20e643f58381019501f627d8689018e0d2c24982a300f9013e027800280e7000c2728689009e01cc046943901c10236001804f00e6023405180e109f613941e0822681cb5dc47da40a3800614cc0278073011a1ef427d86890552124c1d080272b1a1f0c2fb80a301c3030405b82ac81974df47dd40c1a62a3dea051c2dd1b960a7422a835303b608c439994a50196151c119408d89ca0fb2039c00309f6139434496a72d9601cc1d08493055201f61e88cd307725412039c0030d1213ec27296cb2d4e1af402bc43305be034a027c4e512c5000e001856100ae000caae807300fa0234030916b231e421488091db218e2d5401b80c10656013a046c00309ce01cc9d9913f016e3ce203eca93000501ce02b800309ce258c03980e500fa2afc91084b1014501f63e5955d0a660b74302808d00fa094c5dc870d040a30e2046c4e72aba576c9d98155021e0234874906722ae46348bc80e121650236aae84df272203c40768f1524c2234c46f8561011a0d1414340eda2de417c8b487010ee62c3c07640f18a6644140b590e10f5a35f2072c0610005028e2b080b701e901f616e8bb904a64e4460f80b7042501ce02b800309ce258caae8a932286018488987ad0a661f2c86c90532236038c19585e919ba0d246be406189ce06da02bd3570005012638d814280574a7c9e1400380c200ac0018c730092164c01580a1056601242e685170966164c64884cd02261834064849907ea00ac00182892aea239c41f918d05021bf43b9865d0cae086c38683151b960c4417195fb040a36fa024c05700920b7414e812d00c300ac00181ac8093012402bc02b000631ca024c003231e0124015800300ae) (ReplayFast.packedGroup 6 0x1bd476f8f19030600e447089352902575479a853d03165bec101894a8073000c00080151e7202f477984df003e3b7c428892d11aa48ac59985e11dce557476b808b006659140f8857f28ca5c7c5a7402b920a24d48f695ef0055005600084e5002a324479a40158006000476f84fd09ca1a3c0e2857f002a3c9427680431e7a1f4c01c8047009a126479685c50a7e4b1ca40404d8006000476f84fd29ad00e600180011dbe13f4055800300023b7c36484fd09ca010c2c884131e7a1f4c00a8f250df63cb4a5c8400802b000c0008edf0d920174b64955301ba071a000c01500021b249af803900be01348d980c900e5013602f8001002a00e42728e8727d605dc27e86c9008652549a3804d00e63e7485d9179234e46dc8d784e10b023c542e284f10fa621e42d09075120a059446a90ef28ae46c2039c4fd268e4d7cb0980dd0dba33a202fc6c9002a13f402f84e5292a010c20993eb08fe52e4026934726be000401c979d1b72493c0cd81a100e647648e2820123c901ce37c86111b7a2e3c69782fb05ea30ec6569279052e36ec3ff838680bf0054000803923c23ab48c7849d1d564fac0bb935f09fa0144a4a9347009a471c8ed90c71f6e1604270887902764214880970503c500e69f584b72d523aac8c796ff210a52540c28445238e14cc78991db0a9e56e48d94015800600048168073000640ac37c90210d92403c25380152036584c884805f0c1a4a9401c8fe6802b000c807801509c20b74364813b1fce029404d40738006408427286c9096e5b242a28511201e406c818902909361bec29f87d31ace250c6a740018006000425b807301123d3c8078003204209e470b8e15096e02847f3803f244a0e9419e80e10b2e006480d81191fa24a9424d8ed9194a40041d38fd88143000c810801d017a4a94884901a81134d7c27e84b70192144a039c0910076143c00a40018002024400a804da6be4fac27e805109ce583c01d93472aba0c12000c00300023d3c81582792042403c253826080031b2437a93eb26be10f4a4a80c9249e5b2cade94b909325e742e88c55009a5d1c00081e1048100069f5818509fa4d1ca4a8051295a1a0c23497470112000475490ff1f6a4314ba68279079a5c3c8414001800201cc7ce40899f664764039c27904c101368c6917f22f2111c8c5403589fa4e6200fc26d04f209cc76b92931de50016195803501b2534a001c01f000a000c050804c80db16041aa404d802a4722020c5870f3e0712006c00d250a499a015c6830081008616c8bc4801b178c357400580da02d4010801f000600148e9813d0019001600180b50042007c002907f1d420b7403a8063007a3ffc097908b016608f49864021811202d409e8073000602840159109058a04bc039804d027202d401080b389ca422c146868f039e08f4b7883431fe205c4a1b402b80e602d4002800320f600acb60802120e619248234073816a001400180730be600aa039cfff01690136059804d09c200cc27a80b5000a000c039802b02c60a34823965b12d241ea039c0b300e60134270803309ea02d400180a11ffe04f406a8163019e42544b490c081ab04144558fee819f5ae405a8fff09c200cc27a8163047a422a059c073016a0b7403a8005000641cc74190b91c4a059c09e93d501d62bbc8d54073816a5b04884800500e501b600180b31e59010637993cc800b02cc002402f8d061bc45934005800a0222006c003003e461a002c041016a03b4006823f000a1264259943509c2000c8d38ecb21ed0016006824d003e000cbe0963d000a5b0412c91c50006245c8d3849d0382589a002c24d2f8258f411f821b027a007c0678003014247548e790f9081e18144558005235645acb098459240214cc03687190e4e35ec68987c5101635f2006c13d000613d407891c7010e0464be084e1003e00bc00180a102c6145c2f981a918520c5c18a82a301aa458c00690fe81e313d4270802f0142126425b810502c61394146908b039e539cb6b96f125d5001627085e704f60012076c01f00064722072c4a90a01037e2c0835081bb140c02e95dd28be484c68e84291c51032e13c827f1dd9003e92d800f0195031e272868907b2124c35e83dd2ecd0306292811a816f4e147db407d89264bac133401f803e02cc05b401f803e13946488003016e3cb400f84e500065b2c797896300fa37a205bc01f000602747d4407d89f61a2403e80c70742089a00fc01f0166007c00180c1016e44d2060c00315263ea200fc041003e0222039c003005704f483e401f8056007c05a8003014201cc455813d235501ce16e8075027a04b48e7402b80e6007c01580c1157e139c01d80032be2258c89a8f15238a458c8e586ff0f5a136c9ab90f6818713ec09589628183000c91d8fa88177186c068401f803e0226001917e803f007c04480b5800637a2044c13d00e7000c8e3401f803e01060018f2c8057000c7d4401f8006043c7d44003808202cc00f8003005602747dc40418006007c79d804100e60222020c0412aba0392039c041221200acb668fff00e60104aae8003003e46d488191dd23223ee48f18f151936138432040738006010400f8f3b0056000c05080a5004200aa02fc24901750106001801f00823cec8a0805f28c600aa02fc0b51f7101060158003003e5b348c88f3b23ba)) (q (ReplayFast.packedGroup 6 0x39c05d820d042a0db4259854f017e02840aa95db01aa126402980cd01ae117409c80630b8a026a06bc0cf02ba02f2066c4b300a6018c05a80470a7e0c540768cc318360b9c06c40bf817601e406b80bf06da12cc24c8119042a08441b380db01aa57c443380cd0e521cb49cb93450c45036e023803301da57b446c87cf01b6033a096c119017608342e185d1033e0694aed80d5025a028409884990273011c07695ed11b223cc2be8773013504c662e93bf029904b60d295db0ba202ec61480e7041a04b40508553024203b4aeb817a825b174461481a900a608541b3836d096601e4286850b0136035c06980cd07021cb4024820b0c45039e106821100aa14cc01e80e700fd02ee0328211042a083405d80fd80020222078c0d500ca032e0298063002a029407880b5108e238446a84a3019602e406c84e50112011c33f84e1134e1204316805f0bc212e4a2440f18196005405c80d9014a014c03184e5011213dcb6494d70142011c0eb849909c2026c3e986f70ee603c402f85e704422a64a1e40f1853e0f2c32a8e228197005405c80eb02760362039c05300e502ceaae80d4802b02cc0988ed702a23c640a9801501e23bcc2f480cb02465cbc0c140cb81e20b546ec8dd7025a13f409c8159015e3b9c0bf80fc802b00540654159895e54b416b811082a704b4b9f80f082a304e479c412d81e204c409c801505aa13f409641478c525e7402d8518802b04e400a8f38828b1a3409f414399460bd46934139827203c20a0d72b249d04e604a80b30272488a04ad6c9012904fe27e81c4812b02cc0988ed71e5a014c79a8f1909c200cc27295bd0b86493c24c804309fa014c0788f251bb2375c16b817d095e0aac275853f0afe1834ac1848309262384472826d10a2235448380951666167c0aa8ee702ee0f8209bc2d526a21a5409b94d482735cbc25c41318262139c0db8f0c8263139c1da80b3027e03c2096d4550891013609e83c70099014eb66805301d6324409680530282036409c808909f24d6c06a84cd12ba0324098414180a604b427c935b01aa04ee09e80468273014c09684f926b6035405c8000825b04b40298c9109ca139c02380eb01aa04f406c8139014202e40298593016504e60758047027a036413c809b0e0200cc31685e30276022405c80b3014a1dcc25381bb0272000c05a8b2309661814b1e8d588277378c00041398bc6026c3b986fd04f200ccb7481bb11b6000c41f8b230cbe087c02f410182020362098c0b9016504b6648805309ca139c06480eb008e0354059811f827a0f4a029c1910b9a5774029978b0316141c64884cb12e6047c2dd412b805a127ca20411fa81a03d2029c18b0a0e173c02983652bba56f4358857480a7062c2e785072bba0644b7d80530fc610e49c540538b9e062c0c897870aa2141caf296fb29da004400c81f70c2e0e74029811e825330145fc83b71819014ea76801b0032004408481912bba04a4bc594950a9a1cb413580432f8212e402986768253062c2e797870a0e04a4aee855103221ac4af28463035e4e24b1f94ed0036004400c96fb0322062c2a881f70c2e04249ab838f03e60974147818f02e904a62e7818b0a0e047e2dd84cb2b79046e17d82ff1a29045e3a587c4822b002c0e6411385aa1a5446892cf266d041e3e981068223115c0b88617021a17440d9410d88ae13f40b88617066a03dc00f9277015a3334bbd410789e214fc30891bb11ce239449e89070b3a168c261817729d61b6a07ac7e9032603d2081c2cb07b2124a080c09d0172035207fc43901a503e6a7f87ef01eb10e405740f180023cea001c0031fd103b600192a481d7000c81640e180063f6206cc0031fed03560018f4e819f000c7e840bd8006400205ac003203502ce0018ede814b000c81040a1800640aa04dc00320610226001902e80eb000c80c407380064042031c0032051017e0018fe6809b000c81a40478006403a01cc0031c2d00ae0018e1480271c6c009833f019900860108a9f193215bc643402180422a742b28c8c804315642ab8aa2803f006400880f2800f000c805400180060004003801f1fee13f4010913f09ca144c25980031fee008489f96a90d9258249af979d225244d49f584fd008652548a18c532276105c6cb402180063fdc88d935f056200ac25b84b3227a0084894402b80063fdc88d850f2dfe00ec01f905301c63dec86c847d2a9a0a0a00fc003000e550c132900f003e129c24d902b20365b24087902d027a3d3a00fc003000e550c132900f1c2e000403a923b1e9e50d408284e12d82406c308801f048a516c2f388db11a620fc46f91bb20523c2c81886f724a1007e272823f007e0a7c18b936500c64bc40e74007800e3ce40008eff002b3c640018edf027a4ca476b40078006000477f8edf000e006c88640078006000477f923f1dbd00060018001002a3ce400f8edf000e3c9402e95dd2aa63cd477584f1011e16040158f371e3211a426f85e306d100ae00184f100023b7ca2f82b1002a3ce437a8683096251bc30686d51272241c72d962e800f000c0008f2d002a3ce400f8edf09fa375c6ec846b09da013402380070a3202aca76955302ee061479a8eeb0a7e160478c84df007253f4482802b0f5216942cf8f3d059a1f442e18463106d013600184ed08fe000479680151e72) (q (ReplayFast.packedGroup 6 0x572a09ed52d000504ee9d0800282730b5c001413391a2000a098d32b000504b60159324815b02b4001405b80b6000a02cc059000504962848002823f00ac89f410f8056452a085c02b22890416015913a820700ac8a64101805644d207fc02b214103f60158e5081e300ac8a040ed80563dea075c02b20a503a6015911a81cf00ac84f40e5859a000a053c0a700050386015846681bf00ac89e40db80560aba06cc2d10005035e015912881ab00ac12840d38056095a028c051000503460158252819f00ac86d40af815e000a055c0ab0005033628c80028197061400140c78312000a061c507000502d62818002814713f4001405d80ba000a035ca9700d62aca049c147000502260859306800f00ac00340738006016c104851880bf000c1d180ff015d00e60018691016900ae001896d005500ce3e9877300e500be92780028057000c16e829d09fa07b402f809300a60224019813d00565114aa180910072028c25c97c1005e4632015c0030066138c045802b2a8600547358e711cfa38bc216868301bd028e001845f04964eaa04bd5bd0005024e8c78ead00060afc00184fd05ba025c04981ed265602ba049c003238e00acaa1801500a6022422f90c723b6479c2c093e7012646ccbe0832723d1013630884528067000c99480331f6e013402fc00309fa0b1a026c00309fa0134289805f08be024e0019543057e4f9c18a824b0971017e00182dd053a13f40f6944506e24ca4061404d80060b7414e84fd03da139c026944506e2030a026c08900a6117c02680930ba2514c3c0805e8127000c02984e7018e013422f869b01121f2c3f693ab00060174aa1814f01120054125839b2e56028c04940c9811e037a063c00309fa48e4266801b25ee000a049c0931f8d0226001933d05ba0a74a9681252c42014c27e81ed0282133493494130c4e1c9c04487ea8187000c16e816909fa07b46fe837281832d6cbcb8fa4817f019c5558aaf076e2ae205ec0031276176c05acd1d027d02ce001868300ba140c3e986f30b8a1b5a054d21300050296a2f800281470fac0518d6d0ff635a2051c7f5100e35aa050c15705da028440888091a6102861768d33102e36fa04dc3bf078500be0019543002a026c017813d1f724af47ce402fa2f2462c01791908127024c7cc409ba32604f47dd40939f4e4af47e540898ba2017a03ac4a52df101ce6b580e90f05018eb20800280bf000cb958516809f05fc001404da47e000a023c00309ca16340a24039a7ce000a01bc3e7029500ce4b6800280575a6c00140178e1a4e448b89100801f0b54001400b81464722004c52d01c9001e61e80c08007000c272800700123cbc0614009800e18b400580150006027406a8017054e011a003c003013a035400380cb00ca03f2003c00309f6139402989630836011c052800b08fe000c91184b9013a035400384e512c6002409780530d12560c31386bd1a2e031c1e8400b816a002c00196c90141002e005800f011100a6b658014801f02d40528047094e13ec3168003013a035400480530052496c007815502e2059c0d381a5033602f40278347044e017a014c029002f005408080028017002400591090169002e36480bf00070294004804700060054059811f01d5000e00180a101d600ac023800900ca03f4a948133016a036424d806501fa54a405a84b7001200f40298545025e018c04d86790a7e1c0420f40038012011c25380eb0bc6014caae806301aa0414019848101b2236c46986ff04f200dc44588df276a02e4260801501fa442405a853f2902120c005860d068201cc02f8017000500de01986ff04f206ea018c4b3002900a68848008802f0a44004c053014a011c29980ed01860024050801701aa00a400a9529096e02d40ec849b01b235141778f2f019232fa014c047002e035400480a506660f4a00bc0c30012028427d8063019e011c052809d09ce0b3c0758015024e234c46f88471cc202d2004c0c3008e033c05280ed002e00e425395ed11b223cc46988df001200540318031016a13ac29f84830c1a01d200bc0a5008e03b406780c300120054253862d006e018c02f85e708f6234c46e88df10b2005c06a84e1030202f402680d904e200a4054800b036a0ea4a40934502be02d2026c1052d820a8c081402989c209c49204017814a011c25380ed019e00dc2f3847b11a6237c46d888b0186002400a8063013a48ec08780eb01b202d4ba583408013129c01b811d002e017c2f3822108f6236c46c88dd11161f3c426806f001600240e8802904da055404996df01a9005e00b8039a6ae035200bc62d007200ac07280e107a613ec026829f04ce005c24940c381fa03c41bd8088817f027406580d481771714204405581a60e02003c00700aa019405d8053273a082410380fd09f601cc28240bb800e019405d80a1096e08ec91680d101923cbc07e40bb81ae001c25395ed11b223cc03ac0532c26019407e80b500c60f9404d807392c613340614007800e0154106939c800f02fc07380bb041a0854108805506ce0d6c1b1836f06da021c24c84b300a6153c03f84c50076035405080cd158e174406b80072bda236447980b500c60f9404d400780e6001c03a853f0ee635d206bc0ed008d03363c587890ba21c64311940512c6324c2669780817f04b428b80530232) (ReplayFast.packedGroup 6 0x28c37a8fb500e2003405a80cf24ce178c30687630c1e236c02a883f0a96197c28d872901de1dc43b980f91b6a1e3c6fb969680bb015c02e818100f21b240e040799f7206bc7dc80571f3a01e47d980b711a6237c03d405780ae3ecc7d4808d0b02027c0528f9d096202ccbe08fba814b3e740fd8fb8813f03147ce408d9f3a01740c08f5c80af02947d9801d1f5237f40b6804b093e00b4051948111c2235406484e50086023404f8c931f7615fc15585c301760f5c3318f5702ee53ec0af81c900ad032600e816d1f5204e409e8fb729962aa400180e3032102967dc80a509da012c7d98dfd1f6e137c3418fa90a7e03240958f5d00062aa2052c0431f5206fc2bf8fb3064e3eea03dc8471f5101e612a9222803b007405280e52aba042a00ec0a300f2007408580510156072c59c829d0336066428b811b00f630841808c06803b0c8c73683f9013a0a740b28eab1c7a007475840e580a200f40e540a5ae2239b203cc0792aba5184085803c80f30d5c1b280a3014a0ae402881cb015601e4ab140a58e3a0d5c07287890f0e5f04052810b01d503960298b39053a1cc41b280e502d2043c0bb8111006a025c60b84dd09ca3ea474d8e271d262f0c718411180a61cac39881690b1e1c7419183210ba20684356840d0f8a139435a813e821f028c0a380ab00a2042e04a8df881cb014c1b0835701ca174408580e10355042e395871d06c217440d087eb0f920e0475a40e596721cc41b28c171d1d016e02d80e5019904060d683251c190196039806481e746d48e4853f23b9004e01f8012816302546f640138206040403f40078026011400380db11ed004e07b80f301621d640098141000e23da083c131015503b601f80ed01d6020a069c0a300a202b2040c4e5037250043478025079e04fa032c06501a5005604080148107020c00a407f80fe0052043c0870029040e09a80148203090c00a40ff849e005207ec23b002903b6123801480f701ec00a407980f20052075c4b70029039e0978014807700ec00a403d807a005201fc03f00290146028801481c70d7c088404d89da013206fc5c5020d0226038808881bb0b6c07840d1824a334a020c0410825030e06183de819f06f400440bd884a03a2042c08501d102d60388974814b028c9ad409f8146535a04ac0b900110206028808081070144041407f80a201fa045c14b012901c6111800880ab017405a84968093054c733400981d60024045805d0146059c05280a900ca014c0c0804909ca5b24021802f0a2a02f406880dd01da015467486b3186e037a024c08b00ba060402980eb001203a4234807100923c4408181cd021e042c07f868311a6137cbcb40498152032c02980a502a60a7425897c102ae145c09d81750b6e152caf18145033e068402483810cfa0e4407b80e280e30024074862d019e027c03840cf8c5a0024032817880e30024316860500ca034407580711869015627280a30086068402a409fa722027c06740098116039cb6484e5014a02a402e80a3005e002464980fd09b210a424b926f12765004149872d02921b1402983ba81fb022c0e380e68013039c04580a900ba028c0b3815301fa04e40468053030205140cf80091a56086207ec0e70116139401780a50152017405181c7280216ac2148149017a125a076d26d2cba2f3a073c0e7011606e4258815702d602a407685af03ca011400440ed81ce158c0454009811601740c0814528320022073c0e701d706bc04540e780a6039a02ac05502e9003626f800c81cf06e404580a501ca4d5c054805d0146059c0a98065053a03f40988009008a0cdc0888025032a4bec24b8c79069e189405e8b19025a1c9c9b9850d29fe4dbc0508174801303a407580ed01ce002408040fd811601740c040f5814603e434c87a1027d022e045955d01f9010602080f4817f02fc094408b811603b2082c05f026503f60e880ea81af028c3f886f30389022e0e880eb00a6041407e800301ce160406b808b008605d40808327031e03c2045c10101d21384045829d01ae211c07e811f11c2000c073858103e203c40ac819083a71a3c14b86c083a30744029810483a3035c074802d0146127c02584eb020214b408e853f070a51042e184dd0a29013602696d2839f314cb2c80ae8177127c29680ba839b03a487f9261021d071602f846083875b2406e41c181ba071a0dfc4e50d1e04fa096c0730259000e1868002821b04340014107820e000a07cc0f9000503d607a8002827f04fc00141118222000a0acc159000506ee93180028227044c00141b59b72000a01ac035000506ce20b800281bb037400141afae5e000a015c02b08e106b62398002834b08e40014195a702000a011c02b0045064e01583b083230c7c001418f83fa000a0c6d395000504de09b8002813f00ac04f418b80560cc2038c02b00e106260158828830b00ac57240438086000a0c1c02b169905860b0800280ef01dc0014181aaa6000a0bfcd47000505f6af2800282f71544001417980562ee20bac02b228505c60158ad482db12bc00140e38056038a0b5d46f000505a6a0a800282cf52b40014165a816000a0b1c5f50005057e1f0800282bb5e540014157ab8a000a0a9d37f000505469a88002829f5114001414dae3a000a0a5d6a90005051e9a68002828b580c00141418056)))) (q (q (ReplayFast.packedGroup 6 0x84002838300860a5420383f10072013435d850d006e011c00280e9003a028c3f8805100aa02ac0b3812101960cb4486800f02e101363f880430146072402682970f890136021840707e200e414a800500a6028c38d83bb008e097c0694043800a014c05187cb1c4240fc27283bb00c6013c0c04041836a1f2a01bc7150e3e1f12012d26d0cda145a010d65106fe02ba00bc0a3002e485cb6f80430022015c0cd80aa802f00140748053006e007405187f1004a015c0268769039e017c09e816d09ca14343f5835d05d61ca493b86e10a9605ac00b839b0081005e0028017012a3ea47c584a315b9005e00280530146014402a8103015606040108177002e4612026c005009a03a202bc00501d2014c01b80a30fe2015c09e81cf0099015e00280e900a600dc00e80a30fe2015c0a18c6d0ed2073ca8282fb02da0eac1cd8be080af015c408880d18e101061ce804080af00140748053006e1fc4026950518ea0c04659404d98ee0c0465a4025800a014c05187f102c2013422b839707260e2c1ca805700d601b4012950505c100965f58aa518b632dc03385730026002c01290e680db001402980a30fe2121c67e84e500bd01ae00280e917c20bfc64e40578342013c055404d800a3e3c0518161000a014c01b801d0fe2025402880ab030206740cc8e6f029e05b403981cf00ae2c9201bc04d006e1052034c43f1f1d013e0288047812a3e3a021c0a3242e5b7c0088199015500de02187f100a6001403480630302013c00c8051006e02543e58f91008e1f4c03e8f9680d3001402980a30086058400e87f100b6019422b8e6f029d019605187cb207e139434783ba80b3001400e80a3015601dc0a3805900a202c41b94057801601fc01d8120809b028c0218161003a1d9c1cb804b80b6053a021c7f10096013402180570e9601945f38c7105f60024075878280cb012c02b874b0086013405187f11002200c6368bdd0a1a0bfc10b87830012022a02bc7d111d61fd44018c748087013405185170082010c028819f015501360258767003a028c039839b009a0144083404d80960e6c021867300c9012e58a83ee808702540dd800500a63e443e9801b1f2d010604380090082019c17d806a80832a540348bde807b017c05180410186025a00dc18d0036054201cc04f05e6053402784d1015500c617d8c40805b00b404d8811100a370a016c09b1a6a1fdc699402b81d202f47ca827121d500a68b7916722ba0c9c8a940258652419200bcfa9216246040ee9064801f03f407f8372801b3e4c7c58f911f2e037c7cc400b807a039c03f400580a6028c00284e50086017c006805101160604014800f001600048f1400b800a003402980510302022c05184e50086017c014800f013a06cc05581770016129c00091dd01e243247dc91eb01e6160438188790ee6421c01e80e700fe49ec6cc400d80560274002c00b000a0034273928f00c64d5c5aa81b722d6005c0168009095242148639101023a0874137832b194e04541b5401780c6139c94780a300a2034c01d80ab242e032c12d825f004a0bdc09f400d800a3edc002811f01720144000815123cd002e00280530146002c3f8800d00a206048e384e50116017c014800f00024722007c4e50d1200e4068400d800a471c04e802a801700148e3804323950016029800f0012005c00684e7251e018c09b935700c200c425480052e8e012c87e4005a192002c881916d000a421a025c4a909be11a434184f12e8e412484b9789024d00c60078017001a4d5c273813700c6002402990f72386472485f84f1011e01b200bc095001f014c051805101a60004055818102ee012c24c80eb0062005c026800f2bda236447988d311de237c43a80910d36477486491c923c646d407980dd0b02113c1f284eb290216940ad86ed2611013600b805101a600040a88fb909ce4a3c9ab806f00ad005e0698001009a557400b800f1f71005e069800f01a6000402880a300960134073803d00fe01ccaae81670d36007475980dd029e004c00b404b80aa012c02a80a300a202ac065818102ce034c00e805700de004c01f80ed16960054041816b0232065c15b8f15283237f46528e3480df028c02880ab02ee060400080d309be014c007910301e247748648273276e00147dc806122d9015e000800f210d015601e80e70029012e06980010099005e04a800101a614ac34d849901d6005c091815500960136007800a809700f4073807f01ee01cc1c680d4806700740518b3b0a66038c0a7402b812a0036004805300f21b2402b800d0126028c01584e5008603d402584ab0df23ea412a81b3009a3e7c0198fa6809b02240b7877323bd012e01581bf0afe014c00480790086003402b8fbd1f423f1c1938fa88057014c02b8fb50012014c04682b1005a015c03c86c900ea003400e80a3095601c437c802b1f463efc7028055009613ac044804d260e12fc26186850d0e1f4c47088e511d23f2446a8907109a174423b806f202a04642b7894f12ae05f41ed890f02ee17242cf402b895600b4ba383251bc601ec7b3815d0055023602b8079001a028c057804f1f6e3ed403dc6c9005a11a426f8683064a499c7cf8f5b0182234a03ace090202380a02ec0d9018e02ba02acfa300ea3f0a006c05d1f6e3ea4254805d0152032c03c86c900ae) (q (ReplayFast.packedGroup 5 0x3400e87f1000a06040d08199000e04840128c14801b000c13680a30fe2014c0028013002a005c015801b034a06fc2bf80191f523e5c7c881c3001a3e2c193808a803303a4001827121d1005e3f88003002600540ae87f10006004c00a826d003a028c02d81b9002e0064008801f0f8606fca0092b103620fcca8c83e7014e03ec4a481090355007e573805d006e1f140a787532ec1005e3f8800300260054573805b0146017413680530042001400e80ab0196005c01b81170f8a053c17e810d067204840b8838303360cb200bc7f10006004c00a8ae700a613943e181bf1a3a163c3918081004e074a00ac00500a609b405187cb031213940e492db25d654bc0c080648027014c13680632dbe05cc032400f814600f2003c0530ed200ba001c01701461fc40298005001e05840018533000e0fec0cc81a3034e03840bf8397158e45fa003c00f002e001c0518161000a03a402987f1052a139c9b68147013203844b2805f034200ec1cb804121d2087414c8cfd188d001e003800b800a3e3a003c053000a000c737800f002e45fc8c585c5000e0c3c22083e30071001e051800501d2001c22b80b900a2000400980ab2322036c0d08c92800f014c002918b0146058400e87f1029e05b40bd81cf23220684aab4003801e005c3f880a302c2001400a869b003e000c73784570146058400e804a800755740c180e1004625941ae83950006002c0348006803f55740518161000a0fec4b28047001500563f880a302c2060c00a8005030e025a00ac1a7034206a400f80aa801f00a400b800f006213940028053002a1fc428b80330059005605180510156034c27384e500a61fc4286819b033e015400a803f01b60544bbd81cf0f320e02019c0eb02e100b6051805102ce1fc40508517005a03ac3f587170f0500c62738032805f05b40e74029801e014c05187f100be0e040078017005200bc14a87f128e200bc04b80310067001402340318146014406980ab03365dea017c74d0fe21d9c00280e9003a00bc93c8bcf19fa00c438086fb02e246843bf816c806300c469940298fe251c400780170f0e1e0c1ce839b006600bc3368bcf005e03ac7308097000a014c05187f119fa00a40828042805339840c28113295600a40664043800a014c0518029015e02b40cd93588053097412f80bf027e45542bf802880671fc43c38017052a0d641ad87830ece014c051805f001e007401780eb052e0434019867d012a0bc2007c005002e00743f8800f0ece1d2c98992470736010c02784e50099013e1ac835b01d21f2c086840702c60484486404381460a542738308801f005c3f880a300a6) (ReplayFast.packedGroup 3 0x3c0038015002200fc02281eb0012028c05587f1000a06040908017004a066c48640198ece0e440a74015800609b400a9365000e1fc40dc800f28e2005e0068380802b001c3f8800304da06e4007800d25aa0e02003c05b000609b4949801d01461fc40b08007002a0e4c0298005029e03840748ded0e3e1c8c0ae82790b1e06fc73c4015814605843f8800304da06e402d801b003a4d941c5818b280209a40298005029e133473880491cfa1db473c80d71cd5001e3f8800304da06e4003800f8036003ca649624800f000c13692930022011400383970027028c055800d000a06040d0819902423052003c0a30156))) (q (ReplayFast.packedGroup 2 0x43aa003c007000609b400e80a300b6017400487670032053c1cd81f480131fc4001826d0372003c0068381014601740dc8007000609b43f88009002254bc58c818b01c2579c05383f700b100263f8800304da06e400780072526028c0558013034206740cc80452e3e2c640c94007800609b494987f10372) (q (ReplayFast.packedGroup 1 0xc003800102a24642003c051000702540058003000a00d42e891928007000c006800704da0014004802b09ca5b12004c00501d2027403080850452) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37534 : (runProg 6 (evenMask 217) (s37534,get4 s37534 0) p37534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h46 h80 h85 h98 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3272,(R (R Z7122 u46 46) u110 110),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z4404,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1543,(R Z5359 u120 120),Z1543,Z1543⟩,⟨(R Z2588 u98 98),Z6086,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z189 u72 72),Z3460,(R (R Z7278 u46 46) u110 110),(R Z189 u72 72)⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨Z1773,Z5470,Z1773,Z1773⟩,⟨Z2700,(R Z6574 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z522 27),Z3729,(R (R Z7554 u46 46) u110 110),(R u27 Z522 27)⟩,⟨(R u8 Z1221 8),Z5081,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1996 101),Z5699,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2874,Z6825,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z753 80),Z4080,(R (R Z7749 u98 98) u108 108),(R u80 Z753 80)⟩,⟨(R u27 Z1400 27),Z5176,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),(R Z5811 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3096,Z6981,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3294,(R (R (R Z7152 u46 46) u108 108) u110 110),(R u65 Z32 65)⟩,⟨Z1005,Z4480,Z1005,Z1005⟩,⟨(R u27 Z1565 27),(R Z5386 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,Z6186,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3563,Z7339,Z300⟩,⟨Z1135,(R Z4962 u120 120),Z1135,Z1135⟩,⟨Z1826,Z5492,Z1826,Z1826⟩,⟨Z2766,(R Z6648 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R Z587 u16 16),Z3787,(R Z7649 u98 98),(R Z587 u16 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5099,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),(R Z5734 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),(R Z6847 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4156,(R Z7766 u98 98),(R u80 Z813 80)⟩,⟨(R Z1469 u21 21),Z5192,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2406,Z5845,Z2406,Z2406⟩,⟨(R u121 Z3143 121),Z7005,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R (R Z7182 u46 46) u110 110),(R u65 Z66 65)⟩,⟨Z1028,Z4556,Z1028,Z1028⟩,⟨(R Z1627 u16 16),(R Z5413 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2657,Z6394,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z411 1),Z3602,(R Z7379 u108 108),(R u1 Z411 1)⟩,⟨(R u85 Z1178 85),(R Z5017 u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1880 37),Z5550,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2802 u120 120),Z6696,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z642,Z3829,(R (R Z7676 u46 46) u110 110),Z642⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨Z2193,Z5755,Z2193,Z2193⟩,⟨(R u57 Z2952 57),Z6878,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z883,Z4236,Z7796,Z883⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨Z2433,(R Z5870 u120 120),Z2433,Z2433⟩,⟨Z3199,Z7030,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3390,Z7244,(R u65 Z130 65)⟩,⟨(R u85 Z1077 85),Z4632,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1650,Z5445,Z1650,Z1650⟩,⟨Z2675,Z6526,Z2675,Z2675⟩⟩,⟨⟨Z484,Z3644,(R (R Z7516 u46 46) u110 110),Z484⟩,⟨Z1203,Z5056,Z1203,Z1203⟩,⟨(R u37 Z1912 37),(R Z5648 u120 120),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2850,Z6747,Z2850,Z2850⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z3874,Z7702,(R (R Z694 u16 16) u46 46)⟩,⟨(R u91 Z1383 91),(R Z5153 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2231,Z5782,Z2231,Z2231⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6947,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z920,Z4308,(R (R Z7837 u46 46) u110 110),Z920⟩,⟨Z1527,Z5320,Z1527,Z1527⟩,⟨Z2541,Z6016,Z2541,Z2541⟩,⟨Z3246,(R Z7085 u98 98),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3276,Z7126,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4420,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1547,Z5367,Z1547,Z1547⟩,⟨(R Z2592 u98 98),Z6092,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3493,(R (R Z7282 u46 46) u110 110),(R Z193 u72 72)⟩,⟨(R u85 Z1123 85),(R Z4716 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨(R u101 Z2729 101),Z6588,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3756,Z7562,(R u91 Z546 91)⟩,⟨Z1232,Z5085,Z1232,Z1232⟩,⟨(R u101 Z2000 101),Z5708,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2885 u40 40),Z6830,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u80 Z758 80),Z4104,(R (R Z7753 u98 98) u108 108),(R u80 Z758 80)⟩,⟨(R u27 Z1404 27),Z5180,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z5815,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),(R (R Z6986 u46 46) u110 110),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3302,(R (R Z7158 u46 46) u110 110),(R u1 Z37 1)⟩,⟨Z1012,Z4508,Z1012,Z1012⟩,⟨(R u91 Z1580 91),Z5394,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,(R (R Z6210 u46 46) u110 110),Z2645,Z2645⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3569,Z7344,(R (R Z347 u69 69) u72 72)⟩,⟨Z1139,Z4988,Z1139,Z1139⟩,⟨Z1833,Z5496,Z1833,Z1833⟩,⟨Z2775,(R (R Z6660 u46 46) u110 110),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z592 80),Z3800,(R (R Z7654 u46 46) u110 110),(R u80 Z592 80)⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨Z2112,(R Z5739 u120 120),Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z6853,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4172,(R Z7778 u108 108),(R u80 Z822 80)⟩,⟨(R u85 Z1481 85),Z5205,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2411,Z5850,Z2411,Z2411⟩,⟨Z3158,(R (R (R Z7016 u46 46) u108 108) u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R Z7209 u46 46) u110 110),(R u1 Z89 1)⟩,⟨Z1032,Z4580,Z1032,Z1032⟩,⟨(R Z1631 u16 16),Z5420,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2661,Z6460,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z443 65),Z3616,(R (R Z7386 u46 46) u110 110),(R u65 Z443 65)⟩,⟨Z1183,Z5023,Z1183,Z1183⟩,⟨(R u101 Z1890 101),(R Z5568 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z6704,Z2806,Z2806⟩⟩,⟨⟨Z660,Z3835,Z7681,Z660⟩,⟨Z1358,Z5132,Z1358,Z1358⟩,⟨(R Z2217 u108 108),Z5759,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2956 57),Z6884,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z898,Z4252,(R (R (R Z7821 u46 46) u108 108) u110 110),Z898⟩,⟨Z1510,Z5276,Z1510,Z1510⟩,⟨(R (R (R Z2461 u16 16) u40 40) u46 46),Z5974,(R (R (R Z2461 u16 16) u40 40) u46 46),(R (R (R Z2461 u16 16) u40 40) u46 46)⟩,⟨(R Z3207 u110 110),Z7035,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3413,(R Z7252 u98 98),(R u8 Z159 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4648,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5454,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2682,(R (R Z6542 u98 98) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z497,Z3651,(R (R (R Z7525 u46 46) u98 98) u110 110),Z497⟩,⟨Z1208,Z5065,Z1208,Z1208⟩,⟨(R u101 Z1941 101),Z5663,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2855 u120 120),Z6762,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u80 Z699 80),Z3880,(R (R Z7719 u46 46) u110 110),(R u80 Z699 80)⟩,⟨(R u91 Z1388 91),Z5158,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2236,Z5786,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6952 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z924,Z4332,(R (R Z7841 u46 46) u110 110),Z924⟩,⟨Z1531,Z5324,Z1531,Z1531⟩,⟨Z2560,Z6060,Z2560,Z2560⟩,⟨Z3259,Z7090,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3280,(R Z7132 u98 98),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4436,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1551,Z5376,Z1551,Z1551⟩,⟨Z2600,Z6116,Z2600,Z2600⟩⟩,⟨⟨Z247,Z3510,Z7292,Z247⟩,⟨(R u85 Z1127 85),Z4732,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1813,Z5480,Z1813,Z1813⟩,⟨(R u101 Z2738 101),(R (R (R Z6632 u46 46) u108 108) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3763,(R Z7636 u108 108),(R u91 Z555 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5090,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5717,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2924 57),Z6835,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z768,Z4120,(R (R (R Z7757 u46 46) u98 98) u110 110),Z768⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z5821,Z2382,Z2382⟩,⟨(R u57 Z3111 57),(R Z6996 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3311 u120 120),(R (R Z7162 u46 46) u110 110),(R u1 Z41 1)⟩,⟨Z1016,Z4524,Z1016,Z1016⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,(R Z6266 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z352 u69 69),Z3575,(R (R Z7355 u98 98) u108 108),(R Z352 u69 69)⟩,⟨Z1148,Z5001,Z1148,Z1148⟩,⟨(R u104 Z1850 104),(R Z5503 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2779,(R (R Z6666 u46 46) u110 110),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z603 80),Z3816,Z7658,(R u80 Z603 80)⟩,⟨Z1331,(R Z5111 u120 120),Z1331,Z1331⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z5747 u120 120),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2944 121),(R Z6867 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4188,(R (R Z7783 u46 46) u110 110),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u85 Z1493 85),Z5213,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2416,Z5854,Z2416,Z2416⟩,⟨Z3180,(R Z7021 u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,Z7229,(R u65 Z115 65)⟩,⟨Z1037,Z4596,Z1037,Z1037⟩,⟨Z1641,Z5429,Z1641,Z1641⟩,⟨Z2665,(R (R Z6472 u46 46) u110 110),Z2665,Z2665⟩⟩,⟨⟨Z471,Z3620,Z7501,Z471⟩,⟨(R u85 Z1188 85),Z5028,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1895 101),(R Z5594 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,(R Z6721 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R Z669 u69 69),Z3860,Z7686,(R Z669 u69 69)⟩,⟨(R u27 Z1372 27),Z5136,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z5767,Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z6900,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z906,Z4268,(R Z7829 u108 108),Z906⟩,⟨Z1514,Z5292,Z1514,Z1514⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5992 u98 98),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3211,(R (R Z7047 u46 46) u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3434,(R Z7256 u98 98),Z175⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5460 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2689,(R Z6552 u98 98),Z2689,Z2689⟩⟩,⟨⟨Z504,Z3665,Z7534,Z504⟩,⟨(R u8 Z1213 8),Z5070,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1972 37),Z5675,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2860,(R Z6799 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u80 Z709 80),Z3884,Z7723,(R u80 Z709 80)⟩,⟨(R u91 Z1392 91),Z5163,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2240,Z5790,Z2240,Z2240⟩,⟨Z3066,Z6956,Z3066,Z3066⟩⟩,⟨⟨Z929,Z4360,Z7850,Z929⟩,⟨Z1535,Z5329,Z1535,Z1535⟩,⟨Z2567,Z6068,Z2567,Z2567⟩,⟨Z3264,Z7094,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3284,(R Z7136 u98 98),(R u65 Z25 65)⟩,⟨Z985,(R Z4456 u120 120),Z985,Z985⟩,⟨(R u27 Z1558 27),Z5381,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z6154,Z2626,Z2626⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3536,Z7318,(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z4943,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1818,Z5485,Z1818,Z1818⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6640 u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z565,Z3780,(R (R Z7645 u98 98) u108 108),Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5094,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z5723,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u121 Z2932 121),(R (R (R Z6842 u46 46) u98 98) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4140,(R Z7762 u98 98),(R u80 Z806 80)⟩,⟨(R u91 Z1428 91),(R Z5188 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2395,(R Z5832 u120 120),Z2395,Z2395⟩,⟨(R u121 Z3136 121),(R Z7000 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3315 u120 120),Z7170,(R u1 Z45 1)⟩,⟨Z1022,(R Z4540 u120 120),Z1022,Z1022⟩,⟨(R u91 Z1597 91),Z5406,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2653,(R Z6362 u98 98),Z2653,Z2653⟩⟩,⟨⟨(R u8 Z365 8),Z3591,(R Z7363 u108 108),(R u8 Z365 8)⟩,⟨Z1173,Z5010,Z1173,Z1173⟩,⟨(R (R Z1868 u98 98) u108 108),Z5507,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2797,Z6676,Z2797,Z2797⟩⟩,⟨⟨Z618,Z3822,(R Z7671 u108 108),Z618⟩,⟨Z1348,Z5115,Z1348,Z1348⟩,⟨(R (R Z2168 u98 98) u110 110),Z5751,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z2948 57),(R (R Z6871 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4208,Z7790,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1502,Z5217,Z1502,Z1502⟩,⟨Z2429,Z5861,Z2429,Z2429⟩,⟨(R Z3184 u46 46),(R (R Z7025 u46 46) u110 110),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,Z7236,(R u65 Z125 65)⟩,⟨Z1041,Z4612,Z1041,Z1041⟩,⟨(R u80 Z1646 80),Z5438,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2670,(R Z6496 u98 98),Z2670,Z2670⟩⟩,⟨⟨Z480,Z3637,(R (R Z7506 u46 46) u110 110),Z480⟩,⟨Z1194,Z5039,Z1194,Z1194⟩,⟨(R u101 Z1901 101),Z5611,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2831,Z6734,Z2831,Z2831⟩⟩,⟨⟨Z677,Z3864,(R Z7693 u98 98),Z677⟩,⟨(R u91 Z1379 91),Z5147,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2227,Z5776,Z2227,Z2227⟩,⟨(R u121 Z2980 121),Z6921,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z911,Z4292,(R (R Z7833 u46 46) u110 110),Z911⟩,⟨Z1518,Z5310,Z1518,Z1518⟩,⟨(R u121 Z2523 121),(R (R Z6008 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,(R (R Z7062 u46 46) u110 110),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z182,Z3445,(R (R (R Z7272 u46 46) u108 108) u110 110),Z182⟩,⟨Z1111,Z4684,Z1111,Z1111⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R Z2696 u120 120),(R Z6560 u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z509,Z3716,(R Z7549 u108 108),Z509⟩,⟨(R u8 Z1217 8),Z5074,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5689 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2866,Z6803,Z2866,Z2866⟩⟩,⟨⟨Z739,Z4060,(R (R (R Z7735 u46 46) u98 98) u110 110),Z739⟩,⟨(R u27 Z1396 27),Z5171,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2245,(R Z5803 u120 120),Z2245,Z2245⟩,⟨Z3075,(R Z6975 u108 108),Z3075,Z3075⟩⟩,⟨⟨Z933,Z4380,Z933,Z933⟩,⟨Z1539,Z5350,Z1539,Z1539⟩,⟨Z2578,(R (R Z6078 u46 46) u110 110),Z2578,Z2578⟩,⟨Z3268,Z7116,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3273,Z7123,(R u1 Z5 1)⟩,⟨(R u27 Z945 27),(R Z4408 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1544,Z5360,Z1544,Z1544⟩,⟨Z2589,Z6088,Z2589,Z2589⟩⟩,⟨⟨(R Z190 u72 72),Z3488,(R (R Z7279 u46 46) u110 110),(R Z190 u72 72)⟩,⟨(R Z1116 u21 21),Z4704,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1786,Z5471,Z1786,Z1786⟩,⟨(R u37 Z2703 37),(R Z6576 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R (R Z7555 u46 46) u110 110),(R u27 Z531 27)⟩,⟨Z1223,Z5082,Z1223,Z1223⟩,⟨(R u101 Z1997 101),(R Z5702 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2877,Z6826,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z754 80),Z4088,(R (R Z7750 u98 98) u108 108),(R u80 Z754 80)⟩,⟨(R u27 Z1401 27),Z5177,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2294 37),(R Z5812 u120 120),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3099 u108 108),(R Z6982 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3296,(R Z7154 u108 108),(R u65 Z33 65)⟩,⟨Z1008,Z4484,Z1008,Z1008⟩,⟨(R u27 Z1566 27),Z5387,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R Z6194 u98 98),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z308 8),Z3564,Z7340,(R u8 Z308 8)⟩,⟨Z1136,Z4963,Z1136,Z1136⟩,⟨Z1827,Z5493,Z1827,Z1827⟩,⟨Z2768,(R (R Z6654 u46 46) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R Z588 u16 16),Z3793,(R Z7650 u98 98),(R Z588 u16 16)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5100,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),Z5735,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),(R Z6849 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4160,(R Z7767 u98 98),(R u80 Z815 80)⟩,⟨Z1470,Z5199,Z1470,Z1470⟩,⟨Z2407,(R Z5847 u120 120),Z2407,Z2407⟩,⟨(R u121 Z3144 121),Z7006,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,Z7187,(R u65 Z67 65)⟩,⟨Z1029,Z4568,Z1029,Z1029⟩,⟨Z1628,(R Z5414 u120 120),Z1628,Z1628⟩,⟨Z2658,(R Z6454 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R (R Z7383 u46 46) u110 110),(R u65 Z434 65)⟩,⟨Z1180,Z5020,Z1180,Z1180⟩,⟨(R u37 Z1885 37),Z5551,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2803 u120 120),Z6698,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z643,Z3830,(R (R Z7677 u46 46) u110 110),Z643⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨Z2194,Z5756,Z2194,Z2194⟩,⟨(R u57 Z2953 57),Z6879,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z885,(R Z4240 u120 120),(R (R (R Z7818 u46 46) u108 108) u110 110),Z885⟩,⟨Z1507,Z5257,Z1507,Z1507⟩,⟨Z2435,(R Z5871 u120 120),Z2435,Z2435⟩,⟨Z3202,Z7031,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z139,Z3392,Z7245,Z139⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4636 u120 120),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u80 Z1651 80),Z5447,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2676,Z6528,Z2676,Z2676⟩⟩,⟨⟨Z485,Z3645,Z7518,Z485⟩,⟨(R u8 Z1204 8),Z5057,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1915 37),Z5653,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2852,Z6752,Z2852,Z2852⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z3875,(R (R (R Z7712 u46 46) u108 108) u110 110),(R (R Z695 u16 16) u46 46)⟩,⟨(R u91 Z1384 91),Z5154,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2232,(R Z5783 u120 120),Z2232,Z2232⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6948,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z921,Z4312,(R (R Z7838 u46 46) u110 110),Z921⟩,⟨Z1528,Z5321,Z1528,Z1528⟩,⟨Z2553,Z6022,Z2553,Z2553⟩,⟨Z3247,Z7086,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3277,(R Z7128 u98 98),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4424,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1548,(R Z5369 u120 120),Z1548,Z1548⟩,⟨(R Z2593 u98 98),Z6094,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3495,Z7283,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1124 85),(R Z4720 u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1801,(R Z5477 u120 120),Z1801,Z1801⟩,⟨(R u101 Z2732 101),Z6590,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3757,Z7564,(R u91 Z548 91)⟩,⟨Z1238,Z5086,Z1238,Z1238⟩,⟨(R u104 Z2042 104),(R Z5713 u120 120),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u57 Z2915 57),(R Z6832 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4108 u120 120),(R (R (R Z7754 u46 46) u98 98) u110 110),(R u80 Z759 80)⟩,⟨(R u91 Z1421 91),Z5181,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z5816,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R Z6992 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3303,(R (R Z7159 u46 46) u110 110),(R u1 Z38 1)⟩,⟨Z1013,Z4512,Z1013,Z1013⟩,⟨(R u91 Z1584 91),Z5397,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,Z6218,Z2646,Z2646⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3570,(R Z7346 u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨Z1140,Z4989,Z1140,Z1140⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨Z2776,(R (R Z6662 u46 46) u110 110),Z2776,Z2776⟩⟩,⟨⟨Z593,Z3810,Z7655,Z593⟩,⟨Z1324,Z5106,Z1324,Z1324⟩,⟨Z2117,Z5740,Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z6855,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4176 u120 120),(R Z7779 u108 108),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u85 Z1482 85),Z5206,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2412,Z5851,Z2412,Z2412⟩,⟨Z3160,(R Z7018 u108 108),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,Z7212,(R u1 Z92 1)⟩,⟨Z1033,Z4584,Z1033,Z1033⟩,⟨(R Z1632 u16 16),Z5424,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2662,(R Z6466 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z447 65),Z3617,(R (R Z7387 u46 46) u110 110),(R u65 Z447 65)⟩,⟨Z1184,(R Z5025 u120 120),Z1184,Z1184⟩,⟨(R u101 Z1891 101),(R Z5581 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2811,Z6710,Z2811,Z2811⟩⟩,⟨⟨(R Z665 u69 69),Z3854,Z7682,(R Z665 u69 69)⟩,⟨(R u27 Z1363 27),Z5133,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2219 u108 108),Z5760,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2973 121),(R Z6891 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z901,Z4256,(R (R (R Z7822 u46 46) u108 108) u110 110),Z901⟩,⟨Z1511,Z5277,Z1511,Z1511⟩,⟨(R u104 Z2469 104),Z5976,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3208 u110 110),Z7036,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3415,(R Z7253 u98 98),(R u8 Z160 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4652,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5455,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2683,(R (R Z6544 u98 98) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z499,Z3658,(R Z7528 u98 98),Z499⟩,⟨(R u8 Z1209 8),Z5066,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1969 37),Z5669,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2856 u120 120),(R (R Z6773 u46 46) u110 110),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u80 Z700 80),Z3881,(R (R Z7720 u46 46) u110 110),(R u80 Z700 80)⟩,⟨(R u91 Z1389 91),Z5159,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2237,Z5787,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6953 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z925,Z4344,(R (R Z7842 u46 46) u110 110),Z925⟩,⟨Z1532,Z5325,Z1532,Z1532⟩,⟨Z2562,(R Z6062 u98 98),Z2562,Z2562⟩,⟨Z3260,Z7091,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3281,(R Z7133 u98 98),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z4440,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1552,Z5377,Z1552,Z1552⟩,⟨Z2616,(R Z6132 u98 98),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z261 8),Z3512,Z7311,(R u8 Z261 8)⟩,⟨(R u85 Z1128 85),Z4906,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨(R u101 Z2740 101),(R Z6634 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R (R Z7637 u46 46) u110 110),(R u91 Z557 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5091,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z5719,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R u57 Z2929 57),Z6836,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z770,Z4124,(R (R (R Z7758 u46 46) u98 98) u110 110),Z770⟩,⟨(R u91 Z1425 91),Z5185,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z5824 u120 120),Z2388,Z2388⟩,⟨(R u57 Z3112 57),(R Z6997 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3312 u120 120),Z7163,(R u1 Z42 1)⟩,⟨Z1018,Z4528,Z1018,Z1018⟩,⟨(R u91 Z1591 91),Z5403,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2650,(R (R Z6270 u46 46) u110 110),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z354 8),Z3577,(R (R (R Z7356 u46 46) u98 98) u110 110),(R u8 Z354 8)⟩,⟨Z1158,Z5002,Z1158,Z1158⟩,⟨(R u104 Z1851 104),(R Z5504 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2784,(R (R Z6668 u46 46) u110 110),Z2784,Z2784⟩⟩,⟨⟨Z605,Z3818,Z7659,Z605⟩,⟨Z1344,Z5112,Z1344,Z1344⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z5748 u120 120),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2945 121),(R Z6868 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4192,(R (R Z7784 u46 46) u110 110),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1496,Z5214,Z1496,Z1496⟩,⟨Z2418,(R Z5857 u120 120),Z2418,Z2418⟩,⟨(R Z3181 u46 46),(R (R Z7022 u46 46) u110 110),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R (R Z7232 u46 46) u110 110),(R u65 Z116 65)⟩,⟨Z1038,Z4600,Z1038,Z1038⟩,⟨(R u80 Z1642 80),Z5431,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2666,Z6474,Z2666,Z2666⟩⟩,⟨⟨Z472,Z3632,(R Z7502 u98 98),Z472⟩,⟨(R u85 Z1189 85),Z5029,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),Z5598,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2827,Z6722,Z2827,Z2827⟩⟩,⟨⟨(R Z670 u69 69),Z3861,(R Z7688 u98 98),(R Z670 u69 69)⟩,⟨(R u27 Z1374 27),Z5137,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2224,Z5773,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z6905,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z908,Z4272,(R Z7830 u108 108),Z908⟩,⟨Z1515,Z5296,Z1515,Z1515⟩,⟨(R u57 Z2490 57),Z5994,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,Z7051,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z176,Z3437,(R Z7258 u108 108),Z176⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨Z1726,Z5461,Z1726,Z1726⟩,⟨Z2693,(R Z6554 u98 98),Z2693,Z2693⟩⟩,⟨⟨Z506,Z3668,Z7536,Z506⟩,⟨Z1214,Z5071,Z1214,Z1214⟩,⟨(R u37 Z1973 37),(R Z5676 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2861,(R (R Z6800 u46 46) u110 110),Z2861,Z2861⟩⟩,⟨⟨(R u80 Z711 80),Z3886,Z7728,(R u80 Z711 80)⟩,⟨(R u91 Z1393 91),Z5164,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2242,(R Z5792 u120 120),Z2242,Z2242⟩,⟨Z3069,Z6971,Z3069,Z3069⟩⟩,⟨⟨Z930,Z4364,Z930,Z930⟩,⟨Z1536,Z5333,Z1536,Z1536⟩,⟨Z2568,(R Z6074 u108 108),Z2568,Z2568⟩,⟨Z3265,(R Z7108 u98 98),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3285,(R (R Z7139 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z989,Z4460,Z989,Z989⟩,⟨(R u27 Z1559 27),Z5382,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,Z6156,Z2627,Z2627⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3539,(R Z7333 u98 98),(R (R Z296 u69 69) u72 72)⟩,⟨Z1132,Z4956,Z1132,Z1132⟩,⟨Z1820,Z5487,Z1820,Z1820⟩,⟨Z2753,(R Z6642 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z574,Z3783,(R (R (R Z7646 u46 46) u98 98) u110 110),Z574⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5095,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2064,Z5724,Z2064,Z2064⟩,⟨(R u121 Z2933 121),(R Z6843 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4144,(R Z7763 u98 98),(R u80 Z807 80)⟩,⟨(R u91 Z1429 91),(R Z5189 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,(R Z5834 u120 120),Z2401,Z2401⟩,⟨(R u121 Z3137 121),(R Z7002 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3316 u120 120),Z7172,(R u65 Z62 65)⟩,⟨Z1025,Z4544,Z1025,Z1025⟩,⟨(R u91 Z1598 91),(R Z5408 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2654,(R Z6364 u98 98),Z2654,Z2654⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3593,(R (R Z7364 u46 46) u110 110),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u85 Z1175 85),Z5011,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1873 37),Z5508,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2799,Z6682,Z2799,Z2799⟩⟩,⟨⟨Z621,Z3823,(R (R Z7673 u46 46) u110 110),Z621⟩,⟨Z1350,Z5116,Z1350,Z1350⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z5752,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2949 57),(R (R Z6872 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4212,Z7791,(R u65 Z866 65)⟩,⟨Z1503,(R Z5218 u120 120),Z1503,Z1503⟩,⟨Z2430,(R Z5863 u120 120),Z2430,Z2430⟩,⟨Z3188,(R (R Z7026 u46 46) u110 110),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,Z7237,(R u65 Z126 65)⟩,⟨(R u85 Z1069 85),Z4616,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1647,Z5441,Z1647,Z1647⟩,⟨Z2671,(R (R Z6510 u46 46) u110 110),Z2671,Z2671⟩⟩,⟨⟨Z481,Z3639,Z7509,Z481⟩,⟨Z1199,Z5044,Z1199,Z1199⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5616,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2832,Z6737,Z2832,Z2832⟩⟩,⟨⟨Z679,Z3866,(R Z7694 u98 98),Z679⟩,⟨(R u91 Z1380 91),Z5148,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2228,Z5778,Z2228,Z2228⟩,⟨(R u121 Z2981 121),Z6923,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z913,Z4296,(R (R Z7834 u46 46) u110 110),Z913⟩,⟨Z1519,Z5315,Z1519,Z1519⟩,⟨(R u121 Z2525 121),Z6010,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,Z7066,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z183,Z3452,(R Z7274 u108 108),Z183⟩,⟨Z1112,Z4688,Z1112,Z1112⟩,⟨Z1736,Z5465,Z1736,Z1736⟩,⟨Z2697,(R Z6562 u98 98),Z2697,Z2697⟩⟩,⟨⟨Z510,Z3718,(R Z7550 u108 108),Z510⟩,⟨(R u8 Z1218 8),Z5077,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5691,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2868,Z6804,Z2868,Z2868⟩⟩,⟨⟨(R Z748 u16 16),Z4068,(R Z7737 u98 98),(R Z748 u16 16)⟩,⟨(R u27 Z1397 27),Z5172,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2247,Z5804,Z2247,Z2247⟩,⟨Z3076,(R (R Z6976 u46 46) u110 110),Z3076,Z3076⟩⟩,⟨⟨Z934,Z4388,Z934,Z934⟩,⟨Z1540,Z5354,Z1540,Z1540⟩,⟨Z2580,(R (R Z6079 u46 46) u110 110),Z2580,Z2580⟩,⟨Z3269,Z7117,Z3269,Z3269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3274,Z7124,(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4412,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1545,Z5361,Z1545,Z1545⟩,⟨(R Z2590 u98 98),Z6089,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z191,Z3489,(R (R Z7280 u46 46) u110 110),Z191⟩,⟨(R Z1119 u21 21),Z4708,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1787,Z5472,Z1787,Z1787⟩,⟨(R u37 Z2712 37),(R (R Z6578 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3752,(R (R Z7556 u46 46) u110 110),(R u91 Z541 91)⟩,⟨Z1228,Z5083,Z1228,Z1228⟩,⟨(R u101 Z1998 101),(R Z5703 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2881,Z6827,Z2881,Z2881⟩⟩,⟨⟨(R u80 Z755 80),Z4092,(R (R Z7751 u98 98) u108 108),(R u80 Z755 80)⟩,⟨(R u27 Z1402 27),Z5178,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R Z5813 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,Z6983,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3297,(R Z7155 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z1010,(R Z4500 u120 120),Z1010,Z1010⟩,⟨(R u27 Z1570 27),Z5388,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R Z6196 u98 98),Z2642,Z2642⟩⟩,⟨⟨Z326,Z3566,Z7342,Z326⟩,⟨Z1137,Z4964,Z1137,Z1137⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2771,(R (R Z6656 u46 46) u110 110),Z2771,Z2771⟩⟩,⟨⟨(R Z590 u16 16),Z3794,(R Z7651 u98 98),(R Z590 u16 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5101,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),Z5736,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),(R (R Z6850 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4164,(R Z7768 u98 98),(R u80 Z816 80)⟩,⟨(R u85 Z1475 85),Z5201,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2408,(R Z5848 u120 120),Z2408,Z2408⟩,⟨(R u121 Z3150 121),Z7007,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R Z7205 u98 98),(R u65 Z69 65)⟩,⟨Z1030,Z4572,Z1030,Z1030⟩,⟨(R Z1629 u16 16),Z5415,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2659,(R Z6456 u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z437 65),Z3614,(R (R Z7384 u46 46) u110 110),(R u65 Z437 65)⟩,⟨Z1181,Z5021,Z1181,Z1181⟩,⟨(R u37 Z1888 37),(R Z5555 u120 120),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2804,Z6700,Z2804,Z2804⟩⟩,⟨⟨Z644,Z3832,Z7678,Z644⟩,⟨Z1356,Z5129,Z1356,Z1356⟩,⟨Z2209,(R Z5757 u120 120),Z2209,Z2209⟩,⟨(R u57 Z2954 57),Z6881,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z894,Z4244,(R (R (R Z7819 u46 46) u108 108) u110 110),Z894⟩,⟨Z1508,Z5258,Z1508,Z1508⟩,⟨Z2441,Z5872,Z2441,Z2441⟩,⟨(R Z3205 u110 110),Z7032,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z141,Z3394,(R (R Z7250 u98 98) u108 108),Z141⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4640,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u80 Z1652 80),Z5451,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2677,(R Z6534 u98 98),Z2677,Z2677⟩⟩,⟨⟨Z488,Z3647,Z7519,Z488⟩,⟨Z1206,Z5058,Z1206,Z1206⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5659 u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2853 u120 120),Z6753,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z3876,(R Z7715 u108 108),(R (R Z697 u16 16) u46 46)⟩,⟨(R u91 Z1385 91),Z5156,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2233,(R Z5784 u120 120),Z2233,Z2233⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6949 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z922,Z4320,(R (R Z7839 u46 46) u110 110),Z922⟩,⟨Z1529,Z5322,Z1529,Z1529⟩,⟨Z2554,Z6024,Z2554,Z2554⟩,⟨Z3257,(R Z7088 u108 108),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3278,(R (R Z7130 u98 98) u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1549,Z5371,Z1549,Z1549⟩,⟨Z2594,Z6096,Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3508,Z7288,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1125 85),Z4724,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1811,Z5478,Z1811,Z1811⟩,⟨(R u101 Z2734 101),Z6594,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3760,Z7566,(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),Z5088,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u104 Z2048 104),Z5714,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u57 Z2916 57),(R (R Z6833 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4112,(R (R (R Z7755 u46 46) u98 98) u110 110),(R u80 Z760 80)⟩,⟨(R u91 Z1422 91),Z5182,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R Z5819 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R (R Z6994 u98 98) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3306,(R (R Z7160 u46 46) u110 110),(R u1 Z39 1)⟩,⟨Z1014,Z4516,Z1014,Z1014⟩,⟨(R u91 Z1585 91),(R Z5399 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,Z6246,Z2647,Z2647⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3572,(R (R Z7347 u46 46) u110 110),(R (R Z349 u69 69) u72 72)⟩,⟨Z1141,Z4999,Z1141,Z1141⟩,⟨Z1838,(R Z5499 u120 120),Z1838,Z1838⟩,⟨Z2777,(R (R Z6664 u46 46) u110 110),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z596 80),Z3811,Z7656,(R u80 Z596 80)⟩,⟨Z1329,Z5108,Z1329,Z1329⟩,⟨Z2132,Z5742,Z2132,Z2132⟩,⟨(R u121 Z2942 121),(R (R (R Z6863 u46 46) u108 108) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4180,(R Z7781 u108 108),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u85 Z1487 85),Z5211,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2414,Z5852,Z2414,Z2414⟩,⟨Z3173,(R Z7019 u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,Z7213,(R u1 Z101 1)⟩,⟨Z1034,Z4588,Z1034,Z1034⟩,⟨(R u80 Z1635 80),(R Z5427 u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2663,(R Z6468 u108 108),Z2663,Z2663⟩⟩,⟨⟨Z455,Z3618,Z7388,Z455⟩,⟨(R u85 Z1186 85),Z5026,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),Z5587,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2813,Z6712,Z2813,Z2813⟩⟩,⟨⟨(R Z666 u69 69),Z3858,Z7683,(R Z666 u69 69)⟩,⟨(R u27 Z1364 27),(R Z5134 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2220 u108 108),Z5763,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),(R Z6894 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z904,Z4260,(R Z7826 u108 108),Z904⟩,⟨Z1512,Z5282,Z1512,Z1512⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5986,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3209 u110 110),Z7042,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z161,Z3417,(R Z7254 u98 98),Z161⟩,⟨Z1095,(R Z4660 u120 120),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5457,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2687,(R (R (R Z6546 u46 46) u98 98) u110 110),Z2687,Z2687⟩⟩,⟨⟨Z500,Z3661,(R Z7529 u98 98),Z500⟩,⟨Z1210,Z5067,Z1210,Z1210⟩,⟨(R u37 Z1970 37),Z5671,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2857 u120 120),Z6794,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z703,Z3882,(R (R Z7721 u46 46) u110 110),Z703⟩,⟨(R u91 Z1390 91),(R Z5161 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2238,Z5788,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6954,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z926,Z4348,Z7848,Z926⟩,⟨Z1533,Z5326,Z1533,Z1533⟩,⟨Z2563,(R Z6064 u98 98),Z2563,Z2563⟩,⟨Z3262,Z7092,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3282,(R Z7134 u98 98),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z4448,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1553,(R Z5378 u120 120),Z1553,Z1553⟩,⟨Z2618,(R (R Z6146 u46 46) u110 110),Z2618,Z2618⟩⟩,⟨⟨Z272,Z3515,(R Z7313 u108 108),Z272⟩,⟨(R u85 Z1129 85),Z4937,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1815,Z5482,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6636 u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3776,Z7640,(R u91 Z558 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5092,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R Z5721 u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨(R u121 Z2930 121),Z6837,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z776,Z4128,(R Z7759 u98 98),Z776⟩,⟨(R u91 Z1426 91),Z5186,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R Z5828 u120 120),Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R Z6998 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,Z7167,(R u1 Z43 1)⟩,⟨Z1019,Z4532,Z1019,Z1019⟩,⟨(R u91 Z1592 91),(R Z5404 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2651,(R (R Z6272 u46 46) u110 110),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z356 8),Z3578,(R Z7358 u98 98),(R u8 Z356 8)⟩,⟨(R Z1169 u21 21),Z5003,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1854,(R Z5505 u120 120),Z1854,Z1854⟩,⟨Z2788,(R (R Z6670 u46 46) u110 110),Z2788,Z2788⟩⟩,⟨⟨(R u80 Z608 80),Z3820,(R (R (R Z7667 u46 46) u108 108) u110 110),(R u80 Z608 80)⟩,⟨Z1345,Z5113,Z1345,Z1345⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z5749 u120 120),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨Z2946,(R (R Z6869 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z830,Z4200,(R (R Z7785 u46 46) u110 110),Z830⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨Z2421,(R Z5859 u120 120),Z2421,Z2421⟩,⟨(R Z3182 u46 46),(R (R Z7023 u46 46) u110 110),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,Z7234,(R u65 Z117 65)⟩,⟨Z1039,Z4604,Z1039,Z1039⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨Z2667,Z6476,Z2667,Z2667⟩⟩,⟨⟨Z475,Z3633,Z7503,Z475⟩,⟨(R u85 Z1190 85),(R Z5032 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1898 101),(R Z5604 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2829,(R Z6724 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z671,Z3862,(R (R Z7690 u98 98) u108 108),Z671⟩,⟨(R u27 Z1377 27),Z5142,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨(R u121 Z2978 121),Z6906,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z909,Z4280,(R Z7831 u108 108),Z909⟩,⟨Z1516,(R Z5299 u120 120),Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R Z6002 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3220,Z7056,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z177,Z3441,(R (R Z7259 u46 46) u110 110),Z177⟩,⟨Z1109,Z4676,Z1109,Z1109⟩,⟨Z1733,Z5462,Z1733,Z1733⟩,⟨(R Z2694 u120 120),(R Z6556 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z507,Z3708,Z7537,Z507⟩,⟨(R u8 Z1215 8),Z5072,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1974 37),Z5677,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2863,Z6801,Z2863,Z2863⟩⟩,⟨⟨(R Z722 u110 110),Z3891,Z7730,(R Z722 u110 110)⟩,⟨Z1394,Z5165,Z1394,Z1394⟩,⟨Z2243,Z5793,Z2243,Z2243⟩,⟨Z3073,(R Z6972 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z931,Z4368,Z931,Z931⟩,⟨Z1537,(R Z5336 u120 120),Z1537,Z1537⟩,⟨Z2571,(R Z6076 u108 108),Z2571,Z2571⟩,⟨Z3266,(R Z7111 u108 108),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,Z7142,(R u65 Z27 65)⟩,⟨Z1001,Z4464,Z1001,Z1001⟩,⟨(R u27 Z1560 27),Z5383,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,Z6162,Z2630,Z2630⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3543,Z7334,(R (R Z297 u69 69) u72 72)⟩,⟨Z1133,Z4957,Z1133,Z1133⟩,⟨Z1821,(R Z5490 u120 120),Z1821,Z1821⟩,⟨Z2762,(R Z6644 u108 108),Z2762,Z2762⟩⟩,⟨⟨Z580,Z3784,(R Z7647 u98 98),Z580⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5096,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),Z5726,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),(R Z6844 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4148,(R Z7764 u98 98),(R u80 Z809 80)⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,(R Z5839 u120 120),Z2403,Z2403⟩,⟨(R u121 Z3138 121),(R (R Z7003 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z7178 u98 98),(R u65 Z63 65)⟩,⟨Z1026,Z4548,Z1026,Z1026⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨Z2655,(R (R Z6378 u46 46) u110 110),Z2655,Z2655⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3595,Z7369,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u85 Z1176 85),Z5012,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1875 37),(R Z5538 u120 120),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2800 u120 120),Z6690,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z639,Z3824,(R (R Z7674 u46 46) u110 110),Z639⟩,⟨Z1351,Z5117,Z1351,Z1351⟩,⟨Z2170,Z5753,Z2170,Z2170⟩,⟨(R u57 Z2950 57),(R (R Z6873 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4220,Z7794,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1504,Z5219,Z1504,Z1504⟩,⟨Z2431,(R Z5865 u120 120),Z2431,Z2431⟩,⟨Z3193,Z7027,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,(R Z7238 u98 98),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),Z4620,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u80 Z1648 80),Z5442,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2672,(R (R Z6512 u46 46) u110 110),Z2672,Z2672⟩⟩,⟨⟨Z482,Z3641,Z7510,Z482⟩,⟨Z1201,(R Z5051 u120 120),Z1201,Z1201⟩,⟨Z1905,Z5623,Z1905,Z1905⟩,⟨Z2845,(R Z6738 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z688,Z3868,(R Z7695 u98 98),Z688⟩,⟨(R u91 Z1381 91),Z5151,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2229,(R Z5779 u120 120),Z2229,Z2229⟩,⟨(R u121 Z2982 121),(R (R Z6926 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z914,(R Z4300 u120 120),(R (R Z7835 u46 46) u110 110),Z914⟩,⟨Z1520,Z5316,Z1520,Z1520⟩,⟨(R u121 Z2529 121),Z6012,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3239,Z7083,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z187,Z3456,(R Z7275 u108 108),Z187⟩,⟨Z1113,Z4692,Z1113,Z1113⟩,⟨Z1737,Z5467,Z1737,Z1737⟩,⟨(R Z2698 u120 120),(R Z6564 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z511,Z3722,(R (R Z7552 u46 46) u110 110),Z511⟩,⟨Z1219,Z5078,Z1219,Z1219⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5695,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2870,(R Z6819 u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u80 Z751 80),Z4072,(R Z7740 u98 98),(R u80 Z751 80)⟩,⟨(R u27 Z1398 27),(R Z5174 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2249,Z5805,Z2249,Z2249⟩,⟨Z3089,Z6977,Z3089,Z3089⟩⟩,⟨⟨Z935,Z4392,Z935,Z935⟩,⟨Z1541,Z5356,Z1541,Z1541⟩,⟨Z2582,(R (R Z6080 u46 46) u110 110),Z2582,Z2582⟩,⟨Z3270,Z7119,Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3275,Z7125,(R u1 Z8 1)⟩,⟨(R u91 Z964 91),Z4416,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1546,Z5364,Z1546,Z1546⟩,⟨(R Z2591 u98 98),Z6090,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z192 u72 72),Z3491,(R (R Z7281 u46 46) u110 110),(R Z192 u72 72)⟩,⟨(R u85 Z1122 85),(R Z4712 u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1788,Z5473,Z1788,Z1788⟩,⟨(R u37 Z2714 37),(R (R Z6580 u46 46) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3754,Z7559,(R u91 Z544 91)⟩,⟨Z1229,(R Z5084 u120 120),Z1229,Z1229⟩,⟨(R u101 Z1999 101),Z5705,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2884 u40 40),(R Z6829 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u80 Z757 80),Z4100,(R (R Z7752 u98 98) u108 108),(R u80 Z757 80)⟩,⟨(R u27 Z1403 27),(R Z5179 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z5814,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),(R Z6985 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3300,(R Z7157 u108 108),Z35⟩,⟨Z1011,Z4504,Z1011,Z1011⟩,⟨(R u27 Z1571 27),Z5390,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R Z6206 u108 108),Z2644,Z2644⟩⟩,⟨⟨Z343,Z3568,(R Z7343 u98 98),Z343⟩,⟨Z1138,Z4965,Z1138,Z1138⟩,⟨Z1832,(R Z5495 u120 120),Z1832,Z1832⟩,⟨Z2774,(R (R Z6658 u46 46) u110 110),Z2774,Z2774⟩⟩,⟨⟨(R Z591 u16 16),Z3799,(R Z7653 u108 108),(R Z591 u16 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5103,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2109 121),Z5737,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),Z6852,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4168,(R (R (R Z7776 u46 46) u108 108) u110 110),(R u80 Z819 80)⟩,⟨Z1476,(R Z5204 u120 120),Z1476,Z1476⟩,⟨Z2409,(R Z5849 u120 120),Z2409,Z2409⟩,⟨Z3155,Z7008,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7208 u108 108),Z88⟩,⟨Z1031,(R Z4576 u120 120),Z1031,Z1031⟩,⟨(R Z1630 u16 16),Z5417,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2660,Z6458,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z441 65),Z3615,(R (R Z7385 u46 46) u110 110),(R u65 Z441 65)⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨(R u101 Z1889 101),Z5566,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2805 u120 120),Z6702,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z647,Z3833,Z7680,Z647⟩,⟨Z1357,Z5131,Z1357,Z1357⟩,⟨Z2211,Z5758,Z2211,Z2211⟩,⟨(R u57 Z2955 57),Z6883,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z896,Z4248,(R (R (R Z7820 u46 46) u108 108) u110 110),Z896⟩,⟨Z1509,Z5268,Z1509,Z1509⟩,⟨(R (R Z2458 u16 16) u46 46),Z5962,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3206,Z7033,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3397,(R (R (R Z7251 u46 46) u98 98) u110 110),(R u8 Z158 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4644,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1654,Z5452,Z1654,Z1654⟩,⟨Z2681,(R Z6536 u98 98),Z2681,Z2681⟩⟩,⟨⟨Z489,Z3649,(R (R Z7524 u98 98) u108 108),Z489⟩,⟨(R u8 Z1207 8),Z5059,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5660,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2854 u120 120),(R (R Z6758 u46 46) u110 110),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u80 Z698 80),Z3879,(R (R Z7718 u46 46) u110 110),(R u80 Z698 80)⟩,⟨(R u91 Z1387 91),Z5157,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,(R Z5785 u120 120),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6950,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z923,Z4328,(R (R Z7840 u46 46) u110 110),Z923⟩,⟨Z1530,(R Z5323 u120 120),Z1530,Z1530⟩,⟨Z2557,Z6056,Z2557,Z2557⟩,⟨Z3258,(R (R Z7089 u46 46) u110 110),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3279,(R (R (R Z7131 u46 46) u98 98) u110 110),(R u1 Z18 1)⟩,⟨(R u91 Z973 91),Z4432,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1550,Z5373,Z1550,Z1550⟩,⟨Z2595,Z6114,Z2595,Z2595⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3509,Z7289,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1126 85),Z4728,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1812,Z5479,Z1812,Z1812⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z6630 u46 46) u108 108) u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3762,(R Z7633 u98 98),(R u91 Z554 91)⟩,⟨(R Z1249 u120 120),Z5089,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R u104 Z2058 104) u120 120),Z5716,(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨(R u57 Z2923 57),Z6834,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z765,Z4116,(R (R (R Z7756 u46 46) u98 98) u110 110),Z765⟩,⟨(R u91 Z1423 91),(R Z5183 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2325 u110 110),Z5820,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3106 57),(R (R (R Z6995 u46 46) u98 98) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3309,(R (R Z7161 u46 46) u110 110),(R u1 Z40 1)⟩,⟨Z1015,Z4520,Z1015,Z1015⟩,⟨(R u91 Z1586 91),Z5400,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2648,(R Z6256 u98 98),Z2648,Z2648⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3574,Z7349,(R (R Z350 u69 69) u72 72)⟩,⟨Z1147,Z5000,Z1147,Z1147⟩,⟨(R Z1843 u40 40),Z5500,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2778,(R (R Z6665 u46 46) u110 110),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z602 80),Z3813,Z7657,(R u80 Z602 80)⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R Z2140 u46 46),(R Z5743 u120 120),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6865 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4184,(R (R Z7782 u46 46) u110 110),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u85 Z1488 85),Z5212,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2415,(R Z5853 u120 120),Z2415,Z2415⟩,⟨(R Z3179 u46 46),(R Z7020 u108 108),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R Z7228 u98 98),(R u1 Z104 1)⟩,⟨Z1035,Z4592,Z1035,Z1035⟩,⟨(R u80 Z1640 80),Z5428,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2664,(R (R Z6470 u46 46) u110 110),Z2664,Z2664⟩⟩,⟨⟨Z459,Z3619,Z7394,Z459⟩,⟨(R u85 Z1187 85),Z5027,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1894 101),Z5592,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2815,Z6719,Z2815,Z2815⟩⟩,⟨⟨(R Z668 u69 69),Z3859,Z7685,(R Z668 u69 69)⟩,⟨(R u27 Z1365 27),Z5135,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2221 u108 108),(R Z5764 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z905,Z4264,(R Z7827 u108 108),Z905⟩,⟨Z1513,Z5291,Z1513,Z1513⟩,⟨(R u80 Z2471 80),Z5988,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3210 u110 110),(R Z7043 u98 98),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨Z165,Z3433,(R Z7255 u98 98),Z165⟩,⟨Z1106,Z4664,Z1106,Z1106⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5458,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,(R (R (R Z6548 u46 46) u98 98) u110 110),Z2688,Z2688⟩⟩,⟨⟨Z501,Z3663,(R (R Z7533 u46 46) u110 110),Z501⟩,⟨(R u8 Z1211 8),(R Z5069 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1971 37),Z5674,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,Z6795,Z2858,Z2858⟩⟩,⟨⟨(R u80 Z708 80),Z3883,(R (R Z7722 u46 46) u110 110),(R u80 Z708 80)⟩,⟨(R u91 Z1391 91),Z5162,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z5789,Z2239,Z2239⟩,⟨Z3052,Z6955,Z3052,Z3052⟩⟩,⟨⟨Z927,(R Z4356 u120 120),Z7849,Z927⟩,⟨Z1534,Z5328,Z1534,Z1534⟩,⟨Z2564,Z6066,Z2564,Z2564⟩,⟨Z3263,Z7093,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3283,(R Z7135 u98 98),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z4452,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1554 27),Z5379,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2621,(R (R Z6148 u46 46) u110 110),Z2621,Z2621⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3531,(R (R Z7314 u46 46) u110 110),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),Z4941,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1817,(R Z5484 u120 120),Z1817,Z1817⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6638 u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z560,Z3778,(R Z7643 u98 98),Z560⟩,⟨(R (R Z1253 u72 72) u120 120),Z5093,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z5722,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u121 Z2931 121),(R Z6839 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4136,(R Z7761 u98 98),(R u80 Z804 80)⟩,⟨(R u91 Z1427 91),(R Z5187 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z5831,Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R Z6999 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3314 u120 120),Z7168,(R u1 Z44 1)⟩,⟨Z1021,Z4536,Z1021,Z1021⟩,⟨(R u91 Z1596 91),Z5405,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2652,Z6280,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z359 8),Z3589,(R Z7361 u98 98),(R u8 Z359 8)⟩,⟨(R Z1172 u21 21),Z5009,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u104 Z1863 104),Z5506,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2796,(R (R Z6672 u46 46) u110 110),Z2796,Z2796⟩⟩,⟨⟨(R Z615 u108 108),Z3821,(R Z7670 u108 108),(R Z615 u108 108)⟩,⟨Z1347,Z5114,Z1347,Z1347⟩,⟨(R (R Z2167 u98 98) u108 108),Z5750,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z6870 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4204,(R (R Z7786 u46 46) u110 110),(R u65 Z859 65)⟩,⟨Z1501,Z5216,Z1501,Z1501⟩,⟨Z2427,Z5860,Z2427,Z2427⟩,⟨(R Z3183 u46 46),(R (R Z7024 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,Z7235,(R u65 Z118 65)⟩,⟨Z1040,(R Z4608 u120 120),Z1040,Z1040⟩,⟨(R u80 Z1644 80),Z5434,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2668,Z6488,Z2668,Z2668⟩⟩,⟨⟨Z478,Z3635,(R Z7505 u108 108),Z478⟩,⟨Z1193,Z5033,Z1193,Z1193⟩,⟨(R u101 Z1899 101),Z5608,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2830,(R (R Z6725 u46 46) u110 110),Z2830,Z2830⟩⟩,⟨⟨Z676,Z3863,(R (R (R Z7691 u46 46) u98 98) u110 110),Z676⟩,⟨(R u91 Z1378 91),(R Z5144 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,(R Z5775 u120 120),Z2226,Z2226⟩,⟨(R u121 Z2979 121),(R (R Z6911 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z910,Z4288,(R Z7832 u108 108),Z910⟩,⟨Z1517,(R Z5307 u120 120),Z1517,Z1517⟩,⟨(R u121 Z2519 121),(R (R Z6006 u46 46) u110 110),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3232,Z7057,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z181,Z3443,Z7264,Z181⟩,⟨Z1110,(R Z4680 u120 120),Z1110,Z1110⟩,⟨Z1734,Z5463,Z1734,Z1734⟩,⟨(R Z2695 u120 120),(R Z6558 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z508,Z3713,(R (R (R Z7546 u46 46) u108 108) u110 110),Z508⟩,⟨Z1216,Z5073,Z1216,Z1216⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5678,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2864,Z6802,Z2864,Z2864⟩⟩,⟨⟨Z724,Z4052,(R (R Z7734 u98 98) u108 108),Z724⟩,⟨(R u27 Z1395 27),Z5169,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2244,Z5799,Z2244,Z2244⟩,⟨Z3074,Z6973,Z3074,Z3074⟩⟩,⟨⟨Z932,Z4372,Z932,Z932⟩,⟨Z1538,(R Z5348 u120 120),Z1538,Z1538⟩,⟨Z2574,(R (R Z6077 u46 46) u110 110),Z2574,Z2574⟩,⟨Z3267,(R (R Z7112 u46 46) u110 110),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3293,Z7144,(R u65 Z31 65)⟩,⟨Z1002,Z4468,Z1002,Z1002⟩,⟨(R u27 Z1564 27),Z5384,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,Z6164,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u69 69),Z3550,(R (R Z7337 u46 46) u110 110),(R Z298 u69 69)⟩,⟨Z1134,Z4958,Z1134,Z1134⟩,⟨Z1822,Z5491,Z1822,Z1822⟩,⟨Z2764,(R Z6646 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z586 u16 16),Z3786,(R Z7648 u98 98),(R Z586 u16 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5098 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z5731,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R Z6846 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4152,(R Z7765 u98 98),(R u80 Z810 80)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨(R u121 Z3142 121),Z7004,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,(R Z7181 u108 108),(R u65 Z64 65)⟩,⟨Z1027,Z4552,Z1027,Z1027⟩,⟨Z1621,(R Z5412 u120 120),Z1621,Z1621⟩,⟨Z2656,(R (R Z6380 u46 46) u110 110),Z2656,Z2656⟩⟩,⟨⟨Z406,Z3596,(R (R (R Z7377 u46 46) u108 108) u110 110),Z406⟩,⟨(R u85 Z1177 85),Z5015,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1876 37),Z5542,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2801 u120 120),Z6694,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z640,Z3828,(R (R Z7675 u46 46) u110 110),Z640⟩,⟨Z1353,Z5119,Z1353,Z1353⟩,⟨Z2175,Z5754,Z2175,Z2175⟩,⟨(R u57 Z2951 57),Z6874,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4232,Z7795,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1505,Z5220,Z1505,Z1505⟩,⟨Z2432,(R Z5869 u120 120),Z2432,Z2432⟩,⟨Z3197,Z7028,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R (R Z7242 u46 46) u110 110),(R u65 Z129 65)⟩,⟨(R u85 Z1072 85),Z4628,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u80 Z1649 80),Z5443,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2673,Z6520,Z2673,Z2673⟩⟩,⟨⟨Z483,Z3642,(R Z7512 u98 98),Z483⟩,⟨Z1202,Z5054,Z1202,Z1202⟩,⟨(R u37 Z1911 37),(R Z5639 u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2847,(R (R Z6742 u46 46) u110 110),Z2847,Z2847⟩⟩,⟨⟨(R Z692 u16 16),Z3873,(R (R Z7699 u46 46) u110 110),(R Z692 u16 16)⟩,⟨(R u91 Z1382 91),Z5152,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2230,Z5780,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6931,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z918,Z4304,(R (R Z7836 u46 46) u110 110),Z918⟩,⟨Z1521,Z5317,Z1521,Z1521⟩,⟨Z2537,Z6014,Z2537,Z2537⟩,⟨Z3245,Z7084,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3458,(R Z7276 u108 108),(R Z188 u72 72)⟩,⟨Z1114,(R Z4696 u120 120),Z1114,Z1114⟩,⟨Z1765,(R Z5469 u120 120),Z1765,Z1765⟩,⟨(R Z2699 u120 120),(R Z6568 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3726,(R (R Z7553 u46 46) u110 110),(R u27 Z518 27)⟩,⟨(R u8 Z1220 8),Z5079,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1995 101),(R Z5698 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2872,(R (R Z6823 u46 46) u110 110),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z752 80),Z4076,(R (R (R (R Z7748 u46 46) u98 98) u108 108) u110 110),(R u80 Z752 80)⟩,⟨(R u27 Z1399 27),Z5175,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,Z5806,Z2276,Z2276⟩,⟨Z3093,Z6979,Z3093,Z3093⟩⟩,⟨⟨Z936,Z4400,Z936,Z936⟩,⟨Z1542,Z5358,Z1542,Z1542⟩,⟨Z2585,Z6084,Z2585,Z2585⟩,⟨Z3271,(R Z7121 u108 108),Z3271,Z3271⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37534 ok37534)
