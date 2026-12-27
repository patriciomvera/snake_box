import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s24834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999920173121560) (lf 57349) (lf 57349)) (node (lf 16174817455) (lf 1116998268757999680) (lf 16174817455) (lf 16174817455)) (lf 12544308438262509879316) (lf 17249018101)) (node (node (lf 1812111379) (lf 107214061436974) (lf 1812111379) (lf 1812111379)) (node (lf 35738221977629) (lf 16577839214) (lf 35738221977629) (lf 35738221977629)) (lf 1135028616763703500) (lf 70927023808625)) (node (node (lf 8043492070650799079562) (lf 1026930675532202056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197728417) (lf 108862389141536) (lf 141300197728417) (lf 141300197728417)) (lf 135255904018630) (lf 3326235)) (node (node (lf 53328528793625) (lf 1144052853146370172) (lf 53328528793625) (lf 53328528793625)) (node (lf 1794255) (lf 7674539167076483022862) (lf 1794255) (lf 1794255)) (lf 62129856946257) (lf 3162463))) (node (node (node (lf 1138823) (lf 1026927927893983260) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 9372026963314640552008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14967038103) (lf 70926889361469)) (node (node (lf 83418980732527781374738436) (lf 98965375418420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100906021021) (lf 1112519962998456388) (lf 139100906021021) (lf 139100906021021)) (lf 140202699579551) (lf 141304359002361)) (node (node (lf 88521223397525) (lf 1135023667417153620) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 17180917796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8255299691) (lf 3440943)) (node (node (lf 106113677893785) (lf 7084387479601361141788) (lf 106113677893785) (lf 106113677893785)) (node (lf 14027432133) (lf 8117450179329202356244) (lf 14027432133) (lf 14027432133)) (lf 1153054011731837136) (lf 3244397))) (node (node (node (lf 13221666949) (lf 107212987695134) (lf 13221666949) (lf 13221666949)) (node (lf 135252682358934) (lf 2023475) (lf 135252682358934) (lf 135252682358934)) (lf 1794139) (lf 141304224522429)) (node (node (lf 5838725143) (lf 102263910301754) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 129751902421006) (lf 1564735) (lf 1564735)) (lf 70925010214945) (lf 3162371)) (node (node (lf 18144022454287) (lf 136352529055840) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486430125394151096454) (lf 130854501072956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110016824868412175078228012) (lf 3547567)) (node (node (lf 6912598055) (lf 1116979577060327454) (lf 6912598055) (lf 6912598055)) (node (lf 6375989263) (lf 882808885621522468) (lf 6375989263) (lf 6375989263)) (lf 1859763) (lf 3375481))) (node (node (node (lf 221195) (lf 1026915282369413164) (lf 221195) (lf 221195)) (node (lf 1126004373065261234) (lf 16577429564) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16846119067) (lf 115457138711701987074490430)) (node (node (lf 10268893333) (lf 1026926277485690944) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 87971265249306) (lf 17114325167) (lf 17114325167)) (lf 6778560549) (lf 3326223)) (node (node (lf 105014032031887) (lf 1080990367493259366) (lf 105014032031887) (lf 105014032031887)) (node (lf 1712329) (lf 122059750096976) (lf 1712329) (lf 1712329)) (lf 110621361578709332567834702) (lf 3260747)) (node (node (lf 15839232173) (lf 9298185928430976794668) (lf 15839232173) (lf 15839232173)) (node (lf 6510223433) (lf 8117504248913009967172) (lf 6510223433) (lf 6510223433)) (lf 16980549845) (lf 125353654517827)))) (node (node (node (node (lf 155655) (lf 878296495806578716) (lf 155655) (lf 155655)) (node (lf 1974465) (lf 9150666030031676768320) (lf 1974465) (lf 1974465)) (lf 14832804037) (lf 8389615675)) (node (node (lf 10403111059) (lf 1080959577409585198) (lf 10403111059) (lf 10403111059)) (node (lf 68723839311901) (lf 1112497969141694478) (lf 68723839311901) (lf 68723839311901)) (lf 9298154428528259072156) (lf 70927023743041)) (node (node (lf 1286173) (lf 1080973874818842696) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 129753110380576) (lf 581699) (lf 581699)) (lf 8121098343) (lf 3195173)) (node (node (lf 2214830105) (lf 1026904284635856920) (lf 2214830105) (lf 2214830105)) (node (lf 1925315) (lf 990869989521391630) (lf 1925315) (lf 1925315)) (lf 8657969261) (lf 3318163))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 1204363) (lf 1204363)) (node (lf 134153036538034) (lf 1117024657037197408) (lf 134153036538034) (lf 134153036538034)) (lf 14430150809) (lf 114852675792889672658288700)) (node (node (lf 99516339658901) (lf 1035935128759353396) (lf 99516339658901) (lf 99516339658901)) (node (lf 139101174472877) (lf 1062963873282097232) (lf 139101174472877) (lf 139101174472877)) (lf 1144036915530023070) (lf 141304358969537)) (node (node (lf 121506572230805) (lf 1080981571400237142) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 13959299114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 3506485)) (node (node (lf 105563922088088) (lf 1035913683048071196) (lf 105563922088088) (lf 105563922088088)) (node (lf 15906480325) (lf 720660605593452570) (lf 15906480325) (lf 15906480325)) (lf 2023669) (lf 3162479))) (node (node (node (lf 4764852231) (lf 1116979578335592478) (lf 4764852231) (lf 4764852231)) (node (lf 4362543129) (lf 16577052686) (lf 4362543129) (lf 4362543129)) (lf 8255168603) (lf 139104127525053)) (node (node (lf 10671546515) (lf 1035935129162006586) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 87970862596116) (lf 8523358271) (lf 8523358271)) (lf 106993846205060452603936802) (lf 3293443)) (node (node (lf 86441664369572614550798350) (lf 139646433230915) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120453701) (lf 120959433146436) (lf 44535120453701) (lf 44535120453701)) (lf 139104127590573) (lf 3260741)) (node (node (lf 58827026554915) (lf 9372026940224896368670) (lf 58827026554915) (lf 58827026554915)) (node (lf 16040730831) (lf 1062957271447273508) (lf 16040730831) (lf 16040730831)) (lf 8121131093) (lf 3506553))) (node (node (node (lf 1171471) (lf 1080971124496269356) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 16577511494) (lf 1548349) (lf 1548349)) (lf 68725987057749) (lf 140204578824383)) (node (node (lf 10805780629) (lf 1080969473014235200) (lf 10805780629) (lf 10805780629)) (node (lf 11806208975238779568160) (lf 107762474844186) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1099008066820260036) (lf 3227925)) (node (node (lf 7010483411371519295630) (lf 1144040762276560998) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 745551) (lf 122060555403356) (lf 745551) (lf 745551)) (lf 140203907735783) (lf 3211601)) (node (node (lf 11142328850567594852390) (lf 9298239972726016966702) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912791199944) (lf 8191291226307494019142) (lf 114912791199944) (lf 114912791199944)) (lf 16443416757) (lf 878300893584719896)))) (node (node (node (node (lf 548883) (lf 878304192388087836) (lf 548883) (lf 548883)) (node (lf 1482931) (lf 9372062987713613070400) (lf 1482931) (lf 1482931)) (lf 14295802005) (lf 17114816747)) (node (node (lf 29139004465171) (lf 1135014320159031342) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570745373) (lf 1112511164489383968) (lf 68723570745373) (lf 68723570745373)) (lf 69825498701911) (lf 70926889590849)) (node (node (lf 33537051025429) (lf 963886881576763476) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630403) (lf 12616957988) (lf 1630403) (lf 1630403)) (lf 7584129097) (lf 3162411)) (node (node (lf 53330676293661) (lf 6641602571436743295004) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058124478226382986) (lf 7674737325460087685134) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 141303419363565) (lf 3514795))) (node (node (node (lf 1597587) (lf 1144021518205829148) (lf 1597587) (lf 1597587)) (node (lf 466967) (lf 1144050653250650208) (lf 466967) (lf 466967)) (lf 16711852233) (lf 139105067180253)) (node (node (lf 6641530511650192507012) (lf 1116999922052169780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100905971869) (lf 9529753614) (lf 139100905971869) (lf 139100905971869)) (lf 70925010329693) (lf 141304224686273)) (node (node (lf 121508719763613) (lf 125353654517856) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687899719) (lf 15972810794) (lf 56630687899719) (lf 56630687899719)) (lf 68727060930661) (lf 3359035)) (node (node (lf 15168061603) (lf 9371972895929856196636) (lf 15168061603) (lf 15168061603)) (node (lf 5436465223) (lf 87963749089312) (lf 5436465223) (lf 5436465223)) (lf 2007219) (lf 3285391))) (node (node (node (lf 10134610055) (lf 878300894926897196) (lf 10134610055) (lf 10134610055)) (node (lf 33539064422427) (lf 16577151002) (lf 33539064422427) (lf 33539064422427)) (lf 14967087323) (lf 9445872513899808129212)) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 12953575611) (lf 107762072190996) (lf 12953575611) (lf 12953575611)) (lf 15772475619) (lf 3449251)) (node (node (lf 122606352326811) (lf 1080989264223535204) (lf 122606352326811) (lf 122606352326811)) (node (lf 1477224663142154308) (lf 140750642741316) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 9298240007368015970476) (lf 3211591)) (node (node (lf 90068884532266470469812234) (lf 8412526040109193527340) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165199) (lf 936857579513495594) (lf 13893165199) (lf 13893165199)) (lf 8389566517) (lf 3375485))) (node (node (node (lf 113811198828687) (lf 1144008872681259052) (lf 113811198828687) (lf 113811198828687)) (node (lf 68723839311931) (lf 16577593424) (lf 68723839311931) (lf 68723839311931)) (lf 68725718556701) (lf 9445881521099733975230)) (node (node (lf 32437673631771) (lf 1135012668542779456) (lf 32437673631771) (lf 32437673631771)) (node (lf 11806492703664705568800) (lf 122056126218266) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1099008066820260036) (lf 3424537)) (node (node (lf 8191210140627843072142) (lf 1135039060579942512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 876635) (lf 129757271130206) (lf 876635) (lf 876635)) (lf 9372026984762366017710) (lf 3490133)) (node (node (lf 16040452239) (lf 8412616116499787612212) (lf 16040452239) (lf 16040452239)) (lf 131955422757064) (lf 974951) (lf 83572212629528)))) (node (node (node (node (lf 1138821) (lf 963877533110681628) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1135017065582428232) (lf 1482805) (lf 1482805)) (lf 12618104422856248672278) (lf 2072701)) (node (node (lf 46732801155093) (lf 864790093830291508) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399665325) (lf 882808893070671932) (lf 103916399665325) (lf 103916399665325)) (lf 105785658228184424664186958) (lf 70926621089889)) (node (node (lf 51129505521685) (lf 1026937276360065108) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042054213) (lf 14764703780) (lf 55531042054213) (lf 55531042054213)) (lf 1925227) (lf 3309867)) (node (node (lf 6510092321) (lf 7084360458003596869660) (lf 6510092321) (lf 6510092321)) (node (lf 7315529805) (lf 990873288056274964) (lf 7315529805) (lf 7315529805)) (lf 16175194321) (lf 3228009))) (node (node (node (lf 4630683653) (lf 878307491057238046) (lf 4630683653) (lf 4630683653)) (node (lf 1466519) (lf 9298276037806919712880) (lf 1466519) (lf 1466519)) (lf 117661972889752) (lf 141304224719069)) (node (node (lf 7822230220957683957892) (lf 1144021519816441908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9298023808194401697948) (lf 108861181181966) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70925010329633) (lf 1157564759124410560)) (node (node (lf 990895282853224602) (lf 126456924258400) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 98531217821735768159698950) (lf 114361826410556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110016824881924623630630988) (lf 3375425)) (node (node (lf 10773348923200854310916) (lf 864777996316704798) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 8191291205416773091360) (lf 6375989319) (lf 6375989319)) (lf 2023603) (lf 3391859))) (node (node (node (lf 1646745) (lf 954870334929666092) (lf 1646745) (lf 1646745)) (node (lf 105016045559963) (lf 2023460) (lf 105016045559963) (lf 105016045559963)) (lf 14967070931) (lf 70927023726687)) (node (node (lf 10330428900450345598996) (lf 954870336271843392) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819325103) (lf 122055723565076) (lf 12819325103) (lf 12819325103)) (lf 6778806341) (lf 3162383)) (node (node (lf 122606352326799) (lf 1135032459752079460) (lf 122606352326799) (lf 122606352326799)) (node (lf 1646791) (lf 129755660517446) (lf 1646791) (lf 1646791)) (lf 69826572574823) (lf 3375433)) (node (node (lf 59926403964965) (lf 1080958476085887020) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 7305793462074738245692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712114405) (lf 3359103))) (node (node (node (lf 927837191354310794) (lf 864786795295408174) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33539064438813) (lf 16577708126) (lf 33539064438813) (lf 33539064438813)) (lf 105181121517887267174711324) (lf 70927023841401)) (node (node (lf 85232590957988797898440714) (lf 1144021520621748288) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17248559295) (lf 10737713184) (lf 17248559295) (lf 17248559295)) (lf 131407143526599) (lf 3195163)) (node (node (lf 35736342749213) (lf 1135043454868357240) (lf 35736342749213) (lf 35736342749213)) (node (lf 1794253) (lf 140753327095916) (lf 1794253) (lf 1794253)) (lf 9372022478413690945710) (lf 3178845)) (node (node (lf 12953444525) (lf 9372026952319524274228) (lf 12953444525) (lf 12953444525)) (lf 1744981) (lf 2023655) (lf 1035935126880305176))))) (node (node (node (node (node (lf 155653) (lf 1135014318682636312) (lf 155653) (lf 155653)) (node (lf 1581229) (lf 1135012667535917120) (lf 1581229) (lf 1581229)) (lf 14832804051) (lf 140754200477940)) (node (node (lf 10134659219) (lf 1026916381881040942) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311925) (lf 17181335680) (lf 68723839311925) (lf 68723839311925)) (lf 995415378645057692) (lf 70927023808609)) (node (node (lf 8043618172539944263818) (lf 1026930679290298440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248559265) (lf 114359947362336) (lf 17248559265) (lf 17248559265)) (lf 7584145509) (lf 3490077)) (node (node (lf 4362346527) (lf 1144052856904466556) (lf 4362346527) (lf 4362346527)) (node (lf 1925327) (lf 720654008523685902) (lf 1925327) (lf 1925327)) (lf 8657969263) (lf 3211615))) (node (node (node (lf 1204359) (lf 1035935127148740636) (lf 1204359) (lf 1204359)) (node (lf 93091568007182266614972436) (lf 1035944469373648980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14430036119) (lf 68727329366109)) (node (node (lf 83418980840616371656237074) (lf 107214464090164) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115557138589) (lf 1153029268759904324) (lf 106115557138589) (lf 106115557138589)) (lf 1144036915530088654) (lf 141304359002353)) (node (node (lf 103914654638235) (lf 1144030866671910996) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926681115943859833552900) (lf 12616957994) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449960491) (lf 3375413)) (node (node (lf 864779649745649816) (lf 8412580074508629049372) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 14832771277) (lf 8781532965983954173972) (lf 14832771277) (lf 14832771277)) (lf 1007733) (lf 3260781))) (node (node (node (lf 1105927) (lf 1026907585788018718) (lf 1105927) (lf 1105927)) (node (lf 4362543157) (lf 9529876494) (lf 4362543157) (lf 4362543157)) (lf 6376104027) (lf 139104664527069)) (node (node (lf 10268893331) (lf 107214866743354) (lf 10268893331) (lf 10268893331)) (node (lf 4362592315) (lf 130851414065166) (lf 4362592315) (lf 4362592315)) (lf 12986944728738600452128) (lf 3195139)) (node (node (lf 52229017165851) (lf 138547794247776) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486466154191170060422) (lf 140750105870396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 110016824881924623227781164) (lf 3178821)) (node (node (lf 32438747504683) (lf 1134993975838244894) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731087) (lf 999902477677985828) (lf 7449731087) (lf 7449731087)) (lf 9224480056518695862450) (lf 3408249))) (node (node (node (lf 352267) (lf 1026927928967725100) (lf 352267) (lf 352267)) (node (lf 9224227824150620029082) (lf 13154803780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1810525) (lf 141304358985951)) (node (node (lf 10805780631) (lf 1026927930309902400) (lf 10805780631) (lf 10805780631)) (node (lf 17114325151) (lf 10335059994) (lf 17114325151) (lf 17114325151)) (lf 59930162274341) (lf 3375377)) (node (node (lf 122606218076303) (lf 1117019160754192486) (lf 122606218076303) (lf 122606218076303)) (node (lf 647245) (lf 129756331606096) (lf 647245) (lf 647245)) (lf 110620845065368920025317422) (lf 3293515)) (node (node (lf 1433647) (lf 9371972904725949218860) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 8707800059272789360708) (lf 7584096337) (lf 7584096337)) (lf 16980549813) (lf 878287699444989976)))) (node (node (node (node (lf 286727) (lf 878297595318222876) (lf 286727) (lf 286727)) (node (lf 131954281660588) (lf 9298239982621621616704) (lf 131954281660588) (lf 131954281660588)) (lf 16443482325) (lf 8523833403)) (node (node (lf 7748434236364146507923) (lf 1080971124630487086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661785629) (lf 135800021090330) (lf 33538661785629) (lf 33538661785629)) (lf 1135028616360984732) (lf 70927023611969)) (node (node (lf 18143888236565) (lf 1117002671837872200) (lf 18143888236565) (lf 18143888236565)) (node (lf 680003) (lf 130852622024736) (lf 680003) (lf 680003)) (lf 7584145481) (lf 3227941)) (node (node (lf 35736342732825) (lf 1143997876692320280) (lf 35736342732825) (lf 35736342732825)) (node (lf 1925339) (lf 1062927584633061390) (lf 1925339) (lf 1925339)) (lf 7584194641) (lf 3342687))) (node (node (node (lf 1335435) (lf 1116999920441557020) (lf 1335435) (lf 1335435)) (node (lf 1098981675319574676) (lf 1135039055815114848) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 16711868617) (lf 141304224768237)) (node (node (lf 117108525703317) (lf 1080962875944468532) (lf 117108525703317) (lf 117108525703317)) (node (lf 139101174472861) (lf 81373390077966) (lf 139101174472861) (lf 139101174472861)) (lf 1144036915261587614) (lf 141304358904001)) (node (node (lf 121508719730843) (lf 1117010364661170262) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412670170696942895236) (lf 14764703786) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943843) (lf 3522869)) (node (node (lf 105563922071704) (lf 1080949679992864796) (lf 105563922071704) (lf 105563922071704)) (node (lf 15906611405) (lf 8191075029336124031002) (lf 15906611405) (lf 15906611405)) (lf 2056437) (lf 3211631))) (node (node (node (lf 1171591) (lf 1116999920575774750) (lf 1171591) (lf 1171591)) (node (lf 8120705081) (lf 12013699092) (lf 8120705081) (lf 8120705081)) (lf 6376087579) (lf 9445872513900345131228)) (node (node (lf 14429642899) (lf 1080966174479351866) (lf 14429642899) (lf 14429642899)) (node (lf 4228341807) (lf 9932406804) (lf 4228341807) (lf 4228341807)) (lf 15504023779) (lf 3318163)) (node (node (lf 88521357615255) (lf 139651063988320) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528773) (lf 122058944790596) (lf 4899528773) (lf 4899528773)) (lf 9298240007368016167116) (lf 3293509)) (node (node (lf 90067113590792198824411146) (lf 8412499018511429255212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448463) (lf 990900775847247908) (lf 14027448463) (lf 14027448463)) (lf 8121131061) (lf 3539321))) (node (node (node (lf 2080497671) (lf 1116987274916986924) (lf 2080497671) (lf 2080497671)) (node (lf 35738222026805) (lf 13959299123) (lf 35738222026805) (lf 35738222026805)) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 1253525) (lf 1080971125838446656) (lf 1253525) (lf 1253525)) (node (lf 11806492703664705601592) (lf 108861986488346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 134156258156770) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 1117024658312331376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 876623) (lf 129757136912476) (lf 876623) (lf 876623)) (lf 140203907735727) (lf 3244369)) (node (node (lf 11142328850567594819598) (lf 7084387492795500675124) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080978823360118984) (lf 8781587036667273412678) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023543) (lf 864774700667502616)))) (node (node (node (node (lf 548899) (lf 864776899690758172) (lf 548899) (lf 548899)) (node (lf 1532083) (lf 9372081002112122585152) (lf 1532083) (lf 1532083)) (lf 134705007206549) (lf 17114816731)) (node (node (lf 46731190509587) (lf 1144009972192886830) (lf 46731190509587) (lf 46731190509587)) (node (lf 95509714830349899516968988) (lf 16576233508) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 69825498701855) (lf 70926889525345)) (node (node (lf 51129237069845) (lf 116557561462868) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 13153894436) (lf 1728707) (lf 1728707)) (lf 8121098313) (lf 3195179)) (node (node (lf 4362346521) (lf 6862963500321660567580) (lf 4362346521) (lf 4362346521)) (node (lf 1679437) (lf 8191246159524894654478) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 878296495940796446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516119) (lf 8855473108646722584676) (lf 516119) (lf 516119)) (lf 14295834777) (lf 139105067180221)) (node (node (lf 7822122132367603810436) (lf 1135014320561684532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139100905906333) (lf 9529802766) (lf 139100905906333) (lf 139100905906333)) (lf 53332690051105) (lf 141303956250817)) (node (node (lf 121508719730837) (lf 125357412614240) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768226848834) (lf 17180917802) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 62129722662957) (lf 3391803)) (node (node (lf 29140078338083) (lf 8855473069064303984668) (lf 29140078338083) (lf 29140078338083)) (node (lf 6376005711) (lf 882793492458536992) (lf 6376005711) (lf 6376005711)) (lf 2056439) (lf 3309935))) (node (node (node (lf 13355835527) (lf 878304193461829676) (lf 13355835527) (lf 13355835527)) (node (lf 67623924883483) (lf 12013797408) (lf 67623924883483) (lf 67623924883483)) (lf 14832853203) (lf 9335178535360133824700)) (node (node (lf 7895918115861830975622) (lf 1144016569262653498) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 108861583835156) (lf 12953575599) (lf 12953575599)) (lf 15504007331) (lf 3514795)) (node (node (lf 88521357582479) (lf 1080989267981631588) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512069) (lf 114362497499206) (lf 13490512069) (lf 13490512069)) (lf 9298226494919463764140) (lf 3227975)) (node (node (lf 90068884532267569981440010) (lf 7084387488397454164012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 999920069864292394) (lf 16040845519) (lf 16040845519)) (lf 7852564533) (lf 3391869))) (node (node (node (lf 783713206178758790) (lf 1144021519279570988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33539064504365) (lf 14765416540) (lf 33539064504365) (lf 33539064504365)) (lf 105181121531399715726983244) (lf 9445881518900173848766)) (node (node (lf 85231410240267290920763402) (lf 1135014321366990912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11806492703664571351072) (lf 129752707727386) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 134156258156740) (lf 3490073)) (node (node (lf 8191210140077751713934) (lf 1144046256076603504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99740291233317385855844362) (lf 130856782774366) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 8855513644349823500462) (lf 3359063)) (node (node (lf 131404458745999) (lf 1026919677798645812) (lf 131404458745999) (lf 131404458745999)) (lf 5839167571) (lf 974935) (lf 107212585041944)))) (node (node (node (node (lf 1204357) (lf 85771235885084) (lf 1204357) (lf 1204357)) (node (lf 33538661720085) (lf 1144024264971386952) (lf 33538661720085) (lf 33538661720085)) (lf 14967038163) (lf 68727732019261)) (node (node (lf 46731190509573) (lf 878307492533633076) (lf 46731190509573) (lf 46731190509573)) (node (lf 139100906021045) (lf 1112497972765573188) (lf 139100906021045) (lf 139100906021045)) (lf 105784551419033653416149022) (lf 70926621089857)) (node (node (lf 51131384602653) (lf 1035944475614822484) (lf 51131384602653) (lf 51131384602653)) (node (lf 97926681115943860034904130) (lf 14898937892) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7449976939) (lf 3326251)) (node (node (lf 88521357631641) (lf 7379508363183486566428) (lf 88521357631641) (lf 88521357631641)) (node (lf 6241755205) (lf 1062930883167944724) (lf 6241755205) (lf 6241755205)) (lf 17248952557) (lf 3309929))) (node (node (node (lf 4630814725) (lf 954870333990141982) (lf 4630814725) (lf 4630814725)) (node (lf 1564823) (lf 9372063014101892137072) (lf 1564823) (lf 1564823)) (lf 136353804877976) (lf 141304224719037)) (node (node (lf 7822230220957885309060) (lf 864793392365174842) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9298023808194401632412) (lf 114358739402766) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 70925010313297) (lf 1157564759124345024)) (node (node (lf 990895282651873428) (lf 131950724382816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 127008023060679) (lf 120958896275516) (lf 127008023060679) (lf 127008023060679)) (lf 110016824881924623630630956) (lf 3408193)) (node (node (lf 10773348927598900822020) (lf 8412580075608140677150) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731143) (lf 8707800039481580060704) (lf 7449731143) (lf 7449731143)) (lf 2056419) (lf 3506547))) (node (node (node (lf 109961364422788) (lf 963877534184423468) (lf 109961364422788) (lf 109961364422788)) (node (lf 138001528627387) (lf 1466410) (lf 138001528627387) (lf 138001528627387)) (lf 16846151899) (lf 69827243663455)) (node (node (lf 1261038684137005078) (lf 963877535526600768) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12819325087) (lf 129752305074196) (lf 12819325087) (lf 12819325087)) (lf 7315693637) (lf 3211535)) (node (node (lf 122608365609119) (lf 1135032463510175844) (lf 122608365609119) (lf 122608365609119)) (node (lf 14027399365) (lf 130855172161606) (lf 14027399365) (lf 14027399365)) (lf 62129856897071) (lf 3162443)) (node (node (lf 59927477723179) (lf 8486529189186280128556) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 8117450201319434911804) (lf 1712209) (lf 1712209)) (lf 16712114389) (lf 3383707))) (node (node (node (lf 5436088335) (lf 954870335063883822) (lf 5436088335) (lf 5436088335)) (node (lf 68723570860077) (lf 15839158380) (lf 68723570860077) (lf 68723570860077)) (lf 105181121531399715324264476) (lf 70927023841393)) (node (node (lf 85232590957989897410068490) (lf 963880284506996808) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744801) (lf 10737762336) (lf 141300197744801) (lf 141300197744801)) (lf 1108016365720846534) (lf 3244315)) (node (node (lf 53328528793629) (lf 1135043458626453624) (lf 53328528793629) (lf 53328528793629)) (node (lf 1925325) (lf 140753461313646) (lf 1925325) (lf 1925325)) (lf 1974385) (lf 3195229)) (node (node (lf 16174669997) (lf 900825485033406528) (lf 16174669997) (lf 16174669997)) (lf 46734814781461) (lf 2023639) (lf 1080947482781679640))))) (node (node (node (node (node (lf 548869) (lf 1144021517937393688) (lf 548869) (lf 548869)) (node (lf 1974445) (lf 1144019866924875840) (lf 1974445) (lf 1974445)) (lf 14295916741) (lf 2056315)) (node (node (lf 10403094675) (lf 1026927929101942830) (lf 10403094675) (lf 10403094675)) (node (lf 35738221912093) (lf 17180917879) (lf 35738221912093) (lf 35738221912093)) (lf 1135028616763703452) (lf 70927023808577)) (node (node (lf 8043618171440365453450) (lf 1035937872303685643) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 120957017227296) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8121016421) (lf 3359007)) (node (node (lf 6509830175) (lf 7084261376612771282968) (lf 6509830175) (lf 6509830175)) (node (lf 1695883) (lf 7674566188674247294990) (lf 1695883) (lf 1695883)) (lf 7584211025) (lf 3277151))) (node (node (node (lf 1335431) (lf 1080949681804935196) (lf 1335431) (lf 1335431)) (node (lf 134702859460757) (lf 1135032458745249888) (lf 134702859460757) (lf 134702859460757)) (lf 9076798001593970114710) (lf 68726792364093)) (node (node (lf 83418980840616371454885892) (lf 1026919680415924276) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472885) (lf 1112511167039520838) (lf 139101174472885) (lf 139101174472885)) (lf 1004422578034032798) (lf 141304359002305)) (node (node (lf 121506840682651) (lf 117660831187030) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167502018) (lf 13153894442) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040960235) (lf 3391797)) (node (node (lf 864779649745649816) (lf 8412616103305648078876) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15906513101) (lf 8191345242015231868948) (lf 15906513101) (lf 15906513101)) (lf 1007699) (lf 3309933))) (node (node (node (lf 1543626759) (lf 1035935127282958366) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 12013649934) (lf 3825639449) (lf 3825639449)) (lf 6241869851) (lf 139104664527037)) (node (node (lf 10671562903) (lf 1026922978950807610) (lf 10671562903) (lf 10671562903)) (node (lf 4362592303) (lf 140747018862606) (lf 4362592303) (lf 4362592303)) (lf 12987084341976450695200) (lf 3227907)) (node (node (lf 52229017165839) (lf 138551552344160) (lf 52229017165839) (lf 52229017165839)) (node (lf 8486466157489704943750) (lf 108864805060676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091621) (lf 3195205)) (node (node (lf 58827026571307) (lf 1144001175227203614) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448519) (lf 1062952873400696868) (lf 14027448519) (lf 14027448519)) (lf 2007157) (lf 3424633))) (node (node (node (lf 1171595) (lf 1035935128222482476) (lf 1171595) (lf 1171595)) (node (lf 1126003273486450842) (lf 16577495108) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 68725987057755) (lf 141304358887647)) (node (node (lf 1253527) (lf 1035933476740448320) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 10335109146) (lf 1581121) (lf 1581121)) (lf 130307497681093) (lf 3408145)) (node (node (lf 122608365592731) (lf 1117019164512288870) (lf 122608365592731) (lf 122608365592731)) (node (lf 745549) (lf 130855843250256) (lf 745549) (lf 745549)) (lf 110621361578709332567638062) (lf 3342667)) (node (node (lf 61027123585067) (lf 8855473077860397006892) (lf 61027123585067) (lf 61027123585067)) (node (lf 101553901350691461298487368) (lf 8707854102468317904964) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16443547861) (lf 711652313336627224)))) (node (node (node (node (lf 548871) (lf 878300893853155356) (lf 548871) (lf 548871)) (node (lf 434227) (lf 9372026958916594040896) (lf 434227) (lf 434227)) (lf 14832803989) (lf 17114833147)) (node (node (lf 1220629) (lf 1116988374428614702) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 936847139521822752) (lf 68723570810925) (lf 68723570810925)) (lf 1826911) (lf 70926889590897)) (node (node (lf 33537319477275) (lf 1135017070347386952) (lf 33537319477275) (lf 33537319477275)) (node (lf 811075) (lf 140748226822176) (lf 811075) (lf 811075)) (lf 8121016393) (lf 3309861)) (node (node (lf 4362346525) (lf 8486529178191163850776) (lf 4362346525) (lf 4362346525)) (node (lf 1794187) (lf 8191201123528620867598) (lf 1794187) (lf 1794187)) (lf 70926084186193) (lf 3440993))) (node (node (node (lf 1597579) (lf 1135014318951071772) (lf 1597579) (lf 1597579)) (node (lf 134152566751380) (lf 1144046255204073568) (lf 134152566751380) (lf 134152566751380)) (lf 14430052505) (lf 141304224768221)) (node (node (lf 117110136316053) (lf 1080971125033140276) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996946589) (lf 84671925010446) (lf 103915996946589) (lf 103915996946589)) (lf 9371950412022486253726) (lf 141304224751857)) (node (node (lf 103914654638229) (lf 1117010368419266646) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412670172895966150788) (lf 14898937898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846282987) (lf 3359031)) (node (node (lf 2885984291) (lf 1144000075715575836) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472298815684) (lf 846761396367867930) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2007267) (lf 3244399))) (node (node (node (lf 1237127) (lf 1144001176099864606) (lf 1237127) (lf 1237127)) (node (lf 8120639513) (lf 16577101844) (lf 8120639513) (lf 8120639513)) (lf 6107586587) (lf 9445872513900345131196)) (node (node (lf 10671546503) (lf 1080971125435793466) (lf 10671546503) (lf 10671546503)) (node (lf 8523341883) (lf 9932455956) (lf 8523341883) (lf 8523341883)) (lf 15772459235) (lf 3326211)) (node (node (lf 88521357615247) (lf 1035953267949748324) (lf 88521357615247) (lf 88521357615247)) (node (lf 5436416071) (lf 129755526299716) (lf 5436416071) (lf 5436416071)) (lf 9298240007368016167084) (lf 3342661)) (node (node (lf 90068884478223274941366282) (lf 6862999537914772619308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1071977664975962148) (lf 14966972615) (lf 14966972615)) (lf 8389566565) (lf 3187075))) (node (node (node (lf 3154370575) (lf 1116999921515298860) (lf 3154370575) (lf 3154370575)) (node (lf 35738222026797) (lf 13960110160) (lf 35738222026797) (lf 35738222026797)) (lf 68725987057741) (lf 9445881521099734106334)) (node (node (lf 1319065) (lf 1116998270033264704) (lf 1319065) (lf 1319065)) (node (lf 96718788228421268288241696) (lf 114359544709146) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 129757741859012) (lf 3375385)) (node (node (lf 8191210140627843104918) (lf 1117024662070427760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 745539) (lf 130856648556636) (lf 745539) (lf 745539)) (lf 140203773452463) (lf 3260753)) (node (node (lf 12819226767) (lf 8412553066105004310580) (lf 12819226767) (lf 12819226767)) (node (lf 131955422773452) (lf 8781650087062056714310) (lf 131955422773452) (lf 131955422773452)) (lf 991351) (lf 878307490654584856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1026930672914923592) (lf 1466531) (lf 1466531)) (lf 9003002017000365523092) (lf 17114816699)) (node (node (lf 46732801122323) (lf 1144009971319988270) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115557187757) (lf 107764152565796) (lf 106115557187757) (lf 106115557187757)) (lf 69825364451415) (lf 70926889525313)) (node (node (lf 51131384569883) (lf 116561319559252) (lf 51131384569883) (lf 51131384569883)) (node (lf 1859779) (lf 13288128548) (lf 1859779) (lf 1859779)) (lf 1621357445350457416) (lf 3244331)) (node (node (lf 6509830169) (lf 7084324429206577840156) (lf 6509830169) (lf 6509830169)) (node (lf 5436448837) (lf 9445732842930482954254) (lf 5436448837) (lf 5436448837)) (lf 16175194349) (lf 3309923))) (node (node (node (lf 1089541) (lf 878297595452440606) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123072213014) (lf 9372026978707803340900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16711852185) (lf 139105067049149)) (node (node (lf 7822230220957885309074) (lf 1144013270727770164) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7084401006900703232156) (lf 103363622961166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70925010329681) (lf 1157564759124410608)) (node (node (lf 846764701413228692) (lf 126453166162016) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98530627489893313900199942) (lf 107764756545596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 68727060930605) (lf 3277117)) (node (node (lf 55528894341157) (lf 7379508364282998194206) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 999887084515049504) (lf 7449747535) (lf 7449747535)) (lf 2023651) (lf 3342703))) (node (node (node (lf 13355901063) (lf 864785695783780396) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665770) (lf 16577200160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16846135515) (lf 9445872510601273245884)) (node (node (lf 1253401) (lf 1144021520219095098) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 114359142055956) (lf 12953575583) (lf 12953575583)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 122606352326807) (lf 1117018061242564708) (lf 122606352326807) (lf 122606352326807)) (node (lf 13490512069) (lf 120959567364166) (lf 13490512069) (lf 13490512069)) (lf 9298240007367613317292) (lf 3260743)) (node (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 1071986461069115434) (lf 14966972559) (lf 14966972559)) (lf 7852433461) (lf 3416479))) (node (node (node (lf 927828394254614662) (lf 878300895061114926) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33539064504349) (lf 16577691740) (lf 33539064504349) (lf 33539064504349)) (lf 105180088500219139439820828) (lf 9408965512754617893054)) (node (node (lf 85232590831888008332066826) (lf 1144019867797536832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744829) (lf 130852219371546) (lf 141300197744829) (lf 141300197744829)) (lf 1892455) (lf 3522841)) (node (node (lf 1318945) (lf 1144046255204073539) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 140752387571806) (lf 1695949) (lf 1695949)) (lf 9372026984762365821102) (lf 3424599)) (node (node (lf 130854635823246) (lf 8855464075059188760628) (lf 130854635823246) (lf 130854635823246)) (lf 14430150867) (lf 2040055) (lf 1026904287253135384)))) (node (node (node (node (lf 1335429) (lf 107212853477404) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 8855464086054305038408) (lf 64324987297813) (lf 64324987297813)) (lf 14430134471) (lf 70926889492573)) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399599773) (lf 1112511166905303108) (lf 103916399599773) (lf 103916399599773)) (lf 105785658228184424664121374) (lf 70926620958785)) (node (node (lf 51131384569877) (lf 1080980471888609364) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926090784102505085681668) (lf 15838576676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7315742819) (lf 3359023)) (node (node (lf 106113677910173) (lf 8486313007608072929308) (lf 106113677910173) (lf 106113677910173)) (node (lf 7315497029) (lf 846758097832984596) (lf 7315497029) (lf 7315497029)) (lf 16175177937) (lf 3178861))) (node (node (node (lf 1220741) (lf 86870747512862) (lf 1220741) (lf 1220741)) (node (lf 2023615) (lf 9372081028500401651824) (lf 2023615) (lf 2023615)) (lf 136353804779672) (lf 141304224653533)) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 9298010295745849426076) (lf 120955809267726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332555735073) (lf 1157564758855909568)) (node (node (lf 990895282853224596) (lf 131954482479200) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8486466157489772093634) (lf 122058407919676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 110016382146554406048989228) (lf 3440961)) (node (node (lf 88255274414894044026257412) (lf 9298023791147809767454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302181903) (lf 103358119886884) (lf 5302181903) (lf 5302181903)) (lf 2056403) (lf 3539315))) (node (node (node (lf 1138699) (lf 94567328907308) (lf 1138699) (lf 1138699)) (node (lf 138001394393243) (lf 2023466) (lf 138001394393243) (lf 138001394393243)) (lf 14967070875) (lf 115457138711704186634747966)) (node (node (lf 1261038684137005076) (lf 105562445185088) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 17114325179) (lf 130851816718356) (lf 17114325179) (lf 17114325179)) (lf 7315693605) (lf 3260687)) (node (node (lf 87421577519247) (lf 1144039659006836836) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399365) (lf 140750776959046) (lf 14027399365) (lf 14027399365)) (lf 69826572574767) (lf 3195211)) (node (node (lf 59927477723173) (lf 8855464070661142249516) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965261) (lf 8781532987974186729532) (lf 7583965261) (lf 7583965261)) (lf 16712114357) (lf 3408255))) (node (node (node (lf 18253873166) (lf 963877534318641198) (lf 18253873166) (lf 18253873166)) (node (lf 68723570860061) (lf 16577822828) (lf 68723570860061) (lf 68723570860061)) (lf 139103053717661) (lf 70927023841377)) (node (node (lf 102815008792731) (lf 109957605818435) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559201) (lf 103364830920736) (lf 12953559201) (lf 12953559201)) (lf 135255904018658) (lf 3277083)) (node (node (lf 2214846489) (lf 1144050654123114616) (lf 2214846489) (lf 2214846489)) (node (lf 1679499) (lf 5903624714399380570126) (lf 1679499) (lf 1679499)) (lf 7584211053) (lf 3277149)) (node (node (lf 1581231) (lf 1026926274868412480) (lf 1581231) (lf 1581231)) (lf 51132995510293) (lf 2039929) (lf 1080971123154092056))))) (node (node (node (node (node (lf 90119) (lf 878288799225069596) (lf 90119) (lf 90119)) (node (lf 16174817453) (lf 8486529200181396406336) (lf 16174817453) (lf 16174817453)) (lf 14295916693) (lf 8523849851)) (node (node (lf 14161191059) (lf 1035935128356700206) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311917) (lf 1112470481350590478) (lf 68723839311917) (lf 68723839311917)) (lf 1135028616763637916) (lf 70927023743073)) (node (node (lf 8043618172539877081226) (lf 1035937878545055816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 565315) (lf 122056528871456) (lf 565315) (lf 565315)) (lf 6913040457) (lf 3178789)) (node (node (lf 53330676293663) (lf 8412616101106624823320) (lf 53330676293663) (lf 53330676293663)) (node (lf 1794243) (lf 882783596853886990) (lf 1794243) (lf 1794243)) (lf 70926084202577) (lf 3293535))) (node (node (node (lf 1597575) (lf 1080971123422527516) (lf 1597575) (lf 1597575)) (node (lf 103366241173652) (lf 1080990361923141728) (lf 103366241173652) (lf 103366241173652)) (lf 16711868629) (lf 114852675792889672658419772)) (node (node (lf 83418980840616371656237060) (lf 1026927929504596020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115557073053) (lf 1153030368271532102) (lf 106115557073053) (lf 106115557073053)) (lf 1144036915530088606) (lf 141304358969585)) (node (node (lf 103914386186389) (lf 1026938372113596502) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 13288128554) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726115) (lf 3424565)) (node (node (lf 105563922088092) (lf 8486403079600620503068) (lf 105563922088092) (lf 105563922088092)) (node (lf 14832738501) (lf 8707854076080038838292) (lf 14832738501) (lf 14832738501)) (lf 111830139851395718072385586) (lf 3342701))) (node (node (node (lf 2617368583) (lf 1080971123556745246) (lf 2617368583) (lf 2617368583)) (node (lf 8120639541) (lf 9530433550) (lf 8120639541) (lf 8120639541)) (lf 6376087635) (lf 139104664395965)) (node (node (lf 14429659287) (lf 1026927929907249210) (lf 14429659287) (lf 14429659287)) (node (lf 4362592287) (lf 84672327663636) (lf 4362592287) (lf 4362592287)) (lf 12987084341976316379168) (lf 3260675)) (node (node (lf 52228882915343) (lf 139647305891936) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 114362363281476) (lf 1646665) (lf 1646665)) (lf 139104396091565) (lf 3227973)) (node (node (lf 58827831877675) (lf 9298239963929923944478) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 990899676335603748) (lf 14966989007) (lf 14966989007)) (lf 8389599349) (lf 3449251))) (node (node (node (lf 1269899) (lf 1080958477897957420) (lf 1269899) (lf 1269899)) (node (lf 1126004372998078618) (lf 13289021510) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68725718605909) (lf 141304358887615)) (node (node (lf 10805780629) (lf 1035935129564659776) (lf 10805780629) (lf 10805780629)) (node (lf 70922862567457) (lf 103364428267546) (lf 70922862567457) (lf 70922862567457)) (lf 134706081079493) (lf 3195157)) (node (node (lf 122606218043535) (lf 1135033563021803622) (lf 122606218043535) (lf 122606218043535)) (node (lf 876621) (lf 140751448047696) (lf 876621) (lf 876621)) (lf 110621361578709332299202606) (lf 3178833)) (node (node (lf 61026049810447) (lf 1080959575597514798) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080978823360118984) (lf 8117504250012521594950) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16443547829) (lf 878296495538143256)))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 286739) (lf 286739)) (node (lf 483379) (lf 9298276011418640646208) (lf 483379) (lf 483379)) (lf 16443416773) (lf 16980598971)) (node (node (lf 29138736029715) (lf 1116999921649516590) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723570810909) (lf 1112503467907874848) (lf 68723570810909) (lf 68723570810909)) (lf 69825498701915) (lf 70926889590881)) (node (node (lf 51129505521691) (lf 1144024269602144328) (lf 51129505521691) (lf 51129505521691)) (node (lf 1614019) (lf 344100) (lf 1614019) (lf 1614019)) (lf 8121098341) (lf 3326245)) (node (node (lf 6509830173) (lf 8412426952121298173980) (lf 6509830173) (lf 6509830173)) (node (lf 1925259) (lf 8707745986390446866446) (lf 1925259) (lf 1925259)) (lf 8657969233) (lf 3490145))) (node (node (node (lf 1335443) (lf 1144000076588236828) (lf 1335443) (lf 1335443)) (node (lf 516153) (lf 1135043453861691488) (lf 516153) (lf 516153)) (lf 16711868569) (lf 141304224768189)) (node (node (lf 117110136348821) (lf 1116991672963498036) (lf 117110136348821) (lf 117110136348821)) (node (lf 139100905971885) (lf 87970459942926) (lf 139100905971885) (lf 139100905971885)) (lf 53332690051153) (lf 141304224751809)) (node (node (lf 121506840682645) (lf 1135024766928781398) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 15838576682) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3424567)) (node (node (lf 6644129827) (lf 9298185919634883772444) (lf 6644129827) (lf 6644129827)) (node (lf 1695823) (lf 8191291202118238208026) (lf 1695823) (lf 1695823)) (lf 2007251) (lf 3260783))) (node (node (node (lf 1630343) (lf 1144021518340046878) (lf 1630343) (lf 1630343)) (node (lf 1531963) (lf 12013748250) (lf 1531963) (lf 1531963)) (lf 8255135771) (lf 9445872513900345000124)) (node (node (lf 14429708439) (lf 1116994971498381370) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 103364025614356) (lf 8523341871) (lf 8523341871)) (lf 15369789603) (lf 3416479)) (node (node (lf 105014166282395) (lf 1035953271707844708) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416069) (lf 130855037943876) (lf 5436416069) (lf 5436416069)) (lf 8855504637150434525356) (lf 3162439)) (node (node (lf 90068884532267570048622602) (lf 7084360466799689891884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 1153051255569743908) (lf 16040714439) (lf 16040714439)) (lf 8389566549) (lf 3219847))) (node (node (node (lf 81605370723245044522893318) (lf 1135014320024813612) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35738222026781) (lf 13959618640) (lf 35738222026781) (lf 35738222026781)) (lf 68725987057693) (lf 9445881521099734106302)) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 120956614574106) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 134155788370116) (lf 3408153)) (node (node (lf 8191210140627843104910) (lf 1135039056821846128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 876611) (lf 140752253354076) (lf 876611) (lf 876611)) (lf 9372026984762366017742) (lf 3293521)) (node (node (lf 16040583343) (lf 900818887963639860) (lf 16040583343) (lf 16040583343)) (node (lf 131955422773448) (lf 8781650092559614853200) (lf 131955422773448) (lf 131955422773448)) (lf 1040503) (lf 954870333587488792)))) (node (node (node (node (lf 1106053) (lf 954870333855924252) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 1035937872303882312) (lf 1466515) (lf 1466515)) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 29139004497941) (lf 1144021519413788718) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472891) (lf 135802974158884) (lf 139101174472891) (lf 139101174472891)) (lf 69825364418591) (lf 70926889394241)) (node (node (lf 33537319477269) (lf 1026937272601968724) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 13959299108) (lf 1613893) (lf 1613893)) (lf 1621361844068057160) (lf 3260715)) (node (node (lf 53330676293657) (lf 6862999529118679597084) (lf 53330676293657) (lf 53330676293657)) (node (lf 6241787981) (lf 7231844334202947633172) (lf 6241787981) (lf 6241787981)) (lf 17248952559) (lf 3211625))) (node (node (node (lf 2483200005) (lf 864777999202385950) (lf 2483200005) (lf 2483200005)) (node (lf 1564851) (lf 9372026979807314968678) (lf 1564851) (lf 1564851)) (lf 16711753881) (lf 141304224719085)) (node (node (lf 7822230218758660702340) (lf 1144013269854871604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9298023808194401697964) (lf 107761669537806) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332689952801) (lf 9482770506747171700928)) (node (node (lf 990879889489084564) (lf 126450683084867) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 108864268189756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68726792429613) (lf 3350935)) (node (node (lf 10773132750418740527108) (lf 9297996769550045495326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465167) (lf 8191201133424225517600) (lf 5436465167) (lf 5436465167)) (lf 2023635) (lf 3359091))) (node (node (node (lf 1646725) (lf 878307491996762156) (lf 1646725) (lf 1646725)) (node (lf 94905178124558541550665754) (lf 1466404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832853147) (lf 2089087)) (node (node (lf 1261025489527685140) (lf 900827140743299136) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341567) (lf 120956211920916) (lf 17114341567) (lf 17114341567)) (lf 1876069) (lf 3383707)) (node (node (lf 105014166282383) (lf 1117018065000661092) (lf 105014166282383) (lf 105014166282383)) (node (lf 14027399367) (lf 122059079008326) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 3293511)) (node (node (lf 33538124898341) (lf 8486403088396713525292) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714383) (lf 1153051255569743914) (lf 16040714383) (lf 16040714383)) (lf 16980582645) (lf 3441021))) (node (node (node (lf 927837190347636870) (lf 878304193596047406) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 68723570860085) (lf 14899634270) (lf 68723570860085) (lf 68723570860085)) (lf 105181121531399715726917660) (lf 2105473)) (node (node (lf 85232590957989897477251082) (lf 1144019866924638272) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575585) (lf 140747824168986) (lf 12953575585) (lf 12953575585)) (lf 7449927751) (lf 3162395)) (node (node (lf 2214846493) (lf 1144046259834699888) (lf 2214846493) (lf 2214846493)) (node (lf 1679555) (lf 130857722298476) (lf 1679555) (lf 1679555)) (lf 9372026984762097385646) (lf 3539287)) (node (node (lf 1433773) (lf 9371972909123995729972) (lf 1433773) (lf 1433773)) (lf 8043744303020015894674) (lf 2089207) (lf 1026927927625547800)))) (node (node (node (node (lf 1597573) (lf 1026906486276390940) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337380) (lf 8855473093253559795784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14967038151) (lf 70926889492541)) (node (node (lf 83417800140907063963435012) (lf 963877534721294388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139100906021037) (lf 1071964475467087940) (lf 139100906021037) (lf 139100906021037)) (lf 105785658228184424395685918) (lf 70926084087873)) (node (node (lf 85837127663781805736280084) (lf 1117009268907638868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681079912863791333380) (lf 15972810788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742763) (lf 3408175)) (node (node (lf 106113677910169) (lf 8855247889082935050268) (lf 106113677910169) (lf 106113677910169)) (node (lf 7315628109) (lf 7231970434992514236436) (lf 7315628109) (lf 7315628109)) (lf 17248952529) (lf 3195245))) (node (node (node (lf 1613957) (lf 86867861594142) (lf 1613957) (lf 1613957)) (node (lf 2023575) (lf 9372081032898448162936) (lf 2023575) (lf 2023575)) (lf 136353670561944) (lf 141304224653501)) (node (node (lf 5838675991) (lf 954870335869190202) (lf 5838675991) (lf 5838675991)) (node (lf 9298023808193998979228) (lf 122055320911886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70925010313249) (lf 1157563659344281792)) (node (node (lf 1302559) (lf 136348770959456) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 129754989428796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 110016824881924623630434348) (lf 3522881)) (node (node (lf 10773348927599370608644) (lf 900806793335734302) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449862223) (lf 140746078634020) (lf 7449862223) (lf 7449862223)) (lf 2056371) (lf 3252619))) (node (node (node (lf 122891) (lf 107213927219244) (lf 122891) (lf 122891)) (node (lf 855787295844221082) (lf 12617932860) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569883) (lf 115457138711704186634616894)) (node (node (lf 10268893333) (lf 107215269396544) (lf 10268893333) (lf 10268893333)) (node (lf 12819226783) (lf 140747421515796) (lf 12819226783) (lf 12819226783)) (lf 7852564549) (lf 3293455)) (node (node (lf 122606218076311) (lf 1144039662764933220) (lf 122606218076311) (lf 122606218076311)) (node (lf 1646789) (lf 120960238452816) (lf 1646789) (lf 1646789)) (lf 69826438291503) (lf 3244363)) (node (node (lf 15906349229) (lf 9150611975841031946284) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192777) (lf 9445615774628938547260) (lf 62128917192777) (lf 62128917192777)) (lf 16980549861) (lf 3441023))) (node (node (node (lf 1204243) (lf 95666840535086) (lf 1204243) (lf 1204243)) (node (lf 35738221977645) (lf 15973376110) (lf 35738221977645) (lf 35738221977645)) (lf 139103053652125) (lf 70927023841345)) (node (node (lf 6862900449933387776138) (lf 109964249792584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248559293) (lf 107762877497376) (lf 17248559293) (lf 17248559293)) (lf 135255434215622) (lf 3293467)) (node (node (lf 35736342749209) (lf 1144050657881211000) (lf 35736342749209) (lf 35736342749209)) (node (lf 1695939) (lf 7305577264003856629774) (lf 1695939) (lf 1695939)) (lf 70926084202605) (lf 3293533)) (node (node (lf 1974447) (lf 1080969471202164800) (lf 1974447) (lf 1974447)) (lf 64327135043605) (lf 13872528070710259515448) (lf 1116976279800709144))))))
set_option maxRecDepth 524288 in
private def p24834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21362fa88928ff70b842b940c38ff60cec10180c286770cec49d896b0d3a23a219dcc47116a1a6446e40c38ff6030c0338c3510ba23d419d88cf115e21ac139884c8677177c1c7838d070a0df441788b50d3217dc30688dd0676193a47ac619071e0e341c2837d127625ac341869d105e31fc47485f70c1a0cee24182d70cde0c140fe81a10ae610fc21d833b189d217642e837d071e153c46788af12aa21ac47a896a90bb217445a86991156232c4a888e910ce06d40fe8273177a070c444485d86fa0e3c2a788c1114224ec498885d11eb06d41398533178922d634d869d127521562ef8c6e8ff7030c3fd820910aa22d41c6837d0052006424180b918ae206c409869d105122d603380290032215409a887181d602da42ac0ed18f210ea3fdc2090c0723d461340c380ce1784061847d0c9e194409c85b30c1a180c3fd885511e920be63d86990d0625ca3fdc067186a0e341c2893f119e22bc4be8c270d0e06744b58849095215142a3849312aa21ac0da82731785030e2f08067186a030c3fd860d0c9a20bc46788af105209d442685450a8e2554646886a909b24fc1c2837d12d60fb41f18b38905f17dc30147fb8ff6203c61347fb8ff6203e2fa86028ff724fc4be8687041225aa061c5e100ce30d41c6838500ca00a400c880f0ff602c4630842901d2030c251887102d607f4104884d0d021a0c49d47fb8bc2203c3fd864f0ca2183441747fb8bc2203c20187fb0c1a21565ce89470d02082449d47fb8bc2203c0338c350c9a1fec417c82f10aa228434188b490ab21545cec6990d0608244b9485580ce30d4460894704ea1a0442a47fb871e0e141be802d004217dc32b82d70ce219bc0fe8595040615cc2a784cb189e170c615843318da1fec34c88c1103609d452f47fb91121fec465882510ce070c04b8275173931b6450869918d9203e40788a10d3a2262407c8f50c1a19340338c35101e230446e826b0d36215649d85450a8e24c4646885c901f019c61a86990d3a2154474880f0a8a2384646c1b5162125be05684828ee725bc3b94c738bc608b247acc7311e9250e21683e890e3075443889429917044408e8aee98bf0df40168019085210b41934c5798be315a395c2dd19051b5636a872a844308341104c898bee18343364c8796022bfc1a48b0298bf019c62f8067021604645774c858bf2313a4b7c7db0f8123c647886910d1a23a2478c96f0d3623c2641c067042618541334c8195f62cac0878ae49287250c4a3868118e624ec15485470ca123d647a869d128d260639e87c58f8e1f124a1c981128e19e44a149818d1e1a0c4c0482f90361a0c417456d8ada07d263fc38f06fa25cc4b786510c1a153c63ec5df0c9d31ee49d8681128d21c634c868312e6081c4384c79976a06a2634c2ab056631a263bc181106d31d606d86d38da61f22639c6830d0a237262ac06704263152638c60d0c993196108822a90ab319434c86830d3a23d442a88e90c1a151c3264c6f8a8a1932407c28b04e6203a636c8ab116a16542fb82d70cdd31ae15282af18d3215434e885c98cf03c40e18ba898cb1a3c34e88f098c70314171816898c300a400c840d017105be16a816882d705ac11d816e98bf2c1462ec11315c1315e0338c56818717dc0614c438bbe151427485bb0c952ed61718c4297572edc5d5825117691cfe36a873e98b703ac0594c5995aa2b2403d8aaa98af1bcc56346f18f8e1bc262ac2d104bd310e0338065019e310a629c08d01b131462fa85dd0c051ede36b87b70b4d1bbe5d686ee989f132c27f4c4d8ad21402625c73b175b1f54392472d8c2a19c2376c2350e5a1bb2469c6f10f8e1cf2449c5d70c05030e16b860d018619c2426c067105e2134449887111a603c413c81c3175931262df824081870e341c2806700ca00b4015802100321294061819f02d1311e476869f127d311606982408de72b240878ad68da71b4c3794c43894205ca620c93f071a0e144768c270d2e17dc4bc860d0cda19bc17184a4987f084c2fb86150b8530f61088228845b08441164255841e095261dc7db0ee530e6306866e986f03a409781aa8dd71ec4375465588ae0402113c211044d194632a85ab0ca130d6109860f04c930ce109825e9863178432944f38bf2134c27e44ed89da16b42794c2f940a28b434d8a309473282451c867f147530b617c82409857107c19f479b8e961454365c6cb0f3530a63d087478f7e1d1a0f5c1eb046a1c843e3872e86830c441a04c2792fa24fc34588ec8187031406184a5071a00ca03bc06500ed3096032807500ee033c16f8bf6839b018c0e64c238f9a1c42610c39d09b614f260fc7b10ef9307618384e3063d306e183839d09c600ec18f47198d961c6260cc0e70161305e2ce83ec982b00ec183831f037a304e3a5870d8f121c32389c7cf0e25300e6018712982311741c84c0f807613840dc474f8f9a1d3a391c2350e461cb63ed872c981b0e942c98c0b87920faa36cc7cd0db130260718240980f1f3437b4c058df2300e3e786da8e171efc3854c01879601da1f8c4dd0a790fbe1f7837507e12ffe23485cf0c511e3e3c8878e97fb0b0c10781c304da09525fdc3f308312fe61e9857697ef17e41204bf585ba1854131447f854211fc09e4bf3858e061c178421f848608340da827f043d2fc6121826b05d5) (q (ReplayFast.packedGroup 6 0xc961878324865b0c3c196432b861e0caa194c30f065106c610a81b080eb019403a482f80ca3002212c5fb084916e62dc882e98830f2c41e4c278d5a2132015c67700552fd62b28bef893a1ec63d787858f621e125f6c04f01ce00f45f5c35900b52f7e1e7839088a711542294867829e052c12043a7874e219a5edc065029a19540d3808905ee09023d9c7890f652f1632c8564927703b40d54409807e0e9c187840912752f0e0268240977b146c2b24bbb87a611442524bb5863e2ec6614853c97530e8c1f64b9d82ba0902229c4530b85239647283b907762fba49ac93516052e0e38c86fe91331aec44c86bc8df31f3c37c4b7d861e0e84193497d95fa2b9c0878b3a92f30c4c1c8497397b618745ef496b84262fd24b1c8df11f21a0c477477d8efa1ec43a4494796d2045457848f58c4a14fa388c8f50e21217605b813a86d70dac086811b15dd0dae582811515c10da61b5836906c6189442e4943897e11da131c21304c509861098260927f03b40d4485d90ba14fa3dcc7b90b4d24ee1af8326926b0434576492b8ef61da23cfc79f0f9e1da2373c7cf0dcd244e17186708dd31efc374478d8f8a1e32078c3a301e11bde37b88f58f9a1d0a478c04b00ed23b6228848691d314b429585c280f3019403c48e591ba2fac1df8be891bb0ed41d98bec919f0d841f748af80620e42450c66b095122662eb8652911b183c1304889862a170a43fc4b108ed21e6611879c90d7039c02d47358f621cd2433c40909051dee3e7877a90bb1e8c60f84769093019c0428654907b01940258074895b17ec2fb84ac906f17ec2fb84a2905f170427e479b8f360c7a414c13103551bf63d886fc904b165c2ba481b8cca12a2409c62f0c76170a3ffc04f06aa0d023f8c0e90fd7104405947e5825a02ca3ecc4ab0efd0bee17d82408f4b085c10a80328eeb054c0ab824089571e243d244a789560e04253472d8bee0b7439646718bee19c2115c03f06be0caa054c211015208aa12fc0670426097a3b2c8f111da25e434a896a8e8b138460a47318eca0dca393c5a50ed1097e16d825e8e4b1f3c3cf4721989608820c0c06700ca0b54067816882ff060446e817f0fe1060639081810fd51c860cb8c768e3b176c407416f871a019c1c280650952128c210816e84af0df41c283ec841f083c12b46d18e721b3e3ed87d88c07112c0a380f48b4b1f3c3a244d58e9e1e7220cc0eb00b50cee3e387268553026411041eb8fb61cc20c0c1870fc905fe0bf8197107905ee033829b1869030e39d82e8805700ac061884d0675030e01580c30bbe203c0bd896b030220ba0bdc0c30bbe203c0158181105e05ea0c0c38f070a00b401085f70c1a0b5c3388c3903fa15cc62783591855030e061802b06fa0e3c154854f054a0aac14b838505fa07f41f681eb109a06020f5c93b1156232c4a88867104a22240da81c3031e2ec20c0c1810d32143c4984181927e21ac4148955031e0f8c2998bba82f725f4343893e8057082401540f186c20fa2015c419109a030c032860311261cac42e802b05c603c447481810aae030c20c8065109a180c449872b10ba00ac17180f102f62134301872b10ba1c742ef860d0a8a192c23e82b309aa0194449837d005a00640f58059064e13b20c0c0c308320194426860311261cac42e802b05c603c40bd84d50c1a0e341c2837d1912129410282b518d21c742ef85450b42192c23e813312861c843f588dd10f220dc0c086ce82f717dc1c683850ad23134644841f094903c61588c6b0b4a069c03386d111ba21e441b81c302f603c45d446d180ce1a7441e887f02f2319a015c84d0c0618342fb841901860e341c2866f0ce215a401586d1094a055426a82110481135642686030e56183426a88e88da300ac42686030c1a17dc33785690832030c5da81a709ab04c4467871c8057213430185f70c1a19c4337838d070a1b44252841b040a213430185690aae1cac42e80651126183420c80c3071e0e341be802d0056165426a81eb18be13b438e44d58c1a17dc10885e30562170c32584d50906102427641eb856a1c742ef864b08fa04cc39088e510f207040f5472180ca1a7445089130fe220f443f809902fe01b45be41eb841e17b444c88790fd620dc123806d059602f40f5471d8e3a1a74470850511c91c76498850512691b4642686030c1a17dc337872b0186019c0328bb502d2031421d85e1040a1654325840d08fa08b415a45a590361a744094419909a030c134806700ca24fc104860311da1834449888d0b4a1cac42e86d110920b8c0b480c50ffe065c20c871c8da3213449f820911da061c2d280650c06224c44686d10e3b081443546d78806170a368c0650d9f070c0368b828b4b213403282090c06224c446860d018609a40ba872505620abc14d886b10ba069c20cc1c311da0b1430185f7176a0b8c620892b0ce2155c2b485f3091a258c0e081e90e3a1c7c39086d70d9e1b4439c87330eea0ba45fe82310b4a1062392c84d041201943018893111a030c4578725034e0b8c64188e9840a0ad2392c8ed048605d416286030c1a09a409882b3054221ac42e82e90e721cec36b86cf0e621c945fe85a3043e2554467c5df0a8a192a45dc021003222d6076805a91270b842b581f490bb233c45d869d1181030e06182298422178c11440c38186) (ReplayFast.packedGroup 6 0x1cba107c60b041d352e2e784710c5133260298cc88553173c12482830551352633f8d4785920bb26a2c3a1180102a615880a89a87178c0544d418132036269fc691049617b44c082ec9a7b14942a84d3b8c1a19c243fc44310fd34e622883d30721340e1848d029a6f12bc1f24bf98cca2fe269ac5190aa134ce17186729a6312ec2c383e49a5f146430c8550994712bc6514cf599ea1f3a696c2db0e812f6e0928bda99a3049422b84828807100c2058cd099270f4c6494d2b86e6307c2394d29824205443e74d27860606aa692c1ad0d85348e36387669a4302042228c688f4f07641cc858b0a3e137429e8d1d0e1f1c3c3d34d038faa146c6814d1f8c7a120268ec1ad0371346e1f287530ed53466222875a995302046544c1d80761c4460e4d1780761384607cc0f18260c7a68ac45d02e130761ce8c1c9a2714942ba4d118f56158a687c1ad063e1c440e648a191421cba686ccab01f1098e307826299f306b401d8cf892f30eec4bc4d0b993e0c7a684cce302cf059c03a4d0789561cba191c03b09c60c8a682c51f0d8d340e3a9875c9a03147c3ad4cff8cca15ba3ddc3d1009e1eea3ccc04f06220d643cc4cfd87360ff465c877d19c133ee30e84bf08f533e66638c13181d2ed626d8bb4973b02045ce4cf78c2a0b743374cf585b6041265cc039197133ce0f38c0288bf118422f8cf189ca139c2e14cef983e0dca36fc7b30dbd33b61a98326802b1bf400a4cdf807e0c3c1d48c01064e13946538cdf194933ae072824099d311145ce84b318c3301c6304ce7877e1b1a3ddc33f0f760d02672c1ed00e5338e03a807705be0902670c4b31945337e230839099bb04a40428104973b050c22580f48ebf148c0e6444f82c22e72226c44d089e10043b8875e99b70b7430a826098b701041d48411064d20f6188883c8f7f04a43df441b810a00f42068c5a87ef106c1fb4cd98a36156c29e44138756190c209848899af1494608c067182133562588472907b14945ef415982b20f5441e49e589ee27920f8c3d703e1334e1dd84f70665334629485270b85333e05880b30bd230f2666c5e718c9332e2cd863d0aa1313629181ad189925e6291875a8fd71d6c3c146318776327205dc0410fd502d605d801b0169114e321863108a625e42e147f180821fc265cc39b197133261e88076998f0d2c65e4c97807e325a3eac3bb0fa933161af805a9987054c1204cc18c6e170a65fc63d0a9532f6270831e997700fc0768c9699730ff418e4cb78ce61aea35fc6bf0d7a18343394cb585ba18543394cb3899613f2658c3750706153a657c07500a20902656c5250b2a153a655c6fd06e532a622587310e0203d2653c5290a4e3296202840f0b85328e221847499430d1c45a4c9d89c20d2c64e4c9f8e9e1d0a64ec31f09ee1d0c3a7833698df00fc2088c6e993717843274c9989c606b42a088790399325e1aa804f00b53256366874c992719942514c9189561b22647c081022603d2646c241019b032406680329907020407a4c7f829e04143a08486980701bc60181cc8047008c02d4c7b835a073263cc743088a1b1a608c3d3182131de2f284ea98df0d7c1934c6d809e00ca635c429067d31a628f81ad0d9a1cc2633c44318af315c0e64c618ef211d262fc3f9064d315e38d8730836702940d986cc989f0c0c0d44c4d83ce0732623c7b309ee158a615c4430e61309622280f697f704843df47b988ba1ee25f8c3fd064523962ec84cb09d5237633286ba91431ecc2b1488d980e111407a80110d8d206e22287db810203e23eac4f7066d1f4e19b85630eaf1ecc3ab47cf810a04023e6c2f7178507c60f880768f8f0f3c19f47bf810a02ca3dec3d100a601d23cdc3070f351eee0258c248f730f4c40d47a987a62282301c0610c051e661e68c2a8397018c0e541d180c6074218ec3070639074e03181d2839f018c0e74321860e0c82191c30706450c6e183831a863f0c1c18f45ff8be62fea2f6c5ed0bfd197e2f7865e8cc317bc330465d8bde197219cc309067103ee03080fa81e7018407940f980c203e207bc06101ed0cce1848332866f0c2419b40f580c203d2111c20d044501be02f806e866b0c2419a479185862fc23a0c21311191cde47283b111b91bd63a086f4846b1f1c11a46cd8e6e1b3238dc7370e351c3e39b870e8e031cdc38046e18e6e1b823adc7cf0eb51b0e3e786c28e131f3c38447718f221dc2381c7910e051e563ea87b88f131f543e947338faa1cca382c7db0e0913263c484c88d8b1efc36247818f7e1e623a9c7bf0ea51b1e3e686c68d831f3436047638f9a1ea23b0c7cd0f01169e3de85a68ebf1eec2d344c98f2a13221b9c76106e51d763af83728eb71d741b9472f8ec60dca363c75b06e508d63978234802b1b1c00a46c38d860052366c6cd00291b2636480148d8b1b1400a46c18d82005261cc06700ca05aa5dac39d1769300601f832884570c3c11546758bee30e232ac0670ca9040e033810281ff019c07f410580ce0412083c067020d0d161888344867b0c4419e407380ca01ca336c5f70cd9099e109826684cb084c13246738bee19d2337c5f70cdd0406033810087ef0c4c1fb4327861e0c9a2e9c5f70ce5022e10b808a89ff17e427f44fb8bf213ea10fc5d3043d13f62fc84fc8a0317e4280434386220d0a19fc311067d))) (q (ReplayFast.packedGroup 6 0x10dc4a8832d122e120419f890107ce11a41ef8be106962f9a0bfc6f10f122ffc48b8427124e02fc06d417b92a224c41be8385086e24041f383df1671011602288e102f60a1c0bf886082f700a402286190d7224c4470895d0c0e19dc0bd823104921fd421a842f122e249c5ff8d8318761f420bfc269050601720bdc029008a186435c893112ba238416486070cee05ec48b825305d62fcc0bf425392ba011447082c90c0e00a433b87390e761b3c3c48d3f17fe124c0bfc26904e2210c12f88c482f724c44ae88e1059200a433b838d070a109c21a8927094605fc24882f10da2197a022c1fd1106257430c838f06fa0e140f1820912a215d42a5855d0052080c17f886118aa14d446281c317a900a6014802b12b201140bd895c808b00a402281fd11061cac462802b12b20e3c1be8203041221842a989510a6a070c59740458e560114014802b12b2238434a869112a225546288205056d0116014802b12b2019402288c504a6257412b88e10d2a1a444a889551126314444182051ba9095e014802b12b208244a8868d1b9a375a129c029005625640bdc67d1261011601589590e5631544ae867f11c100a60bd8861005209a402288e11bb201766e288a4808b05ec43080291666019c02288c504a22bda014c17b10c200a41604045852a3152014c02905860b246ed402982f6218401488a5008a207c1568b42808b011401488a5166605ec430805d0e7a1cec378878916860abc14c8959118a094c6a589170bd2095c0c08955086a109c11687f5124e02341248de484af062c6f0405d831a0bba022c06715ed00a60338af704860bac39d87890e7a1f1419d820d166605ec43087e100ba01945a18ac5150a2c840ef804516f200a440f829d056623144ac82530ba218a4110839f088a020401b8c9118d215ec1db825716cd00a608480290442363404e809712aa245c21a87f48053086400c80290b96175410e8955122e2b7c6f3c4350161379605f80d89b9b31444aa42c1840623820bdcb3303aa0e3c1be80671b9a154c6f28883038623140bd8c350c1e099c4528269052e0b04470884d0486255417589818b9626026f2cdcd06fa0e3c0ea81ff0a9d37661358dd89bc721846e9cdd315f1378605687f49bbf1c343644ddd8ba208826edc8c50e5625726ecc283118a0a7c4ac4dd783fa220c62a88c5040637564528861038609cc5914dd395f607645844c918a3e06b4648853c9ba3172c6c64dcf966637365bc81d91641372e17085d29a7f19fc303865e85b30b6413349819302363214fc067053e30d2690c6cf0cb9073e01b8d208397308c60381cf03960dc400780f891a7234c06b41818b8e34fa09ac06700ca05ac1c6838503021a9425140af871a0df40338135027202bc2404dc98c16197a11ac5e70459011e30584930cbd01160228047046930e616a830482ff05d461c817e9b8f177461e4dc5871e0df40f08c3d040a179c2f1854a9b8717a40578c649b83166c31f85509933076429181e7193136fe32485509b7b06b460a4dbb8e8e1d726dcc2df1ae9106601e84189b6f195c20b84a2980b051c3018c051b01191e32385c29b6b108c1204db3871215e2680c3971a0136c602487d4925724ac23b4d239a460f926d7c5631b5b1c6c3da4dab878a0d5c6d4c04f0681369e26584fa9b4b03540d44d9f809620ba414c04b0eea01ca1b7c2fd10510db61b6801106de367c1288da38dfe368638c81d09b3f094408a80f89b3b02240a581009b37020c06f80b697bf148c5ef4bf580ea01dc09f81e317e9366601f832a915f0ed41ca8cb90e4e34c2230c06708c20974457437380c2147c0ed825106e61cbc37e871901f2003c6a94d978f3e14f26afc3c51abd365660481a89b271d2c25585389b231c8c1544d8f86f20fa26a0c63f059d347e1d58d1e81bb09146a040c1818217fa06bc0dd0462035a6c6c2470bd9015602a82409b170f141e3842497bf19642b04b8f805e007405b440187e610025c5c2d706092e1e1888bde915f22bc08249eb878e0fa24e9c03f0659273e20b8335877a0cd24cac5c90bd9264e17185d285170a2c5c384db17150a2e27084dd171d0a16142828b04f227aa4c8c99304ea2644135899484eb264c1378275139d27361ce839516c5264e4c989cd0502274a36aca4f14ee051c5224543962206b459140ad815a1b5229dc53b06ce150a6c4c6410909361e1ce84db069e0c7a609c5911a7906fe60981be9b0b17ec2fa843a8197032c01946d58bd208b2064c0c90065169e36a85a69b0712442ff4d8180920ef40374d7f8bf217dc2b74a9589b6137454a4d7d84ee27d200bc01b002e034a6bdc51b076a1b1a412c665104935e60b18c409aef169465c4d0188860ecc3ad448b80c6340219bc049066d12162428379091535d6675805a9ae7041469681009ae30f2c1f44d6f8cb212726b6c2fd041535ae0ad8155048135a60928654866b012419a4d6788ba05442524d6586aa1eea40dc81b014a09dc23c4c8f888a323a6b1c361181935863be84789abf0d5c1f44d5d860206aa6adc15b0351356618e877d08e9355e073803d05ee0bf46678083048135560a68c4098ff31fc0804d538a3e07426a8c05b018a09026a7c44b19051556181893a8a9b012c0f842cf8a9a0dec2aa41f3859e197203cc1f302ae01e26a6c443072e) (q (ReplayFast.packedGroup 6 0x120235bc6530d6d307660e88e892bb11144ae4d9b9b0e1d2c3a187470f661d3c3b58d8d8ac20ccc24883e49b171d2c255853a995301846544d8389c635126bdc089006535c601d8cbc81bf00f406f8083016535363a787d49a9700e418f48e98a3e076463d457991d215e26a2c51b1201350e222811506e534fe1d984b707c9014e1e880529907042c6414d318e1a3472387c70f0a8134a666d84a89a1b115c2444d0980c233f62258cab05d933b608c83fd19c1040e22b810298ab018462a4bf188ba2fc2674c34f06962d4a66ec45719b9339e16a820a82cf04f45f8813880a301440b3438b85fa0afa1a2c37907161542029c5f90bf6014c1a2415783da055c0394cc799721bdc6474caf83fe20a23dec1df0c920b3a070c08301c2034a3ddc4e109e706b44ca40c98bf20d1202bccc903da1ef41e8854d0096032402b8341067e16e40678bf6819333240f687bd07a20c442a6804b00ca1e943dd8bb7068a17e427980c89113077c444475f835a1d7a64ec3ab0a960e2c24048b586ea22d264cc3b50b0a0f92631c3b318ab112c3634c3d8886148c6734c3b87aa012c6844c178896050c07b4bd3897a12dc5e94c0f842e084c0824c0b876a2b725fec07502ba338a5f9c3d502c601d25f8c085020d2f9e1ba83830aa52f862f38c3c97bf0adc091826697ab16ac2dd84ee978b1dd46574bb78bf6033c1204bb58756192409888ec97631d8c3b34ba9877e2f125cec4b50d552e3627b8a378b06196451b40c980960194120805701912a162ef84ee932b00ec607497d80763272446c0611119011e644804692f30e7464c4285877e2f7a13ac28504e925761cc8d7a92b30ecc6a6495580c625e24a8c3b51a6118c601d863086db043c674401380260db24a6c59f175124c601d8cc689930c34264492780722fc20bdc2d502f5245e01e8d9a866f0ef419b4459859a3722191c39d0645083e166820e80f30f5c03c43f788b20fda3dcc1510f7124061ce8bb1063d0a8e1518dc291c30a9411440a98bc602a2462c5d9101d22d61c18550914b1eac2b248938a460742444c3ab1b7d220e1a587d490d71c9c18f441b8252106a430c457024a121a0a5c14b0345212623385388937110c24d4843827e041a40fc55d09391fee2588d6e8feb00f40738bfa8fc31fec2b747df8e860c7a3eec14f05ee069a3ebc3a918dd1f4625e84748f8b04a4424472b86aa3002368c35d1a891ae61d18d708d570e541da8585198e18be39383e48c53046467e4259824609640a780fe8c4f2f0c604805a8c13054422e81230201168e1d18d5e84bf0e9412f4577807a21aa2b8c04b116915b62d287aa885f13dc3cd43c5878a0cfa213c04d1b1610f21f3c34918350f7e3858714874f0efc450438f874a305a1c6c44308ed0dae3db87d10c510cb6189888885db042c5ce42c18612110c1dc86c6853f135c192429988ba34a2138c457024a0e9a12fc59d07d5095e01f8cec84a7110c6734231860e2ed20c8c34d0fa9061e2cc835d0742302a0bfc04b188236e46cf417b833e0c1209ac577070615c2057c06104a2148c686405d810a03fa023c5d30e5a0b5c15d404582262daa014c36b12f9006603380290cee00644ac804704d230d4462805d10c209b4139827911c2229440f86af008a370c6a189550fbe245c3fa87c5049a265202ec04704d200644ac80290cee017447086af12aa01143ef87c51b8a3744452404580ce00644ac804704d230d446280290606011202ec067003225640238269186a2314135805c808f00644ac80290cee019409a88e1008e05ec4ae872b0d421a8c462895512a202bc125873d0e721f140f585ed0b46172c28488a5129a0abc4308bfd11060b842b6417b805200644ac80470c7e18bc09a88e100ce05ec462829f0542099c40f82db108605e40d38de282f704d447082c90052011c33b8065015e182c39c86cf1b9219742ab817b110605fc42182df03e905fe249893082f7182c0148677026a23841648047015e1ce4367865d03d605fc12a4047826a2384033801912b230d446282c3005219dc03280470e7a1ce43e281eb0d9e24c40bd895d0c16372412a865d091a124c2488843124e033c0b982df110605fe2ae81c312a20814430417b803225640148677071e0df435086a30c1a255412585ed0b8a172c2e488a5122e31946e2840d0a9e30c20b7c40d18c904d600c895900520194352893112ba05ec46282cd02fe0c0c022813502de1f7442187330926083c5c68141176d05fe17f802882f7019c14b8c34815f00644ac80290cee0b0c3c882ef114a24c41588191103d011e033801912b230d446280290cee0b0c175824b049225543fa8c2702f5011600c8959005219dc3528135126225744218021859a011a00cc0290cee011400c88e10d521aac4aa89510b8e02bc01087d70f8a17b412685130fea016448040af8c320114014801911c21cac462826904ee09f4452881f060602ba010c0450052006447086a912aa171c355895112621cac46286090cee019c314862708c611bc29a881f10c20a9c18181388033011439588c50c1200a433b8271058624c400c87f50492065c17681810e7a1cec0bf8954803324c4022872b118a0b0c138806700ca00644aa818102ea061c6318842803324c4022861900520e341be801900420e143538435085e) (ReplayFast.packedGroup 6 0xfe4247cd1f16cd0c762098457009615342478af9163e2b2c58b8b0f0a4600e43a288f100ea078c0b18b1b096e161464c87690ede16943d9831d17520fe468f8b208e8b153458f83b50a462be418383d107aa2c5458d84b70b0a13dc64c87690ede1d9c4aa87b30e9e38fa247c4130096153424788f100ea078c0b1874515f62cc45948b8316591d160d68e1f15ba191c3a2448f8a9a0ebc1e884df07aa0f442a6848e89bf137c5b2448f8076123c57d8e511661123e1d7803b091e2f445698add1c922b625e8c3af091e25f45e88d0f8af6166c67ece4d19071da42d28d7097a30e0c4448bd10e8b1d145a04bd197062cf43a2c21b0e892e0e25b84e10076381c18f448f80c600ec1838b0b16022c1c2918d710b0a13dc355874b0e861ecc24786c68cab01c40f683ab0caa390c095874104c22f546a081fb17cd25f600581ad166218c45934413860e15344be88f103da104c57c8ae3163e2b2c58b8a5914ae2c3c1da8523072a342458d851980a20902209c04b00ea04fc47881e308260d941b3839515da2c0c56a8b2919062e0c63d441391e207b402580750826014428c87bd94ba296c12045198a9a23c40f187bd03fe14623dec4e117a1146601d88890f7a146426b8d0e882700ec09f81e30a9a33f402b873708262bec5988b291ca32c9c7248b2c9c9f0ed41d98b72882706b418384131ae21d2c3a18719180e31ec3af837119062b72723ce4d1a63163c5bd4cfd9c8e3872209c0611616104c583497d860e15341d783d512fa2be45718b1f15962c5c58d8b0f00c2148c1ca8cfc92fb0f541e8854d0076392c4be839516062b545948b6109c20bb469886fe92fb15341e8803b075e35c4270874b0e1a265468e800b166225f45934e4d87ca393469f84c116e939365868e1b160d392e01d8aeb15c22bd45788aed1c9312dc3554bd180760c7c3888bd09c3b2b943af8af497a306b43af8c1515ba086c5a041bf9ae213840df4a9786c213221fbc3f702da04e40628cce95270f2c1c7456d8ada2ea235cc3610d712a2e7058c288bd712bc35544df9a2e002c0d6897d17a111362f5830719321da42d2831f063a35c426c84df15262a2c54b844d12a91afe2c78e1a8a43039c01e804b02ae05642a6859b19ba383435f87750862148266ec0ed189d104e2918e1c845303ac01e804b00ca0eac206841319ba14841148dcd122e01d4724816c8c8f0eac3234e4981d600f4228840d106e1484120441383be104a65bc63f0a4e2f5465b44138266104a6e6c37f196222d42ef84ef0b6a133c6e6824084532f8411482ce9c8f1c446b84e458c7a1aea721c38100e2041a712c1df0b363892720c40d1a3d38fe2b0849519a52e3e27785e70bca2e3a71ec1070202048c1304e1f9c3e35c2323c6491c1118d631a8646989316cc62441d1820e04ea079c0f301ee003c1b881d0984b01b46124d159a2a041271dc2ad016d36960248630879b11441e64d89881a3622050ccb90e921bac1fe8cc7010204fc6d280a0878b013c1ab83c49c7316744674e378436266a71ac0f9001e0742719c12d05fa06aa718c6f501b138be310887e9703050c5c04d418f7a09843a085290a95149e0ef8d4088f7188423d44138c921ef444483450a4e104c2774e2d824202c26b7c3c30896051c6b74ce599d6113c67247a982ca1ea26e2c4f51b89148610b85209c57049c3e74e2984ce0ada696c36113d534360f7824097eb19645fa4cdd8f8a33746968d0c9c4f09446a9800f01e5389617f820a9c47138c47483df1a391ade2d485b30bee1ada710c51b09b615f44804e1f8e221d7a70ec44b18ad386e25a83e484a7094c3a14e1982a20f32061cbad018500961e086c6803b009400e805a9c2f013c1a14c7998f232e270ac51b0afe14e2700c12f1c01384e28d857d0a7138462218472985303a4097840d1851362e2718d8b1835383e2c683e49a8b15fc6a24e0d8bea17dc35e4e0b81da0dba6dac3cf0d76199c6cac0551b6a0cfa489c91303552e1e0aa8d94922703140d344a58b3e0fba20fc51b0b0214f21e6c41f079a129236bc37f06ee0fb222ac311170e15d469c84551225102e20586d6928718744a14e0988ae04ac24344c9807a05fa0d7c1af099134360948d0c9c0f1c9c64c438d89660e32702c2510395121609984849b1304cc6c44c218a3615f4610444d888a1132081c1250205380e180812303490fde04183f69c0310342424dff85a20a5c3a04dfd827e01ca470c0e9025e12140d288e101690ee61dc8c548a43084405b44498a4211243634dfb8842005a6fcc5df09e137be1da8dee891f123c2b04df781d6103421f4df582621212118c58b04610e9e030844b074d37ce1df8c549be311443d448a18a3622826f7c51b0ac537b63ec853a9b0716046c14dbb8a3636ea6f5ccb90efa11141fe811308e937a60f18c1c8f3f1e7c1f24de598aa1d0a6f1c5fb0bee129a682c0631a09378627b85149b7736ec60d4d37876634da33ac6a50ce918be3178cb89bb71e7c29d4dd98bf616a42db85f5082a10ea6ebc5f5087937562d28d869853121411480b48a830e7418f8c290a81373604180329b93146c1dd875a880f0b5c2e94087880e021a6e2c1e30269370e0a1844b093904360868251182d0fde042816c810f021c1fb4c3d80c630f24aec06112b936fe1fc84510c32)))) (q (q (ReplayFast.packedGroup 6 0x85c04485df048216d4277444d843627da0fdc38307020dd40258157029a01cc0838e3d17aa183c5f381fb0a9508a6674830716522d4c5b08aed0a460ee4114425380c200ec183844b04521b1c2918b27173a2cca114c7431ae106e601d8aeb15e22e7457b416394a2293c120415d84a60e3c0ae805704a623c40f183070096153458f8a5914ae2c3c58a8b1717fa30ec29184f7072a161457183a716350576129838f0076057401e8057011a094c47881ed009601d40dc81d5062e15340328c6703fa07fc114865507ee38743d281631876290452a8a711502113425e8a7487ef0c541bb83890aa22a142a741638e6e195418b83f7196e33f440f8b8d16c90576129838f02ba058c52c8a571875058e0ae825300962c5c52c8a5717fa0e54183854d15962c7c58b8af916362c3c5718e4f0a4634220aec04b04a601d447881ed03720c5c2a6803b02ba01440b183630e8a015c2b684e11a1e0e3c5fa839514e229b41204d0f950229fc1204bf589ee1e6c2c28b8d8b062d9a3a2c34704be1e64674456d94d2299c61d43af964e075c59b436383aa166c0fe8d350e8a28dc120415d84a61534025815d06c60d941b383950ada094c0ae8395075d15b61c78b0316ca2d845b384b90b062fd20aec25300ae05741a3825f19d1057602b815d04a623c40f681e30a9a343c2e9856d1719343e129815d075f0e3c12988f103fe07f40f681b903aa0c5c0258a7114da0ebc6244b8d871e2d922b6c56d0a022e322b6c57b0b3a2ca45b08b671ae2148c2b64b8d871e2e3262ac58317512e365b08b53171a2d9a624cb2903ae2ce20aec25311e207b40dc81d5062e012c2a681fd03fe0d3c67e815d150229fc68783af97fa34d20aec54d04a623c402b834f19fa07fc0fe81ed009601d40dc83af02ba31246b88d330e86391468f43af869e0f6c0ea83171c9634d462a83ae9a6b149c31f823517aa38a267ece4f19fa320c7234cfd8b0a33f2687cb3103ae2d0262ace4f060e35c43a18d1f18aa0eac31e8d3499cf1be43c1849c946f296c0eb8a5e8e8b29740eb8a60875f2cb40eb8b3c84a706e40ea8317009615341d783d107960f541298c67146e2c7c58b8af916361d141ca85851a7e166c0ff876f0ece01cc3d98761027e393251bc31704a60f2c0258c6707aa0f441d781b903aa15343a2857b0b3607fc039813f1ca6207e01d8cfd16ca2d4c270842e8e8b012c032837f007a1e946e681ed19ce01ca129c3cb07a233a440f82530e8a2c5a40fc3d10a9a14041ea83cb075e06e40ea804b072a19545b28b5309ee207c2bd859b03fe37f4729481f96c22d9445a863d16ce322451b425380760f2c1e88ce907aa06e40ea854d04a62d945a9881f09c213dc3cd857b0b0622d431e8b6684a700ec1e583d119d20f541d781b903aa15346878cb1116a094c26b8d41063e18f43a3876b1c8d343e1e583d119d20f541d78d0e9a3f0c1c68f47458e8a2c3a129c1b903aa0f441e583d5007633a41838cb1116a135c18f874304a6347e71f8e071a3e30f4566425387960f4467483d50c7a16141294e4d962a2be458d8b2109ee12dc32c8e4c9ca70d941b3839516062d945a98b6116ce13dc32c84b91ca32fbc2b04e4d8ac20dc424e4253875e33f20dcca9304a6015c18b854d037223c40f6850103ee07fc11486551c9a2c5c58a8b1f13cb16144f24e4d98ce015c2a68e508f7f23c40f687bc8373094c18b804b00ca06e40f68e48837315341298057007a319c075804b00e606e432a83d506fe38743df8e51163d387603287a5010a113c01985b503611efe32a8e4c837304fc1ea8381075e103472087bf1c3a39341b2839516062c5c5b08b2916ce138401d81ad097206e2726c3071ca22c5c5878b1516362be457185850a460ee47264e5192fa345a726c7671a7d392601e837f0f4a07dc0ff8dcc9c3b2c7c5b28b311bd70e543dd425384a60d1c6f583cb04bd37ae1298c6780ae33a2605cb6506922d6a129ca9304a50c7625e84af160d094e18e86550096094c57c8acb162e2c6420984bd07aa37ac03a816315c5094e18e804b0a9a094c478807503c604fc633816318162b7470e8b6c981719541838e491c3a2b345638063035a148c2228c5718162b5270eccb9198e1d2c38c8e1c9c93387c5954c678caa0c1c6a0881f076a319a71fc03b1c7d347e01d8e070c5212bc3558b0084a70c741ea881f0a9a35041d78655060e094c0f18c6798ce347c70f8bd0903f2c0c56a8b610c522d7a129c04b00e604fc2a6831d07aa35041e883af0caa0c1c1298acd15a62b5c56c8ac900c606b429182c10966110c680876718ae1e0c40f8d3e84a7153418e83d51a820f4401d865504a638fe5838b6916ae12f43554253860e2f44031852304a6381e01d8b051c922d52129c253197135065858add16da18a45b94c67959a2b5c56c8063035a148c6334d1f965a2da42918c7b0e2232e25e8cafb0c522caa32ac39507362d7a209caf915962c643148b1a8373347c0dc431d8096104c18e836306ca0e5456a8b29162e06b432a807502c62d842708bd08cab0c741ca8b17165206b45368a7115aa0d941b18413062e012c1ea8b6109c22f4403981ed0caa02241204bd1807215345b28b0308ae04fc3238b39043606f43868d1f0e9612e45e883209a3f1c1c38687610e961274190865917a3) (q (ReplayFast.packedGroup 6 0x146c0258447162e0ed41cc8b1515962be4184800b00ee01cc1ea8b1b1a122b8c0b0835f1aa1002e27b834d0afa146c0f18def161e1eac3d687130ea6073400587d4888f146c025854d00ae140461d857d09ba111c1cc853d0f3a1e846038c230f021124039844f09922bac5ab8ad305da2c02264c34d1bc111260f181f703fe31ec4f28b26888f153413b805718761cdc28d804b088e01cc2278aed16062b545a98b61061234241cf840916bd111e0f1857d0a362ca45a9875f077613dc6d7427780a209dc1148b1284ef014429784ed00ae30ec13b8b471b3e07fc0fb8b130afa13744ee4277873209dc20f83bf89ba2c4a13bc581073212ac3b78b4b15fe094e69f834d168908a60ec8b2483f7078c3af8b24837306b444941af84a2368c3ed415d843606f207ccad1006e2c4a044c1d91a3901c6233831a80a302242a68051150229fc03883470992319a038c54d00a229fc540807116ee2c7c025815d00e61dd42a6805100962c7c0388b7702ba01dc1ea8b73105e2d9460d87470ed60e741298b0a80a302240258051035e0d1c20c405180a231040388a7b14fa1dd407c41af80ae15340288d9f0a0201c418b84ed03c606bc58a84f709b615f40ff8a32835f146c60d8c1d0e962c9c3d983bb09ee15f42b140f98112015c2a6804b007a01446cf850100e20c5c2768c41163a29ec53e8b0916b236e427b84e103fa01640d7898c80a3015c0388c67139a03e4028808900ae0c5c545807109da15342808159139a319c0dc858103f6296452b8b15195e13dc26d8a3283f7056422341b9963a2d645b88b6b007617aa028c071139a319c02b805101f32c5c5b184db16a600ec114405180e22734633805701f216040288a5914ae2c5457c8c3b09ee136c58d85151a7e1e043b5405198ce071c0ec81b907aa01443df41b998ce01c44e681b881f301c44e68c67163a29ec53e8c3b03f5022604483bf04ee03e21dfc34b00ae2c5213bc27702b202240388307163a2b2c58d839d0a3600e41df8b171aaa2b8c6f984db0fbd0efe0ac8b1b077e00e40388b1d0a360e742c08057162a13dc6cd44138f561eb42d28753063e00043ea427784ee367c0f681e3079602240388b1d14b2295c565839d0a3600e426d857d063e1d2c3d985191636104c5d4894d16410d8e0ed8e2684ef022458b8089159611240f68071139a09dc044836307aa014452c8a5704810d8e01c8af906c62c6a224c089159609dc6648089007216046c384db0e961b2c28a84f716290dae1738a0486c7160469f8dd50ed109de03880891639094e2c58d3e835f064c503408980e215340448b77035e09dc2a68b6504a615340ac8b7300e22ddc1ce83070096306c3a1815d00e6053457a806118c6147c59841af8a9a02240388b77035e09de6cf81e316620dac60e41af8a9a02245b281af04a7015c60541af8a9a0224585807116ee0e7460d87470ed6162c69f8b7307aa23c40aecde9166102260388089073a0e6c13b89cc811302240ae8d9f03c60d8a0aecc67011306bc0ac8071060e094c6cf8d5503c6057404483bf00c2112c6dd83bf060e2cbc6b885231bc9094e0d781590a9a094c02b8737088e2ca40ec84de888f306c3a3876b0b02071c0ee81d916462cb47058d371655094e0d7815900e22d8c53d8adb14fa2dc41da8d710b0a1d0c3a38c070ed61afc69b8b7916d633740768bdb1a4e04fc57981091a9d06be0d78d9f03c6094c1b1c36306d7015c1b5834b164d0dae01d81d91c450d8e038834b00ae2d62129c1af188204fc6cf81e3079601c4129815d1af202241b18c1d159a331c35c8b2a86c7310409f8adb198e09de35c8b6a84a7094c28d8c1b183a1d2c5668bd10f6615f44a68ba91665094e56d8b09165e18a42918d7116d61d2c4a687b318aa2de20d7c03b00e2015c67481af16c62d4c271822989ee08762be879a835f0d3c038854d035e0f543cc88f103c607b4280821d16c63074594421d876a08742c0851b183630743a58c47164d087618b84ed007629ec53e8b0916b233ac27086ab09ee06544c641af80e208a45358b0314de2d8456a8b630c522ca460d874b0e3212ac3a1851b09c60efc01d830700c606b460e81d908921b1c6a98cd9182a35142a0844704ee06bc10e836a845301c40dc81fb96122e0c5b841c78076360a0dcc03b0b02138c28d8c1b12021d1c0ec876b15f634fc596415d96e23074596408995e630745724071862e012c032815d02ae01c40448a5914ae071a044c07101f22a4c0448395162d03e62a68b1e81132a4c038805719d22b2c52c8a57162a2c5c01c84f70b0a012c0ae8157105232bc3cd8bc503ee135c65840719526012c0ae815702b20c5c2a6806500e2015c39b80891516195407c81b9150229fc0e3c8291c922f1207cc04b0aee0c0c2904071809605740ab8159062e0c1c2a6805719d202240388add16ca2a0453f8b7315ea02041ca882918121dd46b88061089607f43a1897d1662068c6038c631a2e04240e380f880e305740768071072a29c4536815390521dd40fe81a880e30c5c0ae808900ae33a42a681590e6e012c0ab897d03723374038815311e20d8c68b41b9845233a401d81b904a62d5c2708bf480e3153402b897d02ba166c1818cdd1c1a01c43ba8e25146e345a044c04b02ae053403a807303ee07fc0fd8cb1116a) (ReplayFast.packedGroup 6 0x113c01f8a57046e08e41088a5f0a82058c03383b9057a015c5398a7714ce12bc1a6854d1496086c1af89ee8a9b084410b80e71c59150652b8a5f046e08e43de83a904a215046378a4a8397301c61281ca8a8303bc52f82130422023410d8111132e102409d45218422085c60c4519807a306228ac21304220bf40ef82b480cb077c03242bd88ba084c10b82bc89c719246fa43b9824a0ee226fc525075634e225bc12f01610f2e109821103be0f2a15ec151020d019610982110c9204c415e404b80ca012a227c007148a01ec52944498e1606da1eac1ad02bb00dc0ae43cb8c7e0ada10ac3ab1079015e10a8217062231b2025c04b00ad0ee622b8c0e874f04645a44161873a0582000ce21184200046a6879c86db112c6558c16865312ac4ac42ed872e34043b48d36850b076c57d41cf8b36073a13bc59b04a718f41d58c9d0806152a0f6c39712a1073e31e82ce8287050c176844b19cd07360eb8251037106be30e8e1482ff003c0e94157888a022e6558c8e80a70e7c03181ce80a330f43bc838c800f001c028854d150101460288053007e0d7c2b8405380a200fc025830f000e16dc2da823f00ca055c0298a7917e606c4019814d0115014e0298a6914aa06bc0bf8a5c835f0e5c2048a7482ff148c031834d0b0a0c2469f87690812340453a415780a2055c538800682af001c2da85a907960d74368825f09d503961af8c0080a3001c0288a6480e713dc223400780a2012c2a68065000e01cc02b8a9e80e7012c039817f029a01cc072804b02ad0396003854d15ba01cc00380e5035e0e5c2a6840916d9039600380e50a9a30ec5b9415383b2054a072c073007e001c025854d039a0d7c2048b0b15ea016c5b6808101ca0db467183f906ea0c9a0e6c073007e012c1af8ce500b506be2a68b6482af055c09b41538a3e13742c58d9707c901ce2a68051169e001e028804b00ca001c5318057861e00fc3d24007800e054c02b8051009601cc20c835f1689054e073815280e7001c0258073029b0d7c20c4073800e2a5c0288aff000e015c025854d00e62ba420c8c3b068e2d2c280814d0a462c920a6c44b168e12dc0a1858509ee0eec2718b51029a05845a6859b144d0536184814d193101ce0398006829b0ee43b34073807a012c0328085089e2ff4039837f0702390c0f680330f9e06c409385bb04c1001e025800702ae05346618c40829b012c003815700a2015c09b8b45000e012c0ab813700a22b44003804b02ae04dc028814d06ca0d9c5a38b13164a0e5c0d68b491c162f6c59a8ae903ae04440d7414d89ee0c2402880070096055c09b854d02b2015c39b8b47164a2d2c2c2834d00c6148c0e681e300e60534574844b07721d7439787670ea61ecc6c641cd82b201445a581cd074e2d44574814d19b9073632c8e1b1762159a0b0c399168d04de01f835f0c4d002e01b87a6800f0144003800b079605fc1c78b4c8017001c02881cd03aa04dc5898b1715f235941da8b15069a13dc005805104ee2c4a09bc1cd03aa001c028804b04a60a1403b8cc900e60dd45a28b59007e0d7c6a88329075e058416d82d5046a04da142c05104a6012c0f681fb00ae2d12129c1cd03aa001c028804b0a9a0cbc1dd828509ee0d34224807707aa002c57f835f08122c14280831d142d002e025807707aa0e0c1c0837500e61614028854d09be002c01f835f1aa20ca4193850105b60b8c2728ca5143e151430b400b809601cc09f807707aa1614028825306ca0d9c1cb8b4900162d445a584e3896e196472844df969a2dc41af84b70a02285a224c007039a0a142c284f707760c24028804b03c607b40fd8b2515a22bfc5a680630a46075c2b18b350f5611245a583d50a31112637c8d0105da2d243238ae8826f0adc15a8649026d0f46380878a850b01440258b4716c600fc1d4828500ee01cc1c0838306be0ca41938d5109ca329416d82e3189218cc30b428580a209dc5a341cd850a0ed40e68d65007e012c13b807700e60dd41ea813f07a22b4c5808b57096e0d7c2048d51064e2d540b083f9164e04641cb844308ea2bac291888d0ef10f4614281cd1aca00fc025854d04ee01dc1ba8585069a13dc1af83291b4e287c10289d6850b07346b2803f000e012c2a68b6316062b545a983a909ee09dc03b807307aa2d841af8409065235445af8da702c204642598137135109de02581ed03f700fc1af8d74839b0144589805100960a141da81cd07a233242c281fb09ea09da0e6c285076a001c028804b0a9a2bfc5a28b4d0b0a13dc0fd807700e60dd41c183d5027e2d2c25b825306ca0e5c5a48b25089207345a844498b3618f42a58da7144d094e028804b00ee0f545a58b4509ee0d34184858515fe0ed412987690ede1d9c3d9874f19a62c942918955092a15820fdc1e303f62c9438985231a21111e2918daf0ebd0a160288b4684ef0d641a041cd8cb22fbc142400b87060dd466540078096146c13b8d6502fe002c0e68b17076a0e642c08b1515f20c241a684f7088e32643b4876f0ece1ecc3a785630ac2334c3ea81e3000e01dc6e483d5092a2c6a223c4bd08122c620e6cd65009615340ec81cd088e01dc1ea8b27069a13dc57d835f0a0210245e98a16888f13742be81d903c62c9c27b8def0f5a1e0426441cd965205fe01f835d02fd002e13b8d65007e))) (q (ReplayFast.packedGroup 6 0x3043b985ec93bf224c59c46ef85be32322eec2230dde0372068c5dd0459032e06880ca93b7177463242638542098a4eac611191215420dcc1d70371272e18188dc8f63018c29183bb0e611c0e2778cb08cdf146c1e1873089d713ac2e0c05714ae29b452d804b0a3e07644fb45b98b4a24c2275c001119d08e6332889880af015c536835b00ae29b400083ee828719640a140578472299c025852f00ad135638381b68473012c29780010b8216c452b84eb0b160d3426e835f143908de35c87031425000600082390b3a295c11b8a7a847308e429789ea8473295c00087b1046f076452d4001800e27b411c85c10b7e16c411b84d50b3a167c2dc866f101e36ac10284eb0da229ec0008a9513b6278c4ef855f0d0a272c10089d480032a9c0008aa289ab1354536407383ce01ca26ac04b0a5e27b45038a5700ae291453384dd13de135420f4a0793da012c28d89f693df01240c849ed847229fa4e2c4b30935146632c84b91389085e10882170a31015e01f8056847316644f687b1000e165c5368237047229143de83b70a3e27dc01f89ee93ef298c1a782310076295a4f7ca830732015c533834d13de054c52b49ef8976102453940578b8212dc1be805693db14bc2c989eb809629b24f4c8e311de279628288e68b7b14344ab405386120ef402944a189420b8c06786710b7a10924ebc3c707d507a630581e8874f2bfc1d38ad08217275c5778ad702162c124eecae91692044c56849d793ae317456449d78232043c56349c780f62ac24e1cce904532c4c1148b4c937b2c145af807b1579083e077820e8f1b1e3426249a986fe36ca0f9c55d03e5251e4a38b3c9343067c16a816c81ff001c07f4999958601ec585442d86ee0e1c2414213885a084a49ac46f1651125e49a8b388183125c06046b58bea17dc35a4997932e25cc59f49978c42187c5f240ff85aa03fa4c8c1c3132105a618884fe81ff03fc0b4499184f22c8a4c6cb0912fb2d8c399c07b15811c7e5a68b3503b62c92237cafb00f62aca216cc8b158e045456b40ff9a2a03fa1a0c47108de2452165c625103d09562168341084907a616581c303d20954399871e92b3013c0768bea92ab0e5c2228603095e31824a8c39f19f5253630e887e924f0eac66848f18ade1f8469d481f966a2ce42c5881f09b623c42978b230a3e223448048f180762c42470c72f1a461b1c25587430a7211a418d489395fa01ec55a481f869a0d3c5ec47cd899e00ca308c6110cd9008e089802282b703b43e6815b02aa2edc6eb82408f9b03b46f181a90f9a0bdc02d8dfb04811e262918cf28ad7079c2b545bb8b76280c0c189c28b7706640c289bc8363133c0d844f18b5616ec278473b93d201b44e346f18752095a177c35d05de1b42213c45d1c310f4664783d109350fa60ec8c4c85e70d8440f40538092014a177c03f16fa101407683e90ea62314213422f85e608bc17746178d4e0b8206bc73d0e761bc43c480d717fe02341348c6487070e041c186168d671ae451c86b31419223659f8b1103b22c8a41ec355192e10a46598e168d73195c35c45678756159a0d7c39f035d00061a5800087ef0c3c1fb441f8732107a417c40d11c120a61cb8d36904b021467a42238baa088a40fc3a313d5149e2cd85268fbf056c6f840e1809a03823eac39b124d1efe2278a8c8f63012c55447ad80c632423d2c06318d11e6e0318c568f170eec6814781808203a42088bfa88330d6420c477587a62092269c3a109a51aee18186ba8ebf1cac6cc837518d51d760d686c08eaf095c1aa83cf18d6325a2b8c0410ae10fa61d083e88ea700fc662407189b6146c1ce83070e4a16943ad80711c25008e01c80a08037006c011474598e60aea39bc0e7025a068a2b5cdb10eae15f427b851b0776158a170c56b05c219ba169c2d305be06a2381c6b314721b5635986d48d731c0c51c86b30d711c0e34086890cf6283a36ac695147d1ace34d86850d651ae6340867914151ace3488a3c8d572d140248ab68bd716dc1df8b4c8b6f136c2708b1c8ae30d6c2088b7c8adb0e6c67643e986b60fa224fc49f0f6215822b3c63d090d153601f8c01064e179426684ea8a832f542a5452180ce337a28ac04f19660d02269c35d13d512de3958c7704ad0f2e26984fe823f088408f87030e510ee6359880e8447091404c822284eb264413a83b9132e09b44cc43b984fe09cc4d042bd857a0ee4500868914610ee6343869f14210af634d86990d022812109cb3b159e044c57341cb875618f460940658e021c6c71a404b8096001c522404b94f6012c531844f14ae00ec0328a730396297c17e8515079604240918a4b069e028452741cb889e012c5318a7b00ca29cc52b803b046e08e43de8395039609440b182bd14ee12bc221821314960ff408e834f1ab1084e01e854c839708dc11c8a7b07b61ef452b81d7089e012c531806514e60e54109803d0a4215340848a4f17da33a46b881cb0e85019611b82390f7a084410b83b900ca293c52f82510426039c01e84b68427295c525821b14ae17042d88213042213bc27089ec879704b428a404b94f60f2c0258a448797113c025821304220edc2a0806505fa077c28a8a73056e0f2c084812d02460e5c30c8a831496293c2c784bb088a11dc3bc8c1f180e1db464783e50daa0d343cc8a668a83) (q (ReplayFast.packedGroup 6 0x49c094830518720b440b3429584121c7c12f8387062a0c3c189803115320a5414b82ab020a0a9c4138a6315d218d45a482fd021e2bfa14ac25f052a2ec2153c0ff04be0c3c2c48b4c852b1c7c07f825f070e0ddc187801f00623144407884d0bb62fcc15382950912041405c89dd17ea1b5c5f7882697eb081c5f9c0ff061e08a440785d9109a21bc431880f0bb6213407f825f070e0ddc1878b4d0c3a12042d6471f84121c7a2b4c315062215a238fc0ff04be0c3c38f86d717dd1c7e10180ff061e1c7c4344bef8b12163c5f1467992a614dc4b845b18b622fbc4a5867912892fbe341868f13052f665ec89830d1625125e8cbd117d725ec34e894497cf1a3c46f4bd18d222f422b4c56909f52f9618a831109fe253a0b4c31502d12f7647988f90cfa237a5ecc6970cfe252a5ebc9650a1e253a54cc38906fe35fc54c4bbf8bee18341964b7d91de14144714aa192b61a5c4994a9b90da141443145bd953616f44814a9b8a0e2a6a2d8c97b12fe19f44a040ff804e0dfc07f85b10af616745eb4a9d861e0c445ec84f717b92a6e282890a8b630e241bb85b10a962a6c54e89530a0a21344b64a9d8a061424426895695370e241bb80ff0b62152c18a831109f625844a7850f109a25922d8c25f0b620fda54cc311062a13ec1878a9b154213dc2c189608b630c5418784ef0a9217641018aa281ff03fc2ca838906ee213440785d90a9509b62d8880e81ff0dfc1c485951afe03fc1bb830f16fa13d42b9856f19b62a64284850312ae23440fb81fd146621b413688ee95330dfc2ca8b7d09ea03fc1c4856f19b615cc6bf8377061e25b4466850512a607dc0fe8a3310d223ac136ca9d04da2a625bec595062a0c445df80ff09d60c5418884ff06fe0e242ca8d7f06ee15bc5be8a33153a32b25dfc4ff12c12a761c48377062a00b41bf84530c1a31f207fc25f07120c3c1bf8bbf01fe2a842ca8d7e81ff0c3c1888a9b0bee17d411f85f9070e0dfc01884f712ca25a433c86850cb2259c4738a9d05fa0a5c15580ff09592efe013837f177e15ec2ce859517af07fc03b8bd717b52f4e5e9896697b70c3c1888b45164a2d3c55b86ab0a46079c27b83ba97af0c3c1888b45069a2d1a5e9c9650d22239a5e8c69712812f3e46b890b0d2224325dfc4eb144d2a8e551897112da1a444754bb1976225044a2868d127907461c38031033607425d8cbb112e21a644bd4bb18d261a3c4b64b9d91fe24343498908971b228c34588b8964721cc434868110d92bbe340889695472a8c479868d11dd2a8e34d869512f50fae34d894084bf2c8c1b0830f16a20fac1bf825f09da373c2db886287d72a8c577837706fe0d8410283ea9707079c70f4b7d8af60e241bf81f70ae52c8e5518aef96ce2aa6577807b16192a9e55381dd03ae2f5a553cbcf03b62efa428c85110ae09cc44d485184da09ac42847e78fce202404b885095472a8c1878b5095472a9c1ca8aa3164235c45548b7904622cca554caa706222d743a1874f16462dec2ca8aa8964727bc5774aa995522bbe0038ac495531d0c3a7831116ba2a9c551838906fe27bc19b8b7b09ea2aa42b94a2787120ddc0ef8a26955307dc1fb4aa785de2d9a551c01f004e328254fc111073600e440d49bd800e26f254bcaed15aa044c5af454d86f6153210ac06708ae085223dc4bb08f52a56024888294ff0ecc70d46bf87661afa528ca7f14a2046c08b8ad6952732142b74a8d873635843ea47cd862a1f32268c4ff0a02134433583d30ae9234e12488d305e102ce05b80b31b8d13f633384fc8fa70c1c1ca873087770eec3e94a838c1a175c350864c94db11f464d4a31813229b20bcca3102f2030a175c243043e312c1754a7f94a22b2408e8b048ca7183c32945c78bb213a2119c5c7030217b41198c7494a32bf45288b3a94f7019c0268d7a8e431c8411740db832a036a53bc6af101d177639f8a7485b702fc2ee40fd81fa0b6c1314a75858a0bc2175c2c505d529ce46282ce94db09146ee478d8f1a17b2533cbd51a65296e1af8a578f322d12529c35f156d294608c811b159d293e3328597192610ac35e49a187520c9a019c3cb09fe0c5401945af818a26822d6cbe509ba2f1a118c03b0a3e076411842ef86c20fbc07682ef041206a2177c36101da0bbc2528a3e85df033c17785af0b5a0d841f7800102b6166421284fd1b55292e01f8b7c94830e8c24042ef86c21294067836107de000407682ef101e10fc1fa8a4102b61092520c5a317da105251fc4390e3a10f251ec5fb1bad0e061c08d8e9473111408a81dd1bda11da46eca2914561a444ff44f986b213e46d443018602237251bc4dd0a750cf62fd85f9067928ce2ca8d3c94630274110411f813a11ac08f40b39c7602ca513ca270aa114f628f81d90a7918de31586370659289e3198645065911e63a48c1f0e9612ac08e862508f20dc429c4a1f8886187466a4a178bc6319240dc081088a0ff465c87430e92301c3758c1f1035095625c8d6e818f031c12a4a1385aa05c2507c2c50301282e3bd875b1a5e11da503c44300492386183839711c127de1cb84af0886348a080c45d020127b61af815a93d71d3c4f7429f87f20a7a4f1c2a706091066027841891eb147c0ed88f48ee714942ca888889970e8436884cb096d009602f80248da71b4c6e840c18b92) (ReplayFast.packedGroup 6 0x8245d8825e831708245d840bf84be195c2d8825f017e062c33d867d1279062e4b88687128902fe32b825f070e0ddc00f837f0062062c0cb84370862200c215894518a22484240892f094622cc05b8491017e026412285ff174a1ddc25f8e30832f23140c5829b1219062e462825f0cfa24cc303825f0cfa17bc05885cd031610dc21887f30856314448a8925032e228a0c5c25f0cfa062c10689150bb60ee2106c25f0cfa02c418c88fe832f0fcc10684e109b2169c111418b8cae062c12f40dd84be0b9406e86570315037615988c504be0abc14489450512260c2b489670be23144459820d04860a6c48684311242203c21584370b5624bc4018617017e065c44880dd058a0704376429b92b602c418c871d12410a2612f82b305122f6415782e1052b16ac407428985660a2412f869701620c541888bd91102128416289250be62314628880f09fe24cc45185db12720834121891503820c6447f84370fe602fc6c842898566097c34b888110820b1412f869701620c5418888c518a2203c27f89331146176c49c820d048624542f881c1063223fc21b87f3055202f4391426d863224ca07fc95306322472058c25f052a02c407f818b97b22f72099c2ad11f21a1c47540ff85120a6c2fa8315062609b414d85d7031604cc08480ff070e0c3c018864d0c1e041415ccad1166a044457442898536175c0c58133021203fc1c48377061e0dfc328864b08c227720c5c5ad053604cc084801f0062062a058c29b18a20a6c0998109003e00c4058818b9bce02e2058c295031602c444d88f3053604cc08480ff04be0c54187831317de265c15c8c3f0bb62364238853683170a6c2eb84eb177d02c614d8133021203fc1c38377061e007c01885ad016210d424480b9051204cc084801f0b5a00c414d80b1086a02e41bb838709120c3c4598921013a2e8423589448163062c09981090b5a007c01880b117de03fc1878289969a04cc144830f074e25ca0c5c133021216b400f803101620a541bb830f100622cc0c5809705022e7c5cb82b90e5a182447688568b5b314414d42af954225c434f89448537097c1578bd1055e04cc14d85ad04bd0a6e157896312d60a6c38f82110bc62efa4b5c2b3055f0a5412f88ef055e0a54477896309d62efc2ef89e4853704cc084801f00620a6c4b5496384be0a54416cc1912c50abe5f388f2853703fc14d8133052a097c10885e3177e20b410885e3177e0c3c34288d504de2cd410885e3177e0c3c157822910e525ae05c840d0266042400f80310172178414a80ff04be192c3068c19105b298c46f471f84be0c5418783130d3a1a1434d871f0bc2105460c893d0bee1834000840a8e3f04cc07f830f105a19444b5871f074f0e9c0998109070e00c442b81050c121cb24b5c30f15a1215e18789dc905b04cc084842c8e3f248c04e88b88537178c307829b0c9916b6084838706ee0c3c00f8031183225042fb860d12d6000419685e10bc6120c05c891f116211ac29bc09d17410ace5e8825e855b305c34f8689129504ce159882d0e3e0ab46e3813301a10ab638f85ad105a0a5407f825f061e0ab434882b117f6303a158c25f0562215a156c71f0b5a20b407f825f055a14dc42bc5e318e23062156c30f055a08a4436453784be03fc14a85ad061e2a8c5a6897b17ea14dc5d9471f8e3e215c12f8bd10b59215e38f85ad04be215c1f5c96b07d624f24b5c69f0d3a25b242bc25f0b5a1c7c41682b3183217dc23e8857062a0c4c000863518761a74458896b036a2ece102886c92d730641bb830f17820b9c1358bb311a233444b54c3b92820c5418884ff184b141449c4c199832252c342894098331a74345897e8e3f213438f4c1792ee1a2c49e426d84da18d2609c68b11a92a8634b86951279215e2d682b301fe097c550885697eb0c3c276895b0d22255a550c315061e2a846fc8bf392661a744ab4aa1862a0c4c2fa85c712661a7c345895317e6257a42bc5ad04be2a8407f830f09d916b607f830f09da0a5418a831111c616b442b88f309fe309c4f44a638d0623e242bc29501fe0c3c2d68b4d0a6e081442b45ad85660a5407f825f11d6298c47982950b59298e18a830f0626237c343869911f223bc2fb8a8314c618d24f2c8e3062a0c4427f89e48e3f0acc1c383770e3a12022d6c25f11d61a4c46f42b3905a1c7c14a85ad11e603fc32882b317ea215a2d6c29501fe097c18784ed11c616b430e8b4c8e3f1c7c12f80ff061e2d3430e8b4897d72fd4434471f905a1c7c5f580ff0ca20acc12f830f045221b434e885e97d71c7c5f5825e981f08a44374bfb840a2a8a38fc71f181e2fea2e3c315061e171a607c94504be1a7c102897097f71c7c43780ff17e91c7e41680ff04be194438f868905662fd4613886897eb0c3c114471f905a03fc32882b10566175c5fd864b0c1a0c3c43988b917ea257c299871e97f70c5418784e897eb175c07f864b0c1a309c4bb482d852a03fc12f881517ea2fec415881d0d2e1a2c41688310bae18343254bfb852a20545fd825e97ff060c0368aae97eb0a5440a825f17ea20ac5fdc69d10392fd614a881517de03fc12f8315062617d440e869f0d16209c4188bf3800218d45414bef870e0ddc2434bc98d0625b254cc25f003e00c405880b9086a2ec238fc1b517910a9e2988862852f))))) (q (q (q (ReplayFast.packedGroup 6 0xc54188803309f5042e1c4831506fe0c441198209021607f40c0410b8cee0fe40e085fd0326026418c820303fa13ac5918dff054a10dc540810b03d307a45a042a595de222a0e0c09904060a946ff81fd0382213444741c183260c640e08437886e11ac4bb44378aba157c4b042a5909a21b20f4cb1f03ae2cc20e0c34111a2070c598410b870e0c5400f8313006209a415282fd055618d405c81050216202c4138811104620c44048559038207a2153c0270aed0a4654d88648467026412f86b10d5e1a9418a830f062200cc27d820304660fdc6fc428788da11943ad428388ca1b1a019c389003e00b4013837f00620c44019856e846708cc141424d846609344b0428385062582119c23317ad0a0e4b6824d8a0a254a119c5030a12255a0c9c315062213ea0c0c4ff0ae5037646f888117fe2102067c3130622033c21240d792fe12444a040d180b2243a059c0b30326065446f40b38fda06643f94099803e026410281ff06fe009c03b8209062a0c4427f830f0166016c06880d709da166c2ce825f016233a45e740d781a20e241bb85530b7a02fc5e9825e81a30e241bb84550aa602fc06e8290817f0c3c188859f017e240c4e18862817f0c3c2f540b387120814104800106ee0c54187831300b202cc2fa84550862154c06880bf0d4e18042e186050bd602fc33b87f710c624cc4718919099e257c0c98249050e035c6a440d187120ddc2a9830f0bd6256a059c20503fe082418a831109fe0c3c05980d111e625ec06e85050b3613b44ad40d1868e08140ff82090af60c3c05f85970b3613b45ed8b7d15360a1c2db89570fee22140c98a0e8167259c4b287f911ce221c43282c503260a1c0c0409987120ddc18a830f062213fc11980990992128402c80b312ce2f5c4b287f90d1a1362059c38906ee0c5418785090a0625ec4008957017e13b427786770aa217142f285e70406247c458828311dd02661c4837708aa152c119824d06220c5427f802706fe026415380b303fa01dc2b98b77165e16dc56081e7110902ce22a824d04660e241bb854b01320a9c00f8311062a13fc26484a1086e10c401885b712b61fdc47184cf0326371c06887e516110266188831509fe132425084370862080c00f80310166034404c84cf12b5026628184db09c21fe448d88a901322e6a267c0bf0cee1fdc48c88e3114e173c141c19304920a0a119c24d07120ddc119896d08aa152c2db8952846725c405f867706220c5427f896107120ddc1878232849b0c4418a84ff07120ddc18780b10cee133c4b8896109f225b4119c50d0a0a24244a9805909da13bc3fe85510bce093410188ad046623aa27cc311062a13fc267896112e202c433b801f006211544a985070b9a242402c84310ffa247427c8203016623ac0688193049222b4141c28301321c8227cc38906ee152c5f544cf86220c5427f838906ee0c3c26484a100b2133c284850309f21154218854b0a160a9c5a6450b92321fdc1c4830f003e0dfc01881f7016615cc44280d10ab6229c04c8ba289f302c4188831509fe0e241bb830f06fe25ec4ab84ed09de0ee42a885e7040607dc45888ef0ae60a0c54e44cf86220c5427f84c909420164058867707120ddc18789670ff2133c5eb896509b313b4277824d0aa2179c10188a911ce08ce14181930465133e188831509fe259c1c4837708aa152c5f285310dae0c3c5f183e31271132628585130a22259422a8be48943241c28485031216115448142a7894221bc1538868894319e429a853312b507e60fc888088e30314509446b8ab625a2234cb350c4a2d22230c91702e111562ec8315061e13ba10bc2171aad10ae1cf8a1e84630d3c1184401873e23d21f9c59713950ee60ef8dc0874f0c243d8436d873e25320b7c5e902dd09b6344826c86bb0f3c27c43418bae29da196c35d14950c6616b8674817f186405f40a182260282170c3cf08a90b6e7068db4856707643d642af80c20db2154c39b18f10a361cc815285130e6c6ac427d86be1482136c57b0da9088e2c284c8841b133c5c741978bea1ada0c5c39f128503fe1848dc8817f097c0cb818b0e3a097c11180bf173a2314058825f01fe1a4c1368914817f10dc218825f044602fc62888a30d2622b205fc219041a065c12f80bf044609f42fa82d7060a13ac5138269070e0ddc00f8031090202dc14689150fe624f404c82a90682187440e89e30512171c5cd81b512650aa62c48ba6851b1744349891d0ffa11a451880990e521dc421584011251088e104819781ba065c46f82910fda088c0ca828c8537051c570422398a2037412f8aa3017e23e411185e70ad22df45e942238bee08441968aa30ad22f4c5be830f17a908361118c5101ba088c106829102ea0a32148c8c511c602c421a88d9063210dc46b428d9136231447180b10fda1c7446c831911ae10ac46d84e105b50a2642f869310d10836101820c84fb25dc349894a841b0e241bb82090aa20bf411180bf070e00c46e3827d19b608340d0819d020e1c741c38377003e00c4144420d85fa02fc1c48377041215441118dc704fa336c1c3848715320832144c0b7090204ea13ec87311720a34446420d870e00c4082820d111a084c404422384be062c0cb420d841a202413e8852841b0a4413d8810832f097c0cb868f01ba237a0cbc0dd11de) (q (ReplayFast.packedGroup 6 0xc5470688131132183c35e85d70266233401984e91192140c4634133861e1b5c27580db04be02f4103831301320c547068813062204cc40f8b3e8267033c27580db04be02f4103831301320c547068813113218143078193033207e435e826f04d604cc10088268267033c27580db04be02f4103831301320c547068813113218143078193033207e4109880d02661fa412482f10e721b3c45c8315062219742ab855909f622a2099c19b0265084e27580db04be02f406786bd0626026418a8e0d1026371a0c9c0990dae13ac06d825f017a1af418983151c1a204c10388df127a252c46181f9032607c445189db011a070c137881d0152234c3f941c39672070c11741f184d61e4459c81c3967e1ce42c08d20832702f446f84eb0132009c1bf817501660634062881d19c602a44ef826b1145033e067809909d62efc2f1831301b6097c18a80bd1c1a204c103860d1862007c01881c3032613ac06d8cdd04bd070e04c84eb177e178c2ef831301b6097c18a80bd1c1a204c103860d18621a8400f80310172069c0e140cf813213ac5df85e30bbe0c4c06d825f062a02f47068813040e183461886a1003e009c01882e3042619cc0f880cf017208cc0e1ca51038508ce01380990c1a0b8c33981f1062613ac06d825f062a02f47068813070e00c44898d7302e5033e0678233033610ea119c4610279084e04c84eb177e178c2ef831301b6097c18a80bd1c1a204c103860d18621a8400f80310426064c00f80310336054442e4213803e00c405c81c314a2054410941c3904e20ac2878820826703ac09e40db817a026409980db0385081e05e80991c1a18da100c8ad0152276c3fe808d11a507f6458827f10d902ae0558dd10bda172444e41f985920b0c46a41f390da21cc42c883310b6092c06040c7804e0dfc18983870952031c12585ed0f821f2c367873f03f207cc53a889683e7092c164849103e6198448d855f10f507e653a887c83e712440608661108a157c41a41c387d6237c477869911d50706613882c826704cc15688de8343033c496419d891a033c06c419390e204f20c7c0010dae1efa0c0cc51105905ee05e88df013220b44a08bbf0d36000449e41698a0a13a4499410b81da1efa082c5f50bee20b206cc8db092223e205ec2030132036427582ff06061a9405e810b070e0dfc0188105103a245442f85e102d206240bb87f302f621020b4c31506262bf452a82790b86183c46141058132036435886d709d60bfc1818169020a042c05e881701b20bfc04c86a5070e0dfc0188195030a1f8c403817b8852128c6b985ae82d3063c082cafd14aa2c0c31b83e316120a1443440d98412097c0b480d9020a1a1c3408940820b2f2449e40d981b2007c013810482d313ac04c80d90bc22efc12f801f004e252c4bb869912fe041621a843100b50366275825f0216026448a80d9123a1a1c34c8923123e036e2eb8bbe81b302f401883870132081c1008dff020a042c18a8313102e22fc42c887b1322070c17e8a5d0c6a320205ec0db09d6036405e80990556042c48a847d0ca2064c18240db81b20264155810b0cee1ac435286af05f224f44a5891512820a8c2f081810156228c04687f3048a37442e587c10f861b3c5d6822101b61d0446140db8c1609cc0f981f910bd036606d80990556042c1bf80d90dae0e3c2cc86b1063205ea06cc4eb02d2068406d80d9017a042c04c86b10d4a18dc0ce8805032a0f8c54741a1813202f4275816903260aac182419385560e241c38377062a00b41bf823d05a20b54229816682d3036c04c82ab021605a417c82d702f7194423e892282d3036c05e80990556042c18286b10d4a1abc491897f08fa05a461840db840602f404c82ab004e0dfc06d82a308fa04e40bd86b10d5e1b5c0c981a10b6616fc3158bfd02d2234443688b104e6277a0b4c30f02d213c412641a18132036c23e82ab070e02f40c981670bc20b541c383150626009c1bf84eb0b8608fc41b817103fa01da0c9c099017a036c155847d027205ec35885e104060fdc329417b8bc206041c3829681b7042c06d825f0d0e082448e40db821603643f78195017a026435886d7123a0f8c58140d9817a0264155810b015202ac44e80d9124605ec33b86b10d5e1b5c48e891f07c637440c987c10d9e036a0bdc923070e0dfc018817b060a12a441d82d1030a124c0838bab117d03663528b8a815702ac06c419d855625dc35282328327195c1c3837f107612a40c284931771036e07e88bf08b2123424880cf122103662f08180817b02640ce81a102ea0aac085820901b624f448a87f310820a8c2f0847d030202f4451808d048a036437a87cb0382193c30681931295070633b86af1ba225020c9c10b122a097c340894108620a9a06dc2090132036c181825f0d0e1a0c1a0896c81b7042c04c80db04220a8c2f18bbf1245036e04c819d034205d408580db0cee1a9435788b903821b4c4bf40db81320aac08580db113a064c45c40db8132042c15580db046724744bb81938c1a29b206dc25f033a06840ba80990556042c1f1869903261bd40e0860d14da1fbc41d80bd048a036a0e0c923109e20142f08181017a0914629419382ea042c04c879303260d044bf41938556183416b8d3b14da123448f84c30bae118c3274181861e0c4c23e84148067) (ReplayFast.packedGroup 6 0x114464940758c4a0e6429f83690f3d01663158cc0806736ac65986d08063189451c402d8226206a001c0a70006028a014c5d9081e3662013c04f079e0d6419f402183ba071a00fc28102f1000605e80990052009c12f801f0d5a0004477401f8132007c013825f0c5a18e405e83150626383403b4001817a00a4013825f0066226c2e582470132007c316863911be118c1c3831506260dfc18880010d46170c47c85fb0bf220dc46d80d911ce2a9403a85ed06621f043e488d70d9e1e3c2198021098a10b445e818501fa20e2013c029017a19dc04c802d000200c44168315003e041418986350c1a2154188802680630164016c4eb01b500a600f80bd01320e1c1bb8029006209a4275802d090617845df882d02de02a202ccc27013100b601683150712007c05e8029020a0dfc1bb8099006213ac22980db04d219dc02c80a9105a08140fe885119b61a7446140a9805a0c541c4801f017a00a4082837f06ee026401882e709d6114c06d82690626175c54185c3171a183c1358c1301b901666e382b0806300a405e8105003e02641c48377062a0c4c016837f00620664275863501b6114c102888d10bd00c60188029017a041400f809907120ddc18a8313005a0dfc02c863501b6114c04c8c27167e19dc0588099017a20b4306885509b62fca02cc01f031e04c452f4031817a00c402c8001031e1b5c08581aa80b3026400f838706ee120c2f080bd00522efc0e080da8053007c04c83150626097c32086390c5a00cc2758bbf0b8600a423e803114c20e1c1bf88370bea17ec231805901560a040548a78815720ac40688311032092c2e584910f1902a645c8491113d01664518281103900c60c68199103900a600f842d04be02a40198099070e0dfc2fd823f047a17d42fb88370052228c48a894b124a25041218dd101821f0442081eb01fa066c461816d04d6083a014c25f0bee17ec0548033003e118c04c81990052092c05587c90f1e131426383e10062016447d403189220342014c38706fe20dc2fb85f5047a17ec018897f125a00a424880fd04c635a454840a9815201d603a8d848153026400f862d0c720c54189807789d6170a03ac0bd0166007c04c862d062a11f40d5818f14aa102a019c099003e18b431c8641062a0c4c10885c3142e00cc2068d8480670e1c1bb80a912dd008630582cd0cae008432f819d107100a645888d1048625fc1358d470e721b3c22c8021091a035c0d0884a803f00a400f800101322efc05e8315061e0c4410281ff184e13fc416825f0b3e166c274829113520c3c11485b712be253c442855f16ca2ddc5988231163d007e05e8099062a0c442ef85d7003e009e27f89e8803f02642f185d70b8a00cc0148199003e22c434e824b0bda07fc3e585dd10e9007e03a8027048600cc0cc80990bc6175c2ef8029040a07fc00f825f0d3a2fcc43681fd111e087c16280c2803f02642f1801f0bc200c405b85a9000202f431d813d0276219c0d440278132178400f80310bc601d405b80330332175c2e28029017a009c1bf81ab040a07fc03b80b90d3a097c2cf859b18b2374c3f340b9803e00c405b824303fa200448f882b012e1bcc08f4075806602642f185d70bbe1784014801f006201d405c8205017e097c34e8bf310da247c41581b5013a2b2a05fc029040a02642ef859b00b202fa03ac03303320264014807501fa0a8404c85e30bae17842d585c5017a0e1c18a831306fe0c4410281ff09fe336c13084a9105a08ec212825f018e07cc2cd81fd111901d604c85d70bbe00cc0148075118e234410281ff0d3a214c43b827f05d501d613582430b8a0b0c019819905d21cf419d8221011a02642eb85df0b5200a40008387062a0c4c018820500ea041c09d881304be1a745f9821f10d901d604c85d70b5202f418a8313018a066c09e88130482097c171882c806700a405e8099062a0c4446f8075006602cc0c6881d01fa02a446188a3184e13fc4a081331272177c0674133817a237c4a0817b13021e42019c0bd11be00a404c8167114608140ff885f11020b1401940dd817a237c121800101320c541898bbf12960b2406e85c30c1e230c13582e90e7a0cec0b481330382097a0b4c5470a8a217c10f893282cf00a400080bd0132178c5df81690b36059a0b4c029000202642f18bbf017a04cc0b3c18104bd04ce18a830f0622165c35684e909f62504612893281bb0c5418785f90bea041449c894104be166c0b440cf8a0a24ca03ac0bd0052009c1bf8075019e07fc06e40cf813202f446f8841058e060c0d381a90152228c019820510bd00ce1218315061e09fc174873d0676087c5428932805302f404c8387062a0c4c36b84eb01b6097c70682071026033c44c86050c1e00cc01488df127a252c461884103f207c40c188a3038609bc099881c805300c41c3809909d6036c12f80bd040e0c4c18a8e0d1026033c44c860f0066041c1bf84a900520f8c47588cd108e25dc2498b3d128e09ac41388ad0267059c05481a8805300c41c380990dae13ac06d825f017a081c18983151c1a204c06788990c1e00cc08381330052059c4038b0303062052099c0bd034e06a407481d08067026427580db04be02f410380cf0d7a175c09988eb062a0c3c01984e911ce140c4714133819e0c3c27580db04be02f410383130132))) (q (ReplayFast.packedGroup 6 0x2d22085c03709c20e540b7874b0e1a042c0518b2a82170e540b787470ed61d340338457021602c42b3807f0d9a06b459686bf166506fe0eb81ad016201fc36084d482d3012402f830916722b5408e8b5f162e2ca45a380b1006e086c0eb81ad09c201fc6ef81bc801f01241de805f061205a41a6800f0a862c445678b35006e0e5449887430e921d1c3608c1f0ed601fc0588b3b05462d0c3dc83fd19462cf2058c3ab037d003e0b4834d00ce165414d800f162602c458c812508ae042c2b38b1b1642163c25a89aa81630e5401c83fd19721d2460f847b16421ee40588b1a801f05a414d834d09d6165401b821b0586081c0eb8b2509c224c43a587490e1a1bac0dd800f0539081e10d82ab164a0ab40d6820685870f74125812508ae09fc4cf42ad94ca0ef41568b4905462d44158c86719b90ab6033812508ae042c2b38b4b0d7e2d42155c03709c20e5418f8c150e92003c0d686eb053b02941fc83fd124e2caa14dc34d15962b34568829783ae37aa0f5c4e1072a26520b4cb1716720a5c56a81eb1672086c01b804900be0c245948b47035a138460a83d5072619543838169037d07ae1a58b46837f049414d40658092017c184806505720aac1ca8349037e150c5888acf15ce00dc0f541bf853a2b1c57181bf15c90a760888acb159a01b60eb87ba80cb012402f830905560d3403680650a862c4459a8ae7006e0e540f5c081192a24c2032c34d00da01945748ae315ca07261ca81bf89c2086c0eb8dbc80cb0d340368595010201940ea81bf16262c3c1ca8039153e094458c83ab039632b45198b2109ae30d42c7831f11961d0c0858c070c062c6a0dfc0810092017c2ca8309043607ac5928395153e24c459587430756072c6038cad14662ccc30185df0b1e2cb463288ab02150196040834d037e2c4c5878039153e094458c80651636042c3ef8c330539019602483bd00be0c242258c050c0601940e48014837f0d34024805f061200dc10d81eb164a0e540df406d958e2b3c5658acd15a2138401d81d704a20e5418f874b0e861c646038e0500da03ca155c1fd16710a9e1cb862112560a8a152c5910c7e0c02151c4bb0b1e0f92150c1ad0d9907e603181ea81430d2405041eb806e06b412881d703d602040fc429d91820f8c465429b88ae31fa14bc1d7165107f60fe8aec852301fc3ae41fd80c20c2458b8ad516522aec01b808104a206b40eb81fc850b04545764281882e038213fc3ab18ca17a4321848884f3051414d4273810a0484667411f87f60ffc3ca4101823e11740808107027a11fc14e82ce84df12c45b3426b80ce117c07e4263990a1f82130c529081502d620880eb0169064e1d585910325097e556811f157d09761cb84af1c2109360f38b2a84970e541cb8b48849335dc3a84247821e11140c54077957e2af403b8ac4848b33c419240e58752039211fcabd047b102455b423b800e2b0a11ccb6d08122d3a0a5c1ef048230240a542338cd204d2117c0ed0ea50886331862b0d75087e1cc839716d5084e6048c448423001c5c4412f825e085c61b413780ae04da107c1df1ad9067627a819c840f086c01b87690e1206da0e3c1c70635031e28f81d9018d07f602481fc8403068411c41fd83d607e636483711b4107ce25e80ce83e300dc69241eb8222020403081ad04a21b1437d87da83a32a7c011830305fa2d0a0e3c7250a3e212424541a187a60682055c1150155070e0f181c189ea165c5fc41b585c6344a0d4c45d1925068622d852d01f9067632b813483370ce46db85608327149465f418f880612020c2cdad175102ee0758085024e02ea0c0c52b194905ee21080e082f3018468c416f869e32f2067c0cf160105b62ca816e82a709741c140cf82da05e41a680cf07620c242048b051612162c0038aaf00be2bec28f89f7160e2bec2048b0506be2c241cc8af90a9a374c0a980dd0976078c3ba8b0c82db113c0678179069a05b20bcc007155e0d3458584f70b0a2bec06dc04901b505b61af840914aa00fc1d4859518b6268460085e5080a13942e1816d02df077c3198d3c82db2b2457c8afd18ca04f45288e3682d301fc360416786be03ac00d80ba8003000453d40cd80020332099c0010ddd032e00080ca823f000466b410b8002137a082c001182103f6000839081bb147c4748879018d034610d899c819f033c57f8af904622bea067c0cf16122bfc06881df075619245198b0b000e2abc02483950c622be2068caff07b6321c57c8b05000e2abc024805f03be0e5452a8309089e00ec0688b0b0b2a149406e83e309c235c42c7874b0e861d24586870d0db21d3c60f85270c7e389419a88b503c607bc1208c85082e15bc6c08afb0cca04fc0d68b0701c21b040dd844315920254048847481bb034458585250b2a001c5578395076235c43a187470e9e1dac19b882907ca13d458384bb07a633fc58640db83ce148c1dd40d993d61d0a06bc1d7189903460038aaf00920e5431840cf95f62be457e81d715fe0e5467c40c78732162c1f840c598461d3c63d8dc5066d02ce28f81d70165019603287d281871dec05e40c187fa11d205fca0b0db502f622184af08ed02e60098d4281671c3c1ea40038dd2000a058c443095e0a22055c523088a094403283a68153077457e40a7863a2c12051c1d707a902661cb8b0480ef) (q (ReplayFast.packedGroup 6 0x24fa011c00116a6165429280231112003c0008b45162a2c9c59b839500570d3c036402380022d4c00780010b2a092c55c8b4516aa2c5459383b7069e00ec0b787470ed60a8c5ae85550046077c293812d01c608d40614023962a06b459b81d71a2d003e02b8595000214940078d7f1976008a00bc3b3076e2e4a007c3cf14d2008a000c00700562aec007802b162e000449a81ad0a4a165444489df03ae005c5a38b03007a052c1b283670836125c576814104a2368c07b403d801e00ac00085950a4a22244ef8b17126a075c00b8b4706961384581803b077a06b41d58c5903fa086c1ea8457020a3054383870d16c20d941b38761018a1d2c0a28657064212741fc84b9091d00ae007832f019e01ec00085250b2a222449a89df1562075c0d6834d002e07ac55b4017881200060858abb0122003c0858595162e14940b48b470caa0d2c6b887430db21d3c19b84f5126a000401e8b03002e0dd41bc857303c6360409f81411c562bb200bc00f137a2c0c5a3803b06120d2c32a8d710e86012402f81ad0d8201fc27581df0b2a0cbc29283b90a9e28cc5b3864509de005c01587cd009a04040418b6082031b6402f8145058207146c04017835a0d2c32a8d168003003c048810b162e05a45a3803b06120d2c32a8d710e86012402f832f0e9e0cdc27a8935035a1b0403f8335082e1d2460f86d909d616542928c5901022c0c4de8a7115da15b45b083d30ae61f840f18d81027e040467581b10106005c000416989d6077c2ca8525075205b42a78a7119e2058e01f835f080a2682085c0910216003c19780cf00f614bc02583b10a4a16540ef824b069a2adc4de8ab1149235c425e87430e8e1d843b582a3158a149c31f8e25116a32142b78d0d0cae199455f86290886127424c8c59027e0a02085c00f065e033c03d83b1061214941d489bd069a16540ef83b9072e12f45198ac5126a186415180630ed2042c08c815598de3162085c77b072e282c05e844504bd0246048810b162e2d1c0078655167224d40a5c34b00d902461d48c6f001e042c59c89bd001e316458b8abb00920ef4581859507520cbc292893503fa0244082870716c21b643b081450966110c037849d03c6195c0728133990a04d2085c10b001e0cbc067807b13be2ac4125834d156e01b4237410b875231bc007832f019e277c4de811b069a01ec5588c59027a019410d835f1335038e0f782f70415034e39386be80f30ff401c8288801f003c03c83d70a4a16542758d7f1789030e17e81df0a4e18fc5ea80a197be0e2a017c147191d003e00780e7005e0284719832f018633a45a340c381862ce2066c0e7007a09ca061ca8b162e2ca45a384e103ae06b432a8994805f003c0738e3301420d340178ab7156a2ac414b8ab2805f003c54585250b2a0cbc00780a109d600bc05f808387a635fc0418240817f05540bd408387a607bc069402f84960d340178b4b167a2c6c0368b2c805f092c1a680e7007a16542928273021602fc071837506fa030c0848ccf005e020c6bf80e7007a165410b81a3026606d412040c38a4a0cbc2ca8163069a030c0ea82cf0c3202f43bc874f066e13d447840c387620d342578443019a1654292814b0186186416781f70ae6344c27a8657066e1d543c2849d028e1384574416397aa098c3388a9281c70d34125810b01ce165429280e3195a152c0ea82030c32052c08481aa8297110c257834d0762033405e80c30ef2307c3a7876d066e140c1f240e3865e0d34125810b088612bc1d8859509ae2f546428c7d1466075410181f7026a19c417181a30212030c066cb11054e2c82061c34d0186110c25783b10d7e0a9c3b485b91669030e5a884f3166502fe073803d0b2a0cbc29283030aaa3374084813f1c1a02fc1ba837d01c603340f181f71b020b3c36d86190185033629285731a260f2c33380cd17ed038e106813301c5042e59d8b2b163201b45a440bf827e0ec42ca832f0a4a12bc22180bf01c6152c30c80bd0ef21d3c3b08337033a1272071c20d190a038a05fc05f0612078c0fb80bf1b01038e2b98135070a199c066824081a713443f0400f801e0286275832f01da0d7c51e8022812306b40eb821b006e06da011c03f075216541af80e5026e0c9c64284e50045010e021822e8047008c6524065875231942f484e713a5008e0f78232801f13ac2ca8525001e019444482fd041e2aec1a68a4915562adc55e8023155a048c0a54065801e2aec1a68ab115562adc55a81c91565003e27585950a4a003c44481df05fa083c0f181ef00ca048c0a585a90b6a1c0c6bf406580ca277432a8a97069202440508ae302262c62032c06504960d3404880d315c62c4c0118b1881a7092c02483bd00be0c240508ae9164a2d2404081f1180a1da45a582a3054a2d42050c0370092017c184816f0e861d3436c874f1b020cd409f84170142058c572804d01c60a4406940a1806e0c24050808105422caa048c04900be0c245658acd149a2b4401d8d71035a2f0c3a186d90e9e1b046c0833500fe04fc20b821280cb2b545768b4716be0d2c011400f8092017c1848065001e05a4085854316222b3c59a803709c20e540b7874b0e861c3436080910375042e0078169021213ac14d811d0216296458c84571b3a1f74120410b869a012402f8309006e086c0858b25037e) (ReplayFast.packedGroup 6 0x12d4000858f0122196405e4091830a02442c38659096a000405ec677023d02462c78051012212d40c780bd0a92039205ec4b50b1e02440c782030cee0004028858f075204343b280bd01fa001c060410d8cee12d4086418f800207a44ec40c199760f62048c4b50002077c2c780c10cb20242060c0c1030b00040a5cb0b00f608ea083c3ab0c92077c4448345031d01460288b6100a2041c0078051160d041e03d8007157d01460038001030a07f4028800f020e2ce45b2865905ce0eac33b8583039607c40a28aba820f001c33b800102de19641d581df13aa160c323814b02d62722028c20703fa06140838b3903922d7c0b78307023618840288b28840f06145a3410783fa12e40c2800103be081c048865916c9024633b8091145a0b946448a73020d081e0c2858302dd07f60078185160503f6308866d0c2603f20fbcab700f62bfa0f8c9c9187228320c2c00f0002061400384b50cee266432c811e830b003c00080070b0e266208fca2d080e32240e28106801f001c00740a58076086c040811f014905be0008b64819b148c0f3818501ad0246516840713fd003e00780cd1852024400780cd07562ce458b8ad504362d840008b650cb22d1c33b81cb09c2160c51a8ccd13f10246000800f03ee07c401d83951c9e0eac33b80c3039602445b9858f069e13840b7874b0e861d1c365874f0ed627bc1f28b5706b22884341851683e32d2c5a784b50b0e2d2c5a7865903e107de0078b1b096a000458f86590b0e07c61d58677145a072e308866d19121502066c3ab0c9204c40ef8345090d003e0078b47060e2d840008b6516be110c55d8b17039203040f8400f8002003c5b98b4b16362da401d81ca801f0724103800f03ee2c62007c0c1040e00040e481fd096a07dc7278b11069e22bc0078acb019a2b8a103c0010cee07240fe86590b0e2c4c5a48ab70886030459a8621040e174c1718c891b961cea103cb3512ea07ac59241fd969e2c7c0fbc03b01a70d3c069816e83970d3c0b7872703d9030633b800105fa083c6e581cb018107c659c81eb165107be68088a483d70f0c0d6852303ce075c3cd41cb909a00040f581ca821b00040e2810c83d70ea40ef82fd059e2754273880f0179072e00081df05fa0b3c5ea866d118a02f2060c2bd0182072c34e868b1475072e06082bd141a1a0c50441c98caa092c5a341c5852a19b20dfc397054506ee1cb87d0836f166c11041b580c607c205cc39f017100b601c802c832701840c9416f872a05ba06ec1d901b9005e1d8801680530d7c014419f833e11c20d8c40d090900c61cf8030833b0e7c23c4193860e0aa20bdc05f0cdd05b62658daa82d30f0c3c4415d802e2fa41e08b9082272d54569811315d5032e0658424829f0d6416d414b84f22e045c241278c66096c15b4115879e0cf46ca410d945a28ac33f89fe81430bf415b82dd0c2a0bf4050410b84ea2ce207dc0fb1671041e46e8107145e1a6c50141078d2a1a4c3468a00819317ec06440f381e62ce2080c2e305be15d207dcb5f023a2b52079c28516bd03165af826f16c1030615e8c2f14521a144ff40bd8d7208dc359826d0d1a284202acbb700aa1f1a053c4e100b1026608c805880f3047403c406d872e02f2004c0fb001201ba015c11d1c5d003e2228115054d000600380010f3200ac58b80c10ee6003c000802b018201b404c8b39042a13845768b61126a06b408681d70dfe1c340ae80a6818300ac0008b5f0f3200ac0008099162e01b40608119014d03062708b61088612cc02c80a788322b5204cc02b0002013c0628b4680b30e6c02c406d801e2c0c015c09900da00040158215001e2ab43cc8ab1072a0d3c6b88743180e2abc18b8abf0186072c0ef8ab5021a2aca04cc06d047a00aa036c0010f3201b4000802b042a003c0b5807b072a0c5c5708af9160e00ec270834f04f205bc3a587430e8e1dcc3868719180e1dac57e86bf161a072c0c9863d03aa2f5457d8265035a09444db81bd051e03ca036c07b020100ae0008799001e0004015806d155e2af455f834f0c52106462c406d8056041c55b402b80f600043cc800f160a003c57c81010056041c007803b01320d3c270816f160e029c0ef874b0e921d1c221870d183e1dac35f8b0d05fe149c712863f17aa07bc49a81ad037601b410c8109056e0304133812718b1041e08380008057003c57c800f0202026449a802b13bd0406000800f0201041e02780c48203013c57f80c587521d5a041c3af162900f603d8ab88003003c0008b531572008e03d80ce801f008c00784eb0189003e011804f06b21f1c21183cf067a00f400740598faa1df4060403d89d616540ef8100801f008c01e800f1672013c1ac87c7083a108c1e7833d06ba03b4292859509d615dc00d80590106090468682f7029e344c0d182dd0212041c2208b47162e2d7c5b38ad509c218841fe8a8c8203038c12040c586b2013c3e3841d06ba108c02c83cf067a0eac29285951176090468682f705c224fa061cab1156e2afc5628091807613841ca834f10d61afa041c3cf1afe013c076835917da1f1c09d84230482343417b857505c6068a036cd710e961c34270803b1a2e06ec0ea8219057d01661e7833d0b220bec02c82da807b008c1e785250b2a35fc297804b009e0d643e384231a1a09042ba82f705c6)))) (q (q (ReplayFast.packedGroup 6 0x1c00b822f009a000410f8115005e02a208ac01d06be03b400d811f162a2c9c0058ad2805f017c2c584af06120d3417683e50a3e1da43de8acd0df209640178ae482272c6c596800b15b1038e58c8b2b00162b5a054c113156101d644980cf023618940f9803d00f60d340ed8074803b007400383db002600044c6801d0812001c449801300460f6c000821f0c4a038c3cc835d004e12dc20b83790152271c26e8935083202cc62c40e3819e07cc065c07b15722ac41408ab28153162c18e862515f22c1c05484dd00621e743d18ae10ec2307c10a806d027e04243e78a5081532be40548a3680532ac403d8af8803b00fc4ac801307b6015c000803f03c203b41af822f1176056c00e804d01c600a406540e382b603b4003859719ba038c51e886702e5044e13a8ab28027102400940dd96862ccc0298ade8107020c58a8ad3166e2c9c06a8037043606b4224871481ab037455c40ab81aa313a029c0ab01ad004e003801316da004c0298abc81570f7c0514053802604545aa823d09ee0d3406d8b2a80470f6c4de401380262b0c02981150026008c0a58b5b163e2d045408049061214bc02583a907b62cc41af8c5b01ca058c11d815b15ba0f640fc826b15e9008e0298023002614bc0258a8100870d7c62d811280472664009c11500a6008c021801315720c240ba83b5072e01f455a824b15622acc37184f7069a018c29181d701561c1422382ed155a079455f829902a20524555806504360d7c4da40138046014c021811502a6049c1da852f00960e5c18b83db14d20a240098c9915d60d1c13e815b07b1054e3b3874f13de1da438980dd966e2c5406b8b268087008c029852f00960ea406e804318de2a1c0894043822a014c01180dd02a6023402182fd0a5e012c1d48585069a07b4414817902aa27b45ca41558772149c31f815482f3048c49d41558a52095a021c11500a6008c06e804302a70ea40a98c6f16fd054e544852f00960234089c1df05fa03940608113026d037601180dd024f161414640dd8046014c1d4811514d203746378ad281bb161418b852f00960a240ef82fd076a0ea41cb803f011a03741f283471802189c0608113846a049a06ec585076a14bc02587690ede1ecc0898b270a46079c2b2865701b9044e37c808d15d6044c040860306be0a12011c05302a6008c08a80cf07b62ae427b834d02aa1f5c62c4155956a046c18b808d027a294c0728da7134d008e08a802282a7045402980cf00f607cc1258ab909ee0d34184839719321da43bd83a907b6054c1b88155007e0c5c08c81bb14a6317a0a9c39719321dbc3d9876914920ed4297804b0ac205e432b8aad01bb030413e863302a5014e06e8b7701ba045413980cf00a604540678b1f022a2d6c02b8b410c4a07742c5834d09ba14ec255876f105227b45b9405395862d6c58f8a8101da0d7c09b801b04b2047c57a8add00a62cc206ec11504e6033c06e8ac1076a0e5c5ac822100ae12bc4f68b7081bb045413980cf01ba2ae418485810a36015c08a84f7069a0d7c0ad8501157e241417640dd81ba045413980cf0b020a361da8057072e13dc110834d01b612bc4f68b2c81bb045406e4289895e2d5c52d828582b62d5a06ecb15164e079c06e427382ea09cc0a54281876209d61a6828c84e705d408a83db12fa24d403d8ab9076a12f41a6828d156104561aa8c97038e145441e8114838f013c1aa875e826316941ca830709b6162c0e340ad8262077c324838b06de02b4271426f80be146c3f58d6e84db130470742518dbe2ef2004c2510011018628d8d07083d002622583b300c2148c0f387d30dc21c04004426183ba362a0e7c59b0c7a073c2a883450d6a1204266826084c72ccc56f826315ed099e5908231166509966828b3084c7148c654425f862e29241ca8ab1018635c42708303020e1d2c61b8ab50e1a2aac0518ab28417075c70f41978b2e0c0c0cb80e304162e1c686419d81a62dea0bfc19d16ad02be128817f015d004e58a8b2700262cda0fac2d303e9096e5788ae500c60bb2119c03709ba0aca0e6c5230465041e2cd8106837306e40e6824f155a040e0a8810282e317ec0b8425783be0bfc712823505b20ada125c585158509162c28d30847b16145b64047996a011c31f82ba846f18fc11b423b875214a46538244846f166c35d423383ce2ea2110c58513de0d3468d400380061c5210ac3b3095e126a0edc1db1565004e222852300c607340eb871900261cba05cc1db017101d62c580748323089c4f840098896051c00440438ece1d3c0218190842718cc2a840298052203a03ac39900ea0da41b8892b07c9080e1d8834d040508361db83b3157d081e1db8ab8840713742c6861d1bb606fa0fec39d1b261f520f8c1510246069a0e5c0fd07b106762578c98831f0d2c65c8c9f1b6104a63708d8081bf04a406f4167825a059a073c0e7025a35720c2c0e9025a06aa0b8c5f9068505be01c81110102361c37b860281bf1f3c41280df02e1029e08c80a6819710fc21e83f50195053e65987fe823f04b43f8411586ea095a086c39f16bd042e15a810a818b00fc12b832b06ea23943ff40bd87fa067465c409186b219040a782f5022901460288409012219dc062810d0cb200042c180bc821b02440b740fd87521cac41e86f08183058c67880e48123) (q (ReplayFast.packedGroup 6 0x1241ca801d0c622b2a00ec0130a5e012c0ad8347072a01a41ed8013000200146d882490039011600983db00d20004614804501062d6a022c0131852008c1ca852f00960f6c0ad8347000200f458f8add168213846b8874b0e1a028c598403d8092004c01183950a5e012c0ad83470c6200c627b80db161d008e009852f009600141ed815b068e00045a78b45003313dc06d8b248027006400980070e65006600c8023000e0e540098b0915822c7470583b716d60d3c6b887470ed606fc5bc8cdd0aaa039c09f812315b6331c579401980262cfc1ed8023000e0e540028b0915822c7407683b709da16dc1a78d7100321d0c3b0803d0af616142c78b7716f20c0c66e8031027e2dac1d6820116e212bc221898913fa01e424e82c911a500f60098b1d00460d3c1ca8d710e8e1dac3a1874f0db2001c56083b700622dac0df882916f22dc466e8799027e2d646c08db1066e078c0e08b768063004c58e8023069e0e546b8874b0e1a16dc59f8a8b15b6028c5974029872a18ba011c013000a2d32010c597185a13f435e4017889609ba009c58b002e0d3c0098017000e16dc0108023041a0e640148c1b0e961d1c255876b0a7a20a4595402996322ac4221805f11c2147c58740218b16005c003802107b600a41188934804300c400b85b7000a13b40038013069e2a2c70580ed000a0f6c010881f16222ad45678359183606444c38743012e023c60389a50c060494573402195160e6401e80210c3e29fc1308769159616946a5403d951605d40028ab1148e290c061807d155600ec60d81dd04c2155437287491202186c08481250dd614740528aac80432a2c01e803b03ba24041b88c1b0e86301c130802104ce2a2c705855519ba0424092813f044e01145638add01ee165c6be4045843605bc4fa859715e900f65658b2102de15540928ae28063005c0098023963608c4596401789d6001400984ed077e00f4009800516962d245898007156e162c532802301da005c17e80450062048c43381a2808b001458980e708322d445a28229040500c60028ae9028e03b45a484af07662b444ee8c8f07a2020437e841712aa1db41fc8829068e10e200bc005169212bc2348b35002e00c43d18ae9183e01b412e811d07f21fd4568403d800a0efc2c580051626001c0118a8b1c162b4459a821b007a089c4f9403d800a2c4c00380231c162cd40ee8a8b15a2086c55b805f16960ecc1cc83e1096a06445a883590aaa2d14092830915d2112c1138061007a27d200bc469002e2cd201ec597169d005e0ee853a8027001c00b83db008a004c4de8799019e07cc054803d06920e641ed858b07ca1da409889348027004c2758017000a0bf40768015830a24fc6ec8d6a8027001c00b83db002626f43cc807480271e6400a804507b6005c0028013103e0b2c275800503c216dc27681970ca2278451284bb154d02a61d88206802705d400940158f32001c02284eb002e00141ed815b068e207c05482cb000e0052054cabd16da2d542b58b2a802b162c13084db017a005458f829909b60c1c1cc8e130f3a1e844ae874715c60f9c575401595ba008400a4045802e001c0118799000a2994022807715a20bf40038ab7076e017c5a48399168a0c24592851f127e07c409f815715d101de275800a808b00145a48b35008a2d3c52b83d3000e001455b83b709d6056c1a3858b164a02e42008ae90f3a359c3a789ce808b00145a48799000e001455b83b700be13ac1cc8b450d56056c1a3878b0442111425d8ae916a200be0a88cdc802f011400b8799005e001c23180cf138e033c003848d00f600f41d8834907ce1d0c3a3874f0ed601dc1cc826c80ef2aa403b841715660ccc0e18c1c808b005c0a580170f32001c011834f0b6e16041cc80cf138e00f401d842e805f001c011c00503ed005e3cc817508c6004e2c580cf0026005c58c8017000a2d241188b2a802f00142768023002e382c011800507b6207c0178ce90462362c30c861f07e62cca017c00507b6207c01184dd08a20f4c41b812f07322d14568834d043606440178b510c3e02cc592402f8606293a011c00507b611441e98837025e05645658b1315622c5401c8ce91b0e1d2c3a18719180e1d3c19a84171776359c09f8ae31c16207c0888363161d004e0678159000a0e640098a8b003b008c58c4013800a033c0ac8399003a004c011cb4916da2af46d28b54802700145e38bcd04222f2c0098b98803b033c275815b019e056400a8005002e0d1c0118037003a29947108a80803b033c0028159002a13741ed8e0b103e005c1a38023043635ac00e402395a22b7401d8e20803b001427683db19ba168411389f4802f00141ed81dd1c16207a00ac00516262c7c5588b151596004e01c80d91b0d002e17e8d6b0e6d00161ed800700260004002800b009e08bc4c6400b87b6004c0008007003a0014560805f14fa10245b5835f00ae2d6439983090092033c076815b026e006c58e8b7104b2047c2218af3165e2b6c0228081028e03d40d680370029001601180170f32001c0058abf15622acc031851f0f4e031c00283288017005c003804f045e0f6c03d893508322b240058af88047005c027822f07b610244de40178812005c01181f3019e001c065401788120074009835f01da006c08f80e307b6015c0ad8113095e) (ReplayFast.packedGroup 6 0x360419a833703c6105c27a80f5026a15ec2cb804b0972127410484ed0a2e1a144dd40f58782195c6e184b9032a066421d804b0d522612018c0cb006103ce3ce80e681e319942cb83d31a1a15d2018c03101920062018c0c90061038650a8c431431026608c83fd0faa02643a48443183e25445ba40c98b32233a04ec2ef159102461a589be81170f24078408980be11140a0808a806301b4018839d00ab007467480e100b100c601883570b320fba018c01909da0152016c02d00610156036802f073a136c183803900aa1e6400e803500b200f428f8089140e1c1a02ac799006a136c00e805903b20154705809080ab0f041ce83070a3e01540318d0900c1015626d8069003a018c0ec814500aa024603d822703c2086c4e84055835a076422b8039073a009c211841d06ba1e641ac83cf009e03242e086350256121c1bd80550122012c2c4853d0f421c2c3a381bd013a0c8a048c597012101561e789af131e01541718a13020226c44d185970cfe012a076c3bd0171039e30e85890a71038e03689cd060e122c02c40e183b21eea06fc7d912a10376127884281b3043c03040d588c60014036402d828200b2069c1df0425033e22e8d2917e1007e121801e80130d2c0044051891a0142065cd630001031e60680008187164c0004073878601ca00fc2c7003d02fe1cf817a817b1f640d740b3873618c2035c05f0102323c03581b2806309e4018402d828a00b2058c45701bd00ee270803b09ee0e7410e40a383ae028a054c3c30afa076403940a5827e05040524003822e086c00180d6814b1f1403040a3835a05a2002c00502190286002810a812f0014079408f800a03ea041c005152d01f6002849680f7001459c4079800a29aa03bc00516c901d60028a6e80db00145b14063800a2c0a030c00515d901660028b28809700145b34045800a0d4201ec00516bd00d60028b60806300145dc402f800a2b52016c005175d00a60028b52803b001458b4019800a2d1a00ac00514e1004e0028aba8013136c1ce8412800b001c002800907b6004c0008ac2800b001c0028009069e0f6c00980010496005455e8395156200642708d71157e1d2c3cc86cb04462ae200ac007000a00540048ab30a46018c0ba834f14920e5418383b5002614bc0258ab109c235c43a587430e8e1c34363876b088232642608ac5020e390444980a3155500560048005155e2acc0048e0b156a0d3c1ca80130a5e012c558825f1ae21c440dc4005800e00240028ab6801301ec004400f8842057c07040098012003c1ed801300021614585400f8af60f6c0098001001e0e5400a8245060615547068109005e08f42c28b1f16e62cc42708443095e0d3c0d6805915ba039c0f48d16802b004c1ed800f072a00043cc8ce90b0a2c7c5408b310b1e06b45bd8d17036e33740f4815100ee149c31f8256801f0f6c0098001000a16145a74009802a00240028af915fe2c1c0078b0500330e541a78030801f2c1c00983ab000a2bfc1ca803b07b60004585852f00960d3c0698aa9039e2bec0ea8b8280130edc034800507b60064027800903920d6420c895902e200d4007801d005200b401e830707b600140e4834f1ae2034c3a18b6f187a2cca01ec3db002600040ce402d87b603b4009852f009600042cd8cdd0aaa07d4433820f027500a658c8acb069e12bc014401d87b600641ac80ed001e0c1c02781710832004c004852f009600045b48b7316362cb456c834f005a148c45781d104b62dd44338e02801f00141ed80190832002400983b700be01a40008b1316922d3c5a584af164a148c0f3801d16a2003c32c80cd040a07fc0f78b35112a19b464480a10b5608b200ec0ed07b6004c000859b03ea279a004c013000a0f6c0008009169e2c7c5b98a81072a00ec069802f16f5002600c804f00260edc00e8307072a03b41ac84191c1605c400d80b1001200b40178045069e00f2022c013000a0f6c00784e101b900f61ac804f02e2106407680130a5e012c51f8209084624fc0d58241027e042417182630cb212d450d402f800a0f6c009852f0096000401e402d872a2cb459e834f0059002658d8b0f16220024571401d8032004c07683590832382c00d80b1003900661ed8005002600640e48001005e2d3c58f8b6d16e6302c018cc83105100be1ed8005003207240188ce9005e01145aa8d710e4e05fa022c3db000a07246d2402f87b600140e483b7162a2c640178b1a80630f6c00281c9076e2d145a48b4b005f12bc110401980320e54009800507b614bc0258001005e00ec0188b731502034c5bd803d8b36094c1818cdd14ce3912018c02f00320e540348e0b15163694041402f87b600640098ce900022c540188b1e803300145a2800500260f6c0008b4f069a006200ac799002900b60f3820a80471384029401d87b6004c0008005169e2c4c59a8b2515a203e457482b903ae079c0d6821b1c0a135200ac0cf00260014297804b01da007417e8e0b00290076009852f00960f6c0ad834700d200040118395003a2c545ad8d710e961c6406a401d808a008c1ca80130a5e012c1ed815b068e03b41db8001003a02fc01e8b1f16da2a046b887470ed606fc5bd83031ab6090200ec04500460e54009852f00960f6c0ad8347076e000400e8b6d15ba2d04014802d09762bd40178b7a803b))) (q (q (ReplayFast.packedGroup 6 0x440318005006a006c015806d096605142218001007e106407e802f003a029c00c402b800a00d400d801100c600ac32d839f096601e403a800100860c1c184830d061600dc00c80290db60d7c032877b11fa00bc02281190eb20e3431187b68087001401a8443003602fc00d871b00b20fa400e403f80ae00a201bc035028a0f0c00083070612003400c802900de00fc1af804f0abe016c49b8cb3038d00ae00d851b073e001401a84b3028a110c00a85c10786017c24e878301fe1d6c0148307107e2524027835900320b8c01f8d508023004400e401f83ce0162008c06100b2001401a844300360f0c000805f03ce148c0d6801100f6048c015803703aa076400f806d05fa011c11b804b0cb2160c0e687ab0f5e1c4c3ad878503a622dc026824f027e01743a240378a46079c1e1879b001a00da00fc219035a006c29181e7000a00d422183c30002017c0ea81d900da0bf41c580470142186431f824f0096074c32c84b10e2e1c6460f87850e5e11cc43f804d11ee175400f4037824605a409f82fd034d00ae23181c901aa004403d80150b82010a008c01b0a46001401a83c308c6017c13480d70e3602c400c8781005e023c02984d70022039406a4011843600dc00d80d70e2e307c38a86e9001606b40028035088607ac015800d0022012c0b4809f027e02aa035c4db1c25006e0008076800b006c000846300be018c2e08077002a0f0c038808d0232024c00c879906be00fc01483090092025c04a806d0752268406080e5003a329c22d8da7006e13dc00280d30af601640f3852300e606b42b187ab0f6a1b9c37c87130d861b8403581d300fe360406e8060812b1e640148001012a01da002c13d0009025e049801906be00fc1fc8799000201dc4d0806d0052025600e80a900b101c6017807100da1f5c00c8093800201dc3cc8029009202cc00e405780ae0162038c07100321e64208822b000201dc01484f700920c24208851b073e0f0c02f84d71b4e03ac1af8439082e0ce43a8872501fe384c1438467144501c600080770f3200a41e1805f19d201c2045c7990051006e177801b000201dc0458061053200bc213818f0051022e177801b0f3233a402c844501de000403b83c307360c1c231805f03ce148c0c98731005e1c6c0748e3300f6025c0574089869601c654a80710ea102160fc80588037006c042408787860944037408585de0062033c45d1c56033a032cc6f06ea10440a7822a80af079c09483a680ab0d842068df707de0e046138a40809b110c3fd40418c9206c2018c4b9028500b628d808a804f0d842524021815a01ea005c1d700390016017807b003a019406840018016061c000800500d9006e02b89ec800b006c005805713da002c00d8cbb00360014005802d00aa008401e806102ce01ec05c8058800b0154010802d000a00bc03080350052020c0a38309018632a2010c01b004e0f4c0a8845d095a008409b800a804f006c0058027197600a2013c00100da009c005801b00ae00d400a82b10016006c3c0802f0096016430e84b108860e7c02483bd0612017c28f8d051a561de41b6809301361e9400e40278016006c138803c804311743d4401b80160084013801b00c5009e1d0835b0b32275a00dc0270082118c0108061003604e40058799005200c40178411016a2f84115401b804e018400a80410016015c01083d3007e1e641af8029006200bc208808701d60534115801b009a321405b8241044a3434335857880630ef4184800101aa01b40618088804f002c01f803108220214013403180421e64020800b005e00a40248057002a019c1bd80310096000403685890c3a046406a80590a3e02541fc89510efe12ac29c84dd00390256000806d00b2147c02b801500ce0dec018804b0b121e6401483090232035411584d701ce1e843d1870b183e02544a84031806206a2033c35f007e019c08283270342060204ac01d006e06b4119809503b206f2020c00b081200f2010c00b030e008402a803500c600f402080d9000201b400283c108320322020c08500161044020802781d608ac05d8be1016d008606580270846105c1e7800b0ffe17041ae804f06a60cf402a8001005e018c01a806d007a04641e08145088600144e287830ef6062c670804b07f207ec0628020819700bc0318055007a0464000806d000a00d401680c980b212cc221814500520c24000806d0016341424587790db61e0c0c58ce11b02127402583f903c6195c2cb813304550156204800a80631084078402d80d20ef40ae400b805a0bbc018802d00aa0054000806d00b204bc01e829900c200542758799001600a4076807a80ab00641838001005a00c401a89cd00da0f0402a80610896032403d8a8b012e0dcc02c40c9806a00c4016812d000201b44e683070aaa382c025803d09b6022c061c51f00b1015600a8031005a04840748217035500b60648019005a0f4c02a800101860e941f64055805a03244e6806d0f320152058c307073630aa016c0cb019200b4183803100d2273401a806d00c600f41e081450966110c20c802919d2136c07186db0ea21e0c6c08337093a078c27a8657026a165c025808b0a3e24d2045ca0701e500b60458031081a01a4058802d02d600d4036806300c203ac20c83c1089600a467484db01c61b6c3a887830f2e) (ReplayFast.packedGroup 6 0x3c0028009001600042d18b56800300240058005000210245a540018012002c00080030696006a005c2f300090006002800100122dcc1798076800b00040028b6d000a00f40048b69119e1e64269857b16aa00445a4400980160f040018001000a005c2b8801516da2d240138b6f083215f432c800916a9005600a801780160f040018001000a017c03b803d0a36106c545840900c2018c00c816108960c1c3ad80250f061e7412a804b1b1201ec03e82af184209ec035401580aa002e005800f80b20074001800100ee079c002803d11d20764611879d0812308400c400b80060004002800b16da146c1e082ef004e2c145b78145097215fc32c800f16aa36ac1e284f5082e127a007c00b000a000c0008b6d004e2dbc1778b050cb215fc0a28049049a021a004c51b0011002e013800b07460f042468001000a0bbc204801504722d4457f8659028a00c425c8ae9002e003c4c98b3518720daa00ac8cf0af6168c1b082ef07460f04246800300020c1c1ce8039002a2c2c5bd8b5b028a12e426d834b137e0c7c4c9874314362cc43a78d05092a0cd200ac0390782000c28d801f0cb20054580800989ee00242b040158072007c001851b073a0c1c1e08d090029007e001839d16ba012444184db0696342a00ac145091a000432c84b9002a003c00b8c391326286c50282e706962cda00bc4b9091a14642038c89038a26e42dd869113810056034816b01222baa007c4b90cb20514246800100d204ac7048c890a3226b40c4818d1316067c502400b8782000c000800f002a00bc56e83a3003e2b44183839d0016008456f82e70972005c5678ac71c122b3430c897915950086013802e803f102400ac00515ad003e007802f0412233a007c02f000a2b5c04e802706c210242d18adf15a22b4c25c834b13f5002e04e802e8007002c001800516d60e8c0078d5f16b1003e005800516d6000c1d18d2d06c20bbc204802716e22d3458484ed0bd62de41a584b91429002e71c8003801e01b4002803d0756000403b800300c60054025800b027e20bc017801f006a051c32c805100c2115c092886104e2191c13f8c890a8a006403d84e10899007e005813f002a001401e800300c60eac000801f024a2184668810319ee37fc25384290349007e005813f000a00f41e680290612000c031882f005e2ed403d801f010a0182005c015000a00f40018063000201dc0058bb500f6007c0518058803f012404540158006018c00a800100ee1704002803d0c7a09dc08380591c02135c03d8053005d002e01a804b00b2001401e800300c601442bd800100ee0334010400380b2000c0308141003e00a40248309000201dc1e18005007a06b429181e71806360400586db00f6010401780810369000e002803d0c8e007c0148049000201dc1e18005007a0eac03d8059035a148c0f380d703ae1c5c6018735014a0514017803502ee05f40c1821b052636fc001401f803e01ec02c800100ee001401e840908320064011802e803f001401e80150b82041c025801f00c200dc0008077078600c43cc8034803f0014323803c80232cac27b834b01b5003e00e8e391639003605e8950800b001400082ef001a0e7c00f804300560c1c26d8027008a003c5808b0d0f3200b4583400f801a000400282ef003e010c01584db004e01142be851b078613ac183839f00be011c5348b5d0c3a00b400881fd16ae2bac56983c7001e00fa023c001000a0bbc006801f008600ac26d8027008a0c1c1cf87990832011c56c802d15bd011e0068001000a0bbc00f80430056136c01380450afa146c1e18307073e017c3ea81fd01320a0c3a1404596162d6c5bd8799083212fc04c8adc8087007c000800500662d6c1e182ef16020e840068361004e34b45ae8b57028a010a015c01f001a00141778001168a2d3c57f8799078a0f0c5a584170966051424d8783004e1c945a883bf035d007e022801f001a00140138b51077e011400f805f001a00ac28d8309000a0bbc57f83bd00222ba427b857d00920e7c01681af16961e741e3874f0ec611740cd404580560ef4006805f011100ae00f800d000a0bbc1b0800108c62d3c58584db0696009c4678b7b097e1874070401f877a0c24006839f000a0bbc0008571065a0fe400f8b0b15ba04640158b73088633841328778803f001419683f90da2135c2b8800d073e0bbc28d84d3003e2c1c56c8119004e2dd406f80e6803f13dc006857d0a3600141d083bd06120e7c1b0805f08860b0400f88a103ce009c599400d801a00140228b71008e134c5a64047801a01145b8879916b201240008b77073618c458e4045801a00045bb83c3000a0bbc5848145004e2de42c1804d0f0e1ecc0e68b2e8087007c3b0804c807f09040b280668057134c002401f8ef21e740d7829f0855006e2b58b2c80230e7c2228cef048d003671c800588c6006c0028035002203bc0068029005600bc0418081003e3012015c463005603543eb81c8805700440068029000a00d40a3844300ae006a006c01b000a00d40088147083200bc1e1802b00da146c06a80ef08c6020c654800d191e1bf436e801f00dd00ae02c802b006f1064017402b8036148c00280350022051c1e1800100be323c38080b101fa0062008c005002a1704000846300d20184015806d002207240e5827c8023)) (q (ReplayFast.packedGroup 3 0x420482ef065a300400e83f9080a135c08c801b002e009c64280150b06003427b800f018208ec2ce80d3027a26ca00dc0030012061c00840098006002400b8599062e002c00c8361004e031c00a802109da003c2c4834b1439002600580190012006c007834b0075006e71c80028017000c1ab800b002205b406380328017002420c801f00061e64177800b003a008c2d1801a8047110c25980a68003000411f402180020a2a00fc001155500760008aae8037000455e401980022ae200bc001158500560008ac480270004524401180022ada007c0011581002e0008abe80130004558400580022912001c0130003) (ReplayFast.packedGroup 0 0x1c0018009002215c400f835b0742002c00c80050026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24834 : (runProg 6 (evenMask 217) (s24834,get4 s24834 0) p24834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h6 h8 h52 h68 h70 h84 h85 h88 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u83 := (R u88 (R u84 (R u68 Z1021 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1027 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1032 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1034 68) 84) 88)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1236 88),(R Z5735 u112 112),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2140 u44 44),(R u108 Z3090 108)⟩,⟨⟨(R u1 Z411 1),(R Z4396 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1512,(R (R Z6096 u6 6) u70 70),Z1512,Z1512⟩,(R Z2376 u112 112),Z3269⟩,⟨⟨Z666,Z4566,Z666,Z666⟩,⟨Z1648,(R (R Z6937 u6 6) u70 70),Z1648,Z1648⟩,(R (R Z2645 u83 83) u116 116),Z3449⟩,⟨⟨Z784,Z4730,Z784,Z784⟩,⟨(R u101 Z1895 101),Z7060,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2862,Z3750⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1330,Z5785,Z1330,Z1330⟩,(R u108 Z2203 108),Z3174⟩,⟨⟨Z481,(R Z4442 u112 112),Z481,Z481⟩,⟨Z1536,Z6564,Z1536,Z1536⟩,Z2427,Z3291⟩,⟨⟨Z698,Z4616,Z698,Z698⟩,⟨Z1736,(R (R (R Z6958 u6 6) u70 70) u82 82),Z1736,Z1736⟩,(R u37 Z2714 37),Z3539⟩,⟨⟨Z815,Z5127,Z815,Z815⟩,⟨(R u101 Z1932 101),Z7251,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z2906 u116 116),Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4228 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u91 (R Z1393 u83 83) 91) u92 92),(R (R Z5878 u6 6) u70 70),(R (R u91 (R Z1393 u83 83) 91) u92 92),(R (R u91 (R Z1393 u83 83) 91) u92 92)⟩,Z2276,Z3200⟩,⟨⟨(R u27 Z531 27),(R Z4486 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1553,(R (R Z6898 u6 6) u70 70),Z1553,Z1553⟩,Z2455,Z3317⟩,⟨⟨Z726,(R Z4664 u112 112),Z726,Z726⟩,⟨Z1814,(R (R Z6990 u6 6) u70 70),Z1814,Z1814⟩,Z2778,Z3620⟩,⟨⟨(R u27 Z954 27),(R Z5295 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1973 37),(R Z7512 u82 82),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121),Z3858⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4346,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1495 u85 85),(R (R Z6060 u6 6) u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u101 Z2322 101),Z3236⟩,⟨⟨(R u108 Z595 108),Z4530,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1597 91),(R (R Z6917 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2557 52),Z3390⟩,⟨⟨Z764,Z4696,Z764,Z764⟩,⟨(R u108 (R u68 Z1862 68) 108),(R (R Z7011 u6 6) u70 70),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,Z2827,Z3666⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5497,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u8 Z2029 8),Z7742,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2978 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5747,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,(R u108 Z2154 108),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z443 65),Z4406,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1516,Z6136,Z1516,Z1516⟩,Z2380,Z3273⟩,⟨⟨Z671,Z4576,Z671,Z671⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6943 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u52 Z2652 52),Z3489⟩,⟨⟨(R u8 Z788 8),(R Z5036 u112 112),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u101 Z1899 101),(R Z7089 u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u52 Z2870 52),Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4178,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1355 u82 82) u92 92),(R Z5847 u112 112),(R (R Z1355 u82 82) u92 92),(R (R Z1355 u82 82) u92 92)⟩,(R u108 Z2253 108),Z3181⟩,⟨⟨Z497,Z4452,Z497,Z497⟩,⟨Z1541,Z6618,Z1541,Z1541⟩,(R Z2432 u112 112),Z3297⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨Z1761,(R (R (R Z6963 u6 6) u70 70) u85 85),Z1761,Z1761⟩,(R u101 Z2734 101),Z3569⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z5173 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u101 Z1937 101),(R Z7294 u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2930 121),Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4242,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1400 27),(R (R Z6032 u6 6) u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 Z2290 37),Z3204⟩,⟨⟨(R u91 Z550 91),Z4496,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1560 27),(R (R Z6902 u6 6) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2511,Z3325⟩,⟨⟨Z748,(R Z4671 u112 112),Z748,Z748⟩,⟨Z1819,(R (R Z6995 u6 6) u70 70),Z1819,Z1819⟩,Z2797,Z3637⟩,⟨⟨Z1055,Z5309,Z1055,Z1055⟩,⟨(R u101 Z1987 101),(R Z7528 u82 82),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2949 57),Z3863⟩⟩,⟨⟨⟨Z300,Z4356,Z300,Z300⟩,⟨Z1500,(R (R Z6068 u6 6) u70 70),Z1500,Z1500⟩,Z2341,Z3252⟩,⟨⟨(R u108 Z604 108),Z4538,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1627 u24 24),(R (R Z6922 u6 6) u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z2588 u116 116),Z3415⟩,⟨⟨Z771,Z4708,Z771,Z771⟩,⟨(R u37 Z1879 37),(R (R Z7022 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2837,Z3690⟩,⟨⟨(R Z1170 u24 24),Z5582,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2059 u72 72) u112 112),Z7771,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u121 Z2982 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4144,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5751,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2158 108),(R u121 Z3142 121)⟩,⟨⟨Z465,Z4416,Z465,Z465⟩,⟨Z1520,Z6332,Z1520,Z1520⟩,Z2388,Z3277⟩,⟨⟨Z677,Z4592,Z677,Z677⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6948 u6 6) u70 70) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u52 Z2659 52),Z3517⟩,⟨⟨Z793,Z5089,Z793,Z793⟩,⟨(R u101 Z1904 101),Z7137,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2887,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1365 27),(R Z5851 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2263 108),Z3192⟩,⟨⟨Z506,Z4460,Z506,Z506⟩,⟨Z1545,(R (R (R Z6887 u6 6) u70 70) u82 82),Z1545,Z1545⟩,Z2438,Z3305⟩,⟨⟨Z713,(R Z4650 u112 112),Z713,Z713⟩,⟨Z1773,(R (R (R Z6969 u6 6) u70 70) u85 85),Z1773,Z1773⟩,Z2764,Z3589⟩,⟨⟨(R (R (R Z878 u82 82) u83 83) u85 85),Z5182,(R (R (R Z878 u82 82) u83 83) u85 85),(R (R (R Z878 u82 82) u83 83) u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z7398 u82 82) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2934 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4320,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1455,(R (R Z6040 u6 6) u70 70),Z1455,Z1455⟩,(R u101 Z2304 101),Z3208⟩,⟨⟨(R u91 Z558 91),Z4504,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1580 91),(R (R Z6907 u6 6) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2525 121),Z3333⟩,⟨⟨Z754,Z4678,Z754,Z754⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z7000 u6 6) u70 70),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,Z2803,Z3644⟩,⟨⟨Z1067,Z5437,Z1067,Z1067⟩,⟨(R u101 Z1997 101),(R Z7597 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2953 57),Z3873⟩⟩,⟨⟨⟨Z346,Z4366,Z346,Z346⟩,⟨Z1504,(R (R Z6072 u6 6) u70 70),Z1504,Z1504⟩,Z2348,Z3260⟩,⟨⟨Z621,Z4546,Z621,Z621⟩,⟨(R Z1631 u24 24),(R (R Z6927 u6 6) u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2592 u82 82),Z3434⟩,⟨⟨Z775,Z4716,Z775,Z775⟩,⟨(R u37 Z1885 37),(R (R Z7028 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2854,Z3713⟩,⟨⟨(R u88 Z1184 88),Z5611,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R (R Z2063 u72 72) u112 112),(R u57 (R u27 Z3014 27) 57),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4160,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z5772 u112 112),Z1307,Z1307⟩,(R Z2193 u44 44),Z3158⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1531,Z6494,Z1531,Z1531⟩,Z2403,Z3281⟩,⟨⟨Z684,Z4600,Z684,Z684⟩,⟨Z1726,(R (R (R Z6953 u6 6) u70 70) u82 82),Z1726,Z1726⟩,Z2700,Z3524⟩,⟨⟨(R u8 Z797 8),Z5116,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1908 37),(R Z7209 u82 82),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u88 Z2895 88),Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4212,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1385 91),Z5869,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R u108 Z2271 108) u112 112),Z3196⟩,⟨⟨Z510,Z4468,Z510,Z510⟩,⟨Z1549,(R (R Z6892 u6 6) u70 70),Z1549,Z1549⟩,Z2445,(R Z3313 u112 112)⟩,⟨⟨(R Z721 u70 70),(R Z4656 u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1791,(R (R Z6984 u6 6) u70 70),Z1791,Z1791⟩,Z2774,Z3614⟩,⟨⟨(R Z906 u20 20),(R Z5261 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u37 Z1969 37),Z7463,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2938 121),Z3835⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4336,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1476,(R (R (R Z6048 u6 6) u70 70) u82 82),Z1476,Z1476⟩,(R u101 Z2313 101),Z3219⟩,⟨⟨(R Z588 u44 44),Z4520,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1590 91),(R (R Z6912 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2544 52),Z3382⟩,⟨⟨Z759,Z4686,Z759,Z759⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z7006 u6 6) u70 70),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2811,Z3652⟩,⟨⟨Z1102,(R Z5490 u112 112),Z1102,Z1102⟩,⟨Z2009,Z7688,Z2009,Z2009⟩,(R u121 Z2974 121),Z3880⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4378,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1508,(R (R Z6084 u6 6) u70 70),Z1508,Z1508⟩,Z2354,Z3265⟩,⟨⟨Z643,Z4552,Z643,Z643⟩,⟨(R u88 Z1641 88),(R (R (R Z6932 u6 6) u70 70) u82 82),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2632,Z3443⟩,⟨⟨Z780,Z4722,Z780,Z780⟩,⟨(R u101 Z1891 101),(R (R Z7035 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2858,Z3742⟩,⟨⟨(R u88 Z1229 88),Z5649,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2117,(R u121 (R u91 Z3040 91) 121),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5736 u112 112),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,(R u108 Z2144 108),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R u65 Z434 65),Z4398,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,(R (R Z6098 u6 6) u70 70),Z1513,Z1513⟩,(R Z2377 u112 112),Z3270⟩,⟨⟨Z668,Z4568,Z668,Z668⟩,⟨(R u88 Z1652 88),(R (R Z6938 u6 6) u70 70),(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u52 Z2648 52),Z3456⟩,⟨⟨(R u8 Z785 8),Z4732,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 Z1896 101),(R Z7069 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u52 Z2864 52),Z3752⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1331,(R Z5797 u112 112),Z1331,Z1331⟩,(R u108 Z2205 108),Z3175⟩,⟨⟨Z482,(R Z4444 u112 112),Z482,Z482⟩,⟨Z1538,Z6566,Z1538,Z1538⟩,(R Z2429 u112 112),Z3292⟩,⟨⟨Z700,Z4620,Z700,Z700⟩,⟨Z1737,(R (R (R Z6960 u6 6) u70 70) u85 85),Z1737,Z1737⟩,(R u37 Z2716 37),Z3563⟩,⟨⟨(R Z824 u72 72),Z5142,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1933 101),Z7255,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2915 57),Z3814⟩⟩,⟨⟨⟨Z88,Z4230,Z88,Z88⟩,⟨(R u27 Z1395 27),(R (R Z6029 u6 6) u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2278 37),Z3201⟩,⟨⟨(R u91 Z541 91),(R Z4488 u112 112),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1554 27),(R (R Z6899 u6 6) u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2457 u44 44),Z3319⟩,⟨⟨Z728,(R Z4666 u112 112),Z728,Z728⟩,⟨Z1815,(R (R Z6991 u6 6) u70 70),Z1815,Z1815⟩,Z2779,Z3632⟩,⟨⟨Z1044,(R Z5296 u112 112),Z1044,Z1044⟩,⟨(R u37 Z1974 37),(R Z7517 u82 82),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2945 121),Z3859⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4348,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1496,(R (R Z6062 u6 6) u70 70),Z1496,Z1496⟩,Z2329,Z3240⟩,⟨⟨(R u68 Z596 68),Z4532,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1598 91),(R (R (R Z6918 u6 6) u70 70) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2560,Z3392⟩,⟨⟨Z765,Z4698,Z765,Z765⟩,⟨(R u37 Z1873 37),(R (R Z7013 u6 6) u70 70),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2829,Z3668⟩,⟨⟨Z1148,Z5498,Z1148,Z1148⟩,⟨(R u8 Z2031 8),Z7745,(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z2979 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4136,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5748,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,(R u108 Z2155 108),(R u57 Z3118 57)⟩,⟨⟨Z455,Z4408,Z455,Z455⟩,⟨Z1517,(R Z6240 u82 82),Z1517,Z1517⟩,(R Z2381 u112 112),Z3274⟩,⟨⟨Z672,Z4580,Z672,Z672⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6944 u6 6) u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u52 Z2653 52),Z3491⟩,⟨⟨Z789,(R Z5041 u112 112),Z789,Z789⟩,⟨(R u101 Z1901 101),(R Z7092 u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u52 Z2871 52),Z3757⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1356 u92 92),(R Z5848 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u108 Z2257 108),Z3186⟩,⟨⟨Z498,Z4454,Z498,Z498⟩,⟨Z1542,(R (R Z6884 u6 6) u70 70),Z1542,Z1542⟩,(R Z2433 u112 112),Z3299⟩,⟨⟨Z707,Z4638,Z707,Z707⟩,⟨Z1762,(R (R (R Z6965 u6 6) u70 70) u85 85),Z1762,Z1762⟩,(R u101 Z2738 101),Z3570⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R Z5174 u112 112),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u101 Z1939 101),Z7302,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2931 121),Z3820⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4244,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z1401 27),(R (R Z6034 u6 6) u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 Z2291 37),Z3205⟩,⟨⟨(R u91 Z554 91),Z4498,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1564 27),(R (R (R Z6903 u6 6) u70 70) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2516 121),Z3326⟩,⟨⟨Z751,(R Z4672 u112 112),Z751,Z751⟩,⟨(R u52 Z1821 52),(R (R Z6996 u6 6) u70 70),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2800,Z3639⟩,⟨⟨Z1063,Z5425,Z1063,Z1063⟩,⟨(R u101 Z1988 101),(R Z7533 u82 82),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2950 57),Z3864⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4358,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1501,(R (R Z6069 u6 6) u70 70),Z1501,Z1501⟩,Z2342,Z3257⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4540,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1628 u24 24),(R (R Z6923 u6 6) u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2589 u82 82) u116 116),Z3417⟩,⟨⟨Z772,Z4710,Z772,Z772⟩,⟨(R u37 Z1880 37),(R (R Z7024 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2841,Z3691⟩,⟨⟨(R Z1173 u24 24),Z5587,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2060 u72 72),Z7774,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z2999,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4146,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5752,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2162,(R u121 Z3143 121)⟩,⟨⟨Z466,Z4418,Z466,Z466⟩,⟨Z1526,(R (R Z6352 u82 82) u85 85),Z1526,Z1526⟩,Z2392,Z3278⟩,⟨⟨Z678,(R Z4594 u112 112),Z678,Z678⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6949 u6 6) u70 70) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u52 Z2664 52),Z3519⟩,⟨⟨(R u8 Z794 8),Z5090,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1905,Z7140,Z1905,Z1905⟩,Z2888,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1372 27),Z5853,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u108 Z2264 108),Z3193⟩,⟨⟨Z507,Z4464,Z507,Z507⟩,⟨Z1546,(R (R (R Z6888 u6 6) u70 70) u85 85),Z1546,Z1546⟩,Z2439,Z3308⟩,⟨⟨Z716,(R Z4652 u112 112),Z716,Z716⟩,⟨Z1786,(R (R (R Z6970 u6 6) u70 70) u85 85),Z1786,Z1786⟩,Z2766,Z3591⟩,⟨⟨Z888,Z5183,Z888,Z888⟩,⟨(R u37 Z1960 37),(R Z7401 u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2935 121),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4324,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1467,(R (R Z6042 u6 6) u70 70),Z1467,Z1467⟩,(R u101 Z2307 101),Z3209⟩,⟨⟨Z560,Z4510,Z560,Z560⟩,⟨(R u91 Z1584 91),(R (R Z6908 u6 6) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z755,Z4680,Z755,Z755⟩,⟨(R u108 Z1846 108),(R (R Z7001 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2804,Z3645⟩,⟨⟨Z1068,Z5443,Z1068,Z1068⟩,⟨(R u101 Z1998 101),(R Z7618 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2955 57),Z3874⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4368,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1505,(R (R Z6078 u6 6) u70 70),Z1505,Z1505⟩,Z2350,Z3262⟩,⟨⟨Z639,Z4548,Z639,Z639⟩,⟨(R Z1632 u24 24),(R (R Z6929 u6 6) u70 70),(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R (R Z2593 u82 82) u116 116),Z3437⟩,⟨⟨Z776,Z4718,Z776,Z776⟩,⟨(R u37 Z1888 37),(R (R Z7029 u6 6) u70 70),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2855,Z3716⟩,⟨⟨Z1194,(R Z5632 u112 112),Z1194,Z1194⟩,(R u57 Z2067 57),(R u57 (R u27 Z3015 27) 57),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1324,(R Z5773 u112 112),Z1324,Z1324⟩,(R u108 Z2197 108),Z3167⟩,⟨⟨Z477,Z4428,Z477,Z477⟩,⟨Z1533,Z6536,Z1533,Z1533⟩,Z2404,Z3282⟩,⟨⟨Z687,Z4604,Z687,Z687⟩,⟨Z1733,(R (R (R Z6954 u6 6) u70 70) u82 82),Z1733,Z1733⟩,(R u37 Z2703 37),Z3525⟩,⟨⟨Z804,Z5117,Z804,Z804⟩,⟨(R u37 Z1910 37),(R Z7212 u82 82),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u88 Z2900 88),Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4220,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1388 91),Z5870,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R u108 Z2272 108) u112 112),Z3197⟩,⟨⟨Z511,Z4470,Z511,Z511⟩,⟨Z1550,(R (R Z6893 u6 6) u70 70),Z1550,Z1550⟩,Z2449,(R Z3314 u112 112)⟩,⟨⟨(R Z722 u70 70),(R Z4658 u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1799,(R (R Z6986 u6 6) u70 70),Z1799,Z1799⟩,Z2775,Z3615⟩,⟨⟨(R Z907 u20 20),Z5262,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u37 Z1970 37),Z7465,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2939 121),Z3840⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4340,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1477,(R (R (R Z6050 u6 6) u70 70) u85 85),Z1477,Z1477⟩,(R u101 Z2316 101),Z3225⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4524,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1591 91),(R (R Z6914 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2553 52),Z3384⟩,⟨⟨Z760,Z4688,Z760,Z760⟩,⟨(R u108 Z1855 108),(R (R Z7007 u6 6) u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2813,Z3661⟩,⟨⟨Z1104,Z5494,Z1104,Z1104⟩,⟨Z2011,Z7691,Z2011,Z2011⟩,(R u121 Z2975 121),Z3881⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4388,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1509,(R (R Z6090 u6 6) u70 70),Z1509,Z1509⟩,Z2355,Z3266⟩,⟨⟨Z644,Z4560,Z644,Z644⟩,⟨Z1642,(R (R (R Z6933 u6 6) u70 70) u85 85),Z1642,Z1642⟩,(R Z2641 u116 116),Z3445⟩,⟨⟨Z781,Z4724,Z781,Z781⟩,⟨(R u101 Z1892 101),(R (R Z7036 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2859,Z3743⟩,⟨⟨(R u88 Z1231 88),(R Z5710 u112 112),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2126,(R u121 (R u91 Z3041 91) 121),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4120,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z5737 u112 112),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,(R u108 Z2145 108),Z3105⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,(R (R Z6099 u6 6) u70 70),Z1514,Z1514⟩,(R Z2378 u112 112),Z3271⟩,⟨⟨Z669,Z4569,Z669,Z669⟩,⟨(R Z1655 u92 92),(R (R Z6940 u6 6) u70 70),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u52 Z2649 52),Z3460⟩,⟨⟨(R u8 Z786 8),Z4926,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 Z1897 101),Z7074,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u52 Z2865 52),Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4174,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1352,(R Z5841 u112 112),Z1352,Z1352⟩,Z2222,Z3178⟩,⟨⟨Z484,Z4446,Z484,Z484⟩,⟨Z1539,Z6584,Z1539,Z1539⟩,(R Z2430 u112 112),Z3294⟩,⟨⟨Z701,(R Z4624 u112 112),Z701,Z701⟩,⟨Z1759,(R (R (R Z6961 u6 6) u70 70) u85 85),Z1759,Z1759⟩,(R u101 Z2729 101),Z3564⟩,⟨⟨(R Z826 u112 112),Z5151,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u101 Z1934 101),Z7278,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2924 57),Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4236,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1397 27),(R (R Z6030 u6 6) u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u37 Z2285 37),Z3202⟩,⟨⟨(R u91 Z544 91),Z4490,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1558 27),(R (R Z6900 u6 6) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2458 u44 44),Z3321⟩,⟨⟨Z733,(R Z4668 u112 112),Z733,Z733⟩,⟨Z1817,(R (R Z6992 u6 6) u70 70),Z1817,Z1817⟩,Z2790,Z3633⟩,⟨⟨Z1046,(R Z5297 u112 112),Z1046,Z1046⟩,⟨(R u101 Z1985 101),(R Z7519 u82 82),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2946,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4352,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1498 u85 85),(R (R Z6064 u6 6) u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2332,Z3245⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4534,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1606,(R (R (R Z6919 u6 6) u70 70) u85 85),Z1606,Z1606⟩,Z2573,Z3393⟩,⟨⟨Z766,Z4700,Z766,Z766⟩,⟨(R u37 Z1875 37),(R (R Z7014 u6 6) u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2830,Z3670⟩,⟨⟨Z1163,Z5499,Z1163,Z1163⟩,⟨Z2032,Z7756,Z2032,Z2032⟩,(R u121 Z2980 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4140,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5749,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2156 108),(R u121 Z3132 121)⟩,⟨⟨Z459,Z4410,Z459,Z459⟩,⟨Z1518,Z6318,Z1518,Z1518⟩,Z2382,Z3275⟩,⟨⟨Z674,Z4584,Z674,Z674⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6945 u6 6) u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u52 Z2655 52),Z3495⟩,⟨⟨(R u8 Z791 8),Z5042,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u101 Z1902 101),Z7123,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2873,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4184,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1357 u82 82) u92 92),(R Z5849 u112 112),(R (R Z1357 u82 82) u92 92),(R (R Z1357 u82 82) u92 92)⟩,(R u108 Z2258 108),Z3187⟩,⟨⟨Z501,Z4456,Z501,Z501⟩,⟨Z1543,(R (R Z6885 u6 6) u70 70),Z1543,Z1543⟩,Z2434,Z3301⟩,⟨⟨Z709,Z4640,Z709,Z709⟩,⟨Z1763,(R (R (R Z6966 u6 6) u70 70) u85 85),Z1763,Z1763⟩,(R u101 Z2740 101),Z3572⟩,⟨⟨(R u1 Z836 1),(R Z5177 u112 112),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1957 u70 70),(R Z7321 u85 85),(R Z1957 u70 70),(R Z1957 u70 70)⟩,(R u121 Z2932 121),Z3821⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4250,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1404 27),(R (R Z6036 u6 6) u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 Z2294 37),Z3206⟩,⟨⟨(R u91 Z555 91),Z4500,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1566 27),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2519 121),Z3327⟩,⟨⟨Z752,Z4674,Z752,Z752⟩,⟨(R u52 Z1824 52),(R (R Z6998 u6 6) u70 70),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2801,Z3641⟩,⟨⟨Z1065,Z5431,Z1065,Z1065⟩,⟨(R u101 Z1995 101),(R Z7555 u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57),Z3866⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4360,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1502,(R (R Z6070 u6 6) u70 70),Z1502,Z1502⟩,Z2343,Z3258⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4542,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1629,(R (R Z6924 u6 6) u70 70),Z1629,Z1629⟩,(R (R Z2590 u82 82) u116 116),Z3432⟩,⟨⟨Z773,Z4712,Z773,Z773⟩,⟨(R u37 Z1882 37),(R (R Z7025 u6 6) u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2850,Z3692⟩,⟨⟨(R u88 Z1182 88),Z5592,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2061 u72 72) u112 112),Z7789,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R u57 (R u27 Z3003 27) 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5768 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2168,(R u121 Z3144 121)⟩,⟨⟨Z469,Z4419,Z469,Z469⟩,⟨Z1528,(R Z6362 u82 82),Z1528,Z1528⟩,Z2394,Z3279⟩,⟨⟨Z681,(R Z4596 u112 112),Z681,Z681⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6950 u6 6) u70 70) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u52 (R Z2670 u20 20) 52),Z3521⟩,⟨⟨(R u8 Z795 8),Z5091,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1906 37),Z7166,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u88 Z2889 88),Z3773⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R u27 Z1377 27),Z5859,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2265 108),Z3194⟩,⟨⟨Z508,Z4466,Z508,Z508⟩,⟨Z1547,(R (R Z6890 u6 6) u70 70),Z1547,Z1547⟩,Z2443,(R Z3311 u112 112)⟩,⟨⟨(R Z718 u70 70),(R Z4654 u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1787,(R (R Z6982 u6 6) u70 70),Z1787,Z1787⟩,Z2768,Z3602⟩,⟨⟨Z901,Z5237,Z901,Z901⟩,⟨(R u37 Z1961 37),(R Z7418 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2936 121),Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1469,(R (R Z6044 u6 6) u70 70),Z1469,Z1469⟩,(R u101 Z2310 101),Z3210⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R u91 Z1585 91),(R (R Z6909 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2537,Z3339⟩,⟨⟨Z757,Z4682,Z757,Z757⟩,⟨(R u68 Z1848 68),(R (R Z7003 u6 6) u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2805,Z3647⟩,⟨⟨Z1095,Z5458,Z1095,Z1095⟩,⟨(R u101 Z1999 101),(R Z7630 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2956 57),Z3875⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4372,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1506,(R (R Z6080 u6 6) u70 70),Z1506,Z1506⟩,Z2351,Z3263⟩,⟨⟨Z640,Z4550,Z640,Z640⟩,⟨Z1636,(R (R Z6930 u6 6) u70 70),Z1636,Z1636⟩,Z2594,Z3439⟩,⟨⟨Z777,Z4719,Z777,Z777⟩,⟨(R u101 Z1889 101),(R (R Z7030 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2856,Z3719⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5639,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u121 Z2093 121),(R u121 (R u91 Z3029 91) 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4164 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,Z5775,Z1327,Z1327⟩,(R u108 Z2198 108),Z3172⟩,⟨⟨Z478,Z4436,Z478,Z478⟩,⟨Z1534,Z6552,Z1534,Z1534⟩,Z2406,Z3283⟩,⟨⟨Z690,Z4608,Z690,Z690⟩,⟨Z1734,(R (R (R Z6956 u6 6) u70 70) u82 82),Z1734,Z1734⟩,(R u37 Z2706 37),Z3536⟩,⟨⟨Z806,Z5122,Z806,Z806⟩,⟨(R u37 Z1911 37),(R Z7216 u85 85),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u88 Z2901 88),Z3810⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4226 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1389 91),Z5871,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R u108 Z2274 108) u112 112),Z3198⟩,⟨⟨(R u27 Z518 27),Z4472,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1551,(R (R Z6895 u6 6) u70 70),Z1551,Z1551⟩,Z2450,(R Z3315 u112 112)⟩,⟨⟨(R Z723 u70 70),(R Z4660 u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1812,(R (R Z6987 u6 6) u70 70),Z1812,Z1812⟩,Z2776,Z3616⟩,⟨⟨Z908,Z5266,Z908,Z908⟩,⟨(R u37 Z1971 37),(R (R Z7490 u82 82) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2940 121),Z3841⟩⟩,⟨⟨⟨Z194,(R Z4342 u112 112),Z194,Z194⟩,⟨Z1483,(R (R (R Z6052 u6 6) u70 70) u85 85),Z1483,Z1483⟩,(R u101 Z2317 101),Z3233⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4526 u112 112),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1592 91),(R (R Z6915 u6 6) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2554 52),Z3386⟩,⟨⟨Z761,Z4690,Z761,Z761⟩,⟨(R u68 Z1857 68),(R (R Z7008 u6 6) u70 70),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2815,Z3663⟩,⟨⟨Z1113,Z5495,Z1113,Z1113⟩,⟨(R u8 Z2027 8),Z7695,(R u8 Z2027 8),(R u8 Z2027 8)⟩,(R u121 Z2976 121),Z3882⟩⟩,⟨⟨⟨(R (R u8 (R (R Z374 u4 4) u6 6) 8) u24 24),Z4392,(R (R u8 (R (R Z374 u4 4) u6 6) 8) u24 24),(R (R u8 (R (R Z374 u4 4) u6 6) 8) u24 24)⟩,⟨Z1510,(R (R Z6092 u6 6) u70 70),Z1510,Z1510⟩,Z2374,Z3267⟩,⟨⟨Z647,(R Z4563 u112 112),Z647,Z647⟩,⟨(R u88 Z1646 88),(R (R Z6935 u6 6) u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R (R Z2642 u83 83) u116 116),Z3446⟩,⟨⟨(R u8 Z782 8),Z4726,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u101 Z1893 101),Z7038,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u52 Z2860 52),Z3746⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),(R Z5732 u112 112),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,Z2135,Z3052,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4124,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1242 88),Z5738,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u108 Z2147 108),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z441 65),Z4404,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1515,Z6104,Z1515,Z1515⟩,(R Z2379 u112 112),Z3272⟩,⟨⟨Z670,Z4572,Z670,Z670⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6941 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u52 Z2650 52),Z3488⟩,⟨⟨Z787,Z5015,Z787,Z787⟩,⟨(R u101 Z1898 101),(R Z7085 u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2867,Z3755⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4176,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1354 u82 82) u92 92),(R Z5843 u112 112),(R (R Z1354 u82 82) u92 92),(R (R Z1354 u82 82) u92 92)⟩,(R u108 Z2252 108),Z3180⟩,⟨⟨Z485,Z4448,Z485,Z485⟩,⟨Z1540,Z6598,Z1540,Z1540⟩,(R Z2431 u112 112),Z3295⟩,⟨⟨Z703,Z4626,Z703,Z703⟩,⟨Z1760,(R (R (R Z6962 u6 6) u70 70) u85 85),Z1760,Z1760⟩,(R u101 Z2732 101),Z3566⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z5152,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u101 Z1936 101),Z7280,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2929 57),Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4240,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1398 27),(R (R Z6031 u6 6) u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2287 37),Z3203⟩,⟨⟨(R u91 Z548 91),Z4492,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1559 27),(R (R Z6901 u6 6) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2461 u44 44),Z3323⟩,⟨⟨Z739,(R Z4670 u112 112),Z739,Z739⟩,⟨Z1818,(R (R Z6993 u6 6) u70 70),Z1818,Z1818⟩,Z2794,Z3635⟩,⟨⟨Z1051,Z5308,Z1051,Z1051⟩,⟨(R u101 Z1986 101),(R Z7525 u82 82),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2947 57),Z3861⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4354,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1499 u85 85),(R (R Z6066 u6 6) u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2335,Z3246⟩,⟨⟨(R u68 Z602 68),Z4536,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1622,(R (R Z6921 u6 6) u70 70),Z1622,Z1622⟩,Z2584,Z3413⟩,⟨⟨Z768,Z4704,Z768,Z768⟩,⟨(R u37 Z1876 37),(R (R Z7015 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2831,Z3689⟩,⟨⟨Z1164,(R Z5568 u112 112),Z1164,Z1164⟩,⟨(R Z2058 u112 112),Z7770,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z2981 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5750,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2157 108),(R u121 Z3138 121)⟩,⟨⟨Z462,Z4412,Z462,Z462⟩,⟨Z1519,Z6320,Z1519,Z1519⟩,Z2385,Z3276⟩,⟨⟨Z675,Z4588,Z675,Z675⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z6946 u6 6) u70 70) u82 82) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u52 Z2658 52),Z3496⟩,⟨⟨(R u8 Z792 8),Z5067,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 Z1903 101),Z7134,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u52 Z2876 52),Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1363 27),(R Z5850 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2259 108),Z3188⟩,⟨⟨Z504,Z4458,Z504,Z504⟩,⟨Z1544,(R (R Z6886 u6 6) u70 70),Z1544,Z1544⟩,Z2437,Z3303⟩,⟨⟨Z710,Z4644,Z710,Z710⟩,⟨Z1765,(R (R (R Z6968 u6 6) u70 70) u85 85),Z1765,Z1765⟩,Z2753,Z3575⟩,⟨⟨(R u1 Z849 1),Z5181,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1958,Z7372,Z1958,Z1958⟩,(R u121 Z2933 121),Z3822⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4252,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1447,(R (R Z6038 u6 6) u70 70),Z1447,Z1447⟩,(R u37 Z2296 37),Z3207⟩,⟨⟨(R u91 Z557 91),Z4502,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1571 27),(R (R Z6906 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2523 121),Z3331⟩,⟨⟨Z753,Z4676,Z753,Z753⟩,⟨(R u52 Z1830 52),(R (R Z6999 u6 6) u70 70),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2802,Z3642⟩,⟨⟨Z1066,Z5432,Z1066,Z1066⟩,⟨(R u101 Z1996 101),(R Z7565 u82 82),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2952 57),Z3868⟩⟩,⟨⟨⟨Z326,Z4364,Z326,Z326⟩,⟨Z1503,(R (R Z6071 u6 6) u70 70),Z1503,Z1503⟩,Z2345,Z3259⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R Z1630 u24 24),(R (R Z6926 u6 6) u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2591 u82 82) u116 116),Z3433⟩,⟨⟨Z774,Z4714,Z774,Z774⟩,⟨(R u37 Z1883 37),(R (R Z7026 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2853,Z3694⟩,⟨⟨(R u88 Z1183 88),(R Z5610 u112 112),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z2062 u72 72) u112 112),Z7810,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u57 (R u27 Z3012 27) 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5769 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2170,Z3155⟩,⟨⟨Z471,Z4420,Z471,Z471⟩,⟨Z1530,(R Z6368 u82 82),Z1530,Z1530⟩,Z2401,Z3280⟩,⟨⟨Z683,Z4598,Z683,Z683⟩,⟨Z1712,(R (R (R Z6951 u6 6) u70 70) u82 82),Z1712,Z1712⟩,(R u52 (R Z2673 u20 20) 52),Z3522⟩,⟨⟨Z796,Z5115,Z796,Z796⟩,⟨(R u37 Z1907 37),Z7192,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u88 Z2894 88),Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1383 91),Z5865,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2269 108),Z3195⟩,⟨⟨Z509,Z4467,Z509,Z509⟩,⟨Z1548,(R (R Z6891 u6 6) u70 70),Z1548,Z1548⟩,Z2444,Z3312⟩,⟨⟨(R Z719 u70 70),(R Z4655 u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1788,(R (R Z6983 u6 6) u70 70),Z1788,Z1788⟩,Z2771,Z3613⟩,⟨⟨(R Z904 u20 20),Z5256,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u37 Z1962 37),Z7439,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2937 121),Z3833⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4328,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1470,(R (R (R Z6046 u6 6) u70 70) u82 82),Z1470,Z1470⟩,(R u101 Z2311 101),Z3211⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4516,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1586 91),(R (R Z6911 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2541,Z3341⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨(R u68 Z1851 68),(R (R Z7004 u6 6) u70 70),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2806,Z3649⟩,⟨⟨Z1100,Z5468,Z1100,Z1100⟩,⟨(R u101 Z2000 101),(R Z7631 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2973 121),Z3876⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4376,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1507,(R (R Z6082 u6 6) u70 70),Z1507,Z1507⟩,Z2353,Z3264⟩,⟨⟨Z642,Z4551,Z642,Z642⟩,⟨(R u88 Z1640 88),(R (R Z6931 u6 6) u70 70),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u52 Z2600 52),Z3441⟩,⟨⟨(R u8 Z779 8),Z4720,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u101 Z1890 101),(R (R Z7034 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2857,Z3724⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),Z5642,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,Z2112,(R u121 (R u91 Z3038 91) 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4166,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1329,Z5779,Z1329,Z1329⟩,(R u108 Z2201 108),Z3173⟩,⟨⟨Z480,Z4440,Z480,Z480⟩,⟨Z1535,Z6562,Z1535,Z1535⟩,Z2407,Z3284⟩,⟨⟨Z694,Z4612,Z694,Z694⟩,⟨Z1735,(R (R (R Z6957 u6 6) u70 70) u82 82),Z1735,Z1735⟩,(R u37 Z2710 37),Z3538⟩,⟨⟨Z809,Z5123,Z809,Z809⟩,⟨(R u37 Z1913 37),Z7238,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u88 Z2905 88),Z3811⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4227 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1392 91),Z5872,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R u108 Z2275 108) u112 112),Z3199⟩,⟨⟨(R u27 Z522 27),Z4480,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1552,(R (R Z6896 u6 6) u70 70),Z1552,Z1552⟩,Z2451,(R Z3316 u112 112)⟩,⟨⟨Z724,(R Z4662 u112 112),Z724,Z724⟩,⟨Z1813,(R (R Z6989 u6 6) u70 70),Z1813,Z1813⟩,Z2777,Z3619⟩,⟨⟨(R Z909 u20 20),(R Z5270 u112 112),(R Z909 u20 20),(R Z909 u20 20)⟩,⟨(R u37 Z1972 37),(R (R Z7500 u82 82) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2941 121),Z3854⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4344 u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1494 u85 85),(R (R Z6058 u6 6) u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u101 Z2320 101),Z3234⟩,⟨⟨(R u68 Z593 68),(R Z4528 u112 112),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1596 91),(R (R Z6916 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2555 52),Z3388⟩,⟨⟨Z763,Z4692,Z763,Z763⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z7010 u6 6) u70 70),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,Z2824,Z3665⟩,⟨⟨(R u88 Z1136 88),Z5496,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2028,Z7696,Z2028,Z2028⟩,(R u121 Z2977 121),Z3883⟩⟩,⟨⟨⟨Z406,(R Z4394 u112 112),Z406,Z406⟩,⟨Z1511,(R (R Z6094 u6 6) u70 70),Z1511,Z1511⟩,Z2375,Z3268⟩,⟨⟨Z665,(R Z4564 u112 112),Z665,Z665⟩,⟨(R u88 Z1647 88),(R (R Z6936 u6 6) u70 70),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R (R Z2644 u83 83) u116 116),Z3447⟩,⟨⟨Z783,Z4728,Z783,Z783⟩,⟨(R u101 Z1894 101),Z7044,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2861,Z3747⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R Z5734 u112 112),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,Z2137,(R Z3075 u44 44),Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24834 ok24834)
