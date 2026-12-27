import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371720694350722990108) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 122057803939852) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989263) (lf 999877188910170124) (lf 6375989263) (lf 6375989263)) (node (lf 70926889492573) (lf 84668301475866) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 900812294652502148) (lf 9371954888128416448552) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362477613) (lf 98418102566960) (lf 4362477613) (lf 4362477613)) (node (lf 12839492372788973043740) (lf 1153018270220419084) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326217) (lf 1153024867290284074) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 9298167921729048674362) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711688377) (lf 140749501890668) (lf 16711688377) (lf 16711688377)) (node (lf 66527500755045) (lf 738668407033200654) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 9445777904215524180028) (lf 3195211) (lf 3195211))) (node (node (lf 237593) (lf 1035953266137808996) (lf 237593) (lf 237593)) (node (lf 17114325151) (lf 74774038790152) (lf 17114325151) (lf 17114325151)) (node (lf 62129722695729) (lf 8560289127390813863950) (lf 62129722695729) (lf 62129722695729)) (lf 702645112269930520))) (node (node (node (lf 1335431) (lf 9298059818845317169180) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 140754065293324) (lf 1417261) (lf 1417261)) (node (lf 16376307922) (lf 81371108376588) (lf 16376307922) (lf 16376307922)) (node (lf 141304358985967) (lf 1153011673150603300) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122893) (lf 9297996777246626889772) (lf 122893) (lf 122893)) (node (lf 1482931) (lf 1071960077420576828) (lf 1482931) (lf 1482931)) (node (lf 53332690051161) (lf 130849266237452) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277083) (lf 127550597431338) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 1026926275673751616) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 1071931485486940168) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642281) (lf 78071499931662) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162463) (lf 7248511044) (lf 3162463) (lf 3162463))) (node (node (lf 95119098552483) (lf 98415417835528) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231151800) (lf 846751502910849032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056371) (lf 1044916484390076436) (lf 2056371) (lf 2056371)) (lf 9297933715856727310360))) (node (node (node (lf 11074183301) (lf 1144000075715706908) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 98415821029390) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526963769431) (lf 90162772344844) (lf 66526963769431) (lf 66526963769431)) (node (lf 70927023808577) (lf 1044925280483311652) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7748434236364146507923) (lf 9150539918246993887276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 130853897093188) (lf 134702322458773) (lf 134702322458773)) (node (lf 15504007331) (lf 127550328897548) (lf 15504007331) (lf 15504007331)) (node (lf 3408175) (lf 96764271558704) (lf 3408175) (lf 3408175))) (node (node (lf 4093878293) (lf 9150611991234194735176) (lf 4093878293) (lf 4093878293)) (node (lf 103916399599773) (lf 9445372551661757775880) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255283307) (lf 7305757407988951777294) (lf 8255283307) (lf 8255283307)) (node (lf 3260783) (lf 999907976175927366) (lf 3260783) (lf 3260783))) (node (node (lf 8412526040113757855876) (lf 74774777528328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 8560181037701221892104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980549813) (lf 81370035027988) (lf 16980549813) (lf 16980549813)) (lf 9150539907251877609496))) (node (node (node (lf 7305658333200028598407) (lf 7822320299542938452008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 1112516662316040228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376104027) (lf 5905924108) (lf 6376104027) (lf 6376104027)) (node (lf 141304358969569) (lf 9445777891021384646692) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7822230220957885309074) (lf 9372062976718496792620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 12013371480) (lf 2023591) (lf 2023591)) (node (lf 134155989721252) (lf 6493920524759159963662) (lf 134155989721252) (lf 134155989721252)) (node (lf 3408193) (lf 8560289146082511536176) (lf 3408193) (lf 3408193))) (node (node (lf 6375596047) (lf 9298185950421209350228) (lf 6375596047) (lf 6375596047)) (node (lf 9298023808194401632412) (lf 738665108498317320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 110621361578709332567834702) (lf 891790797719519246) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3539321) (lf 140746079174748) (lf 3539321) (lf 3539321))) (node (node (lf 57727649128485) (lf 96765009592332) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 999873891315466248) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905641238713) (lf 792718200034115610) (lf 136905641238713) (lf 136905641238713)) (lf 1143997876692451352)))) (node (node (node (node (lf 90119) (lf 9297969746852769595420) (lf 90119) (lf 90119)) (node (lf 128104984289417) (lf 127555362160652) (lf 128104984289417) (lf 128104984289417)) (node (lf 102157552558725185994768402) (lf 1152999578522468364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68726792364093) (lf 84668570075162) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 352267) (lf 1035920280788975656) (lf 352267) (lf 352267)) (node (lf 7583834161) (lf 1112511165563125808) (lf 7583834161) (lf 7583834161)) (node (lf 105784551419033653416149022) (lf 103360267517964) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 127550328700970) (lf 3260685) (lf 3260685))) (node (node (lf 84122707067016) (lf 9371846814931498893376) (lf 84122707067016) (lf 84122707067016)) (node (lf 9150449853405299277976) (lf 693629111150673928) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 62129454243913) (lf 738668410120208398) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342667) (lf 999907975236206660) (lf 3342667) (lf 3342667))) (node (node (lf 794649) (lf 1117019159479058534) (lf 794649) (lf 794649)) (node (lf 70922862567473) (lf 792708305771692040) (lf 70922862567473) (lf 70922862567473)) (node (lf 111830139851395718072385586) (lf 9445777878926756741134) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7084306412609045069848))) (node (node (node (lf 872488965) (lf 954848890426392604) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 1112479277443743758) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106587207) (lf 84665214124044) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204578824415) (lf 8191147092427720228900) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106505) (lf 8412580083304722071596) (lf 106505) (lf 106505)) (node (lf 1482805) (lf 108863664209988) (lf 1482805) (lf 1482805)) (node (lf 8657838175) (lf 999907975236206604) (lf 8657838175) (lf 8657838175)) (node (lf 3178789) (lf 846773491532791856) (lf 3178789) (lf 3178789))) (node (node (lf 102265051635858) (lf 1144019866925006912) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570860085) (lf 6051171642093026263048) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608659657) (lf 1152999578522697742) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 122053039210564) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 792708309194244104) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 9445579717244617195528) (lf 565315) (lf 565315)) (node (lf 9224480056518695862450) (lf 7305703368091958116372) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7379562404179991855128))) (node (node (node (lf 4764852231) (lf 7379472340983537303592) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 135799618699284) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526963769429) (lf 891802890870751244) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926889590897) (lf 891802892078989348) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 83418980840616371454885892) (lf 9371909854331165917228) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 135802974306374) (lf 1515699) (lf 1515699)) (node (lf 59930430971973) (lf 1044957166320730124) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391797) (lf 891809489417191472) (lf 3391797) (lf 3391797))) (node (node (lf 6241624093) (lf 1135017065582559304) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 666607516205088776) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930565189677) (lf 8560136005003482988558) (lf 59930565189677) (lf 59930565189677)) (node (lf 3441009) (lf 7248511064) (lf 3441009) (lf 3441009))) (node (node (lf 6912598055) (lf 78073311641612) (lf 6912598055) (lf 6912598055)) (node (lf 117661167575174) (lf 74772965425160) (lf 117661167575174) (lf 117661167575174)) (node (lf 2023543) (lf 891794095985967124) (lf 2023543) (lf 2023543)) (lf 9150548914451132366872))) (node (node (node (lf 4899282953) (lf 9150485872852442087464) (lf 4899282953) (lf 4899282953)) (node (lf 131404458762415) (lf 98418102239274) (lf 131404458762415) (lf 131404458762415)) (node (lf 8255168603) (lf 7248101388) (lf 8255168603) (lf 8255168603)) (node (lf 141303956119745) (lf 96761587040298) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10268893331) (lf 8264979113515059462196) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 140754065293400) (lf 3825639465) (lf 3825639465)) (node (lf 108203214782563847118798886) (lf 666610816082149390) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 8781695110963702595632) (lf 3195205) (lf 3195205))) (node (node (lf 122606218076303) (lf 9372081013107238862932) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 738665111585325064) (lf 8523341883) (lf 8523341883)) (node (lf 140203773452463) (lf 9445624756539425865742) (lf 140203773452463) (lf 140203773452463)) (node (lf 3416479) (lf 1153052355081388140) (lf 3416479) (lf 3416479))) (node (node (lf 89462576903014139050622984) (lf 16576446476) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595147913) (lf 1071931485487726600) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153058410315284664) (lf 792718201376342042) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 6346436651858344083484)))) (node (node (node (node (lf 286739) (lf 9297996768450533867548) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 12013371404) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1744981) (lf 792714901499052044) (lf 1744981) (lf 1744981)) (node (lf 140754468946164) (lf 1071941381092245530) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3154370575) (lf 9298275998224501112872) (lf 3154370575) (lf 3154370575)) (node (lf 106114751783081) (lf 1153018270220443696) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202833862815) (lf 1071960072789655564) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 108858899480618) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 954868681635692608) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 846751500762972168) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 57731273269289) (lf 738668411462385678) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227993) (lf 1153030364848504900) (lf 3227993) (lf 3227993))) (node (node (lf 2885984291) (lf 9372081032898448162936) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 8191147077034557440008) (lf 106115691421873) (lf 106115691421873)) (node (lf 2007251) (lf 738671707312914452) (lf 2007251) (lf 2007251)) (lf 8412471985918548705304))) (node (node (node (lf 1409392645) (lf 8412724189696705167388) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 98415820701710) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108007568553951430) (lf 891797393312530444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 846766894463025188) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1204243) (lf 9298023798844391161900) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 12013240388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838169) (lf 1153030364848504844) (lf 8657838169) (lf 8657838169)) (node (lf 3375401) (lf 8191201142220318539824) (lf 3375401) (lf 3375401))) (node (node (lf 1946378253) (lf 7896161336625625464904) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 639585918440816648) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117020816129425608) (lf 792711605648752654) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195245) (lf 130849266565188) (lf 3195245) (lf 3195245))) (node (node (lf 125905424130181) (lf 891811141637423112) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910847266882) (lf 999873890375729160) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8389566517) (lf 8560081965106489327636) (lf 8389566517) (lf 8389566517)) (lf 7896107267041817853976))) (node (node (node (lf 10134560903) (lf 774711502401011752) (lf 10134560903) (lf 10134560903)) (node (lf 12617883812) (lf 135799619026964) (lf 12617883812) (lf 12617883812)) (node (lf 66526426865689) (lf 1044925280483049484) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889525313) (lf 90167201955876) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 117108257235091) (lf 9371954890327439704108) (lf 117108257235091) (lf 117108257235091)) (node (lf 2023609) (lf 108863664521286) (lf 2023609) (lf 2023609)) (node (lf 59930162274341) (lf 127550597431308) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 96763197980720) (lf 3522871) (lf 3522871))) (node (node (lf 51131384569869) (lf 9150548947436481200212) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 8559955857719852957704) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930605) (lf 78071231709198) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424627) (lf 127550597431384) (lf 3424627) (lf 3424627))) (node (node (lf 15503532199) (lf 135800021008396) (lf 15503532199) (lf 15503532199)) (node (lf 48933166964805) (lf 1071931485487562760) (lf 48933166964805) (lf 48933166964805)) (node (lf 974935) (lf 1153002877057957908) (lf 974935) (lf 974935)) (lf 9298167903037351002136))) (node (node (node (lf 110511187370117) (lf 954855487496159272) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731410598) (lf 16576446506) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725718605853) (lf 96761587040268) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157564758855778496) (lf 999895880608120874) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10671546515) (lf 7896107282434980642868) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 12013371484) (lf 8120639529) (lf 8120639529)) (node (lf 131407143526599) (lf 666610817424326670) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 9445624781828193304636) (lf 3342661) (lf 3342661))) (node (node (lf 999903581552459926) (lf 9298185957018279116896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 792708304429465608) (lf 12953575599) (lf 12953575599)) (node (lf 139654017630382) (lf 78072574050318) (lf 139654017630382) (lf 139654017630382)) (lf 963853888912556043)) (node (node (lf 128104447402149) (lf 12013207564) (lf 128104447402149) (lf 128104447402149)) (node (lf 745539) (lf 738668406630367244) (lf 745539) (lf 745539)) (node (lf 8389615675) (lf 8191147086930162090010) (lf 8389615675) (lf 8389615675)) (lf 7084324429206577840156)))) (node (node (node (node (lf 1106053) (lf 864776897878818844) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 135805658841100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672078421) (lf 81369766199308) (lf 64327672078421) (lf 64327672078421)) (node (lf 140754468896956) (lf 891802890870800420) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 11678113926) (lf 7822230229749414133804) (lf 11678113926) (lf 11678113926)) (node (lf 105564995961000) (lf 135802303053884) (lf 105564995961000) (lf 105564995961000)) (node (lf 139653010940062) (lf 6174572556) (lf 139653010940062) (lf 139653010940062)) (node (lf 3326229) (lf 140746079010858) (lf 3326229) (lf 3326229))) (node (node (lf 85232590957989897477251082) (lf 9150593972437638709312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 74772964802568) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66527500738633) (lf 846754799298101262) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244381) (lf 7248478276) (lf 3244381) (lf 3244381))) (node (node (lf 1351717) (lf 98415417589768) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 9445525674049088651272) (lf 141300197728433) (lf 141300197728433)) (node (lf 2023635) (lf 792714901499232276) (lf 2023635) (lf 2023635)) (lf 7895981166252251250712))) (node (node (node (lf 4630683653) (lf 1026906484464451612) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 98415820865550) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 1044919782924828684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023841377) (lf 891802890871013412) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10403094675) (lf 7896161321232462676012) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 127555362160708) (lf 101716973625493) (lf 101716973625493)) (node (lf 6778806307) (lf 7248478220) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 96762929381424) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 9150539933640156676168) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810925) (lf 8190993954647226564616) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117020816129196200) (lf 792711606990929934) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342701) (lf 1044943972181147718) (lf 3342701) (lf 3342701))) (node (node (lf 8412526040113757855906) (lf 1044933528968298504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 1152996279988027400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712114389) (lf 8781496937186935144468) (lf 16712114389) (lf 16712114389)) (lf 8265096191712208519192))) (node (node (node (lf 11208351879) (lf 7896071247040891846696) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 1112485875990003748) (lf 61026184060943) (lf 61026184060943)) (node (lf 103971162662587912732344344) (lf 96760244813836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926620958785) (lf 8560289139485441769508) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 117110136316053) (lf 1116987273641852972) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 16576643160) (lf 1564839) (lf 1564839)) (node (lf 1099005867797004452) (lf 140746079174668) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178813) (lf 1044931877553274928) (lf 3178813) (lf 3178813))) (node (node (lf 12617752724) (lf 9150593983432754987092) (lf 12617752724) (lf 12617752724)) (node (lf 139100905906333) (lf 7305604282303086018568) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314407980) (lf 78072573886478) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408249) (lf 1153052355081388120) (lf 3408249) (lf 3408249))) (node (node (lf 15503581351) (lf 7986298892) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 74774039199752) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023639) (lf 1071938082557493268) (lf 2023639) (lf 2023639)) (lf 9150611964845915668504))) (node (node (node (lf 900803497552822404) (lf 9150548923247225389096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 846775148047990832) (lf 1450033) (lf 1450033)) (node (lf 68725718556701) (lf 999895880608120844) (lf 68725718556701) (lf 68725718556701)) (node (lf 3252619) (lf 891816085010481194) (lf 3252619) (lf 3252619))) (node (node (lf 14429642887) (lf 8265006138411358617658) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 127555362193512) (lf 12416622745) (lf 12416622745)) (node (lf 9076870068535266164902) (lf 693632410759413774) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 1153024867290546236) (lf 3260743) (lf 3260743))) (node (node (lf 253977) (lf 1144037459111051360) (lf 253977) (lf 253977)) (node (lf 12819325087) (lf 74772696612872) (lf 12819325087) (lf 12819325087)) (node (lf 62129856946225) (lf 1044913185855602702) (lf 62129856946225) (lf 62129856946225)) (lf 6198808653873847435288)) (node (node (lf 101716705222821) (lf 12013240332) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989319) (lf 78069889089548) (lf 6375989319) (lf 6375989319)) (node (lf 17114816699) (lf 846761398515499034) (lf 17114816699) (lf 17114816699)) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 90117) (lf 6862999529118679597084) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 122053777408012) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731087) (lf 1044913185854963724) (lf 7449731087) (lf 7449731087)) (node (lf 70926889492541) (lf 999883785980379162) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106507) (lf 8486529186987256873000) (lf 106507) (lf 106507)) (node (lf 7583703085) (lf 135801497911344) (lf 7583703085) (lf 7583703085)) (node (lf 12839492374438441811996) (lf 103358656905228) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3178765) (lf 108856349327402) (lf 3178765) (lf 3178765))) (node (node (lf 5972893705) (lf 7822320312737077985344) (lf 5972893705) (lf 5972893705)) (node (lf 12416524441) (lf 140754065293420) (lf 12416524441) (lf 12416524441)) (node (lf 57731273498697) (lf 6936714440123032567822) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 1153024867290677308) (lf 3244363) (lf 3244363))) (node (node (lf 532509) (lf 9150621013826612281444) (lf 532509) (lf 532509)) (node (lf 1581121) (lf 1071931485487185928) (lf 1581121) (lf 1581121)) (node (lf 70926084186161) (lf 999877189850349582) (lf 70926084186161) (lf 70926084186161)) (lf 9150287705672744402968))) (node (node (node (lf 1335443) (lf 7896161312436369653788) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 666610813599121422) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295908500) (lf 1071938082556772364) (lf 14295908500) (lf 14295908500)) (node (lf 141304358887647) (lf 6936768495413189017636) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288457229) (lf 7379562415175108132908) (lf 3288457229) (lf 3288457229)) (node (lf 1532083) (lf 1112519962461585468) (lf 1532083) (lf 1532083)) (node (lf 70925010329693) (lf 140746078846988) (lf 70925010329693) (lf 70925010329693)) (node (lf 3293467) (lf 1153049056546455594) (lf 3293467) (lf 3293467))) (node (node (lf 837756402579759250) (lf 1035933474928508992) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 1152996279987568648) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129453998121) (lf 999877188910399502) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211615) (lf 130849266434116) (lf 3211615) (lf 3211615))) (node (node (lf 99517145063587) (lf 135798813179912) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231151792) (lf 8191201120230085984264) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1859795) (lf 81371108556820) (lf 1859795) (lf 1859795)) (lf 9371720692151699734552))) (node (node (node (lf 90169886703749) (lf 9298275991627431346204) (lf 90169886703749) (lf 90169886703749)) (node (lf 33538124849165) (lf 135799216373774) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287348761) (lf 792723697592205324) (lf 53332287348761) (lf 53332287348761)) (node (lf 70927023743073) (lf 90167201792036) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1220629) (lf 9371900847131911159852) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 135805658841156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 126459139874978) (lf 7248510988) (lf 126459139874978) (lf 126459139874978)) (node (lf 3440943) (lf 1071953475719954480) (lf 3440943) (lf 3440943))) (node (node (lf 6241361941) (lf 1035937872975020104) (lf 6241361941) (lf 6241361941)) (node (lf 139100906021037) (lf 666607514460258312) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742763) (lf 846754801177296910) (lf 7315742763) (lf 7315742763)) (node (lf 3285391) (lf 1044943972449714246) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 135798813720584) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 891787500258377736) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547861) (lf 1044916484390289428) (lf 16443547861) (lf 16443547861)) (lf 9371900836136794882072))) (node (node (node (lf 1122313) (lf 8412616109902717845544) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 98417297424420) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869907) (lf 6174359564) (lf 6241869907) (lf 6241869907)) (node (lf 141304358772929) (lf 1153011673151143972) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7822230218758660702340) (lf 9372080991117006307372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 16576774232) (lf 2023575) (lf 2023575)) (node (lf 1892455) (lf 6936642382528994508814) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 999895881548021808) (lf 3440961) (lf 3440961))) (node (node (lf 87421577519247) (lf 1117009263874408532) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808193998979228) (lf 6493992579054663139336) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 110620845065368920025317422) (lf 8191246159524894654478) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3187075) (lf 1044957166589247582) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999397) (lf 135801497583628) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 9445732839631948070920) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303956185273) (lf 84666959085594) (lf 141303956185273) (lf 141303956185273)) (lf 9372062965723380514840)))) (node (node (node (node (lf 155655) (lf 7084387479601361141788) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 127551335628812) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 693635708220506124) (lf 14430150867) (lf 14430150867)) (node (lf 114852675792889672658419772) (lf 1153006175592841242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3020136461) (lf 9150620980841263448104) (lf 3020136461) (lf 3020136461)) (node (lf 91882494649641645491191848) (lf 1112516663121346608) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 105785658228184424664121374) (lf 999902477677985804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293453) (lf 7248314410) (lf 3293453) (lf 3293453))) (node (node (lf 101165338640532) (lf 7896161332227578953792) (lf 101165338640532) (lf 101165338640532)) (node (lf 1531963) (lf 738665108095467528) (lf 1531963) (lf 1531963)) (node (lf 62129454243881) (lf 738668410388643854) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162451) (lf 1044943972181000260) (lf 3162451) (lf 3162451))) (node (node (lf 794689) (lf 1135043453861691504) (lf 794689) (lf 794689)) (node (lf 8657575997) (lf 7305703361494888349704) (lf 8657575997) (lf 8657575997)) (node (lf 2023669) (lf 1152999578523238414) (lf 2023669) (lf 2023669)) (lf 7822176175558769311768))) (node (node (node (lf 1409359877) (lf 9150539909450900865052) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 98415820488718) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232775721031) (lf 792718200033984524) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445881521099734106302) (lf 8560081973902582349860) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288440841) (lf 8486367059599694495788) (lf 3288440841) (lf 3288440841)) (node (lf 31339638464533) (lf 135802974158916) (lf 31339638464533) (lf 31339638464533)) (node (lf 70925010313305) (lf 1044943972181000204) (lf 70925010313305) (lf 70925010313305)) (node (lf 3227941) (lf 7305757426680649449520) (lf 3227941) (lf 3227941))) (node (node (lf 102265185853586) (lf 9298276011418640646208) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064438813) (lf 639585916695986184) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108608659625) (lf 6936768483318561112078) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408231) (lf 1071978764487606340) (lf 3408231) (lf 3408231))) (node (node (lf 125906229436579) (lf 1112485874110955528) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 891787497708224520) (lf 581699) (lf 581699)) (node (lf 8389599349) (lf 792714904183635988) (lf 8389599349) (lf 8389599349)) (lf 7822284261949826400280))) (node (node (node (lf 4764917767) (lf 7822194198753371848744) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 98416223518740) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287332377) (lf 90165859352588) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889590881) (lf 8560181053094384680996) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 83418980840616371656237060) (lf 8412724198492798189612) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 135802974339142) (lf 1564857) (lf 1564857)) (node (lf 59930430971941) (lf 122053039210508) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 8560181059691454447664) (lf 3473717) (lf 3473717))) (node (node (lf 33537050976269) (lf 9298276015816687157320) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472885) (lf 7305577260705321746440) (lf 139101174472885) (lf 139101174472885)) (node (lf 68726792478765) (lf 846754802519474190) (lf 68726792478765) (lf 68726792478765)) (node (lf 3482023) (lf 140746079043672) (lf 3482023) (lf 3482023))) (node (node (lf 11342766243) (lf 135799215603724) (lf 11342766243) (lf 11342766243)) (node (lf 126457260597382) (lf 999873890375893000) (lf 126457260597382) (lf 126457260597382)) (node (lf 991351) (lf 8560181044298291658772) (lf 991351) (lf 991351)) (lf 9371909843336049639448))) (node (node (node (lf 79791760605869319544422404) (lf 7896161319033439420456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403519221903) (lf 96765009592362) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376087579) (lf 130849266024460) (lf 6376087579) (lf 6376087579)) (node (lf 1157564759124410592) (lf 891809487940616234) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10671562903) (lf 9297996781644673400884) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 135804584968284) (lf 3825639449) (lf 3825639449)) (node (lf 131407277777123) (lf 666610816350584846) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 9445777897618454413360) (lf 3227973) (lf 3227973))) (node (node (lf 122608365592731) (lf 9150593984532266614870) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 738665111853760520) (lf 8523341871) (lf 8523341871)) (node (lf 17047609574) (lf 78071500308494) (lf 17047609574) (lf 17047609574)) (lf 3383707)) (node (node (lf 89464347826477860678582280) (lf 108863664209932) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012041) (lf 1152996279988355080) (lf 15638012041) (lf 15638012041)) (node (lf 1121531563521933496) (lf 7305703371390492999706) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 7084306414808068325404)))) (node (node (node (node (lf 548883) (lf 7379562406379015110684) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 7986839564) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51133264076883) (lf 846758097832804364) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153060609606975676) (lf 792723697592254500) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 81605370723245044522893318) (lf 9372080988917983051816) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 864788446912544936) (lf 1153019922709741616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 140202699579551) (lf 1153024867290284044) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326223) (lf 122052099637290) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 9298113881832055013440) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 74771354189832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642341) (lf 8781388847497343172622) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277145) (lf 6174736452) (lf 3277145) (lf 3277145))) (node (node (lf 11208532131) (lf 16576307212) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 8560081958509419560968) (lf 141300197744817) (lf 141300197744817)) (node (lf 2007219) (lf 738671708923527188) (lf 2007219) (lf 2007219)) (lf 8486258962213521129496))) (node (node (node (lf 2483134469) (lf 1008892085954936860) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723179) (lf 78073312083982) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553951382) (lf 84668301131788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105473) (lf 8560136017098110894116) (lf 2105473) (lf 2105473))) (node (node (lf 1543675923) (lf 9371810775139363586092) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 16576643140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17248821471) (lf 6174736396) (lf 17248821471) (lf 17248821471)) (node (lf 3457321) (lf 846773494217146416) (lf 3457321) (lf 3457321))) (node (node (lf 4093878299) (lf 8265096218100487585864) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311925) (lf 7305550239107557474312) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117020816129425576) (lf 792711605917188110) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244397) (lf 140746079174724) (lf 3244397) (lf 3244397))) (node (node (lf 99517413499013) (lf 98415418212360) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868501719538221060) (lf 1044909887320522760) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852564533) (lf 9445525680646158417940) (lf 7852564533) (lf 7852564533)) (lf 900803495874592792))) (node (node (node (lf 11208302727) (lf 9150359772062875484200) (lf 11208302727) (lf 11208302727)) (node (lf 103365905588388) (lf 98417296883748) (lf 103365905588388) (lf 103365905588388)) (node (lf 66526963769369) (lf 90167201529868) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889394241) (lf 1153011673150980132) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 86321931657349) (lf 8486529189186280128556) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 135802974470214) (lf 1564851) (lf 1564851)) (node (lf 128108474425509) (lf 1071984262045827084) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 1044931877553242160) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186389) (lf 8412724220483030745172) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996946589) (lf 693629112224530440) (lf 103915996946589) (lf 103915996946589)) (node (lf 68726792429613) (lf 78071500144654) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539315) (lf 1153049056546455640) (lf 3539315) (lf 3539315))) (node (node (lf 11745419427) (lf 98417296834572) (lf 11745419427) (lf 11745419427)) (node (lf 57729259987013) (lf 1152996279988191240) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040055) (lf 1044916484390486036) (lf 2040055) (lf 2040055)) (lf 9371954879332323426328))) (node (node (node (lf 110512261111941) (lf 9150539916047970631720) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071953480082833550) (lf 135805256138794) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725987057749) (lf 891809487940616204) (lf 68725987057749) (lf 68725987057749)) (node (lf 1157563659344150720) (lf 1044931877552914474) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 14429642899) (lf 954862084565925940) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 16576774236) (lf 8120639513) (lf 8120639513)) (node (lf 131407143297191) (lf 8781316789903305113614) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 1044938474623008828) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552427150) (lf 1035951067114553440) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 846751500763217928) (lf 12953575583) (lf 12953575583)) (node (lf 139654017630382) (lf 1071934784022446094) (lf 139654017630382) (lf 139654017630382)) (lf 774704902311346204)) (node (node (lf 97318121824393) (lf 7986675724) (lf 97318121824393) (lf 97318121824393)) (node (lf 876611) (lf 78068144259084) (lf 876611) (lf 876611)) (node (lf 8523833403) (lf 8560081968405024210970) (lf 8523833403) (lf 8523833403)) (lf 7379472334386467536924)))) (node (node (node (node (lf 1204357) (lf 7822320292945868685340) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 140746078707724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51133264076821) (lf 81370034634764) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 1044925280483098660) (lf 2089087) (lf 2089087))) (node (node (lf 11678236815) (lf 9297969755648862617644) (lf 11678236815) (lf 11678236815)) (node (lf 105564995944616) (lf 1044938479656304700) (lf 105564995944616) (lf 105564995944616)) (node (lf 1144037465621446814) (lf 122052099473420) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162395) (lf 127550328897578) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957988797898440714) (lf 9298167925027583557696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 999873890375270408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500738601) (lf 78069889318926) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277149) (lf 130849266401348) (lf 3277149) (lf 3277149))) (node (node (lf 55528894341157) (lf 74774776741896) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 846751501300236296) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023603) (lf 846758097832984596) (lf 2023603) (lf 2023603)) (lf 8412490000317058220056))) (node (node (node (lf 4630814725) (lf 9298185919634883772444) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 135799216209934) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287348821) (lf 84669643309068) (lf 53332287348821) (lf 53332287348821)) (node (lf 70927023841345) (lf 90165859614756) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14161191059) (lf 8265096202707324796972) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 135805256138820) (lf 134702591025301) (lf 134702591025301)) (node (lf 7181492323) (lf 130849266401292) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 96763197816880) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069837) (lf 9298113886230101524552) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 8559928836122088685576) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117020815994978472) (lf 8781442890692871716878) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3162479) (lf 108858899628102) (lf 3162479) (lf 3162479))) (node (node (lf 8412490009117514285188) (lf 1112516660436992008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 891787498916200456) (lf 1630279) (lf 1630279)) (node (lf 16712114357) (lf 9445579723841686962196) (lf 16712114357) (lf 16712114357)) (lf 8412670144302153367576))) (node (node (node (lf 13355835527) (lf 8265006128515753967656) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743823) (lf 98417297096740) (lf 34637770743823) (lf 34637770743823)) (node (lf 103972048137830297584173080) (lf 103358119886860) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 70926084087873) (lf 999889284478255140) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 99516339626117) (lf 1135001672419770412) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564823) (lf 135804584968280) (lf 1564823) (lf 1564823)) (node (lf 127558718603428) (lf 1153052355081388044) (lf 127558718603428) (lf 127558718603428)) (node (lf 3277117) (lf 96764271755312) (lf 3277117) (lf 3277117))) (node (node (lf 1302559) (lf 9371954912317672259668) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 693629115311538184) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788191944845590572) (lf 1071934784022282254) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424633) (lf 127550597431388) (lf 3424633) (lf 3424633))) (node (node (lf 8486285992611741450374) (lf 16576233484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1071931485487595528) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 738675005847797786) (lf 2039929) (lf 2039929)) (lf 1035911484695953432))) (node (node (node (lf 900812293645844612) (lf 1008898683024703528) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189365801) (lf 1112492473865175088) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861204) (lf 1044931877552914444) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3318163) (lf 1044938474622779434) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 9298023806540972556346) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1112519965414375528) (lf 16711622837) (lf 16711622837)) (node (lf 9076870067985174806694) (lf 6493947546356924235790) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 9445732868219250393148) (lf 3293511) (lf 3293511))) (node (node (lf 6509813785) (lf 9298276029010826690656) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 74772965048328) (lf 17114325179) (lf 17114325179)) (node (lf 70926084202601) (lf 78072574083086) (lf 70926084202601) (lf 70926084202601)) (lf 6346382606463792283672)) (node (node (lf 97318121808009) (lf 7986708492) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 891790796242665484) (lf 7449731143) (lf 7449731143)) (node (lf 2072701) (lf 8781496940485470027802) (lf 2072701) (lf 2072701)) (lf 774704905331245084))))) (node (node (node (node (node (lf 155653) (lf 7822230220953321111580) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 135804584968204) (lf 101716705222793) (lf 101716705222793)) (node (lf 1843401) (lf 78072573444108) (lf 1843401) (lf 1843401)) (node (lf 70926889361469) (lf 1044919782925172762) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122891) (lf 1026913081534218280) (lf 122891) (lf 122891)) (node (lf 4362477609) (lf 98418102599728) (lf 4362477609) (lf 4362477609)) (node (lf 1826911) (lf 891816085010481164) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 5906137130) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 8412616123096857378880) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 639585914816921608) (lf 16711622825) (lf 16711622825)) (node (lf 57731273498665) (lf 738668408778031118) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260747) (lf 9445804925813288452156) (lf 3260747) (lf 3260747))) (node (node (lf 794653) (lf 1117018059967430756) (lf 794653) (lf 794653)) (node (lf 8657575999) (lf 1152996279987814408) (lf 8657575999) (lf 8657575999)) (node (lf 70926084153393) (lf 9445732842930482954254) (lf 70926084153393) (lf 70926084153393)) (lf 7822131139562495524888))) (node (node (node (lf 89070240841860) (lf 8265096193911231774748) (lf 89070240841860) (lf 89070240841860)) (node (lf 33538393350187) (lf 666610818162524174) (lf 33538393350187) (lf 33538393350187)) (node (lf 16376307860) (lf 1153002877057400844) (lf 16376307860) (lf 16376307860)) (node (lf 141304358887615) (lf 792723700276658212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122889) (lf 7822284272944942678060) (lf 122889) (lf 122889)) (node (lf 1466531) (lf 1153024870713393212) (lf 1466531) (lf 1466531)) (node (lf 6510338141) (lf 108857557303308) (lf 6510338141) (lf 6510338141)) (node (lf 3326235) (lf 140746079174698) (lf 3326235) (lf 3326235))) (node (node (lf 86871888846994) (lf 1116998268758130752) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723839311931) (lf 5460875831733246869512) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500509225) (lf 1044913185855193102) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244383) (lf 140746079043652) (lf 3244383) (lf 3244383))) (node (node (lf 125905424130211) (lf 792708304630841352) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231119024) (lf 8560136001704948105224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859763) (lf 6936768486617095995412) (lf 1859763) (lf 1859763)) (lf 7822230218754297856024))) (node (node (node (lf 1105927) (lf 7896107270340352737310) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 1071955127135223822) (lf 59927477723173) (lf 59927477723173)) (node (lf 48934106505241) (lf 846766893925957644) (lf 48934106505241) (lf 48934106505241)) (node (lf 70927023743041) (lf 1071946878650187812) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 83418980732527781374738436) (lf 963864885774172204) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 140749501890628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 130849266434060) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 1153018270220582960) (lf 3211569) (lf 3211569))) (node (node (lf 4093878285) (lf 9150620998433449492552) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021021) (lf 6493920521460625080328) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449960491) (lf 846754801445732366) (lf 7449960491) (lf 7449960491)) (node (lf 3309935) (lf 1153030364848816198) (lf 3309935) (lf 3309935))) (node (node (lf 3154452519) (lf 78068748238860) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 8781541966586139164680) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443416757) (lf 81371108769812) (lf 16443416757) (lf 16443416757)) (lf 8265105198911463276568))) (node (node (node (lf 2751668233) (lf 8486403086197690269736) (lf 2751668233) (lf 2751668233)) (node (lf 131403519221927) (lf 135800692768804) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 122052099260428) (lf 8255152219) (lf 8255152219)) (node (lf 141304224751841) (lf 9445804912619148918820) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 7822230220957683957892) (lf 900815590502498350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 135805658841176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731273482311) (lf 666610814739972110) (lf 57731273482311) (lf 57731273482311)) (node (lf 3547567) (lf 9445732861622180626480) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076311) (lf 1135023662652325972) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592315) (lf 738665110243147784) (lf 4362592315) (lf 4362592315)) (node (lf 110621361578709332567638062) (lf 8560181040999756775438) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3219847) (lf 1071984262045859944) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 135802302988300) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012103) (lf 1044909887589253128) (lf 15638012103) (lf 15638012103)) (node (lf 1153058410315284712) (lf 84669643440154) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 9372080980121890029592)))) (node (node (node (node (lf 286727) (lf 7379535384781250838556) (lf 286727) (lf 286727)) (node (lf 8560118009301034123428) (lf 135805256138764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 738671705165299724) (lf 14430134419) (lf 14430134419)) (node (lf 141304224768189) (lf 1044919782925369370) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 9887652997285959254020) (lf 1116985074618597416) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524526761) (lf 98418102730800) (lf 97318524526761) (lf 97318524526761)) (node (lf 140202833862871) (lf 1044938474622779404) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 130849266237482) (lf 3326221) (lf 3326221))) (node (node (lf 101165338640520) (lf 8265096213702441074752) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064422427) (lf 74769609359368) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500755017) (lf 8191093037137563779086) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539287) (lf 108858899480644) (lf 3539287) (lf 3539287))) (node (node (lf 10625756967207314882584) (lf 1144050653250650224) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8657575985) (lf 792708307113869320) (lf 8657575985) (lf 8657575985)) (node (lf 2056437) (lf 6493947549655459119124) (lf 2056437) (lf 2056437)) (lf 7895963151853741735960))) (node (node (node (lf 2483101701) (lf 9298113862040845713436) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 806241099852414990) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038389123694614) (lf 846761396367736844) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445881521099733975230) (lf 792723701618835492) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 401421) (lf 864785693971841068) (lf 401421) (lf 401421)) (node (lf 33538661720085) (lf 12013207620) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321753) (lf 108858899480588) (lf 6510321753) (lf 6510321753)) (node (lf 3309861) (lf 846773492874969136) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 9372062987713613070400) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 6493893499862860808200) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835915945) (lf 792711604306575374) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309929) (lf 127550597431364) (lf 3309929) (lf 3309929))) (node (node (lf 99517413531813) (lf 98415418048520) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 74772696825864) (lf 680003) (lf 680003)) (node (lf 8121131093) (lf 792714904452071444) (lf 8121131093) (lf 8121131093)) (lf 8265006119719660945432))) (node (node (node (lf 4765048839) (lf 8264916056523206393896) (lf 4765048839) (lf 4765048839)) (node (lf 11812577444) (lf 98416223551508) (lf 11812577444) (lf 11812577444)) (node (lf 66526426865737) (lf 90166127788044) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926889590849) (lf 891802893421166628) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 86321931657363) (lf 1008900882047959084) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515687) (lf 1044943977214443590) (lf 1515687) (lf 1515687)) (node (lf 57731139018789) (lf 1071978764487606284) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 891809490490933296) (lf 3522869) (lf 3522869))) (node (node (lf 51129237020685) (lf 9372081006510169096264) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557073053) (lf 666607517547266056) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930661) (lf 9445579720543152078862) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359091) (lf 122053039210584) (lf 3359091) (lf 3359091))) (node (node (lf 11745435815) (lf 135799618306060) (lf 11745435815) (lf 11745435815)) (node (lf 126458200121478) (lf 1044909887320686600) (lf 126458200121478) (lf 126458200121478)) (node (lf 1040503) (lf 1044916484390453268) (lf 1040503) (lf 1040503)) (lf 1008889886931681304))) (node (node (node (lf 110511187370119) (lf 8265096200508301541416) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 135801497583658) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 140746078633996) (lf 68725987057755) (lf 68725987057755)) (node (lf 1157564759124410560) (lf 96762929217578) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10268893319) (lf 8265006135112823734324) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 127555362160732) (lf 8120639541) (lf 8120639541)) (node (lf 131407277777095) (lf 8191020979543525720078) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260741) (lf 1153018270220910640) (lf 3260741) (lf 3260741))) (node (node (lf 122606218043535) (lf 1035945569556414550) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8560027915313891016712) (lf 8523341855) (lf 8523341855)) (node (lf 16040902830) (lf 999877188910776334) (lf 16040902830) (lf 16040902830)) (lf 3441023)) (node (node (lf 89464347826477860678565896) (lf 135802974158860) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127556839325832) (lf 666610811518697484) (lf 127556839325832) (lf 127556839325832)) (node (lf 1153058410315186360) (lf 792718202718519322) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 7822176177757792567324)))) (node (node (node (node (lf 548899) (lf 7822284264148849655836) (lf 548899) (lf 548899)) (node (lf 8560118009301034107016) (lf 16576774156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933972369477) (lf 81368424022028) (lf 48933972369477) (lf 48933972369477)) (node (lf 140754468946108) (lf 846766893926006820) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 96217938911367) (lf 6862999537914772619308) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318457409704) (lf 1153018270221000752) (lf 97318457409704) (lf 97318457409704)) (node (lf 139653010940118) (lf 108856349327372) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227925) (lf 127550328864810) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 9371900858127027437632) (lf 50031738707987) (lf 50031738707987)) (node (lf 138001394393243) (lf 891787497707765768) (lf 138001394393243) (lf 138001394393243)) (node (lf 62129454227529) (lf 9445471634152094990350) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178845) (lf 122052099637316) (lf 3178845) (lf 3178845))) (node (node (lf 15235063971) (lf 16576774195) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 792708308456046600) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439)) (lf 756688307798474776))) (node (node (node (lf 4630618117) (lf 9298167905236374257692) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 135799216046094) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108003719927611542) (lf 84668569567244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70927023841401) (lf 846766897147379748) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1812111379) (lf 7822320301741961707564) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 122057803939908) (lf 103916265447589) (lf 103916265447589)) (node (lf 17181712606) (lf 122052099637260) (lf 17181712606) (lf 17181712606)) (node (lf 3522857) (lf 9445579739234849751088) (lf 3522857) (lf 3522857))) (node (node (lf 6241361947) (lf 8412670170690432434248) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311917) (lf 639585919782993928) (lf 68723839311917) (lf 68723839311917)) (node (lf 1049465172316979368) (lf 8191147080333092323342) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260781) (lf 108857825886278) (lf 3260781) (lf 3260781))) (node (node (lf 125906229436549) (lf 98415418245128) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 74774039003144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980582645) (lf 846758099980615700) (lf 16980582645) (lf 16980582645)) (lf 9298059816646293913624))) (node (node (node (lf 13355786375) (lf 9297933724652820332584) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 135800692228132) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 1071946878649925644) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926621089889) (lf 1044925280483508260) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 117108525703317) (lf 1026915280557473836) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466535) (lf 1112519963132674118) (lf 1466535) (lf 1466535)) (node (lf 134705812644005) (lf 1153049056546455564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391803) (lf 96764271722544) (lf 3391803) (lf 3391803))) (node (node (lf 10537353364) (lf 8486511196778003169364) (lf 10537353364) (lf 10537353364)) (node (lf 139100905971885) (lf 6493947543058389352456) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314408036) (lf 999877188910612494) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3252619) (lf 130849266565208) (lf 3252619) (lf 3252619))) (node (node (lf 15503515811) (lf 3422896140) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 999873890375925768) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089207) (lf 81371108966420) (lf 2089207) (lf 2089207)) (lf 8486529178191163850776))) (node (node (node (lf 110512261243017) (lf 8265105207707556298792) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 12013371434) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53332555767837) (lf 96762929217548) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 96764271394858) (lf 3162371) (lf 3162371))) (node (node (lf 10671546503) (lf 9150593965840568942644) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 1044957171353976926) (lf 12953526453) (lf 12953526453)) (node (lf 9076870068535266394278) (lf 9445399576558056931342) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 1153024867290513468) (lf 3211591) (lf 3211591))) (node (node (lf 2080612377) (lf 1117015860944175200) (lf 2080612377) (lf 2080612377)) (node (lf 17114341567) (lf 74771354435592) (lf 17114341567) (lf 17114341567)) (node (lf 62129856946281) (lf 1152999578523074574) (lf 62129856946281) (lf 62129856946281)) (lf 900825483422728203)) (node (node (lf 128104984289447) (lf 16576610316) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 792711602964119564) (lf 876635) (lf 876635)) (node (lf 17114833147) (lf 792718204060696602) (lf 17114833147) (lf 17114833147)) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335429) (lf 7896107269240841109532) (lf 1335429) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 140749501890572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972254741) (lf 999880487445102604) (lf 48933972254741) (lf 48933972254741)) (node (lf 70927023726687) (lf 90167201579044) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 95668115988614) (lf 7084387488397454164012) (lf 95668115988614) (lf 95668115988614)) (node (lf 434227) (lf 1112516663926652988) (lf 434227) (lf 434227)) (node (lf 139652943757470) (lf 127550328700940) (lf 139652943757470) (lf 139652943757470)) (node (lf 3195163) (lf 7248511018) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 9371954901322555981888) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 1044909887320064008) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139051561) (lf 891790796242894862) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293533) (lf 140746079010884) (lf 3293533) (lf 3293533))) (node (node (lf 88255274378863047984037892) (lf 135798812934152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118384) (lf 7305757404690416893960) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056419) (lf 81368424202260) (lf 2056419) (lf 2056419)) (lf 8486276976612030644248))) (node (node (node (lf 10000343173) (lf 1116978477548830748) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 999897533097164814) (lf 33538393350157) (lf 33538393350157)) (node (lf 66526426882133) (lf 1071941381091704844) (lf 66526426882133) (lf 66526426882133)) (node (lf 70927023808625) (lf 90166128050212) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10403111059) (lf 8412670155297269645356) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 12013371460) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 140746079010828) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 999895880608284720) (lf 3309867) (lf 3309867))) (node (node (lf 51131384569883) (lf 8486529204579442917448) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 639585921125171208) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449976939) (lf 9445525677347623534606) (lf 7449976939) (lf 7449976939)) (node (lf 3211631) (lf 1071965570348023878) (lf 3211631) (lf 3211631))) (node (node (lf 8412526037914533249156) (lf 74774038863880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 891787499184635912) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980549861) (lf 891794094777991188) (lf 16980549861) (lf 16980549861)) (lf 8486457120597125791768))) (node (node (node (lf 13355901063) (lf 8412580081105698816040) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 135800692441124) (lf 61026049810447) (lf 61026049810447)) (node (lf 103972048137830297584074776) (lf 4563746828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 116061638501487749844697152) (lf 1044925280752042020) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 6641530511650192507012) (lf 1144008871808729132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 127555362160728) (lf 2023615) (lf 2023615)) (node (lf 1099005867797004452) (lf 6051198666989325418510) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309885) (lf 1071953475720151088) (lf 3309885) (lf 3309885))) (node (node (lf 2080595983) (lf 1026937270790029396) (lf 2080595983) (lf 2080595983)) (node (lf 9298023808194401697964) (lf 693629115579973640) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1957999) (lf 1152999578522910734) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 1071984262045827164) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 96760446189580) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1152996279988224008) (lf 57730333745221) (lf 57730333745221)) (node (lf 70926621024345) (lf 8560027925209495666714) (lf 70926621024345) (lf 70926621024345)) (lf 9150620972045170425880))) (node (node (node (lf 7379454317793297612932) (lf 9150593959243499175976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 98418102403120) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839366271999406669852) (lf 96764271394828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3547567) (lf 103361341259818) (lf 3547567) (lf 3547567))) (node (node (lf 1677893641) (lf 954865383100809274) (lf 1677893641) (lf 1677893641)) (node (lf 12953526441) (lf 130853897093228) (lf 12953526441) (lf 12953526441)) (node (lf 1908841) (lf 693632412504244238) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1044938474891575356) (lf 3342663) (lf 3342663))) (node (node (lf 532511) (lf 9372063005305799114848) (lf 532511) (lf 532511)) (node (lf 12819226783) (lf 999873890375516168) (lf 12819226783) (lf 12819226783)) (node (lf 62129856913457) (lf 1071934784022478862) (lf 62129856913457) (lf 62129856913457)) (lf 7822122132363240767512)) (node (node (lf 128104984289445) (lf 16576643084) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181903) (lf 78071231266828) (lf 5302181903) (lf 5302181903)) (node (lf 68727732019293) (lf 9445579727140221845530) (lf 68727732019293) (lf 68727732019293)) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 8264952078723155656732) (lf 286725) (lf 286725)) (node (lf 128105521225897) (lf 127550328561676) (lf 128105521225897) (lf 128105521225897)) (node (lf 1835208) (lf 1071934784021839884) (lf 1835208) (lf 1835208)) (node (lf 68727329366109) (lf 1071941381092048922) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221195) (lf 9150611973642008690728) (lf 221195) (lf 221195)) (node (lf 7583703081) (lf 135801497944112) (lf 7583703081) (lf 7583703081)) (node (lf 105785658228184424664186958) (lf 103359999082508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244301) (lf 122052099473450) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 9298059838636526469184) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 666607512983797768) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 7305649321597894688782) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293515) (lf 108857557303364) (lf 3293515) (lf 3293515))) (node (node (lf 532505) (lf 1135032458745348196) (lf 532505) (lf 532505)) (node (lf 4362575921) (lf 6936768480020026228744) (lf 4362575921) (lf 4362575921)) (node (lf 13577380161132323209264) (lf 1044913186124136462) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 6346436649659320827928))) (node (node (node (lf 1089541) (lf 8412670146501176623132) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 806234502782550030) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 738675003700232204) (lf 1761367) (lf 1761367)) (node (lf 141304358756543) (lf 792723700545093668) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 401423) (lf 8265006130714777223212) (lf 401423) (lf 401423)) (node (lf 1466515) (lf 1153057306910392380) (lf 1466515) (lf 1466515)) (node (lf 6510338137) (lf 108857825738764) (lf 6510338137) (lf 6510338137)) (node (lf 3277089) (lf 1153052355081388074) (lf 3277089) (lf 3277089))) (node (node (lf 102265185861787) (lf 1135012667536048192) (lf 102265185861787) (lf 102265185861787)) (node (lf 33539064504365) (lf 5682236760618164142088) (lf 33539064504365) (lf 33539064504365)) (node (lf 108807456308923179341512744) (lf 78072573673486) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277151) (lf 1044957166320730180) (lf 3277151) (lf 3277151))) (node (node (lf 99517413499043) (lf 806241099449761800) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620096901296) (lf 846751503984590856) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1728691) (lf 792714902841458708) (lf 1728691) (lf 1728691)) (lf 7822257240352062128152))) (node (node (node (lf 4764803079) (lf 8412616104405159706654) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 98416223354900) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426882073) (lf 90164517175308) (lf 66526426882073) (lf 66526426882073)) (node (lf 70927023611969) (lf 1153011673150816292) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 83418980840616371656237074) (lf 9150548925446248644652) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123072213014) (lf 140754065293380) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930162520133) (lf 140746079043596) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375413) (lf 891809489148756016) (lf 3375413) (lf 3375413))) (node (node (lf 6241361933) (lf 1117002666804641864) (lf 6241361933) (lf 6241361933)) (node (lf 106115557138605) (lf 6936642379230459625480) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255266859) (lf 8191201123528620867598) (lf 8255266859) (lf 8255266859)) (node (lf 3342703) (lf 122052099670104) (lf 3342703) (lf 3342703))) (node (node (lf 6912548903) (lf 98415820259340) (lf 6912548903) (lf 6912548903)) (node (lf 126458200129735) (lf 9445624753240890982408) (lf 126458200129735) (lf 126458200129735)) (node (lf 9298276040562678857908) (lf 1071938082557165588) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 963853890657894424))) (node (node (node (lf 4899151881) (lf 900812291967615016) (lf 4899151881) (lf 4899151881)) (node (lf 105015240155279) (lf 96760446189610) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 127550328487948) (lf 6241869851) (lf 6241869851)) (node (lf 141304224555201) (lf 846773490995822634) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7822230220957885309060) (lf 7084387492795500675124) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543157) (lf 140749501890648) (lf 4362543157) (lf 4362543157)) (node (lf 61029942616135) (lf 7305577264003856629774) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 1044931877821808688) (lf 3178821) (lf 3178821))) (node (node (lf 105014032031887) (lf 1144030862041284692) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 7305649318299359805448) (lf 4228341807) (lf 4228341807)) (node (lf 110621361574202983892762670) (lf 891790798793261070) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3391869) (lf 1153049056546488424) (lf 3391869) (lf 3391869))) (node (node (lf 57727649128457) (lf 12013043724) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512009) (lf 8781695088973470040072) (lf 13490512009) (lf 13490512009)) (node (lf 9445854497302812360888) (lf 6936768489915630878746) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 7379409283991684235292)))) (node (node (node (node (lf 548871) (lf 8486340029205837201436) (lf 548871) (lf 548871)) (node (lf 8560081976655523119240) (lf 7248175116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117661972979858) (lf 81366679191564) (lf 117661972979858) (lf 117661972979858)) (node (lf 141304224719037) (lf 84669643849754) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1171471) (lf 1134999473396514856) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 135801498075184) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025162911) (lf 103361341259788) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 108857557303338) (lf 3162383) (lf 3162383))) (node (node (lf 101165338624136) (lf 8412670166292385923136) (lf 101165338624136) (lf 101165338624136)) (node (lf 67624059232299) (lf 792708304429219848) (lf 67624059232299) (lf 67624059232299)) (node (lf 66527500754985) (lf 8560027918612425900046) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211609) (lf 1071965570347876420) (lf 3211609) (lf 3211609))) (node (node (lf 1335331) (lf 1144052852273938544) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 792708307382304776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2007267) (lf 693635712649740308) (lf 2007267) (lf 2007267)) (lf 8264898033328603856920))) (node (node (node (lf 4630585349) (lf 9371900838335818137628) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 78069889392654) (lf 59926403964965) (lf 59926403964965)) (node (lf 122609976533143) (lf 84666958954508) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881518900173848766) (lf 9445525689442251440164) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 401417) (lf 9150449846254446313516) (lf 401417) (lf 401417)) (node (lf 93089501971846011145191444) (lf 16576610372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8657838173) (lf 1071965570347876364) (lf 8657838173) (lf 8657838173)) (node (lf 3326245) (lf 846773493143404592) (lf 3326245) (lf 3326245))) (node (node (lf 1946378261) (lf 9372081002112122585152) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860061) (lf 6936615357632695353352) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835670185) (lf 7305703364793423233038) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178861) (lf 1153049056546455620) (lf 3178861) (lf 3178861))) (node (node (lf 95119098552453) (lf 135798813392904) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042054213) (lf 74772965261320) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121131061) (lf 8191147083631627206676) (lf 8121131061) (lf 8121131061)) (lf 7822320290746845429784))) (node (node (node (lf 9597689991) (lf 8412490009113151242280) (lf 9597689991) (lf 9597689991)) (node (lf 12617908397) (lf 135799618895892) (lf 12617908397) (lf 12617908397)) (node (lf 48933972287513) (lf 999889283538255884) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889525345) (lf 1044925280483475492) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 99516071190675) (lf 9150593961442522431532) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515671) (lf 1112516664597741638) (lf 1515671) (lf 1515671)) (node (lf 64328745918533) (lf 1153043558988234764) (lf 64328745918533) (lf 64328745918533)) (node (lf 3424567) (lf 9445624775231123537968) (lf 3424567) (lf 3424567))) (node (node (lf 51131384569877) (lf 8265105231896812109908) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 666607517815701512) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129722662957) (lf 891790796243107854) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391859) (lf 1153043558988234840) (lf 3391859) (lf 3391859))) (node (node (lf 11342766215) (lf 98416625664012) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 74774039166984) (lf 1646665) (lf 1646665)) (node (lf 974951) (lf 81371108933652) (lf 974951) (lf 974951)) (lf 9150593950447406153752))) (node (node (node (lf 110512261111943) (lf 8412670153098246389800) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458745999) (lf 12013043754) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725718605909) (lf 846773490995822604) (lf 68725718605909) (lf 68725718605909)) (node (lf 1157564759124213952) (lf 96763197653034) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 14429659287) (lf 9298023803242437673012) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 135805256138844) (lf 8120705081) (lf 8120705081)) (node (lf 131407277777063) (lf 8559955861018387841038) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293509) (lf 1153024867290349628) (lf 3293509) (lf 3293509))) (node (node (lf 122608365592719) (lf 9150621006130030886998) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 738665112927502344) (lf 12953575611) (lf 12953575611)) (node (lf 17047609518) (lf 1044913185855569934) (lf 17047609518) (lf 17047609518)) (lf 3309953)) (node (node (lf 97318121824421) (lf 5905997836) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 693632409685573644) (lf 745551) (lf 745551)) (node (lf 8523849851) (lf 792718202986954778) (lf 8523849851) (lf 8523849851)) (lf 756690506821730332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265006121918684200988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 130853897093132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51133264076869) (lf 891794094777597964) (lf 51133264076869) (lf 51133264076869)) (node (lf 139105000128700) (lf 90164517224484) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10604372102) (lf 7084360466799689891884) (lf 10604372102) (lf 10604372102)) (node (lf 105564995961004) (lf 1153057306105086000) (lf 105564995961004) (lf 105564995961004)) (node (lf 123160269340830) (lf 5906137100) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277077) (lf 7248478250) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 1008911877164236864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 74772696367112) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 62129454227497) (lf 792711602964348942) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195229) (lf 127550328864836) (lf 3195229) (lf 3195229))) (node (node (lf 1017911383462019235) (lf 74770213339144) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728441) (lf 8781442887394336833544) (lf 141300197728441) (lf 141300197728441)) (node (lf 2023651) (lf 738671709997269012) (lf 2023651) (lf 2023651)) (lf 7822194189957278826520))) (node (node (node (lf 2483200005) (lf 9371954881531346681884) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350181) (lf 891811142040076302) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108007568553853078) (lf 999883785980035084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70927023841393) (lf 9445579732637779984420) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10134659219) (lf 8412616112101741101100) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 135804584968260) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 127550328864780) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 891809487940780080) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 954873079682203720) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 639585920051429384) (lf 33538661785629) (lf 33538661785629)) (node (lf 9150634525732254580904) (lf 8560081961807954444302) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309933) (lf 999907975236354118) (lf 3309933) (lf 3309933))) (node (node (lf 6641602578041397330052) (lf 135798813589512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 1071931485487398920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712114405) (lf 8560136008302017871892) (lf 16712114405) (lf 16712114405)) (lf 7896161310237346398232))) (node (node (node (lf 10134610055) (lf 7822284270745919422504) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060971) (lf 806241101328810020) (lf 61026184060971) (lf 61026184060971)) (node (lf 103972048137830297584173128) (lf 1153011673150554124) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 70926621089857) (lf 90167201988644) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 99516071190661) (lf 9298185928430976794668) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 12013240408) (lf 1466519) (lf 1466519)) (node (lf 134155989721314) (lf 130849266565132) (lf 134155989721314) (lf 134155989721314)) (node (lf 3440955) (lf 1153018270220746800) (lf 3440955) (lf 3440955))) (node (node (lf 12617752730) (lf 1008922872280514644) (lf 12617752730) (lf 12617752730)) (node (lf 139100905971869) (lf 693629113969360904) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429734148749317144620) (lf 1044913185855406094) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375481) (lf 140746079174744) (lf 3375481) (lf 3375481))) (node (node (lf 11745419399) (lf 12012830732) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 1044909887320719368) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023655) (lf 1044916484659019796) (lf 2023655) (lf 2023655)) (lf 1026904285441196056))) (node (node (node (lf 756688309476966532) (lf 8486466136592473571368) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 16576774186) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057693) (lf 96763197653004) (lf 68725987057693) (lf 68725987057693)) (node (lf 3187075) (lf 103358656905258) (lf 3187075) (lf 3187075))) (node (node (lf 14429708439) (lf 9298167918430513791028) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 135804585082974) (lf 12416622761) (lf 12416622761)) (node (lf 9076843046387410583718) (lf 6051225688587089690638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 103361341521980) (lf 3227975) (lf 3227975))) (node (node (lf 253981) (lf 1135030259722092640) (lf 253981) (lf 253981)) (node (lf 12819325103) (lf 891787497708011528) (lf 12819325103) (lf 12819325103)) (node (lf 70926084202605) (lf 999877188910809102) (lf 70926084202605) (lf 70926084202605)) (lf 1026937269984591883)) (node (node (lf 128104447402121) (lf 6174433292) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328519692063621130) (lf 846754799297871884) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980598971) (lf 9445525683944693301274) (lf 16980598971) (lf 16980598971)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1204359) (lf 900805694897848348) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 140746079264780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 1044916484389896204) (lf 51132995510293) (lf 51132995510293)) (node (lf 115457138711704186634747966) (lf 1071946878649974820) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1006739465) (lf 7822257251347178405932) (lf 1006739465) (lf 1006739465)) (node (lf 483379) (lf 135802303381564) (lf 483379) (lf 483379)) (node (lf 1843297) (lf 7248314380) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 122053039210538) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 8486529200181396406336) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 74774038544392) (lf 1548349) (lf 1548349)) (node (lf 66528037642313) (lf 78071231496206) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342685) (lf 127550328897604) (lf 3342685) (lf 3342685))) (node (node (lf 88255274414894044026257412) (lf 806222407751811080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545776) (lf 846751502642413576) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056403) (lf 81370034814996) (lf 2056403) (lf 2056403)) (lf 9150359763266782461976))) (node (node (node (lf 11074084997) (lf 1134992876326748188) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 1044933529370951694) (lf 59927477755949) (lf 59927477755949)) (node (lf 48934106603545) (lf 1153006175592333324) (lf 48934106603545) (lf 48934106603545)) (node (lf 70927023808609) (lf 999889283538518052) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 14161240211) (lf 954857686519414828) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460757) (lf 16576774212) (lf 134702859460757) (lf 134702859460757)) (node (lf 15369789603) (lf 122052099670028) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 1044931877553078320) (lf 3326251) (lf 3326251))) (node (node (lf 1946329101) (lf 1026930673720262728) (lf 1946329101) (lf 1946329101)) (node (lf 106115557187741) (lf 8781289765007005958152) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742819) (lf 846754799835119630) (lf 7315742819) (lf 7315742819)) (node (lf 3244399) (lf 1153030364848652358) (lf 3244399) (lf 3244399))) (node (node (lf 8412526040113556504708) (lf 98415418376200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8191246156226359771144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980549845) (lf 81369766592532) (lf 16980549845) (lf 16980549845)) (lf 954846691403137048))) (node (node (node (lf 13356032135) (lf 9150449844055423057960) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 1044933530847346724) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103972048137830297449857048) (lf 108856349114380) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304359002337) (lf 8781695104366632828964) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7822122132367603810436) (lf 9298276000423524368428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 135805256138840) (lf 1368215) (lf 1368215)) (node (lf 134155788370084) (lf 666610812995141646) (lf 134155788370084) (lf 134155788370084)) (node (lf 3350935) (lf 1153018270220779568) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 9150611997831264501844) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697948) (lf 693629116653715464) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856897071) (lf 891790797451083790) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473785) (lf 1153049056546455644) (lf 3473785) (lf 3473785))) (node (node (lf 26940786647049) (lf 98418102239244) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 8560289124092278980616) (lf 48933166948361) (lf 48933166948361)) (node (lf 113643749955258445950943288) (lf 738675008532152346) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1116976278525575192))) (node (node (node (lf 900812294652502150) (lf 9298167911833444024360) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288703017) (lf 135801497747504) (lf 3288703017) (lf 3288703017)) (node (lf 12839492374438441861148) (lf 1071953475719790604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3383707) (lf 1071960072789655594) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 9150593969139103825978) (lf 5972893717) (lf 5972893717)) (node (lf 12953526425) (lf 135805658841196) (lf 12953526425) (lf 12953526425)) (node (lf 62129454243941) (lf 693632415188598798) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162443) (lf 8781695117560772362300) (lf 3162443) (lf 3162443))) (node (node (lf 794655) (lf 9372081019704308629600) (lf 794655) (lf 794655)) (node (lf 17114325167) (lf 1044909887320309768) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186217) (lf 1152999578523107342) (lf 70926084186217) (lf 70926084186217)) (lf 8412417942723020161048)) (node (node (lf 101716168319113) (lf 122052099334156) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 78071499702284) (lf 7449862223) (lf 7449862223)) (node (lf 68727732019261) (lf 891797393312874522) (lf 68727732019261) (lf 68727732019261)) (lf 9297933718055750565916))))))
set_option maxRecDepth 524288 in
private def p27689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4066027803d00ed405e0568cce86370a8c1bc831aa02b05140998149186921e62e988788ae7167427b8572a02712bc23f431985460c62808c0ad164110d62ec8434a01f102c2d4500d83fe041c03b500b8bc60b923a7c74f0b11402601081baa00f007c04b5005895a11f27e1c0eb1f85400e16d839ca00303ac7a94fff839a09c234ac7550d293ff6018803919291a6e34d8ffb8ec61b9a7fcc30705c93fde02780988da717643694ff5837a0ae41724ff3849e1fc27f8c4ab08f53fbe2c7859d0c2d3fb6311856e9fd716d430b4fe98bee0c627f3c2ff07393f9619e86b70ec61b627f1c4a308fd1cd67d2872e8db71cd419e87430db51a3636f868c8d4f1d0c35347178eca1c5a7f0cf9d08fd3f7e0a4847e9fbb013c04b4fdb817204927ecc5d90baa12727ebc5d90baa12527eac2d50b4a13d2293c52707693f4e2f085a88d431d0c3504fd18c1a183c2d44fcf899638ea7e6c5591f971cdc38e4fc9854e0a940124fc79ef615627e2cf7907953f0e03d80790606042a7e0c031011a3dec2ab47378e521cda7dfc30302193ef607984329f6317541bd8fb08c5b1754316431785460c5a384c70907ed0c5e1bc83168bd3174c2f4452f8ba614ba2f6c5d30bd91cc63b287309ca7174c7294fbb860e394a7dcc1471bdd0c4e14f83129f6f0b6c1d246e98eca1ba26bac0a119011dae08b874b9efe1a0a297c52f1ae91b4e20584348d9b1a3436f86f08cfb1dac36941d183a213da2e0c6c905650d2e33e86cc85670a7415942c585420d2c17a85c105891ace3a586b29f6b318c09a8c288dc71b8c3adc75d0eb51d7e359874b0ebd1b2636487589c1b38340988cc08e9b174c2dd82fb0bcd19fe33f874d0b113ece25e84f68d931da43644fb18bf218b27d7c5a105c90b0e15082c29f5b3eac73a824718b13eae116822f18f93ea61248e669c2738b462182351c253e8611a85430ab109d62fa862a84e709cc16c82749f071a5c06241db8326076a34bc6ed0c331d0c34b46158c32163430a48738bb203bc205843290bf174c7c148598b7e185a42bc5d310e513862eb81d5098213d226dc85f10b210f442b43a789b6163c270410f882e10746754109821e0b3c08443a3874e0b2c1d14f83860a16e42f54f7d923a25e432b897c9eb324944c5863b13193d5e2e184d69ea70bfc086472d87360e4c172467b9f4e1324293c6ef0a4e19ec39647338e661bae3aa86ea9e7f0c042f64e9988be1c3e37487650e1d382e2e98d75860a17b2212c4c90afe2612211c4230b22109210ac58d0b3e1082107c20f059a08523e4c3050bd51f163e287c10f9210ec3e74879860e17b2439c3070bd51126220887910fa10ec4394441888221d421e886c88831104224886a8f8b1edc3e2843d0f711ede22084490f6d2b9e3f187cb087a1f0a379c5b70bc9124e07b8493070210cc2cf862c8d8b1a143b286c48d7b025c04c807b00f203dc1be83031ef119e62c08fa28cef2b9c7ab8f7d1f423d6429e867717a63c7435e8f3f07ca3eac7a986eb0aea19e43998fa28433022410c46bd9f423d641fd8f571e3a0ea429e8f7d031e008474c80890de6086435e867b0e0e0fdc7c18d75012e382c7a54fa58ec61ada7c1c6771f522f4a379cfa11f063d6233bcf571f423d6429e8f7d15ce0f3c1f583e71ea63cfc78e857509ce0eac1fd84c91f461cbc39986770cf21bcc37583c100020ed27d0cf571efa063c74c80890a863e8412a82190d6e19dc3738fa517a63eb40578ed69f5b3d5c74c8543031e02247be8fa104aa086435b86770dce3e945e9826b1f5235d27d5cf5715ce0f3c1f28f1d1f4e3d4a7d4c09f19793e9e1d484c9005e0ed27d2cf5715ce0f3c1f583e71ea63cfc78e83ab09920ed401a8cbc9f4713242ab4fa1997a008404c80a11ae93e7e3448f9d8e861c6a7c3cf871ae93e6e1d484d107693e661d484d100760ed27c9c67b0d79067e01d83a9076a067c7c0c6ef0d5b1ca435646b98eca1ae2348c6910d712b9e5738f1c9e9f151412b82189ca716d42f44ae79eae2b9c0448e9895cf394c01d8f811f323d2c65e8ae70dd619e43438f4e95cf3e4c72984d100760ea40cc802115ce0ed47ce8f3f079613cc26081969f3332f47ac853d1f26394c268803b07523e040108f9907963cfc1fd8f9b076a3e761e983d51ea63e5c5e94f9b89a200ec1d486e70dd619dc33c86ff0d0e1ccc1fb808d0ab611c47a54f999ca6066457384c103aa065a7cbc021003a3e56104807a9f273b5c0568cbc9f231d8c3794f898042007403d4e539f12394a7c7c5790aad3e362a185569f1332f47c480211f1a35d404c826b015a3b5a7c6c021003a028c04f8ed717a63e2e0fd807a9f133d6474c8f570a8602247c0818f1f06086435b86770d063d2c78e8cbd006a3d3e0a3808c9c1711842338f4f02d2382a7c3c0a119793e16101807a9f07008412a825d013235d27c0cf7d1ead1a3e3b1868e9eff1d8c34d46918eca1a427beccbd046a3a627bdc7370e521a2a355c7550d55034e06680d300493de62eb81d105c906c61a28158834b06940d880249eef0bfc0854f7583b213ea7b9cf731312145c4454f7389fe1414446450389fe140c4a34f7183a213d27b7c2e7053a066c19882b09edb03bc21941f5840e07d41724f6b80ba0f32274c2e706420e3a25bc4b709d106be0d081af0049) (q (ReplayFast.packedGroup 6 0xfec8495105a07e440e0b68096a1eb43d408b5101807613441da50ff8a8619d287ec6f70e0143ee2a186fea1f3150c1148218a1ef150c10c50f1a1e20eca35ec0550d7943d60088218a1e7107c39090f18e3641ba877c601095e120a876c2ed0b9943ae2649032a1d31adc18850e7816a439601c90c8a1c713d41e645f98e0a1c521bdc5f906f618aa83fc37902511c8601c907e8c171c8430550e184ba1a4286fcf9d07ed3f0e7e18078a00b105c8024f8f89a23e3a86ec6eb0765434e027903f03e6434a86dc15b1fb54366346808ca1af058c0b381f321ab0b94869c107203140a607b84369f1f14f47c7470f87661c3c22c41f783ee40a2868c467216a12947bf90468cf3150c33c50cf87fe19d285fc04f217e430a35ec3c90d7a0f2a866c13108d6057c24487230e4a1a7437b811700160efa81fc097207e0262865c40f0b51432620e90a70d2e0eca863d09901191a6634c871ea18b09b413782e4a187013c3a950c182da05bc17250bf812e02640838105207f0df481f50bd807e013c7c550bb881a10d2837c4a520dd06ae0d58024a173077429d50b7859605c285ac15f08d6045a859c545043142c602b805905c91d961fd8764a057059c81550af86f617e418c50ad820e40da855c0210379428620d90a0a153104407250a7883a4282852c05f05c9428e05a80c4a14303fc062509f894611ea34fc6950d3d039e2dd80e6a13b10ac84d45c581ba171406f42c385ee0b0a84dc3fb09ce0ef284cc6cd0621425e37b8718a12b10ac1df4fc18a8a06447e050938a8a1bfa848c6ff0e45423e27a908d8b4610ca834c3fb20d1039e17d85e881c3039c00d80e0a11707f414a46e586ee1b92844c41f0189421e20e83b2a10b0f4c8405083801a0f02840c4cd062141fe20f83b2a0fb19cc338907b8bea18c283cc37b0bf218c283bc4bd09e941d602b82e4a0e7102c21950718d420fda837c46108f94136230904ca0d313341e99068a0db3e44373506b899a0f8418850698622139c3738f910781419e24490658e4e1be282ad05520b9418e26881910ab61cd410c50438072410a830c05500f1417e3118494a0bb02d409c8116a0b70b9482cc0f101ea009282bc0b5022d1a4604986910431152620f80390a961524240871b0ed5415634d876aa0a7064410c50518b46137a827c4ed078d4136250847ca097015401250498e161c6280ed01d0431411e38a847ca08b40dc03b50438aae1ccc3b5501d8d7e1c22395c2510535130e0ca84c28e531ca43954fe98b3e10d27e0c25d04311b8636a86e09f5711843844f4f882e0eca3dbc19300491dbe0a6803101191dae20f83b48ed31d142b147679efe119c08b80130ce91d9627383c08ec70f043aec5630df71d1437d4753807e1d4a3aac1fb05351d4e0fd807689d709ac04c44d383ea0a62261c4d309d6130a3a8c22105351d3e27683ca83e707cc10282e48e87016c04b473b83fa0a6a293c3a90a4d1c0e075810c8d7b013c35e45738b2a15ca33dc0831f81187e018876a8bbf08fc80e45d187c219ea2e7c2231f55114e22987b6842f022410b421d8112087225bc5cf096d0ece1d483b2843f022410f421b8112086a1dcc0891e9d0ede1d483b6876b0ea41dc43b187520ec2188c3a907690a7e14f8310885b174421645cd8b96177a281c5cd0c3d046e043811a8233021c08c43bd87560ef21e0c3ab07810abe2808502822f021c08b429d853a0aba158c29d0561024e0428092877f0eac1df44e986ca13a2046c08301191b961518fe88d6b1b9435a46df8eba1c0a163c75d058d1afe36f86be8d5f1b7c35746a58dbe1a9234cc6df0d311a4e36f86928dff1d9437f47298ed21d3a390c7690ecd1b563b486d48e271ca43b746dd8e521b72388c7430e251c2e3aa87108def1d5437b44098ec6102233ac7630ce9005e3b180168e0f1d8c39d47058ec61c822c4c7530b111c0e3a8858888131c2c20443f78e0a0fda380c70307ed1bfe38083f68d9f1c1c1fb46758dfe0fda163c6cf058d005e33a80169f7b0ea41f084c9005e40ca7ddc5d31f7507462eb81d09f6710347de42758baa09d27d3c5d71f65124e2ea84928de7174c3794f3f8ba63cfa3e4c5d30f913dd61f08fa6863b0a8c18e46318baa18c2315c5d50c5517ae2e985ea8bcf174c2f345e58ba61792317c5d50c5d030615380c089ef175c27b4f6f8bae3dd227dc5d709f516ce2d98f6e9ee3175c7b844f58bae13d227cc5d709f1065e15281969edb17647b644318bb210c221cc5d9087110ce2ec8432886f176421b4fd58b363f523a0c56509161d04393c7430e4d1dae0418137016a1dac046504188560fdc1df87010eca1bd281fc26305c91d163948744a07b020c2a182351f8140ee30e8564a07309ac2b6503780a2014c17250358a7a1592819c3b520631ccc2ab46819906132464640818dbe1a0203fc07f00320202817c60908fd070610082e48373070400e81b8a05b01641368098a057058c172502984160b92813c3070ce11b4616386e50da13fae3378feb0ce11a763b2869ca04b008c07150238a7614e425e84faa043093c0e04ffb82d23fea80fcdf9185a04d46444df98262051c6fc501d84824072342c7650d0940761148c5a8e371c6c3a186eca037105c6b84ffba00e0492449c6090ab12246448887f0c7e224a35bcffb0d6d) (ReplayFast.packedGroup 6 0x17a2901c6e90e79480627385269e0b3ad489d8f04a3ff139c4c051fd88ce4012355c6ab0d7547ee20b904ca3f3033c01251f78152324a8abd1570ff547d6230847ea14704bc85151f38b7217928f8c3ab08c20fe433a51ef892218b28f6c3db22313e067c08310a3d7028c75a51e9810a01241eb9118a3cf118486750eb875243aa8f2c3db0ec9478e29e85750aad47860278fdd1f863fda372c3dd1de90d0e1a186e48d934774364875a824702e4091509580be1eda80fc3f92129157e077810a896f405480f41c98392157c25b46c785e2173233ec67d0d8d477e6c6813b182147762d782b0a3b7177466851d98cfa0c4a8ebc2351a014756233861ea3a716d42f251d198da33641178c56a39f17c418951cd86fe18ba8e5c3770639472611682351ca1471e1bf9128a38b0b7c13b51bf844e46fa8e1c3e50e9d16ee2dd82fb0bd5470612a82989c1304c40a38e08a37f090474b51bd846a02328ddc6eb0e013f0e1be807900f603d47e18107039a0b920fbc07b01ea07da8dcc03d021546de16f8270a36b0d341d151b3807e0ad40ff81b6a33b06441dc411988ce0c348ce8011023146c602d87430792056c2138488a35f15140c8822d0ac61d1c10c51ad80aa01ea8d5c0490ec946a6135912aa013006480451a7804213841e551a587f60f023aec3fb0eba0f028d1c5630e8f1afc3a351a187ce467e02a83ca8d4708b474543f387e2004c1f9919d061a1a8c7c9821ca33b0c3409e811aa3370af40db519980b61d3a8cbc15322291d0604b809902b609543a0519587be3d3a8c9c54322154646043854304660c341fb86cf0d423e4c08d801114c1463e0278fc31fb946361ec80470856419c1df518b88ce04d408b421782921294230902e82333dfc7d28119042e056c88d5189806a0eca1e0c0470781461e1d9871b08f5461637787370aa9460e0a39106a303102c07b8432881f02fc207517f8e3245f637583b0a2f70e540fc829aa14b0174852517982d204aa8bbc5dd07ba24e200ec023003a038a812c041204a06fa8bac05b07910e8617f83a0a2e70b6c165810ca157006485551718082038c8b7c023037945ae8558076a2870ff48a1515588560f4449851538b7e184277ec3810c5d343e77e8d051a1e13246884efd9dfa13342688d869dfb35642658d56913710cc22948698492226a432d15510d2141c4324e759cea3a841248e7a9ceb08d41188efc8e9702d4018811b0e96023211ec231047a3ea473a4237a2a645ac11b5153a2a645867d48c6f046631628a9d16118f938568a98c729143091c11a8e14912f225444b889b18a622761158c68913708c41218e1c912f225412282330492310244ac8951162226c19088a0912b225444e8329112d2256192833311293ea611a8fa8a2db0f7c1ec8f0a81d303b40748024a2d709048b0516989a2132c64e51678d9a02328b2c68b0119458e079802492b325646375161a2c23acc1218e2ca2c308f411c8e34846f43b4647823718a5457e0788024a2bb31442688cd0a2b70d2c2c45159859217aa431c04907fa024a28ec51d10c5455e2a687fea1db090411d823f18891d6e2d790ec8e931d6c3a451558a42142c4a2488b8a12147c291888a92d7175c2ea856a92b30914621495180ba0f2a4a7c04101b91f1626484cb14b5114e3e28453129e110c21f8958929f2544225896a88a711442298447129d3e9e2948fa6a227010407080df0542444a28ed1550a3a148c28a88868a3b4554446851d1309455628f85250a32221203ed03700f9218e4319155127e146c4a351558a2e14844a0486390ce21a42898862a2a731e42158c74a2a305a47ee514f8276119c08b514d80aa0f2287dc08921f5429e02483c081eb03d407580789c5704b406e4a5f94be38ac0568c5096db3e742414a5fa14e314405480a116da343c52f8e5ca2971c1437351498d1a1d1a8a3c30304213f1e7e3808ca28b10ac8a1c049077d4176233905ca283106c826513f8d060232866c3f908564332848c545212144f61d9871b08f9429e62881471ca9397e0b190d29cb3041c6eec2b701b929862a1821c94bf013c04c82551c36150c52f8027007a39046288d95046a023434586871f261a5410c8011214e393a52fc04f01323f741be8a6114be39646ee8e409cb301e403d80eb03e5377602780991c36150c044826b1cbe3f741e783e71c960fec6ee8d95227a39526eec3a9009e026470d82551fba0df40ad8a6114be434c0b1816d18a2377472c823508d643d289ec15b07521c8437386750ece11846ee81691cb144ee02784eaa273076427a5137804a3f240e982e4a26b0c1c0865133803200840df513187d201543a7512f8ce219bc2da87c8a25b17d432f86108be717cc189512b80b60262281c5ef0a050c6e08f831aa25317d43164fe388c23f8a88cc3ab2231449e1c086308d971cbc2ac46b38d661b2a83fd07f1fb5449602b872ca247109c82f512187ee3e7423d511f8ba614ca88ed04d08c2437a88dc25501351abe3578738a2331d9429e90fca22f06440ce4f9b80761adc7cd5033875213242c09032a22b05a47ed5113816e0b92888d0d3051a03ac80c510f8ed21b3a886d0910911442e2c08fbca213105c1e890f0a1eb021c2a187090d4a1afc87a4f819f02067233cc2290cf1441e017841707be401438d83b2a127))) (q (q (ReplayFast.packedGroup 6 0x4982941c721083e050c5b6cb6d0dd94a060af846b091545c605c81708ab3150c1148558a19f02248674389882245c211fc389047d49fe29e8558a4fb039401181bea4f70ae48b852798c2e19b213dc3fb04f549de230920aa4eb09f43774f9b9f364952939c4d104f943e62c090f8a4e305a43a1525b820e496a930c0ff24c109ee27384c90af214f41888f010a4e1bbc13d8768a4df00147bf918aa36f0b6c8db526d89a23e02935c5a309ad418e2a19062a4d3063c87b5267817a00923afc75f0b99499615082a50379498e20b90f0a4c300e420e870ea463139c91850818076420292fc2a1054a164c2d284d70379493616c8170843f0c2c10f500d82a604a20b6c16d201a4932244c42b0911497607582e4a4b70ae44a752598002495e7c8876491cb095c47252558a8608bc82950f98992150c11490f9000e3c02929c53d1e014946233924f826a4012926d18d02e143e633c873521f1492e20883b0a48f0ddc138416d807e013c0b69246a01b00fc027900d205548c62a29230a47700fc0ff923aa493008c0db5247a01a0b9213ec23b0e6e150c13e8f8ca11304d401780fd016a4222922c169200f401c09552418c0615627c6c2291f19415e097905684fb3e4c356911704fa414a36dc467248108fe11f85830c061b6c2ac5243857a0d72920c13508f948fe8f8923d8e2a085a823d1f109df11842528143083e411a0e0c1f10381076e27781daa4770ae40db4aa584ae08a4552448982be11ac2445191842e18247e641338266464291bc143246d48e605c8153129d48de20f906ea21b1184252910c954b42cc39a8aa4a46b134411d8556a4231d0c908912aa4670954895523184ae158a917c04f007e3f22916c04f00b60fb26c7c26701360dcc14b41b5827e04c40a38d8e835706d40d542c583720b1414d50159ede0f9427a4df9a02a37e2915c15923ee055a881c057220548a6233813b08fd489e02c903ea44b099c04d52238bae176402d83cc8817102c21052218296107472ac08d1b2b1b341d94ad78d7a01fa34dc7210d364172526ce55083e3652525ca4d083e105c5254a4d949a107456b520da41a1c8290fc6bd2256099c1318743009e00f48c690191f92041c86991dd232b175c1e646bda256099c3a1913b009e082410286bd00e60f2c1e48fd501ee3de235ec205041244ac13382630e8644ec0278fc90d7a47741e685d709c24652859c1912165433e2308545219d48760238ef0a41307e49045105809e44127cac04f007a3e5290dc2a7054604a290cc09702c640fa90bc169012d436e0a990daa42b02e40a98041057a0392909c5dd08bd1d76273875ca41f10d424e5209856a06e28fbc0b9025547a62c6859d09b947762ec80f705c9466e1ae811f06c5447e2eb911e84230a5414b82fd042140ee1ff903aa32b013c0f9807322bd45967c99164a3270e5414d518d820a40628b6c0eb207d4516075810aa26b0af40dc4f8180763e02879c3fb23d1415601c9054a0c708bc8314767810e1d9a873c3f923191d2e09b874aa12702248495069807641a2868c13521a1432609790e68a930fd42a450a787d63e52364c2ed0d910fce00a83f2a10b0ff48a2506b805e4652818c22923253ea61f1916c847b0c7c11e488b84823ea2432c88b10c9396601e8e58914309244504fb380764212204c02d20d50eb61d684088ed700e43b54f8f87d63e5a0e4c4ff03913c1617691dc9e070ff485345f381de44d21b4c3690be53c0681883109df719947dd4ef98bb23eca77ac3cf080d3bc61e987649ddf01541f381f69d6b039c2994e8181d605ca71bc3eb080d37f6101807e9b771cbc2ad4d4d88c21222649c22d20392ea620b83d1231114ae25e852b1ee12a9e020919a954b08ec7c746e5828643ca051ceef192648246a68c93006a028c78091f717522a9c552804f1fba3fdc7e1803f1c6e13346dd86870dd61b941884dbb992647dc5d4804f1a9a2a945538fdd1fee3f0c01e8dbb027e00fc71b8035011a08b47404d4d992600d40518f0123ee2ea41e783e71dea3bc46fe8dbb083a04fc8c490c90dce0284056800b1f223c146a64dfd9e0637f475a8efb08c23be275ad1f71752324c5538aa5014235347ee816f02da434c75a4f8b89ce158a781d1f71752324c0ad8fdd241137f68fb8ba907ce3bc477a8c931f1637f478186e70e0a482c77d91512411482e253842b07f21222781c3cf192600d40518f01062213247814f8ba3ee2ea41f38ef1192600d40518f01154e2a940508d4d1f16421471b90bf1d6b02b475a4f8ba3ee2ea41f38ef1192602846a68131079e028c78086e71efe3e4408b800b015a3c163b28f0483ef00fc7c540a39926482c75a81f7014547ae20e910083ef324c8f58dbb00623bd490791f717520fac5538aa5009e3f747fb837d1e0607dc01f8e371dde134420e83b50de21a343b78ef8a3d747dc5d483eb154e2a9401e91eb1a9a013c7ee8ff706fa07da908c37d04e147ae649920b23d53e1601f8f84a41f482c75a8c93044e3a02051c0a31a99482e9058c9323ee2ea4777803504120fac02a807b007e00f47818e371b7613441238ef90ed64836366876ea4173bd464991f717523bbc1f582091de20f44905807b007a36ec20e81591df2108c0a3881aa41747dc5d48c93009e48260508d4ca40f13ec29a5205860e) (ReplayFast.packedGroup 6 0x2e8404686870dd60c4426281ab04d600720d5c1fd223e0d2200ec0a9058a1ac44a88035164a2e8404686870dd60ecc0fe8311098a3a9c88f868b1f260074020825504c6099c87b81ab031e025c8af83888693026c7fa8098858b2c944a886b1015200d412582c5137626e45eb8b51028e0af404686870dd60c441d984c508224824899902522da025a162c6b104962c94054803503fa0a6c1a48b4f05890d264a886b1049607f414a826b05360e6418f80a9164a00d473292ef170a2dfc5c142c5811a1a1c3758311098a0b141a481b896ff13149294b2592a21ac40548221049208d45bf89a313422dcc0fe908b0536363c8bd826b04c60e641728b83170a015c881853d0aee48645be8b5307fe11ac254861d0e812546054895116d202a48e084c522ae02845924b4b87ca4bdc5a54b4f828e04fc5a74b25966e483459251c1806a0c4437880a10d1a2cdc0a3808ca2af1ac45b481fd015244d405092dc9d4f2dec20b8b78974305140a38ba086930d248ab4e658496399412a80351d4d422e110908b0d612da611a80a9260925460508b3a8d631ac4054803512a22da47cc86f10d1a02340a28131028e3e64377927b0136026402c8b7b136e26d45d08b5d23820e54815527b84aa3e6c5bd4b698152254401a927b011a1a1c3758b69076549ee054814716d547660fa82948d6302a401a86b109920c44378868d25ca02340508147166d1ac60548279006a4b94982854324f613447cc81911f364a5c37786f124da067c7c9868d038a0ba4530808d03d60d9c19785f102624764358527b815249ea982c0a116554b96054824724f7028459450a983ca445a7fac05905320dcc0d54f6fa23e4c121c4c1fd0082499488f80351fea0b9405c82b9258a3dbc299830707124b944a74ff5806a010489a8fc91bf2055c172808d05721a1c0de86eb004642a41d941ab8082499401080571fe900761f291750e8603dc203848f20e644ac133817100b607f402080b924f600940d581a9003a400414d5329872a0a62982d2bd037949ee0fe804124ca447c1f2805b0e8645d429d80f70be649ec81f4d93828e04fc6c952bd85424af27abc041057a44d45538023032a3d5c072527983222982897cf910d0543a61258aa69d4f2a9c89a818f098a43a487b4e6584960a520edc05903b51aae26892550d56445a730c035263a0c443778f931cca3a9c9958e609d4f091c9824ea38b1616542ea92789ccb399492a8ea68a63162c2cb85d309be14c23e4d07d225e1f242c686309cc339849948ea2a65714f426485751e0144fe8678151227d4ca67cc93278d6e42ca7c5c3fb1f15480e9018f74a64b0e9c980893ea64711ac80e5321a5ca0c42969d2d307be0f5479b531f89a24a5a968d2d107be0f5479a531d89a21324730531b8ede1b343b54bc1a6362f041ee83d317752f0698d8bcd07a22f0298dc3e107be0f5479c531987a22de298bc4010ce947067c986ad09a24702671c60119c54c56246856aa6271bb430c80ca8a6f137c29b531187ee3e74240530f8b3e18425a8cb51241a2f5a2a4c4c9046a2e145a18b7b0afe18040a68548a61b03ec065530b882e2f32984c53d0aee1552983c53d0aea1552982c2351c414c0e2ea8570a60313442648a5ea5ff091c52f45498a92155297ec2b705c94a4615e929096d32da420b8b6aa5f7164c2f484bca5f32e849068b46a5ef48349108bc896972d3c5a6916716954a469488aa6a44300d491051c1a4aa470488b52f59a12342c8b38d06a5bb2cbc01a8b3525ba2cda979cf99210e3372978c6b90431338e2bb927e8297052c671920d1a89052e0a5815119d54bbe89a8b72a5db1344929c57724a54bae0a5808ca26b092c89a52e98ba6175433852e7806a054404686870dd60c441d984c9082e35ba972c6f1025a4362971c15b01254b8620b88bc9f7b14f42ba8fbca3af091c8eb4fa38a863e8a5b0c42b1a992546123823516c11d3e276874f12a24b640fa45358a6a138c78152df87d246b28b3c035175205448b352dd882e054472a52db897a16f429d474f89da1d3c29c895100be178c17292d984d218942b844bd8a7614e425e84dea38307748e052d79a12407c68652d5828e404a969cbcb07a22efa968cbc907a22ef2809c60120254b3e01e91e0a59b488c02d803d1f92478291cc2bd24712b2e9118aca871300d41889189098a0e2284cc08d098a4262244c4a7091147d625291f4a59714f42ba8fa2a403132401a857507a648028b8c0b722e14b263008fc6a58f013c7c252c5832a0092158d15b05614b0e0ec84f8a58304c485a52bf8a86156a95ec2f505c93e062668f80a5771bac8404e6b846a39aa70ec239044e387282ac46720a94ae602d83cb256f44ac0ec9210a56b1c6c8fd52ada0d6119c95650878072421a959c10102720312958c0dd01c21354957c0bb08413f4e2d484d51fa54ab694786e6a55742bc24c52a98a7a443a953c4e3221d4a960ad8742a5470ae4070520f8b3e483a950c2551f354a7e15b8308a1ff022487f4fd385ca07047e98532a53b182409e847ea537150c58652999df20f3294bc3110e66156a94ac047203d4a4e29e91e6a523008c4a7528f8a7a0fec33a528d8a7a0fec37f528b883a428a944c467220d42263908697211149062a182332481046609e8118a50f49545b852858856)) (q (ReplayFast.packedGroup 6 0x3f743b4814b071200d401e921f0bfe051404686870dd60c44262930103f649940b68adf159e2ea457745ff953a2a6c73d90bf1f3638ca2d8c769071200d42d884c90d620c422d8c0a10ed20e240a585b125ce35e2187c5ff061e0cf23b4c14b0712007401a8249046a204c89d8ff704aa228473a8e7f1dde132429e85751cf20c441fd84e70ed21bba409c389049208d40508d188b6302846a44349807a01ec856807e82970e2400e803504120d2401f85b107d6429c03f90bd12a2014c02887e704421fcc29d84c506221bc4050868d029602323f9c30702151f9e40f829505360dc439683a08b6300741a4803f0fe616c400e8349007e082401a87e707d6429c03f8951003e014c02881070f360a842d3859324ca1084262932101c91f9e00e8349007e08241c492df07d63e3c20390a712a201fc00f8053020e408c4548669053209dc1bb837d025648ac6fc881302fa1f9a454c0e70bd216dc0de47f3809e429a3cdc2e504ca0a641ba856e8be3082496f45b1803a0d2401f82090442207c1f58f8f214e0a5414d895124760dc481b4349871200d42f883490f363e6426886f10d1a023409f8131028a16c46cd479b803a0e242f8834907d609440ac8d930fe50d2600e86cd069114d67c88534869317c43cd8349014226823cdc389006a3e64358c0a10de21a340468147028a35121a4c01d007a17c4104838901424b7c97a8d0284cb09941a445f191420e261c4879b0d6200740fd8a53049617c48618fdd01d621768bd810a8f371ac400e85f122760e2401a83a71fee3f7412a826313460c4437786f11f261a34046813f0302060c45b879b051a0a3c482892110ba0f9c27c891f0a16297c92a8da08f371e6c59288a8916f0e244d18035003a17c435883110de21a3404681830dde3e4c7fb826704c609541d3804f227600f490f84f9116e0a34147918d2032248448f885d020e3f2428582e514be495453948b78d6200742f8913b1fee098c90f84f9007a0e244d1803506221bc4346808d0306060413382551fba0e9c02788b70f3622a44698fc900ea03ac1cc884f21a62354730850b0aee2bea4d1d3010d6300742f88a5507120c7c01a86b106221bc4346808d027e04c40a389a31b2616c46cf46b1803a08242f884c513463f741f586b0964b0e548a24a5587d642f24d1c01d0be21b36027803d214d1ac629d807f060e45122f8c0a1071217c400e81fb0d62294c01a86cd13460c42366c035099233bc09f808d0d9a35ba529c24b006a3d5c89a812d21311b363669086937704fc04646b18be2092c00e86b10be2092c00e81fb1f1e2a9a2f8c389063e17c44dd80a1006a343c18886f10d1a023409f813119ba16c466f49bb814226ea514c1531fb526ee06185f107120c7c01a8d0f06221bc4346808d0262051c6858d210b630c443778f930d5a16c2212c5dd084926e625984068be30e2401a80a10be226847cc89a38de21a34046813f028e33aa4d0c03519ba04fc04686871a121bac97945f18712028418f8035018626847cc84d10dde1bc43568f930d1a023409881471a4216c67cd85430322445c94b819f14c216c417482b30be20d9c33e8312934300741f5820900fe041c01e8549214e011400f8389014225446808a271a0e40dc1c8829904aa09a41bb837d06fe344c80683fb19ee268437a83bf25ae109c24e49a18a8600d41d486850d7243ec0468113043525462eb85d30a7119961cc829a8713007411083890cca42f48618ff71fba0fac13380eb12a20b1601f81fb103e44d455390bf097e0b124a8c10b23660ad41ca9209097e135c2c685bd23360c741ae482185c60b44085481f85420a940db473b87321cea332c01d071244ec11a8247044200d452a8a531c3e14f47fb82550cca386c264857506221bbc3a2881f1f16386240fd13b1c3e386c2ba83e7264919967ee804f07d6082414d807f072a45b21c4c0a1003a088411a8389006a1324188866509fa07ec3768f9d103e337c09f8d1f09920c443768f9d083a0a6c1cc8d211a5212b43008482903f07ec7ab812d02a633e46908467200a347a2a4c3e723590e2611a8221003a0e2433285490d6307ec01f83eb214e45ec03f80510215199605091d6871308d4110801d071207ec5538f8f0a9302846924389803a091c52f803d048e088410490a705360e441ca80a11452289c81b434984d20b9200ec0350152007426483110de21a341a48389174202321c4c3490152092411a8b72869300d400e84c906221bc434686b101520d24995808d025a04c40a38389169e092c27e8f5703f207bc5ed89b7136a2d74135902b01350e2600e84c9069202a48e043498d62092c01a801d09920c443778737015208d45b483490a92268c4d08b4316f60e64372917b1b1e0a5c5be826322060b921a4cb69046a1ac41258035003a132418886ed1f3a1b9c27e80a9134626845bd8147069207740fc81ef07122e0c2758d8f20e90e264d089a30752020c29e920123ce2ddc5be90c10e850d261258f5702a62d4c233900516f10b162c584d6803b02a401a8b25058a00745d28145011a1a1c37583b326162f5a00ec2c5164a1ac4054803503fa00741a4808d0d0e1bac18884c525f205645a584070a76207c2a688210cca18521a4c13f028a2d1a0d5c05706e63dba00ec2c501521ac44a88b25006a) (ReplayFast.packedGroup 6 0xf3c7fb82631fba44ec07589cf2342423c8ba49cf819e25be4b78cab07ba32924b7c3d307a232da3fcc0cf19a20f7465c40f59fee095406787f912de454407a47f9939e3e6c3fc8c0e939f30843728cc292df332c7cd8c6481eb273c07a8f9b12dd273e61d8f9b185125be61090c9197125b64e889cf05c921de43b896d0a4225ba40fc03f103d16c62d88c3894c7013c5048a0d207d294e2cb8196934310ac88648d38dd60ed245bcaa102b2049244bcc1b1966432461a47f98dca318a3b4cc0d189a1b9462745ff894e4a122d8cc1f219232da162cc27181a432462540f5981e432463040cf819e00745a980f5007a16c40fd85ff04420b1440f8a77217d17fe2d881fb01ea00f490f8b53019e007401a8a5315f6023434386eb0622131493290bf15a62b8c5799167153d16c607a8ff704ce033c00e85b1220617fc3fc88b721a517fe067801d22763fdc12a8b530b62454442e910301ea099c01a808d0d161a1c7c986eb112e234c53245b1819e00747fb80f5243e099c7ee89a10bfe1fe445b876921a6051c0b18acf0b6208b474f8e971487129c86649a19fba3fdc13380f522e244ec067801d16a6487c01a89a102c6290c0468a9b14c6299653290d29487013c0968afb028e39645788af3207d268601a885d011a2a6c567485d828e2682146c1311c2103d67ee80cf003a03d4110828d1fba056c59287690dca1a6c2d8915116fd03d65a98ff704aa3f74067801d2276290c07a8afb036a430c125816310b92dfe72d822d1d3d0a3686181fb15fd03d607a8d971bb2368c1468dd696a70fac5a94aff81d63ddc14d4a9b87521a0c34392bb1535290e01a8a43011a24146ca4a7794ee08c454f4afd95fa2bfc1724a9da31a4352469d0811d4242cc7b2489795f2420453147f994ea08b4531467b81d605c2309c5a309e90a36993908081eb00d409f808d0d161a1c7c986eb210e3d5474b90b31ca1033e02783cf217a3fdc7ee826304ce2d4c1d3867b007a01ec03c80f5040a0a3414888a1080e3f24967858b0b2e065c01280d30172033c0b8831d09660d6c30987551bf2225c3fd87f90a2a2a7233dc3cf217a2d4c1d38fdd009e44ec46983dd07a619ec91186bd15ae46840758fd5207e0c1c28e467b9e763cf42ff8dc9099214f42ba813f0cf5234e1e78b531fee098c12a8fdd217a44ec4698b7395ae45d48d080eb09ea168c2198b69891e101a469c8d316e62dfc5b48dcd07a2372a5b4c035027e023434586871f261bac5b44b7f9ea20f447a14b739c9e0f447254b69a4aa47ac74a48d3a5fe234a5a9cff704c63f7485e913b1f2a082403f8537080e03ac3f99023097a45d42c88b51891e10ca5a5c13f22c92b7e123853d0aea19ea550c12b024a0cfc1a0829a8a6f174c2eb858b0b2e14da2ffc5ff048e08d470c4817902e20d431d8836914316547d7475591421d5254dcf651ec63d6c8678ea091a717fc1e988d292430af44904a4d828e04c45ae486790ca251c4a1850f10cd24860208ade81170284045486989fe3c0a045c8690116007401a8d4b1af6054404686870dd6406c1d94869814221a404581f709fa007401a892103f6294c678813f154121a605088689487373c9068f48920b107420b8dd490d307dc045801d006a3444526908081170284045475590d239f41168e348117007454d80a10115052e255921281170074482808b044207dc678814b1486290401f81fb0eaa0e441ca8399208a362c07d8d71210e10745a3c5dd09623a62482c0a112092d0e20f841d1e912c966cb822d1b4507e60fd900903721d4c154930c83df07e40f782e495f705140a38ef695bf0c441d984c5082249f2045c0a101152b3e72b8e4d1ca2396c95a8ba8811708840fb84fd003a35ec04580a9167a052c7778d671ae22ea43768f9d200a119c67f8a9b02a62b3a0a5c01d02952b3e0fd8f568d771bdc35d4a5580aa0f9c1e441f783ee007452a496b85be0b3408541d7a26e075c17247e7859a25aa0fbc7e7124202840fb4aa38c7620520fbc01d006a33c409f81f71543023434386eb210e35c20fbc01d07d6082403f8a431482088414a829b05fe0dc481b81f702952a6e6a582311a4d25ae16582768237046c008821c8fcf02843f3801d006a25ac1d98a4d8de21a3404681471af525ae00e8d71082e35ea3f3c96b063e39d44b58243063e088400e8a4d007a08241f590a7052a0a6c4a8807f00a601441b882ff0fce298c81b4a4d92d608c400e8d27003a2932539c6050905293604f8b8092d7293400e80a11a951e6e4b5879a949b2484110801d149a29560508d86949b08241f58f8f053625445538391072a0e6497d8348934740041b14921814224824d0c1311c1d248600e890581522cf2469ce5d045a3a8245bca77045a2992409c15d23151da674e822d1cad1ac68e48e968bff3a441168e4c8b6337941168dde8b33041482243898b3210820a5cd11045a349a00ec035003a0e243b485b122763fdc7ee82670296132499583110de21a34046813f026205146dc8dfb15422a8c72f414b8b6200747fb82551fba1da40a580350bfe1ac40a2808d0d161a1c7c986eb06220ecc7cc84c5149a00fc0fd90c301d6042c17c81bd031e43dc6d092211d291ac62ff876902960e2401a8db7027e023434386eb210e3bca2ffc5b1003a3fdc133826304aa)))) (q (q (q (ReplayFast.packedGroup 6 0x430c0678ff71fba3bbc5a9825504c6099c0758aa91d063c2c0b682e51b7a0be47fe813f1e1a46f42ba8235207a1a2c2628f9324d206f235ec0f503f61af23a8c87701ea07ec01f88ab09fa497c07a90c31fba03ac7fb8255009e42f41e781fb019e42fc81f82ff0eca1d4454f476589ce0fec29e85750ac61cf439f86850d721bdc3b2800d0ea20a4410c8d9c915703d40fd80cf1fee3f745a9826304ce056c55c8f271d1205b48a88f2d046a2b3a43bc485077603d485e83cf03f6430c067891f11563fdc7ee825504c6099c43b8aad1d0a05b46df8031027e3c648de82350ff121de1dd913b09fa3fdc13184f901ea430c7ee80eb09ce07ec01f804f08563f2481f830710ed22ae06788ab16a63c5a455c3fb0756020c067842b16a63a247ee854502b6443478f4291806226ea07ac0cf227603d456180f5019e488c5558ff714e22d4c12a8a5d157627a427383fb235e15d455f40f5819e44ec07a8ac101ea0a44067913b19410a4614880f5019e44ec7228f0f006644ac90f8e8d04aa371c1168f31169649523cec14d0ede3e7c8a0429181ea033c89d82911b8e328489d80cf0f3a3cac01e88ab23c2381c1e78a431e350a4689d80cf01ea328489d80cf01ea391409f913b019e3fdc746822d1fba056c12a8037011a1a2c3418f930e0a414c1fa861f1c0e3c6c8a8920b1e5503d607a804f052200f47e44291819e291c52d89e7019e3fdc5378255045a42cc7c9868b0ede2ac2099c467026503d607a8291243e033c64a8291124603d490f80cf1c7237fc01981311fee09547418545045a414c7c9868b237a3c32491c0f511573fdc7ee826321ad1e7688191050596434a35ec26304ce2a72148c0f5007a033c02782911fee3f7485392cf04c6099c0ad90d3193a0f3c86b9103192e30bc50b8c9a852303d401e921f019e013c89d8ff71fba429c967825504c6099c0ad90d3222213e41e790d7153a041488182910d7a1e7471f8e871c0600cc11681310ff202323cec4e70f3a22ac1168e3b142e376a455ce85142e378a3cec79d030e22aa35ec08307f60eac7448e411c0a3c9c2a28191045a4c8a35dc0890a8a0644649451d89c2065c84683cc858b248c0c387da81eb033c07a8c9f019e03d472180f516a60b140678f2d1fee099c1318fdd074e3c3435e83e722ea2b5c28e830723b90b167fb8b53019e099c12a80f51e5a1aec881910503e62a7c110919305892a7e6e28e8b1e320f5c79087f90edd1aee79686a31d163ca478c90b30d76299250bc46b142d2a6e3b387148ff3151434586831f263e443fc4a6587ae4272531c545234642ca50bc42b2416419484d47f9843200343b240f5819e03d425fc7f9097e311a3fcc2470ff103d60678b53074e013c53282050d7a3fdc7ee8255207e03d40758a63142d29965a9913b1fee3f741318a6507ce2dca532c0cf16a63fdc12a80f5074e285c5328a63a2763fdc13184f91fba056c0678a9b14c645445674a9b899615d454d80ff0fad285e64b8f17142e36fa532cfdd228a0c1c0678b531fee095407a913b04c613e40ad83a714ca2a7a07ac0f50a7a39046238d911c7215d409f83fb09ce02348a48562953f2a7c567cc9d1b863c7c8ea8e0494cb2d4c7ee9145060e44ec7fb826309f2033c07a83a722a229941e78acf1c82311c6c88e3f1c7204fc215808d225e426a567d145060e056c1d38a63153f132c2ba88851302143c4c24a638a7a298a54dcdc31b7a132c8ff4a6582b614f428e8a63993a3c2c7938f1f01060eac1fd89a0942f132c09f8ade923f03bc21b47f9845e31723b4c247097f08d470b42c5858a090c1188e16858b38c41168e7681eb03d460a8037188d03d601980311b21033e89d80cf058a07ec07a8a1714321fe207ac0f5058a430c083810503f600f490f80cf227612fc7fb826314c613e492f87f90b16165c50a89ed09ae1da244bc22f222d1fe607a804f20324634083903e8d9b11bc1d844bf8d9a03d2162c0f5019e44ec1628a19142e12fc1e792ce897f44ec06782c5009e315466b87f901310b1607a803d243e033c02790a7058a25bc07a921f2276013c01e90a71fee098c27c83a704aa033c25f8c4918a21da627384c90aea260225fc53d1f323e6c3778c5f18ce1d141fd84e70aea158a162c0f5243e44ec027803d214e3fdc13184f9074e099c7ee80cf18a6284450a8cad19a22a747e184e7099a0a4403a891f0fa903d616280f50ed212fc067913b18463bbc6578cbb219230f48a885ff19990b1607a82c50ed30f3c85e80cf16a631441ee8c4a897f3fdc131825516a63f74067913b0ed2430c0fd8eef01d613e48a2830714ca14f425f8c1f182e13242ba83fb09ce158c2d8c73d0e7e1ba437b831100021d9225fc0cf16a61da40fd8eef1fba430c0758ff704c644ec27c9145060e299417f82f9007e056c1338039153645442d884c926560c4411086ef037206dc39b84bf09ae4c1c2c685bd063a225c1ae869b0c1230b254dc03915361d449954a9b996e32ac2ff8cc894cb30846568cb919a2139c8648c3b22a2332c21b842b10ed1da607a82c5819e1da48a882c493a313347ad491f830e247a4e7c54318d51fe69508c6a81eb3fdc7ee8b5304aa03d41e787f914ca273c4e88a7796d245d2532c3cf019e2b5c03f81dd0d56319c1e98c5e8d5700ec11786aa93a3) (ReplayFast.packedGroup 6 0x46e08d873891cf225c3578f8c8563046c38f40c59dbe2a544738ecf190203146d98a93152e375415848e79aea34f464081471d8a239c7728ed717521bb47ce80a9200a2e6423391511bed239e76b8edf08c23b144738b9923063202473c8e71d9e03146d98a93152e375454acd751a792a468b9867a91d711846e4923c91cf32041fc80a901422e6469e8fdd1d8a056c76b8d031dbd03160628ec49023425c8a0480982be11ac87348038f7e1e2c29087c08e9708bc7e043b7a0da0eda09bc0b5007204dc7c191888e930f4484242eb848e234a062cc81007204fc76f841f018a3b94878923708c202841e78ed70e32441c69e83dd01fe1e7434a86eb1732013c77580cb0ed63e140cd8e2e818b3b7c64082eb1dae0f7c1ee83d117323bac76782eb079e01541e48a95152202847c28d3d1c5e3bb43a19151048e123c0628df685d702840548d3d17323f748a8815b0d3637da158c0a91731032607f90a2818b02d4233841f029a00c43b788d30e96187c34186870d12133c26884c702b61a547ce8497018a0324240842706520bac2fe83ad056109b6136902a8b0f1d242c345299ece4c74797433b85420bdc172433986e605ca19bc37f20f50cb6294907686570cac1938339066e2042195c32b10060cec475432b865a0cac40446e386720cb447345c18b5e17043ad438f871e1b8c3ad43319f5a384a191c323066a0cc4475498f9a923d644c789288eab2e9c3aa8c45045e316a6dac2cd05be04320efc1df03ce297a6c8c147027e36d211ec23d1b8d352630d8d9095f719046a4422d847208b20f8c3d315f5076e0f881da9bff0f9c9664dfb849645ea6fcc1d9202937961d590928447088c8ce4de3817241fa6efc3eb258d102e2dc840a92d303dc4b440f381e642ea3a0c3ff0e81376e8528fc49bb3022480e4dd787f6446252ec54521fa2972647c3d925292e9e5d38eb3015a323a6eac3e7259d374e0ae8d4b895a105c2339005227a49bc38a47b7817241fc3db4ba79a96374c5d34d4b819e352c0508c8e9ba702a46474dcd87ca101a6e5c4b3058537261d5928e9b8f222c73e82271d65363e10192de9a8f13ac02b826b1b1e4762645c4eb205a44925d1c38d01450b0e64580a11a8e02a40568ba28347068c1614ba39d62033c5d14969891e41ca366c4c90a7a0ea439886e90dfe1b349834963926e1efc22a89629227371c48989150ca225a2489c6370c8a244a6e3c965122218ec4b34dc584823872484cd911b2a24222fbc54318c10d6e1ad83630bee0c722c2cdc51e5a3ccc2c28ec09b8b371475f857f1d8937162c185811e5d370e2ee89629b7f10d42d184f69b7b43e463146fba3561bec6db4db98b0225726dbc57509ce14f41fd85629b47357c1e98d6e9b4345a46234d9f8036007c03d4d9d8d7e09c26cdcd971932106c60a4d97883a105c60d4d95931e3d646c9c98f1b2536466ca8f59131e36426cac63d0c8a18dc4954d938ca226424c7c6570c82263a6c8c63d0c6a249a4c7c64d131d352631a863f1235351675c8ed1083e36aa694c2d70b4e10ca457c63d0c8a22ba692c8ad11b618ec46e48d3806a234a68ccd1922b9234e469808c9a3313242668c529a270f3c00e4d03885612845d4914b1a99340680f90652415049e915812699f3485c0b4924500b2491c04d4cf78b7217aa66fc1690931324e0ea84c109ed2aee06781f69083100421590672285157e17f855e8f6f108c05c925b07122e8401f9037108204143db82e49083108c05c821524722aea1c4c58b071120f6420883d0c7e20ca121cc9319be2464322897c845b090c1168e6699bf190c32d892c9927195c32a863d123906fe02082bd037d31464f889f909422802076c0eb01da025a35fc09906fa025a352c6a5198204fc6e946a58286051c60f411b8d4a1afc08d4ba580b60f2a53acf911e05207e508822714e90fce0fd881e82670fcc09942a5854a0a9c01e904a9743164c2d38420970b037c17c80e496ff08c489f431581720c54806429182920a42313c6730cde178c31382e496e70f7c00e4b698496490a5a9c14319312d2e0fe9134964b13149254afba6564b2c00092570e5d2b7e0198b6495af02e40ab4acf8082092c0fe82bd01ca008c5534abb863204a254fc23321ed2a7698983b2953342bc24e48d391a61a1a538cf9321ed29be0b484968e77092c39d4a5d808e479252dc6f90e4e121a523c1690249290e0b491f6942f02e480649bb8e5e155a491c04711570fec8f64877a1b21ce23fccf7520da48723b2c60126111cfe123931a8d7b41c482e42918c12120a0b6c46121cd03d62bb861d0fc1033e89d80cf02da2b0c07a816d019e44ec79840f582da03d486180fb019e44ec5608e8d1fee095435e8f1b1942371c0188235027e0a4434586871f261a5487b8011018a106c79146d78a7a0fec2b1873d0e7e1ae437b908321ed05b60b680cf157e05b40678a710a8a488c55583fb0b2e162c16880f5217a0f3c0fd90c31fee3f745a98255228a27a455d84d7226a08d4273857515321fe42b181450e7a46f435c800721ed0c4e36b831282db05b43b280cf193d1d960b680f5019e1d947778c948ecb05b45a983fb075614f40678ff704aa327462e8c9709ce15d40448563221e1cfc37b8a6519364544617846719311d46000901e82db1d4407a81fb007e)) (q (ReplayFast.packedGroup 6 0x1cc7e4427783a215741528fd50b4a164c26c84dd07e6269c06782c904ee0f3c2f5851b05a707dc5044277934e0b4c0e8855d05aa033c13b8299054a3f542d2859309b21374164807f0672179c1578a09014228fa19cc9a7080e033c2c982c90b4e0b5c15182a1054e0e64259842102160ce401e922b01c90a9615284d9934e07442ae80cf05aa0b4c2cd84d887e707442ae89a7019e0b54169859b07e6136677781fb0d560fac811827709b10fce1f98abc89b3101c14c86690ec10fce0e8855d0b4a164c26f82a50f8a2ae47ea8575234226042738aa8854b16942c984df134e07442ae82c905ae0fac10482a5237201fa152c5a505aa0fac1048549240d07460e889e7134e033c33181d1854a07444d380cf0b260b5416982c90b4e0b5c21083f3080e12cc57e8ae115e217a45808417142245dc0458af907a244c456843f3934e0a9450883cf019e022a152c1d1134e169c2c98421019e168416a82d30592166c16b82a305420a9c1528eef07e607ec01f86ab0442092c1f58617080e01fc259810b074217a40728299204614e4096922b04aa15a40ad84d90a3e00d404686830d1e14344318a368a3f27c41e889ea89b3022c4848a1c854b269c0e885a50b26137c50087c5019e0b5416485a70bd6108451582a5079e0f9c04589eb09ee274c7d9851b00761bbc0ee89d70d5a225a152c593059217ac2d282d509b213dc1528a4b12ba257c28f8934945728245768a5f15ba051c513c41705d528062c982c907d60824203853b096617a24efd06d0e9107464ef81d1140227aa355c9a703f62a2a0e8c9df134e033c0e88663814228c20e8c0cf03a20f9c28641d1819e07440508a4483a3033c0e880a1145507460e882550d55074620385a50b420b4c2b6856f0c5a198c14c8d29041245340e846ab819e143477786ab0142289a355c5a700aa0f247b6807f014207743558a40940301541f38d290791277e4d380cf13be28f40508a0093bf29a44f38a69150a05844f883d113bd2a164d380cf138d29a60508a37934e033c5188a3907a2022a286c0a1146d13662d285930a1a0abc0fd84d894c70a8c1539178933f0284054899e94af11846804a2d89ce298a4efc9f913e2280462884611081269e54289a714d2295c9178a2d13bd32066a48d95125d29a6534819904992a3620b81030f5d2a1605489de9503164c8ac4a7d899a213a516c0a1145929a65468a69045e06642d2859309be29f42688a8514fa164c2d38a8108424b82637c4e314c52e1e1f0808a96a700d49954a95894a3532383c72f0e0e36da473c4cb11cd1d862c982c90bd11ad635a87610d8d2a2e01f925e8f8b4c043e28ab8822b0454530496192c224f463b4a7b94f639a411a8c7094f708a41208c5c94f325bc64e4a59828e3ed409a8c27045e30ea433c86718e10dd61ba862c92e325c45a98c14825f06d41988c35025e306a284c2410a112236640860118f90cc60a18135181504e609c8c2a84770cc411d888c930708a46314971828e04fc6e04961927a02a45c74945814202b46994943845e318a49ec0af015a2c62284c2351cdd11d623a8508911b08a46204889815a2962433cc7507a231ca432ca8b015a2832421cdc5066120f6706883d028e30e241dc0ad107520f609a8e0c9077028469b483793fa02a44db483185c2489a413cb0f18f607946214667815a029c5ff45099076209c239883088f3199c1d1447780c60432112cba718fa089463442af855e142223ac47908ea11dc4b0447992a611e44b8473986e605c20ddc193037507ce0f983488a2320f4288864f0c6e20da288c8430caa20d2286c51110ce21942868525111114561b885d703b24af2288c86710ca2624288888c855f0abc28a89450a26250a36ac01d174d146631a88808a13146428489810a3e260a284c50d0a12261228cc941127a141c49f45158a2a14644c4451b8a363dcc4c287391305073e0a482450c122a520a7c609029e107c41640d781ae47e20e5c1cf03951b0636a86c08c3f0f448fd9097203d00ae015841b256508b6757822d1c1e34aa116cc6f1c2e08b430f8c6f028e29ec53c91e1259e3aa401f8da51c46107c1758ba68c3f38146818b86845b31bc7548147045a02a45c38fdd22a2056c6f38d4b1d5908b653d8a79079e381c5c38fdd23c24544967815b007e379c6d28e2308ce08b430f4e07879e0f547038eaa9c2f02a45c34e13895618049144e118c023f8a707c0a118dd381e756802f020612b420b83df0e1e109c05291751a5505de23084a5220e05dc8734e05815231ba681c3e71d563ab475483cf058610ac1fc8eaf18de128423084171a0600d438781752279380e0fb8c8c8397072c01242eb89a20baa6fbc3a9219d21de01a8877259537561f0801c8eb71d0c04b8057086d1d662d7875b0c17182c3ac4dc789a2132c78f4db3a10a41b47cc4d758a8a438269ec3dd24c5311612e86fa91ef3f3c78b432191ee0c8448d4735805a42a210ec5430322156c39a821c9733105c8bf8482952f12bc25884a91e8d2a567cc8a930dda0fd47f04a9380764c7a443c46703223762442c6690969220e2d1858f08411ce628588868a371ce428d88850a02222228dc51b0a1e26022c3c5870b991ce629085070a26220a260cbc11e2e3ea45d943c59df200941e280f9086d07560ea84c1032d) (ReplayFast.packedGroup 6 0xc8c44a47b7817201043db80e49cc3477485283c89103050c23e485b9102216a72fc3812251220643f863b11013976213904e87970f2c04b4e5b88ce393e1ee8e3c83ab0754726c03d1c9511f63b5871b08f9210625688408c53107c01c913c883318a458e44138832104c36f41cb839608322ccc03d0b3138f62568e4490232044842438d871a12bc48b46299c7a078458546218c52188425a4e4b81720092722c417227907960f28e2c8d3f1a7c82e4e1b805e43c256bc04101c62b5c70d4e43871a32f2720cd9b1966325c20f8c189c7f188c25984989c7b077c413439f83ae0e7a71cc24b1ead38d620b84c9076115ce31485728a8f34446364469811211a42a34e3388ce4a72718c01b22dd344609a84672025242620d890896df34445b74bc99ad6033c5e44d0b97a2033c6b94b6b9a16033c5b54e2f9a62105c699449ba29e056c24d4e2389c615aa5b1d28716c538861858a609a23033c6884b2589ce2c9270fcd79019e2f5a70ec0050621386e95191129c33064453a4a998c12028a521d197148605a454c4acf83fa2b3a4e9c60913a61bfa70bc191045e2982707c0fd18312e8e5d180c5071608b2515cd59019e3b0237fc6091fbd151e2a386fe819305245154037806e03225d1c387174519961258664964b01245924e0d8c2a20fa703c269052a0a641c88250964b09742a286b294eb42047c086e70a1629d200bc03b002d28b612e8a2c959f44d45928ace88fb107c23e4e05840e4ca26f3c7190d2a031a6e9c5d72605373e860839e9b8f05448174dc58ad20cda6e0cbad019e35422b8c1d50ae104562e1900e802f150c0c88f990dde1b9c7c98675022a005a6a2c51308bd032e6a280cb1d7610746d640cb882e106c6d340c7819600140634da5884e29521d7c3af003936761bf81d69b2b0eac23090408e0f1c1c8f14d9389c629d2163c1311f71078e0f182c683db14840f64d91939a1b945024b43839a15b2482cb43120a373a6c7c2cf200535362c085791dfd182e25284a7196517366108c0f0452304217bc2cd05ee2d42177c5ab05de182c2e646b5a2021ccc91a42f185a20b741ce41eb9d723b542688e24838f0bc40e3850f0d6a07aa6a5cc7501522e326a1c035218d34ae16782df0425340e03183ec9927367404c4c518152327a420c46102c2210251ec3d1003917fe1e885fe8dc7051c51e433987560ce219ac3350dc5304e3228d9289130fe42444aed81fe2bb25e6c2ff22892e7e4498eac8c4f4ba43134a5d8112297208ccf7f02312a7601c8a9c96a325448114b01826a374a57ec1351a952be60a190a0861f08cc1874af18ba63a8a576c03925152b861d5928c95bb123c0b84ad1870247ba566ca7b1d823a2c1138c9e8d4712fc64f86a31c85179e1c08274871f0b242c985e685cf02b406240d581aa108a122c2e7071d08ae566824504563a92566ce63046638820f6c2f103d902ae05580c4951b16f426b4a09859e3eda467ca5f048e0914646475f81c24abc06e41418ebe05140a481411835217e42f8a0911a218f44674a8b9a6e07dc6ab4a098c861954470485f91b2237431f88cc813f02ac04f8d328a73082429c47638b76217c07142d985b2189427a46b387f61d8a14ec303141104e609f813918ed07a617481e90d660a72542cc11028631da3afcd91147a32220f6c75f03d92a06028926694ef3b4c6b780cf17991c068be870094e70bfc1b8859b05ca03bc24e470d86e60dc404d434b86961c32534c0f716a1292e2c8926a948b42941e6439fa1620272159c67d05650d1e17a8347073d29062eb81d905c928fe2b581d90add28f60a18149182528de6498024945712bc5394a1d9e42371c71e4843810e0ea495645cf815a0284696423b8476210c63485cf18a508ee421823a94230f7c0fb4a09839a166a500c0ad16a925fe4ba89770c9a245a4bec3d1210d0f1e2ec85d7078d24764be897f0c9a24720b9c2cf059605ca4f5c2f505fa06f22abc543045e155a2e0c2ed0b81274e1fa855493671184300909e933f0b6416582129303150c114903292bf11841ff91208e131184384490981fe117a015c0b50055224e64380a11a86033c0548b9e903307bc14c44f387ba421a1e5c6bf02e1017e02f84f307951b5e27382570dad1fbe304906b082e2db23a3c03f1b1d0ee63a383b88fd703a408547c58a8608cc449477b82e20e042b7476187a60072381c0350276119c89e41db86061c0a0d5c26b03b607f4275809b0532006401081aa8e13021498b46ab8d560a1c14288188d571fbc14487ea8cc71fa4032877a8bd30c042f345b986fa416a2cdc37d24b9147e2dc92048a1b00f403c44dd81f2458a26cc0df01c60af40ab42a589b20a9450844d9854a01bc05489be87e70f540fb43c187aa0f0219cc0890a8a0fec38442d38c7a1f1a152c9a7054a00744fc806f1332164c16485a705ae0b4c202810d13e210840818417095a1ee2169c9a7054a00744fc806f1332164c16485a705ae04344f8842115190a9603782d3054a26641ea89ea85a701bc16983cf06720fcc53b874287e701bc4cf4339879e01bc6949175133d0b4e4cc83df13e10a9605489b107a226ca13bc1fd0371074612e8f9a80df07442ae82a51faa16942c984d909ba269c1f9806f15020abc067855d1faa468456682d307a22b72037c27700de))) (q (q (ReplayFast.packedGroup 6 0x218e1ee90c8908b218c791452b927e149c4fc8cb317fe27f42ae852b03fa32640528b19007e3bbc7c783eb214e17846538dfd080e014c0288cbf08560f4448f84b50e5a2d440b088450532178c2dc45e183fa00fc7778f8f07d6429c6fe840700a612cc5a888a90bc24812295cbff13f633046598c9907ba330c293855d1dde14aa293c527127f199c63b4527989a32cc5ff8cc3127e149c4a183e5014a2c641048a550be201fc0778433007a16443f984bc928732fc659894f194d149e661840313f60fac20384b31932331c4a183d1194e29548d085f1084e138c01e85271835250e663803b12864bb249fc93f13f7029458c493f989a330c66084cb0aea09e465989fb194e0f9c64c83a707ba24fa4fdc9f713f60f5c0f18c989def12c490949e7854a279a53ccef707ae29e247dccab199232742ff8c1e8d87029458b43e38d862c541f18caa8d870f641eb8b1c8ac32c742ba8b1e8a4f15dc25884d10a7a03fc20e91eb0dde1bb439b87450e224c242b0863508b50dae0538c7484bf107435a41e3899a00ec27383fb0a7a15d42d8825f1b6e41a429385610d860dac0e2804b03c512fe25f8c5d11f6326a791c3d7235528b62018575045e28b20e8cc5f03a232b2637c403192a311c62e8c9d0d46327c8d0825d0aea31ba47dc19102c223ea1dbc3d11a32334461083b718a5253e4a78c988d6b15e435a4f2180a601443f98b509e3f3bcc58b8c9707aa3292779cef307b20f7c64a4ef3962a0f44589425984b23bca787cc9f07a232b2786cc4707a2312224ac495092d3c2e58e83df19393bfe77f83dd07c22c5a77fcc9707c62c4a77bc96f19293bce12e8c588bcf0f9c7778ec4892b179c24a4eed861a318a1dbd1ab007610741db425f8b6236dc1fd857509ce14f42b0836b09923e6483486ef0092013439b855704bd16c626485b09aeb35d48434eeb87da101a4f6d22313d939368d38e4c9dcb054c71c4b6986ee2da2744c22d1d12031276fc2551bb13b5e23088809d9f3e9487b4e3598ea38d463d40b5883e02d23dbc41708b110b60a987b686970d2c2164ec59a320e9c7528e968a572ffc662852b194d30a661582291851256687689589d6708cc7d1476d85b64712209c4130ed93ac68ad8f049bcf106c15680ff1bcd1abe35785569cd70904735452b988a318a0dfc1bf0a562a9a757cbef04ba30a2756c46725513aae1a7824e9d5346dc1e54ea7878612521b1c3c320bd04de2fd83628203040409b4ea59b2e306420f8cb28087010c0124ea19f4a3a8236ac6d5162113be6fb84ee9b77150c87f8dba9d4707dc58e4ea18e5e155a6cec5d51b390ac62a182b09d2f108c49a4aab825a04d488a8c3091bf092455548d991b218dc31e88de9d2b31849208c869d230b7c92646a1a1fe3764341800701190ac609a846704660ac209cc13923bd07668db805b244609c416681d9079a3be40eb449b8756119c041853d07ee1a84570873d0dea139c6eb909b0ac2002c213861b09352a662fd86268a3b1f9c0eb400f8a7a097411781911bb2003c348426380b644ac3a1826302c6147237fc60115310ac615886fe9d1b1b6c34c90a29bcf050c6f3829085630c341584133846604ca0bdc46121fd02d605a803908ce04d423e876b20aa05ec7c147b7857a1eda4c6c98d14510fa61f4919f00aa07521b9c3d11e9d0dbe1b7837323ed3a2e87f868323793a2630186051db53a1e2338c369d07177c11e822491cf07844734e7fa3b632e273ec87901ce382c379916a9cf7162c30849858bba132c4c2488f8a1e223a73cd1850ed539de1ee90f89ccf185418a86109ccb44c46684e61a60236824bfc03b12fd395601c83dd20651bee1eb86fa9b8b0f746d9c4c91a8535d683691aa90c71bf4349c69310c53526000861e9903105c8c34b4387ba38d257dc103171a03f46d54aab80624baa52ed13118f5277e76c91311db9267e9118aaa931b378c740923892ff134493a91008d6b14f435a459985c616624bdc9df12f9253e1e88db2925343ec62e440d881a04a248ed1311981246e02d9211256e4a6484a475ba0521d6a20cc1df08311a7e3398dc50ce100ae34f802a91b73be4072887301b910e6011843891b3236c31a88d89233054c419491787462e8c48b49098fce0a6244ac8d90c8222b2121c243112a242432c86471319242644a8243125218fc4924901895a2422326c57d24610bbe32682ee85ef0bec17b46d784521b5a47fc3fb11fd10e600d843891d31bcc47441158bb20452418c2d51061136602084d88daf15e436b48ff8756297210ec22f043920c616f883091f7100c6ba48f7a60223da47cce310b8e23d696290ca89bb38c44a74439881a137421c48ef995607dc78548e98e9a382c0dc465592ea23a44bb464f8c9e1952193c8ff064e23d2476c01b2491084e4cf82fd042523a631a89788ffb20043fe863f0fed224602f8e6090fb19bc33986251ff1195632a865b1255195e4bf887d12f6195c48d487d8ca2193c32489188a33224428c887c8c77124c1e64333806a3952194c91d15f625ec31d8918864b17648ca4321864a0c844804325864a0ccc19488f8864b23a419288ec842734ac477821286fb0e041be856e91df3de45a1489584863df44ba8641122d0cd61918895066a23bc19388fa931f3524640898f1826192449643238706) (ReplayFast.packedGroup 6 0xdc614a829b06e214721a5cd9b182a25c40634091814a024210fc4b3194501860308e4a82f34aac8fb4091869602440bc808f0a5612b425f841704f20a942018b1f0a7a2a6c58483b103fa087c1e78ef3161a09741b7824b242a0c5489a8aa71106045401083c886df12b454d8b0916220a44119836f0e3a1c540068f930d1e024c10d815b0616049a10fc091076207f40bc8403011e14ac25684bf082e2c7c29e8a9b16120d2c586825d08e22c441258153159e2a9c377818f1f26087c50b447185220dbc38c800721b90ec60bc8403011e14ac25684bf082e2c7c29e8a9b16120d2c04285611e162c7438084c916863cb437786ed0e6e3e743b289d30aaa2c8c5888471096624621a5c179163e12fc047852b082e12b40bc810908462c1c07f87b902860ea420180850a7a447458d84b3164615dc3df41798696024477781fb007e023c2958279097e0a94201855d02f217841f590a71bfa367c203895100a6014408384b506921cb439d82990b360ddc095897d07a221045808c3682f30d2c0488eef03f6023c29584bf12de2c040bc85271dca2e9c0478e0318b632120bcc0911dde12fc4b7808f0a5612b420b849b195a33446348f2304ba2c9437a86f9108a1ba438881791a8a0ec224dc08f0a56052425684170522182438e871917323e4c37584c90766319c003825d153d0d2e048855d06963bbc0fd803f1e410d2e0488eef097e25bc1a58c21195a35d4668434b81223bbc25f896f0aca023c29581990696050c059434b811e14ac60b849b183d02ce0428403011e14ac1d4853d082e447425680ff210e4a0c930862921ca2a74376860108c602cc38889010d923c1424d834a8acb024477781fb007e1574790808f012214ac2568149097e105c211831f02b23bbc4b788290aca32b424d8cd08acb15d43049283183d149e047852b187630e437d8c3086df0a441198a710e390ab60a180ff007212b420b83d106e64a0c54e86ed0c02182438886c91201074626887648123074425f808f0a4e105c04882ad16162c7c88086ef1f261d2c58642ad84f20a942ae83eb041200f42f8807f12a201ec07d834900a62d442ed808f0a4e105c25682ad00760dbc6568f0f1d320dca1b7d1010dde1bb47c987110e96117c1e88c5e855b3c345808c271d5e0dbc3954091897e023c2938417095a07441d4842301222c2c583810901fe1ee458f814301fe100c042853d0336447459184b31635024610483eb00fe101c0478527082e12b427e855d055a159461080911e1e2954077855f1212042a2b2c20907d6367c03f84070806023c2ae853d09a244047948a9b0dde1bb423087371f3a1d9414882ef076e2a848a287e71c090ede61b84b3187d0bbe6e580a2855b023c2938423082e0ea42018085181a314c0a1853d223a313c2598c570aee18044b28fbb25b502460a180ff0076105c2568403076618a49418a9d0dde1bb41fa8465055a1d14353871112020bbc3ac86350c920634048856483a312fc1db81d116163a8458641d1811e149c20b81d114be334488086ef1f261d2c63341d19a320e9c01e808f0a4e105c2ae83dd07621b9c7c88f230d4a074462446a587ce46842a4893511063dc21dbc08f0a4e12b425f841708460edc5838b1d1e16042407f84f30dca1ee43768b1b0e2212cc0a58b22876f1a8c66883b707ba179c65646a3811e149c21184ad074e105c68c89530752100c042853d0d461a9452f8c1f223a03fc664819b09663352351cd19074e108c79544bf88060214047855d097e14ac3518b131dde178464a8c9b193e0eac0b0842b0a7a4432351c4bf162632747778c9514f231746228c9e897f1db47a88a2d162600f41f590a7080e011462e8c47193e1a8c25f874b09663e94651872f19c526861d5808502c22682516cb1318ba32746238c9f145a31ba750cb1d163e15842658ea0953704d40ae8a9b0db53abe0a98de28df7023c87986fb08ce3aba750cea10e951db63b68f511626157401f81fb1dde3d54790c3eb214e3c846fe4f559dde325464e8a7909351db67a88b13011e305407f84ad188e366c211855d193e379c0cd8c8319460e647aa83eb041201fc14c87e70eda042a7aacc9f188e0e9c64e91691e55066e0a1853d0aee1804877871d0e321cdc34a8ce30aaa066c0634f51811e14aa765c3dd07a23b2a7a7c22115253a8e11a8b7091f3499447c4017845e005a4c6c1531319003e201800e84f70f4c13d4e7d807e39f257dc06315f52d861fc8b608b330b5c2cc474d90f21d322d8c3d30b613a0e13c8e828c9b0fec3264831859a20c247acfc911e9005e04380169b2b0fe46ca49cf8a7a273a380c41707521c0433a84c90dce41ac7514f0b9dfe3c2a7a3c46d12ad25f67a38cac89373c8c37a86e90936311464f897d1841126e201808518ba1b3463440e98aea126a030c0e900c13d2622980f301c52c961eb8b249e8f321462f81331861316e6228c5a9e530ea420180850a7a3ca27a1c7f325b6244a5c9c3dd07be2e4a4c3c14d2281261630089850996474c4c343378ce20cdc3394f3b8dce37dc5864f2d96262c6c1d484171e593cc658d8b231626118430083a922413cb623087009e5715d44ae4f29a37644024a7cf9f09051d363a691f301c1250e1e881f6927f0f7404548a98492023234bd1eb0d2e2bb236bc3d70dad)) (q (ReplayFast.packedGroup 6 0x6dc5a186ed0e223e74148819f014506de20b84ad011e32344778a07141633540a4860905220e2c5cc871d0e2a133c26387370dba3e4463391431e060c3c23887c508521ca40e440bd9602105c05e8b430dda1c447ce80c71962067e0a5818121dd031e5a186e71f221bbc3568f0309c6031c096874d033e07ec71c419f89920e9c28d81dd084a31b462b803b112d031e5a186ed1f3a1324580841721de30fc636842d02a6315c8e883a71c3220e205eccd51872180450b842d06164c0452f821d18cd024e01b80a1054a045404980bd1842332c0a1803912f611847278e65195902f604980a1006e0a9408a80bd07a20f740cf83dd07a2105c25683a90286031c777913126023b5c66440c7810a32a462f84010a86447205ec423017a30744208c172262179a05ec417095a018c04880ff028600e4372928324c21c8454e862913fe280c30486010bfa181c21386ef0dce1bb42318a550d5a3e443888ca91e06240463282ed038e076c47d84c909ca225c7584093814200dc15281150126308405e8f0f07ba399205ec4ad24c21c8421386e70dda29547c88711195a3c0c48084e30bb602f473f875919b102f61f585388127121401b8423082e12b404981590dc6209425982ef0c2a20b2049c0a1006e0a9408a8093079e0f441ee8407096602f4063819f982e44c460f40c787ba105c0a1803921de1c6434a86eb23d61dac26280c7049607e2063cf0d2262297a05eccb122623352049c485006e108c20b84ad01422c0404983311816055494188250c020eda049c31f014200dc15281150846031c0fd8dfb04960a5412a8093139a099405e8165116d024e0a180390e4238f487286e707de02c4005868f036e024a063c4ad018e30349309283084e180437d8c56818f2c0420b803b2202134437786ad1f26031c6078543045e06447cd8897152629840cf825b05d2181c15991ce818f105c88086ed1f3a1c4430c84d1007612b404880ff028649849418af9018e240487784270c0e00441558a5503b60e9c3ac8cd512ba474453a8cb083b713f41f58587126d04564fd8417014a12b40488085011e2c7c59081151636100423081db062a3c2c94d8700862b26741f28b0d0e9e150c79841db9de61a8a08ac0a501222c8458f8417095a0c5408a8f0b163a2c045a18b090dda0d2c7ce8b0b0522076c36a4115814a0244590811506df0f94276904f0ad612346e64115814a2c7c0488b21062a105c2568ef3162a2c041fe8b0906962c2c0fe84c3161a04542a186d506de0a4412a87151b2615b21a5cb1f161a44040e7822f03221bbc36a8f931c42285a18ac417095a04242118b0701fe1ee43df84b3164615fc3008b1d25060f3c779904f09da4c52154cfcb21dd00de2b080a11932028464f831500de028401b421f8836050c07f86a4836f056c45b4037812227a4650872b079e00dc01e845d14f23bbc8d08a5500aa152436484f10a1a08143ac810504ca376c1e282d90ae100de1e784ad12e2366c01b821f14f2326c52a8161080241bc21387150e0a2a5201bcd9b12e202446509131192a00dc64d86350bf241ba01bc2091b3e01fc7c78c1501fe366c2118971080e26e4651860121de1c7438c87370d2a0d2c1548037007e06dc0de8c5d0442131495f4037982a12b46238de7006e320c6178aa102ca12445e68f428e57024465089e9095a1cac01e845d0eda1d6464d81611082325477783e70a920e9c6d08205108e0df4448476d993a328c2bf85dd0d9239f44a3840512e91b2662383a70d911d6631184b30932101c51f905f07ce15ac07b8dbe8d9332743648ca288bb014422e472b895a30544b884231b361cac10f8c9b1022325477783e7074e368449a421f9b36108c4b8821f03f61d64259866502b220923accc9d194639f42bf8dc2843f32741d38da112ba254c2bf821e8e57305407f8d9b084625c40488ca107d6082489887af080e206c49b8d9f192a05640aa8841116e326c0b29145179a12444dc87f31bf6240c65192db18251b262bf8984862b028436441dba47228a40ed8ee4822b0c5415e9239242a28a412591352002170c08a919b0c221bee259905e8d93029458946a58296412487742ef8c12180417746a390822c522b2c2c31082321229ac4c50a6914de216822c80a307ec1f58f851bfa014c02881070f3511761f582090a6e381c1a44371807a02e41f582091f2e0d245408eaf04a20dc21dfc3bf0df21c4422e4527895a0ec212cc3e700aa39320cdc1471509053e1d490df20090246053809081670fac4dc40918d921594048808f014214ac63e84ad082e14f437d8c7904b2108c6088a85029e0c7c0cd819901660f74433874718f5066e050809104b2304407f86c918fa14f437d8c790aca023c295841718861a8c0cd83eb0d49096604880a10806023c29584ad0aca105c63e853d153630ac36486fb18f2149c12c8c428a4f105c2568c7d085a08b430482910e321bac5a18c7b07d626e43a383a3174618544338906829f056411688250a4e053a12cd1010dde3e4c62c825924a91bee2b2808f0a560ea40488403010a05844d0910d1b4a31ca364c0a50122028458746a5937203122b2c0a70ac918d60b092768acb02442b0c0a118e1149e259861481230284048451d854a26b225fd2d1175d126e7bd91e287630544304894f2379) (ReplayFast.packedGroup 6 0xce2217c1591c1910a620f8b6d0ed510962bb903a883313143b2440180660efa0a8c15105650efe12384cb09360232080c3df02010ace15988a886830d04922815486c7050c576869923f90cbe0a88314864b09041238e24833f150c87f89ba822b150c87f86ca814b029419740c7807a067a052c0a1014e0a9405280170d85029600b8c75014a015419283e7022a00f40cf80ef04d2101c2b786250969029605080a5002e32e2052c363022a005c64b89f1194a02940538b1718ea117465b896f0eb2132465e8cb3018e0efc61940c7802e04546308017196e32f42bf8cb30c02325c2648543018e0a34625872f03f610b473e8f910c2a262c4478f0286c70d2c00b8cb9002e045465a8ca5192e09e44f380a5162e117465b896f1966318426483a9002e02142a180c7247e0d8c6258893197a07ec33243f5a0260fd414643fd8832209a1e3c8bd119611cc46b43bf9a221c5438c8f7f0dd63874409437d8b7a399a1b8c3a91f550d8e384836286630cc41d94115814a04521b1c72f051904560508371022a0cbe0508017192d0456050832f0696005c60c80171966329465c8ea5028604544b787210dca1bb465a8f9d0eb243bc65e4115802e32e413c806f041238dc1f5807f1b3e17dc07d849f07fa005c6598ea513ea108c0429047153632d46198115116e32f40b28491179a1fcc489829b0c2a092c96d40b589a202d20aec08508ce057435e432f81420cbc1b18371802e2c5a1b1c017192e005c65c8017183244c41f38017084600e498083a7196e312c7628cb31d4a1dac4ae86ef0a461ab444b8c60865f0284197834b802e0daa198c71b21dd0cbe05080171dde2c5a118c23106650c5620b8332861f134494b83f5230d096e1fa825a85df053420d894f0edd0bb62c8930e85d31c7439b85591619076e0c681da852b07ec14a42b39f3e371a155c59120a1096e3008ff083e724fc50840ef807a0f9c52a825b01de07ca146c6010afe1552132cea70ad5005e053801684b70f9c830421d843a04d40a38c3c843b0a346624205882e25fa0edc6230966417c24c8feb01ee3fa20e4c87923e6038a0e3c2791d063fca0c6c4b3031a101a0dbc279070e18240a487f10ffe11e43fb418d8c4612cc1b1856a82f72bf464e41158c4628fc25986231fda1ee424c859b14e6409a064cb4709e502f62ed866a812712c432b409188560efa02fc4cb009308bc39a403781fe040c58340178142024400b8c7f002e00dc0508c7718fa12b40528417161e017c5808049185602f471a86ed1f3a0a44116842d18ee2c0461584ad012502f663b80a5161e017c5808c2b18fa012420b84ad07d644c46398093085a080c11681490c120a445cc85350e29024e63e8c431f32073c377822d1f26285c1858c59047649e202fc86707ba2972024cc11007203fc20b84ad0dca4a0c3878c79111a109c37d4017806e0a94050809100be331408a8cc3017a024c01e845d1982132400b8ca71dde0f9c8d08055033e15241d38079197e081408281611ef20df442340179986045405e809308ba3304264803d13fa0ff40248017191203240fd8c630a8608cc0bd8311000e06dc3ac8cbf094e05843a486910dea1be412a87310d721a9c14c855b14c20e0c1c9839b208a03ec197818c836f32246608cc3198e185473e857f0bba180c4c5417b998202f437786e70e6e3e44759901f0afe32fc3ac8cc6819331340638c62802f01241fe803d13fa330c1d480c9186a318c00b8c4d03f637ec12582bd154e0a54476802104d2166489b40c99982330c63180c7189a07ec77240c78a86132401d822f032229d478040bd87a20f7448e8ca68127306c07f8d97084643248438c350dce1bb47c88711012633042f38ef7194e331c024901f0eb232fa049c08f07d6082489887af080e367c65388b71e060df474084911c45017e0508037054a0454048808f00be335c049803d018e2c0461e80bd199a210465785f104b1031e1e883dd195e17c466940bd9432335c20b84ad017a334c5a186ef0dda3e4c7ce82911922285c2168c6b0616385c62a40bd8bc20dc2049c091095a308c0498ccd08c225ec4408caf09a23bbc62a40939846024c1e783d107ba32bc6698eef14aa08246e68c551b3e123c34b88b71879024e25692830e4217ec30486010dda324466d871109660e6433985db1201017e01b80a1054a024c20b811508ba017c66883dd017a332c0b08841195a3bbc1f38a55074e3464203893512d2211a05ec45d19a20f745808c3b142a00f420b84ad0eb2067c66c8cad1cfe02f45d3814901920e2c302871d0e2a2e643898f9110d2197205ec0b9007a054c5148de31cb2059481b8265146e15b202fc11508ba00f405e80c7079e29e477791a114aa017c27881970789031e05e811508ba00f420b84ad1602031c0e381b716861bb47ce82910aca2d0c37787370dce0ea40e48ca918be10040bd41c99f22132401e808f0e923c0c5028c3718ca138c05c815325b2396481b898d1c96313c0c7822f14ea155a0e3ceef07ce295402a9301074e24d44398078818f105c25684b5080e0f9c0db8b430dce1bb47c88f9d038e0a443a480c70585071e65489b3196106de0478cc9108223ba05ec11508ba00f43ac819f12de02f20cfc3e714aa0f1c2a48407085e123410282650add02f620b84ad017a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ca416c00f1461209e0078cf49027003c6784811801e33aa3ffc00f19d91fde0078ce08fcf003c51147b3801e28923cfc00f19f91e6e0078bee8f33003c67d476d801e2c9a3b2c00f1a6d1d3e0078bf68e97003c68d4749801e34823a2c00f17f51cf60078ce68e6b003c5994731801e357a395c00f1ac11ca60078b368e43003c5974713801e3412384c00f16511c060078d088df7003c66e46e3801e301a36fc00f18051b760078b048dab003c60446cf801e2fd2366c00f17f91b2e00789ca8d93003c67f46c3801e35aa35ec00f1af11ade0078d7e8d4f003c5f946a5801e2fe2351c00f19c91a660078cee8d2f003c6794693801e33a2348c00f18091a3e0078c008ccf003c69d465d801e35ca326c00f1af918d60078d408c53003c69f4625801e354230cc00f1ab9181e0078d5a8c0b003c59845fd801e34b22fcc00f1a2d17de0078d1c8bcf003c6b64599801e358a2c3c00f1a6915c60078d228adb003c6c04567801e2ce22b2c00f1aed15860078d828ab3003c6c24557801e34ba2a6c00f1ac915060078d688a7f003c5954539801e347a29ac00f1add148e0078b3a8a07003c6c444cf801e355a263c00f17e1126e0078d148903003c683447f801e35c223cc00f1b1511be0078d2688db003c6c34465801e2d02231c00f166911460078d52889f003c686444d801e28ea216c00f145d109600789c48827003c4e342c1801e28e2060c5911c620b04060440388061e6446384511171100e2018797088e2302201c43f087a1e7a1dcc58111cd0e2e20d8e8c86d7007c00c80dc8627020c04683f90856128423086830d121c148f88f9d16c2121c29f8541209a384423f836d0826140a10dc26b1fd905964b18165128e11443d94165889a113c3ef4129801e3552089c00f1a9d0286050811302523b6c0078d331d763fdc12a806f07d60f9c76c85231d9101be0078d33150e3aec03791e1259e00fc6d680cb18ee389c09f82ea8253003c08980cf1792354c09483dd07a235e46b087470be235ec5b58bff007a091c2688ceb021e04fc4694129801e044c0678d5301162ffa089cbd9022602845c78baf25a20daa089cbd9001e2cdc5bd8545011244ac12a816517aa0ffc189873d0e8a1a1435c8b19046a086410d8007002a0c2c8de86cf025a044c5ae812901722d3a0b2c00f166e02845c78b7b0e862f241c59175091e37345d78b191c3e08d40b2438b879e0dac5d74313801e2cdc0508b8f16f615148958255136a26dc24283ff084a2f745d783130c360ce470f85750ac6138c5d283cf06d7007458c433980b61afc3a1883107ca45d407b843323ba1cb40fa85910b3e178c14d866d097a092c30b4313801e2cdc5bd85452256095481a85670aea138c5eb83e517490286050893c84bf10ac52d901e84bb02b44fc40a1814202b466141b9844e0ee4326416587ba2d4a050c00f015a02841f58bff13f227f46ef92cf189a306c64c825f196502860568667014214f466081651bfe326460d8e55196505966538cc103e23262050c9831985023e93f87330765005e2ef9160801f003c0508017011e14ac29a4161896a101a0aec3d308f23bc2053c16b02f1029628687331ee9021665084e71939003e050801718c2028400b8085196a058423080a5197632e4053800f067231d46258ca51dde1b0a042c0a1002e325c0508017014a32ec65c815d183205942088085029204d46438c33242a06e46254085802e02840428c4b0142005c65c80a5197605940dccc610752100c29e825d20c60644117846e810b005c050836b0142005c0528cbb010a32f42598312810b005c050815d1832059420883a9014a32ec2018cb90a7a02141a58c33242a06e21a5c46721be34420dcc0a1002e029465d8c6104ba32e43008577080614f46438e95071608cc099872f098630cc3478fa5061643dc093800d25c5059600b80a102ba30640528cbb197214f42318cbd0aee18040b2834b21de1c7439b81d10a1a15546258cb7098a07f489a8e9482cb005c050815d1832029465d8cb90a7a100c2318cbd095e2a6c61989f513e204b40a48fdb1bc6321c0b28c61014e126c63a8c4b04960af491c842d03de06e4800837d2335118e00b80a1014a32ec65c84631896126c6304463869612cc00b80a1014a32ec189ccb90d86028400b8e371dde32dc6308ca512de31120aec3a90142005c0528cbb080632e429e80850186050c20f842302ba19d479486e70e2a312c3b584810c12154c2a68c87117e029c1258c7482bb005c0508539196e029465d8cb902ba15dc65e84b31c6e1b0a0aec017014214e465b80c308460ea40528cbb197214f4201815d083e00e40a189ef13e60c4c65e860121de0cc473c871d079e131426887371896338c11080a718ea09dc0fe80e70a750c4e2328463083e030c2598957105211b40ac8e7912ca0c7c1a284cf098e0d4447e86df12220d9418945398186108c20f83a90142005c0528cbb080632e429e80850aea132473c876b0c021b9c65e867509663d1a1a5c0a1069514d60528cba884b14f421241158c1208cc3e281150e5e005476740df81be038405b92fc8a4716c46db450d89924c1a237c46f1bb11396268876a89873f9410d449ba2021adc3a5448d87aa0c4223cc6cd0de911ce1528ab082f328a40bc44719c12100219cc25d0d26) (ReplayFast.packedGroup 6 0x2c37186cd20d601f60ba86e680c30f944dc404b8d4a1b3402686dd009600b2026c3df0d49012e1ee87470dbd002e352804d00c21b34259868f093e2104005874500961b7c1f281d500f9012e420804d00c21b3420b84b30d1e118424f8691005a13245a183dd11021bb406c88bf1f3a1e6c8fd812d0095018636686a50d22210436a8601009a127c01684130d9602f40ea9283117e010405d80e700c20bb430a8e530b6a3bec16682cb0402108406f80e306b223b2030c0bb009a127c352869110821b5430080bd03aa4a0c45f841700c200b420989491276160c28f86cf0f6a014408186dc8177013424f86a50d22210436a8601017a075494188bf005a12d420b80610296078c49d89490b0618f4367894d03fa124429d84c509aa2e64210812d026a02ec092879a83c702f402684b5093e1a9434888410daa18040ea9283117e0dbc3a2841700c20bb40f186dd005e040c8358047230e1bc423380810f3601ac1be90b883c7013424f86a50d22210436a8601017a075494188bf082e018401684130406117429d86cf09aa160c210893683ab0f7c1e886dd22621d120a5c0bd10821a9420b8061005a07540a585bf0b7a24e429d83df04061b720eac0bd009a12d442086a500c21a4436a860112960f441b78744829702f442086a5082e0184026912d0c22085449c856b07a220ca05ec0610d4a1a4442086d50c02013424f86df099217741ee8b99250604b409a88bf0e9a1e6c4a0837d12950186202804d8d4a2104348804d0dba018436f84c9080e0f9c36687451686002c377868f0e6e1a9c2a1828d0eb21b52030c04d1c6e1b72026c69110823bd40a58745009a17ec30086d50d9a12b420b906b0016040c376868f0e22188c05e845e809b052c3a28841009a00b477a884103c61b542579283117e01040ea814b0e8a011c01780630d221b3420b906b0206320419886e70dda1bc438783ef08ce05247c887110102109c1e084970f361d3c22f806b09c648e42ed80af03ba14cc6da806120021b3c0d4829a83c7052c3a28ef5005e210436684ad082e002c081868f22461c3a0eac14b00c63baa0a5cef5005e21043488dcd0dbe3dd437687111f3a1b34256841702060a4422f814b0e9e176c36a86a720621b3c1cc86730ce217ec3118c8108c21a3a0e8c6cd0dbe210434886d50d4a13245a184170dde1bb439b8f9d04b60a320e7c71b1685071613988e50d4d05d66fb86a680930fe4048402d8d4a1a442638049005a1d1436683d1108212b4005868f00760dcc37786ad1f26105c3768f9d0db605d437186f101021c4439b8279084a231c29e81e3039e074436f874f0daa12cc1cc8e370dba011c081845f00d6176c0ee8673053617ec7a7417584f200ec2ae869109a2073c35381910a8608bc44b8a6124aa4a5c0e28367239e1b0413041738d9a002c295404d8d1e002c36640498d9e131c01d802d0e8a1b341e8869109a23e64377827d0d4d00b6263804d0dba1a9401686df00921a4202ac15301c1012620486ef0d5a1334024402d90821a9402686dd098e1a4402a86d50c0212bc366802d07be105c187822f0d4d0156263804d0d22210435286dd0d9a12b41f283a9005a41ac1ef841702061b9c0e7870f015e1d3c21389b90d9e0e64827868f0dc643c494981830ee9012602486a6809b1a94263804d00aa1b7c26688bf07ce0e9c36683dd083a3a5a02ac8bf14aa0f9c8cf84ed0dc61b3429586a500aa0824348807f23d6157c377829b05323e4c110825521661a9a02ac8bf08361b8c36786b50d2101360b9805507ce467c02681d50f3505ce01e8055214e1b3c26386a507ce467c27686e310821b3420b84ad07d21e6c36d86a704461c72026c6cd098e210436f86a508ce04d401d8e4e80973f6c025874f017201040058745212a1184242841302e6052488386dd14aa378c8ee404b8082002c3a284a108c2121491c82bd11b6295436e802f07be32042fd8fdb20020d7c1bc8e808017105c2508461084a231c1e8842b032e00241d98001203e340437c81750e221eda004c42b07f20f4420b84a108c21b9c3768f910e0a1c447ce901f077a2d8424384570f6e11ec004800b009601341b685ef0b560bcc8f883ad0da212ec2c4419788c2352489e407d80fa251c36e40f9815e1b3a06cc13521a2001489e407d8dca22fc24291310e8a13f436684b50c6601f407c841722aa10ac37283f9093e03ec06a80d90e1e207447880010292170404840f9a2621d14366842b0dca22fc03e803d08c21ec403c80450c3e05d4680407d807a121420986cb086e10e448f8431059e0b6c16f80f900fa168c0128203032d251e20b802f02ee040c3a28e5d0e1d20ce2768744871b18042578583071a20cc1a889769033090411a85f884473e4c11142a98552338a3e2c2e114a50fc601991bc823709ac275809b1916015c0b38818822f150c3e284670235004e00983f1022d003e0078bc8927b003c7174935801e2dba48ec00f1a1524660078a2a9213003c70f4907801e370247dc00f14ed23be0078a8a91cf003c6d148d7801e343a087c00f021d232e0078a34918f003c4e448bf801e2fb245ec00f167922e60078b3e911f003c6bd4261801e0982446c00f1acd21ce0078d5890d3003c69c4867801e34ca423c00f165921160078d309083003c5ff4839801e)) (q (ReplayFast.packedGroup 6 0x97e12f8235162d097e0098261093e097c58b871f03ca051c86c4261880e344c58b425f80262c5c00e8147079e101c23185430112004c1d481e5011a1a2c341873704b618045e984b3179647c48f38bbb2352247212dc483075e156a11fc4ad006e366c3dc4223828e050c5558c168403089c23741fd9cfa18542ee898a81d30fec07441f188da11fc49f887283cb00d4014801283c73ef405041db83be07920eac2fd06760cd20e8c285050e24420e2c5432591070626584cd1e6506e607e81031ba105f6667817d01522f8a0bec559019e405c06240ab803a02aa0bac0a9001504f6056800a826302b458f41179612045c009876d015a2d545af801d080e04645ac83d116b5046602d874322ea1afc07b8adc822f2d7c00983cf161200745004015815a2e42009c13d16ae2c4c0988bb5022e2ec4235811900262edc3028b75002a09ac8d484eb01362eac02b873907560fe414b8e8b04962b7a0b9c05b238504f65ba8bb51626005411a8543023205cc08b8bb100262edc30289af135a09ac41891a9013640ac5d583951bf6381414c8b6517660774019819109962ebc0ce91f10d5104665cd8b13176a2ebc124813d175604645ba413d822e2ec40098bb70c0a016c8d491c316ea2e245d985430b02464208cc543022e2ec4044923e822f004c5db8605022e2ee410d8014822f2ed44d689af0c0a004c5db811717362ebc881902d0c020054135816f01360b945ba8169072a38142a18b57052e2ecc68882210afe3f3208bcb7502ea2d5c1868bb504660c7c0098bb70c0a2ebc3048119027a045c36c8715067a38cc1c1865b03b62ee20bacbb516ea150c0098bb70c0a05a40b58bb901363fec922826b025a0c2c11f8b888027004c00a417381122dd208ac2df00ae324a00ac1731711004e3028013022a101c41889af135a0054881872d16ea05d45ab9245242e05a47fd922d02f206c431341758c0a04540508467002a2c4c09d8013080e2ed441889af135a440c396853d02de08d40ba857517660f940fa8bab05320eac1fd82550d4105d600a8115162618140098bb5046a028409d8831135e26b4881872d0a7a05bc1728117173637ec5b2803308023f1c54c8bb2822b181400a8013176a15745dc811516ae2eb45ba85770a7a2c4c0508e13046a18047e64115a48a0dec66f4013935e26b4302801502de20c488182e50aba12cc00980a1175a4914938816906f6127436984350b3e0c648cb83951692042420d80ff0f0a05f43d54015976202842308bb516260ffc3028147094a00540ba8bab2256373412a8b75176608d42ba8401022a2d945cd824b119905d600a80a117621294589814708c2020c5da83ff0c0a157457088eb1b921c8c5cd871525aa47d45dc85fb073219bc30d90792502122c5ab815b200d00560508b13028e2ec42308083176a004c00a8bab15c223ac6e4872317361c545d6914124ee436c5a4401597620ffc302849f22561d0c12a815b16ea02242a2840516262ed40509175046a118421391b1221a1c8c00a92f080270284589801309662ee45ab81310c0a05d438a81b907f62eac3a1848f080a45d20dcc60516ae119c0438bb50a7a37243b392a5175505be0b7922482eb2d5c23392d51769004e5898bb107fe2d5c5d8815f08ce04c40438bad02ea1c8c39386850e2e1a748fa90b5002600141fb808d0a962ed20bacbb116ae119c24f860509122eac20291b082e702b4589416b82d238fa0a5c2350a863e847e3872f000e3e9488d90f6824b00245d4400d8372003435940d98c5605bc06c40e787a2039a08bc30d022d03e630388d723c6133a073c3f904bd02768e5831d06f2027206fd1270c6203661bf809a817b3aa404c406180b6018205dc5190bd2216a047cdb11d7e1a6c6f9407d81422f6a030d2b7079901760a19106809b12b43f7404b815e219a016c08708ce053a005c6a5005a1b3c366804b0e8a002c371869110820f4402686df168609ec92c86e6809b013436e83eb0d9a012c3a283d100161b8c348802d0d9e15e40e2404d81f200b6366800b10821a44016804d00ba1a9420b80610dbe178436e906b0dda3e7425682910e761d3a030c6a500161b8c025874507f61a4429e802d0aea139c3fc81f10b62158c36e822104aa0a5202ec04b0e8a002c02e86e2809b002c371804b0e8a013402ec68f02e61a92026c69110821b54300800b0dc615dc366804b0e8a14f4016805d0dba013403081fd0d4a00bc8358417011e1bbc37382210e6e3e442aa91a5098a138c75a827680c31a4400586e300961d1436f87f90d490176005802d0bc20742025c6a50d22002c3718841005a012c36f86cd082e2d0c37786ed0e6e3e7428692cb0bf61824110874f00ba0af425686db0f3609640a9923913463f6a02ec04b08461a4436f84c900161b8c29e88410d9a2d0c3778737051a1b5402e868f0966105c2ba84ad12ad017634888410dbe002c37186cd00fa2d0a025c05d084e0f9402586cd017a1b7405d80610d1d02f63a3802c80c301844dc86d480c3210401784170956040c387405d87ca012c00586e310821a4401684130d9629541e486dd003e017401780610daa15dc30080bb0d1e1b3420b906b0956023c37786ed230e088439b8f9d08ce4c24241879b098a04b4092900902d60702030ca550dba018434780bb9082) (ReplayFast.packedGroup 6 0x9dc009841705d2120a016c0e712c200b40a28b170016097c0b5862313722c2424c83cf0026056c57e425f828a2c5c0738961095a09dc58781311646160c1c68916805b05145908b1701ce2c3c0058131161a095c0168b1d0dae2c5495c83cf21f2004a016c1450016039c1188b15005a004a118c3e5257100b60a2800b01ce33e45848131164214f458b83fb12c209dc01641458262051412080e71d45051605680e7028a0f3c0098b8d171e088e0a38314828b26e409880e70026079405680c5171e051c04686891f3a43bc20b8144837f0634203922d07da026404b82650ad218ea0c6c4b3031a3baa0a7c0e7029702b44234145815a039c5c6413181ce04c45ca40e781ce2c7c45e89bf138605145f2801317b2052c5f08147179e105c256814f06661c0c1108b5f1a8e0a320a7c0e7117a052c5f08bcf00260f3c1e8840705522f0a0a5c0e717b22c7c45e814517ca004c1d48083138226f4230814b17d20ffc5e7812509422f0c1f28295212246c20a5c0e717b22c7c45e801303ca46a45e1814722122f3a0a2c0e717b2039c45e814517c2052c5e1874324e22f3c0ad8b5f00260f7457e414b81ce05145f088bd179e0f5c0a5826b0136056c0b48b5f15fa004a0a5c0e70776052c45e414581ce22f44e089bd163e05145f491a9029e2f0a0a2c46101ce13f40a28bc3052a379437a8a65179d053e0098125179d05161ff855d08c2039c58f88bd1062020c4e189bf00b61d0c89586bf04aa0a542a2801303ca0ea45bf86bb174e24d41258dfb23ba40ac5228a4d029e13bc27081bf1699039e111814501ce08c48d4807d052a097c58d8b1d1642004c6fb86e716862c5a12fc145046246a403e829501ce088c12f8be717be0ffc230801303ca0ea416dc1471d15097e0a28231052a46a403e8013003a0f7412f423181ce08c458c890905b62ef2162c36b02a60942118c01304620b1216fc0011b290b16073822316362efc16d8bde8463039c179899b132e2c7458b8b15042f00245a140e7828a088c13c80130a3a039c10b801d079e0acc11892d28567101c91191a90e8645d419c8a690b3e037a118c013042e00741e78407093e079425f814708c20acc118825f052908c60098217003a039c25f8147082e28f41758b9d0e762d9a10bc14504462c6c58c8b1708c2085c590826b235213ac04d8b151e3e01140ad8d00842f004c58c80e7162e105c1118b1b042e1824588873b16163cec88042178a7a004c58c841704462c6c25083a912be022458640e7828a004c111821716362c8c58c8461094608c4590853d0c3a15dc3a0804500b62c540738b168463085c58c8b230c02088c58d8461133a051400983a904f214748d48d47162a0a5411083f91b76131426881ab1615085e0098223003a0f3c0b04145828a148c00582310025051639482230ace12940058147002607940a284650c020b120a2c0130016051c0a2873b08c6289c384414580161c84111856703ca051445486891f3a085c3944231927e118a111c295044608c445c800b0026022c1e7800b0e52051c11a8035237a1a2c4dc873719c61192118c2230462004c00e83cf080e052c154d271023108c61118231051b49c40a54231933a26641188b230966101c14a808900260f3c88188310e5a088c03e8277164214f40b782e5022e119c14682551f362c2c0f78dfb05362c44110860905620c340c584c2851b02648958299008a2c541038dd7163908c61188b0c8467021c1a54231906205bc881899d13320b94009822300fa09dc590825f082e0aa4119822f162237ec585422384620a348d4822305290b1629f825b8a8608d48de868b0d121cdc7ce825a851b002c2318013147a24fc39a836f0a4508c611884650966002c20383cf0116004a118c26b01363fb4591856f0026124477a801c844720c40b7826b013605a408b822302b6374c1188b1905be003a118c543026a12bc68882b10e3a1c5438f87371efe1a348c58005237a26645888dcf1bf638145858b1d09960a32111c26b1ba62c544d88bbd1776051c10d8dcf08ce12b45e3901305621c7c5ce868d1bf60fc45b3414b852a01f411882c5162a2f14111814b178e12cc20383cf003a004a0a5c2350c0215dc671814b038a1cbc0ad8169000a3dfc8c58116858b01f411882c506ce2c5c18e8bd086cf01f425786010a86004c20b83d1147a4a0c5908277160e0fec154802d04662c248cb8b10863b0eac1fd857706390b1603e8231058a12cc59182df17a50b16118854302de440c4188279080e3f5c1e780130a3a0fb412f801d03ea2c84591827707f61cb4016862705360a645848343248908c64188bc3179e08c41628beb067b12cc7754231a20605bc41889bf13860b9458f814703ea004c20b83d104620ccc5d3822123250b163198be9179e2f0c27c8be50af6139c2ee89891e7e21e4162431d828e150c04486010696052c0b4811686170fec1a542f39782007214ac29516f50b7e51e8012852b14fc5868b81052a46a45bb80132632007216dc76100250a565c08b830a7a2c34041853f16f2004c1d4801d079e0f442038b770e8604648ba815b24e2109c5be83ff2219049e0b48cdf215e049a148c91b162909f61ee8b98801b15f42a2825709ce003213bc00b02862c1c0968135222a2c22139c035028e38f2130c41f12fd))) (q (q (ReplayFast.packedGroup 6 0x27c05688ef079e101c259814d08d902c64228265001501b627986ed0e220f7420d84ad01fe4394930890112661ee4058842707ce01c40368075088228dc2878954829b043c20d828d0166053430c84cf095a03fc877821f0bba1c641eb870b0226369422d414d8166043c0a7828d029a12ac21488d709921344156854d1dde20ec005414d8a060534256827c829f053c0e786010a060f74005801d05cd073e236847907ba03220a7c29510e50536281847909921862087c0b30d32204c41386a309921804257825704fa1a4a059c0b3001600b41f5810f09fa027c09e891910d2082471b8abb08fe05346cf83d1116e22342478a548167043c016828d0016027c1f5814f0362107c17584fd0166126c01f82031f0e0ab496f85408167027c059802c836326e430c414f821e002c018802d07d6018c2578601015a053c2fe8209120e01fc6cf80ff02920bbc3cf822115fe22da0a7c00b0c02043c018828d083e43bc38c871f0dd61a343b588df0ede46f42a78633085e108c4b2882906a20d5c0d88155122223cc47e8111070a16cc33e829e829b11fc1b186c8821f1a4c04f84fd02ea004c0b986a30016051c08783d10e7a44c409e87f70bc21bec1758812821f07dc0e7409f8016005404f827b03ca043c0a687ff0fce1ecc092873d03f244c434b8147029e204a0fcc14d04f6079404f87ff08c21a641ee8272829b079404f827b0846043c11c81f9029a15b41ee920d044e15c20a6c14d006a1e74931824107ba11b20fcc14d006a07e43b28d3d0b0d07e60a6803504fe1184250904d0f3a11f438c8221098a1a540fc88d684ff24fc2b64239829a08e41e880ad04fe0a442cc8eef0ac20bac22742919c6e127c10483eb029a11843ce847d0442131414d88850a7509fe0a685570b0e44c4333814f10d108e61f584fd029a00d4931920d03ee161c13f823910c2080c227409f84f60794408856505220a8c35e809f002644c42ff872a813f079400582a304f6284404f42a383ca204413d800b07ba0a8c154c08b10cd0a8e1ee80390e92260444741e583ca1142100c819040221a2146c14d0015079613d812910e61a8c0b9814320de1c7c346800b0062079213dc28d0d86189434985e70e6211841fc847f001600e41d4814d04f50a36361828d0c4a1a4c151847f02ea004c8988eef11ee1c0439f800a854704f442242958c021862146c28d052305d40ae428d8bce1a4c312865d08fe107c005814d029d09ee745853884ef2e1c00542658cba11fc29a824110ed032620e80ff0191097e13c80630072022c0f8825f11f6250c20e854d05d63bbc52f425f87ba197447383bf1dde1c020f2d1bd0e95073e05687f6838b132c357805e829312b41c5404d829201320a8c02902a106de3ea85070fb105ce087845108361a8a0aec0a10c99052e0318014824708d40e240e78bce01f62598f86806f0fcc312402d8016005605480138026039c0a5800a802700dc009801500fa054c05680e702e600dc0168b91172a08b423084a503ca054208bc6bf226e026203ec013002a02e403e8123170a03941508116824705cc01b80e70026051c0ae8019004e010404c808d04aa1a2c7c980ad16c62e5208bc01500fa004c08b812302ce058c0b9803701ce051c05c815d005a40ac8168059013244dc0138041011a09343418773015a2e445b890cf172d048e05c80970136048c00c805705460ddc5c2839e822f00dc07380ad1355005612f8037005a039c00a8037149a039c0568b95022e1a0c0f291bc822f039c5ca854302e6045c01b815d01063dfc7d291f125822e2c008923321ed004e0098173036e00dc0ae876f0d123e7491b81ce836f039c0db8b4484bf039c0db8b70839f00dc01680e7002906de05680379632073c5838143163e06dc0738b0f161a08a403e8b170212106c01b87970efa0d343d582890f7d06de58880e7049e073c58f8b0f161a08a40168b1b1632056425281b6839f2c6458b8b1f161a150c044802d1636265c4cd81cf162a04c400941cf839e2c5c58680e7161e2c7c02d91c3163a004c33c87331685073e00980e7161e2c3458f802d16362c5c0e785430112265c4cd820502620a4458541cf963e039c5878019004e0104585801309a22a9493983b916421bbc58e91c31e3e0c420cfc1cf23f505ce0738960828b13e49618059013101f6009814502e640440a2807d033e2c7c0a3825e833f067c12fc411028a01f412f802d16360ea48378715219e2c3212fc0ad02e5067e0a2807d005a108c0cf81471635067e0a2807d033e095e0a3800a833f0ffc0a2807d08c205cc2bc853d08221ad41d4825f161601040a4813516222c2491c82bd161a03b41148257033e3764262818f1f7e06f212fc145028e01f20b9c145082200b40738b91161e2e545cb807d0026051c0a7c46107fe14f404183a9006a0dc494993110d1a1b9c0468553076905160a78145002602b40ae802d01ce2e444d489a5171a2e3c092822317160f3c8cc8b92829f053c0a2415d81ce05745c0824116e105760738235044e2e520a2c01301ce2c3c58f8b19162e051458e8b430dde1cdc33c8b0c828b2c7c0168b1b132e266c0058b0d0112150c0988173162904c61e8800905be0dca001c3fb04f60004001815c805b04c40738961028a00b42598b230c022c3c2c18b17095a) (ReplayFast.packedGroup 6 0x4f420f80fc827b001c09580cf1fba039c0ad83cf0d3630cc0568dec8257001c60c80a9015a004c0678daa81fb004c08480fd0ef9039e003803f231d02d6003803101fe3fec0958013019e039c05680b48257001c01880ff1ff602a405acc97197230646258cb3016a30ca094c0a91979049e0548cb2822702a4720410f815232e2080c9f513e20b9207fc08b02a903e611680ad190d03be05780a918e9039e0188ed11b563ae40658e251daa050c1758c74819302b472140c7851221c2059c0ad1c8102c621d878c806300c46cd8007016602c425991030116055409780310846027c084810b1eee0c1c18180cf1fba205441587ed09220a144178641018902ce00380b10966022c0aa812f0062040c00980cf1fba124424784231b36208c2228447103620ac1f5852f1e7e474c3558913018902c60039103011605540978031016602c42118d9b03122092059cf770846366c412818b102902c60458155025e00c404fc4231b361df2018c015000e022c04f806f019e02c401880ff029202b46f440b1800e033c0568da6813f027c055c007014f033c00a409f815a3aec037c007084602a400980cf22a206d40aa809f014201bc0568dac80df001c8a880cf015a37bc8648863079e0f444ef806f1d99027e0038fdd02b6440c8a880cf082e12b441280ad0966124424780c5105e295404f836301fe37ac3be83d11eee2a8c941409f9b1a36a41e88afc80db012c036408b8096014c036407d9932042411f8c9680db33e40034053800e012c0b49151008a01f45668053002e28a4084842300da022c0658ea504822412045c7850f5e10140bf87b8802f08f400b822480fb001c0229151002605ac025816900fa465c0bc83a3049e2e8c20288a301523c7a03ec007009601f412783411ff501f6003804b22a201b4211810900261e5c05780ca80a7014c78f406d80262bec05681031c1d014e00983df07aa02b4763404b800e014402b805900b6006400f80cf02d23f64531816f0136075c135806d03ea014c02588b715422d4417b8a4304a217cc2058ad680db001c0b4809b04d6014400f812b00ae016c91689b906f6483c003805100ae016c0b4809b04d601b421a85a3245a164426b801f148e04ac0b78319067e0d1496180cf002618ac2f282af131e130466a8f2f01563d9a036c00702d229bc24e84b301b1014e00381691fb2014402c805714c605bc172805b0096351c0fa829b06022d42028d217000d012e00381691fb2298c00f805702de07d45508405024d01169388006805b0464203400b883a0402003c00b000e1b0a005c00708a2223c016801307be012c00e800a805b00b4003807d0d7900b6003802d07ba1142016c007027a00b4154800a806f0f9c009402d88a2001e005809f008a11fc00384fd005a00dc02887310ec21892028c65d09fa01b4777825908e21c0201bc44d058201b4312808b079e239c20380ef2342031c13484f1096a0b642b7402d800e011404f801304ee1892003c045013e11fc29a802d0e62001c29c402d80da032401640078a6a014400380370025001e31983ab0a8608d422682c100da38dc10483eb01ce0d240a3846107f20e4c7458299000e3b7a028c5351f0e180401b80131c6e127c0a38625006a096a022c09f01f202cc0878015028e027c07c80831dde044c3a583ab0a8605340228051025211841fc8d9500023a2a028c82d00da1d2c0fd84ad1196014c3a98105020e02c40c9819505ca01441258391226a0a4c5468b6880a3133c256806d0c52182415880510f3e186425980a6816301b40208e4b21d21e7c158862880a7133c777811303f601b4010805321d218a430480510c321d64259860709f2139c2ba897280a318cc2bf81fc808b3bbc089882d010601b40588f8500a201142f08d9502510536777811303f620b403683cf07ae3e2426790e900a218a42f0923f0251043e04f80f9016601b401a808b082e07cc51e83cf00263bbc0fd84ad1f1217dc87483b10c6903e6036887303e2022c0f983d100262234064c03d0be102ce05980150e2600cc0a38247011a1a2c35687370d0620b404f808300da032408983ab01f202c422e86072526338c0d8812881f3027c3898033048e051c046868b0e6e1ab406481130d123e742168839099e235c07c840107ea0c4c30c875902510326036803d0e2620b42f891a114aa152446b80f903ba0674063818f078902ce04f806d082e24fc0f98a3d002600f40a382eb090217c452f40b187d6005204fc5cf028e080404f80ad108a1d946e28868813f00d40a3806d011a1a1c34486eb1f3a02b4422893d10d217e4835837323fa149c00985570f3214dc1f4406d80160054036806302ba027c40886c308a202c435e83dd01921d6435b40b180da01f622886c300c6057427e913100161cac4a1894480db02cc04f817500260794211806d0d2612b40b9807d0eb212cc34b89570aea204a03ec10f00db05d4009807d079e027c21181e5016602c4256817300da05340a79282829b186410f887280db12b412b8759096601b44ab88730aea181a058c2570c4a107c01c814d1f0e1d64005825f01610536198847e80fb027c0f28257080e127c259810f029a189403e847f09921804214414d82ea004c04f84070966043c059814d039e21ca0f2c0b30a6a002c05981750026)) (q (ReplayFast.packedGroup 6 0x10cc2cf80df080a1f247f5866f05360d641a1840c80d7001c4189175174a34a421982b30c25012600380b5008603d40b38831019e004c02483cf07be0f647d4899f155207d48058b508093001c04a80fb016a010c319804b01ea059c06780131f7e04341cd830705360a6483e822104aa127c055809f009231946658cbf19363e6c0268c4f0cca0b0a024c42b191e012437c871108b201ac0948cc480d7323c37a806b193231742308de480d716b464786fd01021bd437486b90b960fe402383ab005e05dc20a806b198627dc0f18c630d8e14f423482190eae0c4425c867e813f32bc05f8ca8812b001c05a8043009603d40b38831019e004c04f8113012a02a400380cf002609e44f38ccb199a281465f8c9b0ff21cb4172804d01b6081c2f1929f0585044e00380b5019e004c08980ab198a32bc094c1771941044e00380cf002602a4003804b0086027c25380cf0026040c3ad80f502ce20c413c89e7017e011c2158c8f00921dc437a86fd0bb61ba4040811318a2326429e8d948227001c0678013005e41ac03588371986077439682e51f320c2415c8c4c817f001c0678013194e32541d4906b0dce433c62f409f800e033c0098103013d0176230805c813f001c0258043019e02fc1f680f502ce20c421182790156279c6cd81750e5a0b940fa87ab0bc60a6c1848183013e0d4c0ac40bf800e108c0678013017e044c3d740bf800e033c0818012816b001c021804b01ea059c41880cf002613ac8d4826b0136374c0ad80b50e5a046c26980fd052e0fb47d4914706760b1405f4095812a3d0205fc423020602a46cd87ae816b001c067801304f20a945548473156a0246253816c8087001c02580f502ce033c0098279008646a43ad80b505921684152814d155204343168ab5158a040c25883d9012102d6003804b008609ac05f8dd3235203d40b3883105ca351c0fa8e05096a02d412840bf800e02fc275410f87b61d72024c0470091036e00380cf00263c9c5b98cc88087059c025862f0086036c003804b01ea033c25a810d060e0bfc1214095800e033c0098f0916e632a2048c04707f210ac04887c70c7a1f2a021c04b0086036c04a81670c5e001c0678013096a040c258810f0fa618f432287cf06021eb2087c103096212d43e64043800e036c0218095040e012c0678013152e12d420383cf021e04842bb87cd00ca21ea090ccbb003a3c6a06dc0db000e033c094801281b7001c025804302fa033c009813d02ba0f940908007019e004c06d8007019e004c5b98177198d057602581608243001c0678121002504f60038f611ed23ccc230906b094205dc1ff86e71e8a1c141f291b082433c445b98cb081b702a46514095800e012c0b3862f012a03d441880cf00260b9406d8ac716062ba45b98a2081b7036c07ac00700ae058c04b40db800e012c0b3862f012a20c445082e501b62b8c56d8ae50aee12a430e84b512f1036e00385d30bb2059c025862f019e004c08184b101ea036c57b8ab716e6281206dc0072446176406d83df0c3a2b5402383f908560b4c04840f58fc22b9c3f1864922a61f9206dc0070bb22afc4cf8ac30aee10ac3e34095800e033c009827905ae0b24152814d1582043455e8ab5158a040c07a4043800e059c025862f1062033c009827900860b5c16482a51a5205341c7810d156a2b140bc8ac102060572021c0070086036c04b4043800e010c0ce816302ce012c3178831019e004c25a840707da488c17281ef1bf6185404a810902b2050409e81b902fe04843c087790de614843c1413d896a144479f8a97102d048600380cf0212004c0dc817f0efe1e0428b8778812b001c6fd8615009612d420380cf07da488c05d81670c5e20c405c82b90082072456b80e51c96400408f898f02fa028c33b84a70641010e003819d02c6012c41880cf0026010c06d8095096a101c1d383ed027a04840c4847502a60944051822b078d062673382ed0b1e10cc87141218152331a06dc04b017f12d405dc007245a101a04ac007008602e40ce816302ce012c3178831019e12d454b8407074e0fb4911826305ca009404a811f02a6036c30a82510176382c79f829a8177094412185c70caa217c17e80bb0eaa06c42908326812b1d34121839507424af40704043800e06740b18095000e033c0848167009618bc25a8407079e48b41f6809900860a3c05f8ef9079a37e42c785e51136090c0da4095800e033c084819d02c6059c025862f1062084404a84b5080e0f3c1f6922300860b9408e80bf02423be41e68df90b1e16742f28611113606240dac17d1e963c743728dd08313263c42f83950a2a06220d8ca5f1cea233c44e8754833b001c0b1804b1062033c839817883130cac3aa417f815633520bcc007096a220c20384f507da48b41e6417593fa36444f44043800e033c131804282e713fc28987dc82d705ac0548cc082d702a464e8e1b1991059e003826702ce026a0aec61d15cd053e64d816d192905361528aac8293287498089d11cad050e126823b0fd104f6294813d0382398a09ed3010996391a07ec0fd000d023e0478ed881fb09ac14c40b5800e20c413584eb016a0a6400c8021080e3e9c4f540b5a072001a007c007016a03fc7fd812f0062108c09580fd196602a4056800f1da104ae64b80a9015a241c75c40fd8256) (ReplayFast.packedGroup 6 0x27b44f48843143102560038031005a09e44f3816f220620c400e809b012a056c04f90c112da27f457e89e8813f001c04c8831003a0b441038e050532055c95e836a8043001c0b79103106200741358dd309d6134c04a8dcf257a0e540ab836a8033001c0248081005a09e44f3805702de440c418801d019e004c4fa8ca51866325c6598cbd0202021c2338d11005e1c5438c8dc90dd632ec1888f9904d613ac26984c51896006401089ea8103001c00e83e502323732016c007003a033c1e7802d1e3d0126003801d019e027c3a1815b009232dc78580b48093001c05d80572206027c911805b04f2279c81f912b04aa028c04080cf00263bfc05f8fbd014a036c0248c630c063e6c6448dfb1899036e30086ff1bf6474205fc00700ae028c04085750176440c04f922300b609e44f3903f22561d0c06780131946326464b80bf0206177414e83050fbd02ee00380572206027c911805b04f2279c81f874302b6028c0408831003a033c00984b313721cb41e780b50aea02ec64b8c5d038a311c6fd8c83193212b41588c2e8177001c06780131f7a029411085fb05360c1433940b5987232dc0bd8cc0813f001c02b80cf067a015c05180810a7a007404f83ab07f602d461c8cc10466335205ac007013e015c0518081019e004c3fc80b4813f001c02b80a3010200740678c31196232ac04f8ca68123024461840b5800e015c0518081003a033c6178c99193a027c65140a3800e20c4067826b031a46a42758573013602ec568856e8103001c00e80cf002630f46628cbb08ce08748838ca080af001c023801d019e004c65f8c37196a04d423391071935011e003801d090a011c3a1806b00b60f2c07b917507ca20c48d48f6b09ea163c2f5827913ce44ac911859b0776033c0098883080a114c65b8c33197632cc2ba808708d614f405a4047800e011c06d815f019e3c7c0484047800e033c00980571e3e011c06d846b02be34046594057800e015c0678f1f07f2036c23584850026037c0bb8007019e004c84480a318c202040998c4b0e76321a06fc485192e057c252814e8147001c0678013005e0eac04380df091a3e6426280fb0a8604cc1a580a3184a2d2c62b40fb800e31b462082330356273a06fc6e70dda43fc7ce854681b7001c00e8c31019e004c61a8c3302ee30ba048c0fb1949015e003848500ae036c29e809102b6057c04d825501bd0246003801d019e004c07e8c31186a024461940fd800e121402b80cf0026021c235810d01f9036e65d84a701b50436087810d1975043e02383d91a01043602388ab196d03f600380cf194a0f8c07dcca715fa325206fc007003a033c0098c31187215d40874057800e007413584eb0136015c3bd40db800e00740678013187a32bc4048cba817f001c300801d019e004c0528c2f18ba325c68884af038a0ac4018871d188e320c89a8737083102ae29e808707560c2a04fc467010e18040098923014a3252040c007045e064400e8f9b24da09540ee80990532026c02b873880d70b3c85b405f8e86001a02ad12b000d012e32b864f0096194c32589248097193c49386591315012600380cf00263c947af8dd5198d010e15b80548053021464a401d809200740558cb8803b001c02480cf0026049c00e806b0092010c0558007075609e40a6804b019e004c4fa8cb518c20fe423080890a8623fc33a8cbb0d52046c02f8c4a803b001c02480cf002600740548cb6803b001c13c8049029a010c07a8167106200741358dd30e5a134a00ec00700d60eac1dd80490096033c009801d07aa3c6c7428f131e2a3c7c1fd846100520b6a00ec04901023c4c00e8cb28103001c02480cf002602040548c96810301ac0248043009600740908cb518c214f46fb8089247e1b9c4498f990e76312a035c00704f201240a68043009603d40b388310102027c0358ac91e0e1cb417281f50bc603f45a883cf003a3292035c00700b6470c1f2806a813f001c79c91a900d63c5c1e7801d196d02060248043009603d404f80df01f602fc0408f3508c23cda040c00701ea012c0218049013e037c07d80bf07de14f42ba8279029a033c009805b225601ac0408255079e0f3406d84e308c2158c9018f1281f7020c0448c60813f001c02480cf002646a404f40df82423cf41e7806a817f001c27e827900920534021804b01ea033c009855d017e0f3c1f0806b1e0d02fe0038049009603d40b38831019e004c13c857501b602fc02d80bb1e6a2b24747849f05ca07147248dfb194a05445cf40db9e2a007465a40bf800e026412a853d0aea01241ff80bf1e6a020478983cd07524a9a05fc0070a7a15d402480cf002602d6003809904aa025c0ad80b5075204aa05ac3ff221e44342718427079a027e0548ca4812b001c0678f531f7e0a6203ec09500fa1e4c28b87d4812b1f6c3ca85050fad01f627f850b0f2101260038043009603d405a804900b601ac1f2807d1a523f541e6407d800e012407a804b008602d403583e52446059c418872d00fa10143e4407d800e010c05a8049225603d4025806b00b602041e68df9110616741f28831065a488c0b382e50e5a0a6c202800701be033c00983371fd619bc17d83071bf60d64070807d0152366c0818d190f7501f600980a900f9020600380f5008620c4911872d009601ac1f2912b02ce)))) (q (q (q (ReplayFast.packedGroup 6 0x6e46e4821a800b00047bf801502b6045c0da918b000a00442339057038a04d40f2827b01d2031410380a90026050c10d826b0246058a074c01500023e947f6821b04aa058c13f90f681cf08cc041c0130152081a00ac1db040e005400087050466056c0fd9277028a094c1f381c501ce086c3b4879c8003081c0fd871503ca09ec10d800103b600c40548013047e094c0a1825f036a05140b983cf1a22031401084b301d206e2000c21b040e020c0fd87150d06079413d8987038a02a40a3801323ea08cc129825f02b605141e783ab14ae10ac1fc8001221a152c046414d829a05bc0f1870704390bb615281df026a06320a1c3eb04bd04661b0835f057a059a00cc0190285023e00c808e81f3006407c40178032005a003c119000d02f600c80bd000d018600c8061000d036606c800685d7006475541bf837e001a118c0190462001a174c0191926001a173c0192041027604e800685c71d6c00342df8682001a16ec0190649066e00c819a85b7006476542d993da001a169c01918510b4600c8958858f006474442c5803239aa0ecc01903b2001a0e5c019039504e600c81388583006457d42b380324adc00342b1800e006448d42138032084a157c3cb000d0ab600c888a855300645d142a580320b1a0f5c01903d50a8e00c8acc853f00642e6429b8032363a14cc0191a550a5e00c82f0852b00647ff42938032282211dc01904750a4600c8346851f1c34003428d8032222213fc01914f509f600c83fc84f700644d342798032142213bc01912c109c600c8864845b0064116426f80323f9a062c019018909b6136800684d700642c240cb8032032a076c0ed000d09a65d2800684cf1afc0034265a206001a131d197000d097e967800684b745d40034259a18a001a12bcacb000d094e6ff800684a3006495c8006849f488c003424d80324844003424ba056001a11fd151000d08f600c91b48473006470a4237a05a001a119cfdd000d08be00c89e0845700644ee4225803237c210fc01918f9087600c8eda84370064760421980323b9a108c0191da9083e00c8ee2841b00647704209803239ba103c01918e1080600c8ee883fb006476841fb80323ae20fcc01914d907de00c89e283eb006454741f380322a220f8c019150d07be00c8a8283cb006453f41e380323b720efc01918ed077600c8dac83b7006475e41cf80323aea0e2c0191b4d070600c8daa837700646d741b980323b0a0dbc01904e106d600c8de8836300646fa41ab803237820cec0191bdd064600c8dec831b0064615418984de001a0bfc019073905ee00c83a282f300641d2417380323afa0b7c0191db105b600c824e82d300641294167803209320b1c0191cd1058600c8e7082bf0064739415d803236620a8c01914d5053e00c8a66829b0064764414580323ada09ec0190419013e027800682670064107412980323892093c0191c59048600c8e2882370064713409b8136001a04bc097000d026604c8006822f05a40034115803231e2089c01918b1043e00c8c10821b00646394101803231d207ec01918f5016e02d8006819f1e2403487a8816311242db88570162033c436843f10e903ee003836b01ba45c404b40ef8032004c0848afb00f9037e0a28006814f001c00c80a681b700640ef81db1dcd02c6058878e819f112c221886a816302c43c540bf803208da05dc3070b3502ae08b8006814f06ec8048c92814b001c00c811480b3001c02c81cd0131028e00c80ee813f0b8c16e8170812b02543ed87df0a021f5a04ac173036d020642688550c96214a02bc32900ae192c31f8659125d015e02b86470ca6264202bc92b0c7224b2026c0191509012600c8d4a808f2384471864b11a100b600c8cb7015a3b4a010c759031900767368019800e029c0038019003a30ec01080cf0026330c2338c9f20d61bb47ce924e804332e400cc007106209e402b910302de01244f3808100423f5c17281f50032086c39685e30532189c33882550bf617d4026802d1896325c8318c60805b001c024802d004209e44f380571fae0064881816f03ea20c4396829904aa020410d862705ca178c33885f5009a024c2fd829b044212b402340939932318c7cd8c4c809b001c418873b0c2e3fbc2c884fb1fa5011e003801d019e004c023853d009a32546178c5d188e0eac1fd8886809b001c00e80cf002600bc20b8c81061e119c6134047994231540178417061d00660038057220609e402489e702de00847eb81f510620b94040801d019e004c00c8031009a011c04f8601014612ac43f809500ca0e5404940a3892a0bb421a40938fa20c1c049409f800e00740678013187e32c466d8843194502560ab84b70c2a1bfc41a40478206011a026c00710620b9413584d31c0a0e8404f4047998e12c466285770f9a0c1c17f809304ea090a010c007009200b413c89e700ae05bc881801d096600640188021012a095405180471932331c6628c630aee3e6c6268dfb02ae12dc30a8c890c0620fa023c057009209e44f384b3003200c40108081003a011c6508c95194602ac6174047800e015c881816f009212cc00c827913ce00c401080a3093e00b4023801d019e004c017841720d61bbc37687371f3a1b6c1db8c3d009a338c1988c2d1bf62962051c00704f2279c418801d019e004c172896d13fa) (ReplayFast.packedGroup 6 0x8a4024829f0546318c0188c6508c2128402e82a3047602dc63384c91101012611489d513b2276c4eb80f10546318c02480ef014e00dc6338c5f168600243768c651f3a0502024c01704760a8c017822107be04fc49086ed1f3a0af402084170282236c632846102ee128423d8c5f0aa2096c02283e509c6012463341418546005c131925105a504fe1518017025a054c63182d308ce38f2078d1bf014503ae16780f101d6416402d81a1039504e678a8f4d21f23a4a099c0f5046e0b92093c51b0059048e0a08423001e00440c18185030202bc05680370146390417181230f721eac1cb84b482470c1c17f80c783a2031c26d410f807e017c1e782ff0d5600040658333001e043c0ef86e5022900662118167047600643fa87f1050a032a084cd4301bf02b400040c1806e096a042c08b010902fe18382fb01c502160ab84b7017e028c018807d009e048c04b815b0182202c06f80a7010a008415440df807a013c7e480ef101a0b641e889e8810b028c1e78037014e024405a80df101e02142738cc515fa30f2060c04f062e025a05fc1090536028c0918117051e05fc17e82f502ae12dc01880c1008202fa060c0e101ba1d7c2e180c1017f05b405f86628247013c018803d04ce09bc0bf82fd00b50426051807d009e049c018803d012e048c7e4815b190627940848c2c8247055c25b8133024e048c0184133831a0e1c0e34123861a013c01e8fc9012e056c09189db0211049e61a8eed1911048e6418c2f061a317208bc2ff08ed042607783cf15f9041e01b80ee820b0b3416581b68147028c080cc61020232e40828c4b016e00b42c08c970992040c12a8cb313e227d4114854321f2410c1e780ef183102de01f80b7014e017a082ccb91966325c08089f113ea041405180a701de30641308c60820b32e464b803b020200b41dc8c608207013c04c40ef809e00f404b809900c3017c14e801380c2004a02fc05f0025016e02d801280ff01fc00940e9820a004a073c1070025036e0ff801280eb01d400940bb8416004a05bc203002501ce039801280e301c400940a787d6004a01ec03d002500fe01f8012809f013c00940a5a15623e2047c3d1032d020e16f8158802b02e400a40818ba602ea03ec0af001501ee12e827a80f335341164077903e09ea036d10b0015012602485d080d30b6c0004063855a0b42030c04f00f1017e027807a80b7013c03b4055849e2b4a024c1e70015011602d83cc8087093c564402ba5d221f200fc2fd02f10046026819b027e0772005c01100b6018c005801f00a2001c1f28133074e00ac1e180430a3617cc041807c8087004400f805b00a2001c1f2806c800f001c203401f803e002c008805b04ce015402f8063005603dc0b8823101ee10cc15585a30b3e16448c0842702b604cc89c804501de146c2dd85f30bd60c0402180e1045a185c18d81690669011600083a904320804016820d02de4c0429e841707fe1ddc886402b8022018400fc00b02ce0044031800b00b6470c0998001074e08ec00f9301109e02a413e401f80020e9c03181330432049c06d8a7c8017004402d800b238608c2005c0630022007c015800100d2002c07a8045080a096c839804901960b0408487ae8093002c07a80630022007c0158045080a096c2198a4b20e6017c127805504f609b402082b9009248547df82e6808b004402f801f049e015413d800b04da03d4031802b046e016c0228081008202e415c92c500923d4c7df830710fa1a7c54683cd05ce41cc90a40498022017c00f824f00aa09ec005826d057202e4020800100d2018c015923901ba038c0248017025a1044199816b043e077c0cf81148103018c21180cb058204243dc8277095a028a022c01f00c609ec06280810846032c1608109008a1ee43df82130cb61eaa040c0c50022017c00f824f00aa09ec005826d01ea018c015805b04ce010405c82b9039202047a982432252012a040c01100be007c127805504f6002c13682b90172010407a923901ba05b400b811f0101002e00080690022007c031802b00be056c02d826700aa093c13d82af00d62a4400580f7053203c444884d9079a101467b8569011e03140bc8242811f1a7c335829b06a20bac9484081845a007c11b801100b6099c12780c50c2a0b1c47481d5010201943d0402b80b601440df8405000d002e000802b03ba077c0ce800b03f900ae09c802a80d30f841ef802c8057000401581c10d360642015c001005e498c0dd802b04490116031800108460b0408480cb0f1609dc051806920d61bb438884ad08be176c401806c803f004402d826700aa018c13d8061056609340528295003e01146da843303b2292c02082c100fa01b605480fc803f004412682cd04a20f3c02d826700aa0a5405282b300c2017c0ad827b003e10cc0ec8591149601042f5851b011d007e0088251049a064c1e7805b04ce015414a8001005e003c00f84c506221bb4388806d0107040c051406d802209440318061084e0f3c0008277014612b43db401f8082029c0de82bd02d9005600f80b7055d00460548001021a077c008811502ee0402008c0a903be000400a80530021005605481df000201b4008c10105da4a240c640059dfa473404d4001839e0054000814503f600c412980828003005400080e7022e06d40438467000a)) (q (ReplayFast.packedGroup 6 0x14c01f804f012e040c030803705c6108c1c18159023e047447a860d06ba00ac05440bf807e013c04b8053005e016c3be805904960552059c0450846175c2c585970ba609c441084d70f821ef428087ba805708dc01f804f00a60d640d7805b00be101401540a9809e099c174829501e2016a04dc099010601f40078005198e2884612804f012e040c029817d246e1b9438c83cf0dd6018401f8c5709ca336204cc00501520312041c005015a0312034cdb30666105c0164065879e03bc127806903dd015e0278097007e014c02d808f00b207bc1258190800b005c002404b85ba1ac200fc0a103c5007655b8ab313d229243ce8aae8017019c04b4005801605b400e800b003e001403e826500a618cc0278103012e099c04180570922012c13a803d00ca059c024825880af18cc0418057131d020e01e80530ba6035403bc0a701dd015e01e863306b20d5402b824300a6019420280ee80cb162c2ca861080af16d47dd875e800b007c00a807d009e099c0028103008f013c01e802503a60ba2002c0050c6612d400f8053046e059c020807d009e02dc024809701aa03ac45082e51cf6015a002c01f002a18cc25a80051f62011c03b811902ce0d4c02080650c5a085407180ed08ee02fc02540658702062404d401f803e0194041807d00ef013c0818267019d0196032801f0c66003c7d8835f02ce06cc0d381ad056a1fac03e805a80cb007c319800f008f471c72f809a803f18cc00f80450846011c48a890d0c862442023c423008e191c32d8966808f256c3228956808b02cc065401f801e12d200ec00b0c6608f40bd8077003e0d3c18082ff003a011c25a8511008a01f4091807e808f003c319801f00ee0bfc022c07d00f5007603b82ff051e0a4400f823d003a003c1b580e10132025c10a8493092203642b4840702ce011404784dd00824ac4681401d80ee0bfc1808293096a0dd42cf82151136059c051814b011d002e319800b00ce0264133807d003a01dc00f830105fe01fc02d808f014e00dc01e800f0846048c25a82e3080600b4032804706ea00148f485690a35019689481011001007603e806704ce025c04c80530c6601942ea84930182033c0078265092200f407783cf014e035402582750bea096430882bb01ce16fc7a4801c81ab17b4183830500b5033e31984b5238e18b42c68407021a012a066c09f01de04ba032c00b116601940c1880080cb002c4598067012e033c007826500ca234424788c9019a238c32888dc819b01f40338267013203340c387a2819b00f40298efb01ce035406688e103ae230c21e80fe819f002c3198065096a2342032c18b1165002e03288d9001618cc03b801f05fe01f4067805b020b00f400740cf801618cc03b82ff0202007c032861b00fa01fc02d803d096a048c3fe406780fa013a032c00b0c660c0403b400b8c66019c0678065020a16d40838851115a0a14005810d814e1792083c0650c86191420288a6820b186c69286370c8a22c2032c0cf00ce174c029806500fa03bc07687f2819f019c2e980530c660164182807d009e025c125852f01de055409787fb0c8a1fc2033c8af1129019603f800b00ce019414280ce80cf1e1c033884882030d440bd401d802e028c016812b006a02b4062801d0422150c2bf90ea81ff028c05681ee81e3074c725896a81cb0ccc06f40db809e0e9c0d2803f00b502a60568ca2811f00fc017407b807a016a03bc28f02f101ce029826723ba025a00fc28f003d01be0508f5c8073105c0378039183a023c60b406fa4c63a1c722403180622bda02accc11b7a077a029c053025a2e8413d85a50b260b2402a804f1f92025c01e803f01fe34a403d914509be01bc25a807300fe01dc056810080ef0b54164813d00ee1984296856b05d101de13d81650506059c20140739a5203040278fc9004e16942c982d505920f3c05380730bd613dc28d802d15ea498c55c406f9a5203040278fc90b4a164c16a82c90b4e0b5c20380a700e617ac27b889b024d014e5d082c905ae0a841538053001e0154027921b055d0156057827a80a70384072847700790126073802f81b6016a00bc2a3005e00d411d8049048208d400e8077016e057c26483dd06221bb47ce8017048208d40ae827900de261c0b04017805e01241208235003a0a8c11d801700ee02dc0af83dd044201540a8814f03f209ec0778037058a09e4092816100ba014c0d540778482002a024c04901e20842024c02f002e08ec1108049029601560278103007e0ba408281cd03a6016c55387ea80930a8c0178035047601dc024805500a6217405480b7015a086472d81b080ef3a74113821c80ab083c1138e9e809301dc01782a304761184018827301520f3c0278049020500c62e48995024a0152017c23b054600c4051810718d202246618a13141e01740178c3b19ae022c2a28ccb02621b94656829f00820ac2083c3df07ba02dc668402f8062330c05184ad142a0a8c00b823b0442017461d8053199603d423086e5053e010415e923902a602e407e802f022e04dc64040fd809e039c055405d88ce2bf409a815b220e013c04b4031854608ec01880890452150c13d81df03ee08ac11780a30016013c05b809701fa056c1ee8afd05a6014408a8131033e0434083804c806300c40894049807e018404b403181e2) (ReplayFast.packedGroup 6 0x1c4062807d000a27a4060803704d203dc8c0843300c202fc05985910b4600fc72084df002a02ec2f184bc802b327c0008c9d1cc236e2004c06700e201f406680c50032008c004803d002a028c01281d3003600dc053802700be01ec01c8091195632b407a819f067638aa01cc0cd24ee1c8c39286e90dee1d441b940278032172450a82d91326085c506401b80e201f400580190146105c03085d905b20e248aa400980460064230860b00fa002c03880a31d4a00ec01b803905c6029c2118175001202c44b58bcd010202240638238801301f400c800900b6006c013803f01b6391468c886f009a0a1c4ae4009801601f402c809b011e0bf41d38d19001100e600c812f007100ee002800b00fa019c211804f126619a45e6893900fe1ebc02c82fd088e01cc498402380e201f400583cf004602dc01f896f049e0182011c02300fa0f3c05f80a307a20b62011c167002e001400583cf080e028c2118ea500c619a45e688c108aa1e5a00cc071001601f466189fd03be32646318019079e02fc0308ea5007e25fc6264019819201f464c8cc3012602dc02a40058046020c04c8005012a00ec0238085040a0062011c07d019202dc0418099000a025402380231cee0062066c15b0015032612a8070818b019c133407180fa040a029c05300e101b6029806c8057014c01540c380a60332030c05300c102fe02980ee8103014c04040bd80a63672059c053148102c6029829c815f014c2cd409d80a6075a002c0050189026e029824a812f014c7e84095800a3362004c009121d0226004890a810b0014663406580a616a2031c0091149013e0048902808f0014636404180120a2a01dc00518ad008e0028cd48033001465e40098032002401d807d07060104023838700a60194000803d009e018c0118025002a0214010801f002e01b2031c00103e207d40f781f704920cba011c023003201f401e803b00be01ec044806301b9022600c807d0046017c03d810303a600ec023804f012e099c01e805302ae047c07a824b067600bc0718169042a21641914079804603ec031c5c50345017e01e80e901f9011e03e8053003200ec1c1800915e203bc01b8ba7045a010402380210bbe0b0c171816d051208b446280f9015a10ac642404780760e0c0048af1174e08b400c807d008201e402f8169008d017e03e804f04ce006401e81030076014c1c1804900e20a540ab84b70d55011e5d3822d074e018c46a80ad0d0101065788076807701f401d8019008201dc05385d70a610106027809704ce006401e81030076002402f804702a6010402d808901a50106027809704ce040c02c8295008204f202fc10300a60adc02f809500f6016409e4095809e025c133810301ae022633d81d300420ba2023c047009e099c00c803d020600ec02983830ebe039c02f816706b5017e01e804f1c961f140384047803200f42c582bf008e02e40a980f501fa0372023c019057e0024307858d009e00ec1c1809d019d00ee03e803a80830084035403b803200ec0518009057a01040cc831f0186014c0278103016e012402f806f04ce025c1e7803702b601c405a8089036e02f414a80470386074c259805b1c6203cc06980d10162062c0c1828503d2201a044c04f012e099c00480190042005433d8a3701b601ec3b18187012901c60278267011100ee00c8009057a0104029807d009e040c02482670076017c1e7806f00e2022609980a880e3051c02782670082012405b8103002e01c4132802101560a5471884c5021101c60a3804f012e099c00b80150cf6038c20880e480df013c04b80b705c20e2403782e880bf013c04b8267016e040c020805300c2017c1c4829500df4854010809e80db051c03280690446084201dc07d003202dc00b805301be060c056806502de36cc10e402b84aa2bbc015806f031e08dc2dc402b802e3a6c87b8f5a8013001406280c9000a0064154806d0056031402980831946287c50d8cc718ae105c057803b01de0f3c01b8071076632c4131800902f901de029807680db001406280ad144100ae002801905520af402080c50056098c0a99239242a236c1c4809b015a001400b817d0172328c50f8a1b198e028c66c8c6d01ea02242a180fd00da04c466a83e51961026e002817d00a6096c0418ca3198e028c658817701dd00ae002802b0106328c0518cb107a201c60028070805700ac03e80c080e3328c66380a300ba30fa015c02b04d201f401b402b849e006402983c300fa03ba00cc07d0056208400c402b808a108c0c381830056013c04b809b0efa05640aa811f022201c41a980170f2d01c60c387a707061e940678005063e061c0c587b903061df41ac865f0f2e1f0c14083690dc213a200cc1830056013c04b810300a60e0c14e801901da042c17c80530206013c04b829d12d6020400782670cf60114211818b00560e0c0ac811f016601c405f80cf82ce0d7205fc31f06b2005c0028899113e230442588b506ca0a1429282448167013c04b810300a601840b38017080a22ea052c60f0b8d00ae007804f012e099c081809b00a60e0c0cc80b7007e108c0c18187008a02cc030803705c602fc076867b01e2042c040807505f2033c0ac811f023a00ac012858d0c1e02940d4835c819f00140c1882b0fda201414285af03da20a2015c00f0136))) (q (q (ReplayFast.packedGroup 5 0xf3c01a80190482015c93181f28033000c006803115c5005603e800d0006004401f800f1042004c1e780b7003a006c0a3920d00d22942007c0c5001e001c038807d000a004401f80b90092027405e858b0b2a174c0378617052e19b2008c015025a006400180ad0021006e0068ad904ae2bac2ff8a4e803301f40038067007a392c3e28007001e019c03e80c5001a00f472580b900be02ac03d8ddd00f1005600180df000602b400b8003019200d4046868b1f26005410e811b24aa082200ac003001a00d404686891f3a005420b91fb11a60484268820e802b000c03e8035011a1a1c375821103d604a40f784e51a8607041e780be801f03d4003400d8116001a004c111000f0014062800b00fa000c00480b7014e001c4dc82e3013e19ec061807708460554007800d0196206c3be8823088a00640f588d280130024007c00d0001002600580c500fa0054004800f00d63a4433d813d00fe01ec1e7812f002e000c6a18333082e0522007c005019201f4001801b002a0024010800f017e0f3c01b8017003e105c0a480ad0299007e00180230665006e005800500fa000c00a809f0042003c056828d000207d400f824700d9005600180df0012006c00b802704e2000c038807d001600d400d8009002e009c41e808d0d163e4c01f8061079e01a40508f5d00560054035402780063714011c0ad0549006e00b801b001a086200dc0030012006c55f8af307ba088a00dc07100fa002c001803f001201841e7800d0002088c10e400d815a000a004c003005a002400680ad0421003600b800300e201f4005803f001a13247048d43079e0f4c0218060801b002c038807d00060334064803f00023c4c5578e0100c204ec23383cf006e3c1c1d58e85001a43d478d83f9002a04e2004c0c9000600b400c801b11ee00240008f131c7638042c0803303c204ec02086c50119006e00c8e511e32133400440198096000a004c00300fa38246a188d3079e0f4c02180bf0089000e03e8009020a019c03e80cd019200640048051002a006c1e78037014e024405a800300520eac0008c9f194230bc2c083fb010e3ab2001c0670012006c05183cf002a006402880230006017461d402380ce028c1e780190012014402e818c80370014038807d001612cc7eb80608007019c03e80cd0032002402883cf006e029c04880a3016a000c02e8c3c802b01f400284b3080e029c01040098012032403e800b00e2045464d8ccb140a319400a8061079e029c87c8cc8802b01f40048c651996326c08a8019007e00f462782611839002606680190012327c23080a3002a32541d583f924ee24a439140158016) (ReplayFast.packedGroup 2 0x340038071000a00440ca800f084600fc0008061006e0b8c20781a902da029404b80650cda1884339400380e2019c005807d000e004401f800101e202bc0308075002e003c012811d0246043a000c00f002a0004004801a8003000c0008241157d0026001800900fa00340078147002a004401f88210026)) (q (ReplayFast.packedGroup 1 0xc017400580e2001c03e80528007019c005800700e201f400b8011007e0004007842301e202040578bcd05f202a40018005008a018a002c00b00fa) (ReplayFast.packedGroup 0 0xfa004401f8001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27689 : (runProg 6 (evenMask 217) (s27689,get4 s27689 0) p27689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4089 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5101,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R Z6082 u70 70),Z1030,Z1030⟩,⟨(R u37 Z1973 37),(R Z6896 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3172,(R (R Z7355 u98 98) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R Z193 u72 72),Z5402,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1215 8),(R Z6466 u108 108),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2354 u38 38),(R Z6981 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3359,(R Z7587 u85 85),Z3359,Z3359⟩⟩,⟨⟨Z580,Z5691,Z580,Z580⟩,⟨(R u91 Z1427 91),(R Z6706 u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2649,(R Z7082 u85 85),Z2649,Z2649⟩,⟨Z3663,Z7729,Z3663,Z3663⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5853 u120 120),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u91 Z1598 91),(R (R Z6815 u85 85) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2872,Z7163,Z2872,Z2872⟩,(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5155,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z6100 u70 70),Z1095,Z1095⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6914 u70 70) u118 118),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z3239,(R Z7500 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5452,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6526,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2436,(R (R Z6999 u70 70) u98 98),Z2436,Z2436⟩,⟨Z3446,(R (R Z7627 u85 85) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z656,(R Z5739 u120 120),Z656,Z656⟩,⟨Z1501,(R Z6729 u70 70),Z1501,Z1501⟩,⟨Z2665,(R (R Z7101 u85 85) u110 110),Z2665,Z2665⟩,⟨Z3750,(R (R (R Z7756 u98 98) u110 110) u118 118),Z3750,Z3750⟩⟩,⟨⟨Z910,(R Z5978 u85 85),Z910,Z910⟩,⟨(R Z1655 u80 80),(R Z6833 u110 110),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2941 121),(R Z7223 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4964⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5189 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R Z6158 u118 118),Z1111,Z1111⟩,⟨Z2229,(R (R Z6946 u70 70) u85 85),Z2229,Z2229⟩,⟨Z3271,(R Z7527 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z455,Z5478,Z455,Z455⟩,⟨Z1353,(R Z6562 u98 98),Z1353,Z1353⟩,⟨(R u121 Z2529 121),(R (R Z7023 u70 70) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3538,(R (R Z7649 u98 98) u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u16 Z683 16),Z5776,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1534,Z6747,Z1534,Z1534⟩,⟨(R u37 Z2708 37),Z7119,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3822,(R Z7788 u118 118),Z3822,Z3822⟩⟩,⟨⟨Z935,(R Z6019 u118 118),Z935,Z935⟩,⟨Z1788,Z6852,Z1788,Z1788⟩,⟨(R u121 Z2979 121),(R (R Z7251 u98 98) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z5026⟩⟩,⟨⟨⟨Z139,Z5373,Z139,Z139⟩,⟨Z1173,Z6388,Z1173,Z1173⟩,⟨(R u37 Z2278 37),(R (R (R Z6964 u70 70) u85 85) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3296,Z7563,Z3296,Z3296⟩⟩,⟨⟨Z508,Z5507,Z508,Z508⟩,⟨(R u91 Z1391 91),(R (R Z6642 u108 108) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2593 u98 98) u118 118),Z7041,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3615,Z7678,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z733 16),Z5805,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1550,(R Z6793 u85 85),Z1550,Z1550⟩,⟨Z2827,(R Z7139 u110 110),Z2827,Z2827⟩,⟨Z3864,(R (R Z7841 u110 110) u118 118),Z3864,Z3864⟩⟩,⟨⟨Z1002,(R Z6055 u70 70),Z1002,Z1002⟩,⟨Z1834,(R Z6875 u118 118),Z1834,Z1834⟩,⟨Z3093,(R Z7320 u85 85),Z3093,Z3093⟩,(R Z5053 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5125,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1034,(R Z6086 u70 70),Z1034,Z1034⟩,⟨Z2086,(R Z6900 u70 70),Z2086,Z2086⟩,⟨Z3178,(R (R Z7377 u108 108) u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5408 u120 120),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u8 Z1221 8),Z6476,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2404,(R (R Z6986 u70 70) u110 110),Z2404,Z2404⟩,⟨Z3376,(R (R Z7593 u85 85) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5716,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1446,(R Z6715 u70 70),Z1446,Z1446⟩,⟨Z2653,(R Z7088 u108 108),Z2653,Z2653⟩,⟨Z3670,(R Z7736 u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5863 u120 120),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1621,(R Z6819 u98 98),Z1621,Z1621⟩,⟨(R u57 Z2929 57),Z7169,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4941⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5161 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1099,Z6116,Z1099,Z1099⟩,⟨Z2172,(R (R Z6919 u70 70) u85 85),Z2172,Z2172⟩,⟨Z3251,Z7507,Z3251,Z3251⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5458,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1307,(R Z6534 u98 98),Z1307,Z1307⟩,⟨(R u16 Z2445 16),(R Z7004 u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3488,(R Z7633 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5749 u120 120),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1507,Z6734,Z1507,Z1507⟩,⟨Z2676,(R Z7106 u85 85),Z2676,Z2676⟩,⟨Z3756,(R (R Z7760 u98 98) u118 118),Z3756,Z3756⟩⟩,⟨⟨Z916,Z5983,Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6838,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2945 121),Z7229,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z5002⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5317,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,(R Z6196 u98 98),Z1115,Z1115⟩,⟨Z2235,(R Z6950 u70 70),Z2235,Z2235⟩,⟨Z3275,(R Z7532 u108 108),Z3275,Z3275⟩⟩,⟨⟨Z484,Z5487,Z484,Z484⟩,⟨(R u91 Z1378 91),(R Z6576 u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2553,(R Z7027 u70 70),Z2553,Z2553⟩,⟨Z3564,(R Z7654 u110 110),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z687 16),(R Z5784 u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1538,(R Z6754 u98 98),Z1538,Z1538⟩,⟨Z2760,Z7124,Z2760,Z2760⟩,⟨Z3828,(R (R (R Z7820 u108 108) u110 110) u118 118),Z3828,Z3828⟩⟩,⟨⟨(R u27 Z954 27),(R Z6031 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6863 u108 108) u110 110),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2999,(R Z7258 u108 108),Z2999,Z2999⟩,Z5033⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5379,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1183,(R Z6402 u85 85),Z1183,Z1183⟩,⟨(R u37 Z2290 37),(R (R (R Z6968 u70 70) u85 85) u118 118),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3309,(R (R Z7568 u85 85) u98 98),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z541 91),Z5591,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),(R Z6652 u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2616,(R Z7046 u108 108),Z2616,Z2616⟩,⟨Z3633,Z7683,Z3633,Z3633⟩⟩,⟨⟨Z765,Z5816,Z765,Z765⟩,⟨(R u27 Z1566 27),(R Z6799 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2850,Z7144,Z2850,Z2850⟩,⟨Z3875,(R Z7852 u118 118),Z3875,Z3875⟩⟩,⟨⟨Z1010,(R (R Z6064 u70 70) u98 98),Z1010,Z1010⟩,⟨Z1854,(R Z6881 u118 118),Z1854,Z1854⟩,⟨(R Z3101 u108 108),(R Z7333 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5136,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1039,(R (R Z6090 u70 70) u118 118),Z1039,Z1039⟩,⟨Z2117,(R Z6905 u70 70),Z2117,Z2117⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7386 u110 110),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u8 Z308 8),Z5415,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1232,Z6489,Z1232,Z1232⟩,⟨Z2418,(R Z6990 u70 70),Z2418,Z2418⟩,⟨Z3384,(R (R Z7602 u85 85) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z618,(R Z5721 u120 120),Z618,Z618⟩,⟨Z1468,(R Z6720 u70 70),Z1468,Z1468⟩,⟨Z2657,(R Z7092 u118 118),Z2657,Z2657⟩,⟨Z3727,(R Z7740 u98 98),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z836 1),Z5872,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1634,Z6824,Z1634,Z1634⟩,⟨(R u121 Z2933 121),(R Z7205 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4946⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5172,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z6130 u98 98),Z1103,Z1103⟩,⟨(R Z2217 u108 108),(R Z6923 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3263,(R Z7512 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z406,Z5462,Z406,Z406⟩,⟨Z1329,(R (R Z6546 u98 98) u110 110),Z1329,Z1329⟩,⟨(R u16 Z2454 16),(R Z7008 u70 70),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3508,Z7638,Z3508,Z3508⟩⟩,⟨⟨(R u16 Z673 16),Z5753,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1511,(R Z6738 u98 98),Z1511,Z1511⟩,⟨(R Z2694 u120 120),(R Z7111 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3811,(R (R Z7766 u98 98) u118 118),Z3811,Z3811⟩⟩,⟨⟨Z925,Z5994,Z925,Z925⟩,⟨(R Z1733 u38 38),(R Z6843 u98 98),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u57 Z2953 57),Z7234,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z5013⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5323 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z6224 u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z2239,(R Z6955 u70 70),Z2239,Z2239⟩,⟨Z3279,(R (R Z7549 u108 108) u118 118),Z3279,Z3279⟩⟩,⟨⟨Z489,Z5493,Z489,Z489⟩,⟨(R u91 Z1382 91),(R Z6590 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2560,(R (R Z7031 u70 70) u118 118),Z2560,Z2560⟩,⟨Z3579,(R (R Z7667 u108 108) u110 110),Z3579,Z3579⟩⟩,⟨⟨Z691,Z5793,Z691,Z691⟩,⟨Z1542,Z6760,Z1542,Z1542⟩,⟨Z2768,(R (R Z7130 u98 98) u108 108),Z2768,Z2768⟩,⟨Z3837,(R (R Z7827 u108 108) u118 118),Z3837,Z3837⟩⟩,⟨⟨(R u91 Z971 91),(R Z6040 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1820,(R Z6867 u108 108),Z1820,Z1820⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7277 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z5040⟩⟩,⟨⟨⟨Z182,(R Z5386 u120 120),Z182,Z182⟩,⟨(R Z1196 u85 85),(R (R Z6412 u85 85) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2339,(R (R Z6972 u70 70) u98 98),Z2339,Z2339⟩,⟨(R Z3315 u120 120),(R Z7573 u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z5609,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R (R Z6662 u110 110) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2632,(R Z7050 u118 118),Z2632,Z2632⟩,⟨Z3641,Z7704,Z3641,Z3641⟩⟩,⟨⟨(R Z773 u80 80),Z5841,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1584 91),(R Z6806 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7155 u108 108) u118 118),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z4089⟩,⟨⟨Z1019,(R (R Z6074 u70 70) u108 108),Z1019,Z1019⟩,⟨(R u37 Z1882 37),(R Z6887 u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z3112 57),Z7338,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5144 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,(R Z6096 u70 70),Z1065,Z1065⟩,⟨Z2129,(R (R Z6910 u70 70) u108 108),Z2129,Z2129⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7492 u85 85),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5434,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6496 u98 98),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R (R Z6995 u70 70) u98 98) u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3420,(R (R Z7617 u85 85) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z642,Z5735,Z642,Z642⟩,⟨(R Z1495 u85 85),(R (R Z6725 u70 70) u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2661,(R Z7096 u85 85),Z2661,Z2661⟩,⟨Z3745,(R (R (R Z7751 u98 98) u108 108) u118 118),Z3745,Z3745⟩⟩,⟨⟨Z883,(R Z5954 u70 70),Z883,Z883⟩,⟨Z1647,Z6828,Z1647,Z1647⟩,⟨(R u121 Z2937 121),(R Z7215 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4958⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5179 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R Z6142 u108 108),Z1107,Z1107⟩,⟨Z2222,(R Z6928 u70 70),Z2222,Z2222⟩,⟨Z3267,(R Z7522 u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z437 65),Z5473,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,(R Z6554 u98 98),Z1347,Z1347⟩,⟨(R u57 Z2497 57),(R (R (R Z7019 u70 70) u108 108) u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3519,(R (R Z7645 u98 98) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z678,Z5758,Z678,Z678⟩,⟨Z1518,Z6743,Z1518,Z1518⟩,⟨(R Z2698 u120 120),(R Z7115 u118 118),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3817,(R Z7778 u108 108),Z3817,Z3817⟩⟩,⟨⟨Z931,Z6014,Z931,Z931⟩,⟨(R Z1737 u38 38),(R Z6847 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2975 121),Z7246,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z5022⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5365,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z6356,Z1158,Z1158⟩,⟨Z2245,(R (R Z6959 u70 70) u85 85),Z2245,Z2245⟩,⟨Z3283,Z7557,Z3283,Z3283⟩⟩,⟨⟨Z501,(R Z5503 u120 120),Z501,Z501⟩,⟨(R u91 Z1387 91),(R (R Z6632 u108 108) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2589 u118 118),(R (R Z7035 u70 70) u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩,⟨Z3598,(R Z7674 u110 110),Z3598,Z3598⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z5799,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1546,Z6770,Z1546,Z1546⟩,⟨(R Z2777 u38 38),(R (R Z7134 u98 98) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3859,(R Z7832 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z6051 u70 70) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1827,(R (R Z6871 u110 110) u118 118),Z1827,Z1827⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7290 u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z5044⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5394,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,Z6450,Z1201,Z1201⟩,⟨Z2348,(R Z6977 u70 70),Z2348,Z2348⟩,⟨Z3322,(R Z7579 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u91 Z558 91),Z5656,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R Z6690 u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2645,(R Z7055 u85 85),Z2645,Z2645⟩,⟨Z3647,(R Z7722 u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5849 u120 120),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u91 Z1591 91),(R (R Z6811 u85 85) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2863,(R Z7159 u110 110),Z2863,Z2863⟩,Z4905⟩,⟨⟨Z1026,(R (R Z6078 u70 70) u110 110),Z1026,Z1026⟩,⟨(R u37 Z1969 37),(R (R Z6891 u70 70) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z3144 121),(R Z7347 u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5115,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,(R Z6083 u70 70),Z1031,Z1031⟩,⟨(R u37 Z1974 37),(R Z6897 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3173,(R Z7357 u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5403,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u8 Z1217 8),(R Z6468 u108 108),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2355 u38 38),(R (R Z6982 u70 70) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3372,(R (R Z7588 u85 85) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z583 16),Z5708,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u91 Z1428 91),(R Z6708 u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2650,Z7084,Z2650,Z2650⟩,⟨Z3665,(R Z7731 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5854,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1606,(R Z6816 u85 85),Z1606,Z1606⟩,⟨Z2874,(R Z7164 u118 118),Z2874,Z2874⟩,Z4918⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5157,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,Z6101,Z1096,Z1096⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z6915 u70 70),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z3245,Z7501,Z3245,Z3245⟩⟩,⟨⟨(R u8 Z356 8),Z5454,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6528,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2438,(R (R Z7000 u70 70) u98 98),Z2438,Z2438⟩,⟨Z3447,(R Z7629 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R Z665 u69 69),(R Z5743 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,(R Z6730 u70 70),Z1502,Z1502⟩,⟨Z2666,(R Z7102 u85 85),Z2666,Z2666⟩,⟨Z3752,(R (R Z7757 u98 98) u110 110),Z3752,Z3752⟩⟩,⟨⟨Z911,(R Z5980 u85 85),Z911,Z911⟩,⟨(R Z1656 u80 80),Z6834,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2942 121),(R (R Z7224 u85 85) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4965⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z5190,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1112,(R Z6160 u118 118),Z1112,Z1112⟩,⟨Z2230,(R Z6947 u70 70),Z2230,Z2230⟩,⟨Z3272,(R (R Z7528 u98 98) u118 118),Z3272,Z3272⟩⟩,⟨⟨Z459,Z5480,Z459,Z459⟩,⟨Z1355,(R Z6564 u98 98),Z1355,Z1355⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R (R Z7024 u70 70) u110 110) u118 118),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3539,(R Z7650 u98 98),Z3539,Z3539⟩⟩,⟨⟨(R u16 Z684 16),(R Z5779 u120 120),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1535,(R Z6751 u85 85),Z1535,Z1535⟩,⟨(R u37 Z2710 37),(R Z7121 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3823,(R Z7791 u118 118),Z3823,Z3823⟩⟩,⟨⟨Z936,(R Z6020 u118 118),Z936,Z936⟩,⟨Z1799,(R Z6853 u118 118),Z1799,Z1799⟩,⟨(R u121 Z2980 121),(R Z7253 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z5028⟩⟩,⟨⟨⟨Z141,Z5376,Z141,Z141⟩,⟨Z1180,(R Z6390 u118 118),Z1180,Z1180⟩,⟨(R u37 Z2281 37),(R (R (R Z6965 u70 70) u85 85) u110 110),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3300,(R Z7565 u118 118),Z3300,Z3300⟩⟩,⟨⟨Z509,Z5508,Z509,Z509⟩,⟨(R u91 Z1392 91),(R (R Z6644 u108 108) u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2594,Z7042,Z2594,Z2594⟩,⟨Z3616,(R Z7679 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z761,(R Z5811 u120 120),Z761,Z761⟩,⟨Z1552,Z6794,Z1552,Z1552⟩,⟨Z2829,Z7140,Z2829,Z2829⟩,⟨Z3866,(R Z7843 u118 118),Z3866,Z3866⟩⟩,⟨⟨Z1004,(R Z6056 u70 70),Z1004,Z1004⟩,⟨Z1838,Z6877,Z1838,Z1838⟩,⟨Z3096,(R (R Z7322 u85 85) u98 98),Z3096,Z3096⟩,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5127,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,(R Z6087 u70 70),Z1035,Z1035⟩,⟨(R u121 Z2093 121),(R Z6901 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3180,(R Z7382 u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u8 Z261 8),Z5409,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1223,Z6480,Z1223,Z1223⟩,⟨Z2406,(R Z6987 u70 70),Z2406,Z2406⟩,⟨Z3378,(R (R (R Z7594 u85 85) u98 98) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5717,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1447,(R Z6717 u70 70),Z1447,Z1447⟩,⟨Z2654,(R Z7089 u110 110),Z2654,Z2654⟩,⟨Z3697,(R Z7737 u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5869 u120 120),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u16 Z1622 16),Z6820,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2930 121),(R Z7171 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4943⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5162,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,(R Z6118 u85 85),Z1100,Z1100⟩,⟨Z2175,(R Z6920 u70 70),Z2175,Z2175⟩,⟨Z3259,Z7508,Z3259,Z3259⟩⟩,⟨⟨(R u8 Z365 8),Z5459,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1321,(R Z6536 u98 98),Z1321,Z1321⟩,⟨Z2447,(R Z7005 u70 70),Z2447,Z2447⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5750,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1508,(R Z6735 u85 85),Z1508,Z1508⟩,⟨Z2677,Z7107,Z2677,Z2677⟩,⟨Z3786,(R Z7761 u98 98),Z3786,Z3786⟩⟩,⟨⟨Z918,Z5984,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6839 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2947 57),(R Z7231 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z5003⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5318,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,(R Z6206 u108 108),Z1132,Z1132⟩,⟨Z2236,(R (R Z6952 u70 70) u108 108),Z2236,Z2236⟩,⟨Z3276,Z7535,Z3276,Z3276⟩⟩,⟨⟨Z485,Z5488,Z485,Z485⟩,⟨(R u91 Z1379 91),(R Z6580 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2554,(R (R Z7028 u70 70) u118 118),Z2554,Z2554⟩,⟨Z3568,Z7656,Z3568,Z3568⟩⟩,⟨⟨Z688,Z5786,Z688,Z688⟩,⟨Z1539,Z6755,Z1539,Z1539⟩,⟨Z2762,(R Z7125 u118 118),Z2762,Z2762⟩,⟨Z3830,(R (R Z7822 u108 108) u110 110),Z3830,Z3830⟩⟩,⟨⟨(R u91 Z964 91),(R Z6032 u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6864 u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7261,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z5035⟩⟩,⟨⟨⟨Z165,Z5382,Z165,Z165⟩,⟨Z1184,(R Z6403 u85 85),Z1184,Z1184⟩,⟨(R u37 Z2291 37),(R (R Z6969 u70 70) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3311 u120 120),(R Z7569 u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z5596,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R Z6656 u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2621,(R Z7047 u110 110),Z2621,Z2621⟩,⟨Z3635,Z7684,Z3635,Z3635⟩⟩,⟨⟨Z766,Z5820,Z766,Z766⟩,⟨(R u27 Z1571 27),(R Z6800 u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R Z7152 u108 108) u110 110),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,Z3881⟩,⟨⟨Z1014,(R Z6066 u70 70),Z1014,Z1014⟩,⟨(R u104 Z1863 104),(R Z6882 u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z3102 u108 108),Z7334,(R Z3102 u108 108),(R Z3102 u108 108)⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5138,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1040,(R (R Z6091 u70 70) u118 118),Z1040,Z1040⟩,⟨Z2118,(R Z6906 u70 70),Z2118,Z2118⟩,⟨(R Z3207 u110 110),(R Z7489 u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z326,Z5417,Z326,Z326⟩,⟨(R Z1248 u72 72),Z6490,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2427,(R Z6991 u70 70),Z2427,Z2427⟩,⟨Z3390,(R (R Z7613 u85 85) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z628,Z5723,Z628,Z628⟩,⟨Z1470,(R (R Z6721 u70 70) u98 98),Z1470,Z1470⟩,⟨Z2658,Z7093,Z2658,Z2658⟩,⟨Z3729,(R (R (R Z7748 u98 98) u108 108) u110 110),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z859 65),(R Z5878 u70 70),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z6825,Z1641,Z1641⟩,⟨(R u121 Z2934 121),(R Z7209 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4947⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5174 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,(R Z6131 u98 98),Z1104,Z1104⟩,⟨(R Z2219 u108 108),(R (R Z6925 u70 70) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3264,Z7518,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z408 1),Z5463,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R (R Z6548 u98 98) u110 110),Z1330,Z1330⟩,⟨(R u104 Z2469 104),(R (R (R Z7016 u70 70) u108 108) u110 110),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3512,(R Z7640 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u16 Z674 16),Z5754,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1513,Z6739,Z1513,Z1513⟩,⟨(R Z2695 u120 120),(R Z7112 u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3813,(R (R Z7767 u98 98) u118 118),Z3813,Z3813⟩⟩,⟨⟨Z926,(R Z6002 u108 108),Z926,Z926⟩,⟨(R Z1734 u38 38),(R Z6844 u98 98),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2955 57),Z7237,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z5017 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z6350 u85 85),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z2242,(R (R Z6956 u70 70) u118 118),Z2242,Z2242⟩,⟨Z3280,(R Z7551 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z496,Z5494,Z496,Z496⟩,⟨(R u91 Z1383 91),(R Z6592 u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2571,(R Z7032 u70 70),Z2571,Z2571⟩,⟨Z3589,(R Z7669 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z703,Z5796,Z703,Z703⟩,⟨Z1543,(R Z6766 u85 85),Z1543,Z1543⟩,⟨Z2771,(R (R Z7131 u98 98) u110 110),Z2771,Z2771⟩,⟨Z3841,(R Z7829 u108 108),Z3841,Z3841⟩⟩,⟨⟨(R u91 Z973 91),(R Z6046 u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1821,(R Z6868 u108 108),Z1821,Z1821⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7279 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z5041⟩⟩,⟨⟨⟨Z183,Z5387,Z183,Z183⟩,⟨(R Z1197 u85 85),(R Z6436 u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2341,(R Z6973 u70 70),Z2341,Z2341⟩,⟨(R Z3316 u120 120),(R Z7574 u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5621 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R (R Z6664 u110 110) u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2639,Z7051,Z2639,Z2639⟩,⟨Z3642,(R Z7714 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z775 u80 80),(R Z5843 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1585 91),(R Z6807 u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7156 u108 108),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z4131⟩,⟨⟨Z1021,(R (R Z6075 u70 70) u108 108),Z1021,Z1021⟩,⟨(R u37 Z1883 37),(R (R Z6888 u70 70) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z3118 57),Z7339,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z5092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1066,(R Z6097 u70 70),Z1066,Z1066⟩,⟨Z2130,(R (R Z6911 u70 70) u110 110),Z2130,Z2130⟩,⟨Z3211,(R Z7497 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5441,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6518,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2433 u103 103),(R (R Z6996 u70 70) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3441,(R (R Z7619 u85 85) u110 110),Z3441,Z3441⟩⟩,⟨⟨Z643,Z5736,Z643,Z643⟩,⟨Z1496,(R Z6726 u70 70),Z1496,Z1496⟩,⟨Z2662,(R (R Z7097 u85 85) u98 98),Z2662,Z2662⟩,⟨Z3746,(R (R Z7752 u98 98) u108 108),Z3746,Z3746⟩⟩,⟨⟨Z901,(R Z5955 u70 70),Z901,Z901⟩,⟨Z1650,(R Z6829 u98 98),Z1650,Z1650⟩,⟨(R u121 Z2938 121),(R Z7216 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4960⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5181,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z6144 u108 108),Z1108,Z1108⟩,⟨Z2224,(R (R Z6929 u70 70) u118 118),Z2224,Z2224⟩,⟨Z3268,(R (R Z7524 u98 98) u108 108),Z3268,Z3268⟩⟩,⟨⟨(R u65 Z441 65),Z5474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z6556 u98 98),Z1349,Z1349⟩,⟨(R u57 Z2499 57),(R (R Z7020 u70 70) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3521,(R (R Z7646 u98 98) u110 110),Z3521,Z3521⟩⟩,⟨⟨Z680,Z5759,Z680,Z680⟩,⟨Z1520,Z6744,Z1520,Z1520⟩,⟨(R Z2699 u120 120),Z7116,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3818,(R (R Z7779 u108 108) u118 118),Z3818,Z3818⟩⟩,⟨⟨Z932,Z6016,Z932,Z932⟩,⟨Z1765,(R Z6849 u108 108),Z1765,Z1765⟩,⟨(R u121 Z2976 121),Z7247,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z5023⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1162,(R Z6362 u98 98),Z1162,Z1162⟩,⟨Z2246,(R (R Z6960 u70 70) u85 85),Z2246,Z2246⟩,⟨Z3284,(R Z7558 u118 118),Z3284,Z3284⟩⟩,⟨⟨Z502,(R Z5504 u120 120),Z502,Z502⟩,⟨(R u91 Z1388 91),(R Z6636 u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z7036 u70 70),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,⟨Z3602,(R (R Z7675 u110 110) u118 118),Z3602,Z3602⟩⟩,⟨⟨Z724,Z5801,Z724,Z724⟩,⟨Z1547,(R Z6772 u108 108),Z1547,Z1547⟩,⟨(R Z2778 u38 38),(R Z7135 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3860,(R (R Z7837 u110 110) u118 118),Z3860,Z3860⟩⟩,⟨⟨Z985,(R (R Z6052 u70 70) u85 85),Z985,Z985⟩,⟨Z1828,(R Z6872 u110 110),Z1828,Z1828⟩,⟨Z3052,(R Z7310 u98 98),Z3052,Z3052⟩,(R Z5047 u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5399 u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1202,Z6452,Z1202,Z1202⟩,⟨(R Z2350 u38 38),(R Z6978 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3326,(R Z7584 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z565,Z5661,Z565,Z565⟩,⟨(R u91 Z1424 91),Z6696,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2646,Z7056,Z2646,Z2646⟩,⟨Z3649,Z7726,Z3649,Z3649⟩⟩,⟨⟨(R u16 Z784 16),Z5850,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1592 91),(R (R Z6812 u85 85) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2864,(R (R Z7160 u110 110) u118 118),Z2864,Z2864⟩,Z4906⟩,⟨⟨Z1027,(R (R Z6079 u70 70) u110 110),Z1027,Z1027⟩,⟨(R u37 Z1970 37),(R Z6892 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3158,Z7351,Z3158,Z3158⟩,(R Z5098 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5118,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z6084 u70 70),Z1032,Z1032⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z6898 u70 70) u118 118),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨Z3174,(R Z7358 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5404 u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1218 8),(R Z6470 u110 110),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2382,(R Z6983 u70 70),Z2382,Z2382⟩,⟨Z3373,(R (R (R Z7590 u85 85) u98 98) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z593,Z5711,Z593,Z593⟩,⟨(R u91 Z1429 91),(R Z6713 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2651,(R Z7085 u98 98),Z2651,Z2651⟩,⟨Z3666,Z7732,Z3666,Z3666⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z5857 u120 120),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u16 Z1616 16),(R Z6817 u85 85),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2877,Z7166,Z2877,Z2877⟩,Z4928⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5158,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1097,Z6103,Z1097,Z1097⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z6916 u70 70),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨Z3246,(R Z7505 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5455,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6530,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u16 Z2439 16),(R (R Z7002 u70 70) u108 108),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3449,(R (R Z7631 u85 85) u118 118),Z3449,Z3449⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5747 u120 120),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1504,Z6731,Z1504,Z1504⟩,⟨Z2667,(R Z7103 u85 85),Z2667,Z2667⟩,⟨Z3753,(R (R Z7758 u98 98) u110 110),Z3753,Z3753⟩⟩,⟨⟨Z913,Z5981,Z913,Z913⟩,⟨(R Z1657 u80 80),Z6835,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2943 121),Z7227,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4982⟩⟩,⟨⟨⟨Z88,Z5269,Z88,Z88⟩,⟨Z1113,Z6162,Z1113,Z1113⟩,⟨Z2232,(R Z6948 u70 70),Z2232,Z2232⟩,⟨Z3273,(R Z7529 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z481,(R Z5484 u120 120),Z481,Z481⟩,⟨Z1356,(R Z6566 u98 98),Z1356,Z1356⟩,⟨Z2541,(R (R Z7025 u70 70) u110 110),Z2541,Z2541⟩,⟨Z3546,(R Z7651 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z685 16),Z5780,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1536,Z6752,Z1536,Z1536⟩,⟨(R u37 Z2716 37),(R Z7122 u110 110),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3824,(R Z7795 u118 118),Z3824,Z3824⟩⟩,⟨⟨(R u27 Z941 27),(R Z6029 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z6854,Z1811,Z1811⟩,⟨(R u121 Z2982 121),(R (R Z7254 u98 98) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z5029⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5377,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1181,(R Z6392 u118 118),Z1181,Z1181⟩,⟨(R u37 Z2284 37),(R (R Z6966 u70 70) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3302,Z7566,Z3302,Z3302⟩⟩,⟨⟨Z510,(R Z5547 u120 120),Z510,Z510⟩,⟨(R u91 Z1393 91),(R Z6648 u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2597,(R Z7043 u98 98),Z2597,Z2597⟩,⟨Z3620,Z7681,Z3620,Z3620⟩⟩,⟨⟨Z763,(R Z5812 u120 120),Z763,Z763⟩,⟨(R u27 Z1554 27),(R Z6796 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2830,Z7141,Z2830,Z2830⟩,⟨Z3868,(R Z7849 u118 118),Z3868,Z3868⟩⟩,⟨⟨Z1005,(R Z6060 u70 70),Z1005,Z1005⟩,⟨(R u104 Z1850 104),(R Z6878 u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z3099 u108 108),(R (R Z7329 u85 85) u118 118),(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5128,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1037,(R Z6088 u70 70),Z1037,Z1037⟩,⟨(R u121 Z2106 121),(R Z6903 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3188,(R Z7384 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R Z272 u38 38),(R Z5412 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1228,(R Z6482 u118 118),Z1228,Z1228⟩,⟨Z2414,(R Z6988 u70 70),Z2414,Z2414⟩,⟨Z3380,(R (R Z7595 u85 85) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5718,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1455,(R (R Z6718 u70 70) u85 85),Z1455,Z1455⟩,⟨Z2655,Z7090,Z2655,Z2655⟩,⟨Z3724,(R (R Z7738 u98 98) u118 118),Z3724,Z3724⟩⟩,⟨⟨(R u16 Z800 16),(R Z5870 u120 120),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u16 Z1626 16),(R Z6822 u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2931 121),Z7176,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4944⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5163,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,Z6122,Z1101,Z1101⟩,⟨Z2196,(R Z6921 u70 70),Z2196,Z2196⟩,⟨Z3260,(R Z7509 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z5460 u120 120),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1324,(R (R Z6542 u98 98) u108 108),Z1324,Z1324⟩,⟨(R u16 Z2448 16),(R (R Z7006 u70 70) u118 118),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3495,(R Z7636 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z671,Z5751,Z671,Z671⟩,⟨Z1509,Z6736,Z1509,Z1509⟩,⟨Z2682,(R Z7108 u98 98),Z2682,Z2682⟩,⟨Z3799,(R (R Z7763 u98 98) u118 118),Z3799,Z3799⟩⟩,⟨⟨Z920,(R Z5990 u98 98),Z920,Z920⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6841 u98 98) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2949 57),(R Z7232 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z5005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5320,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6210 u110 110),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2237,(R (R Z6953 u70 70) u110 110),Z2237,Z2237⟩,⟨Z3277,(R Z7536 u118 118),Z3277,Z3277⟩⟩,⟨⟨Z486,(R Z5490 u120 120),Z486,Z486⟩,⟨(R u91 Z1380 91),Z6586,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2557,(R Z7029 u70 70),Z2557,Z2557⟩,⟨Z3570,(R Z7657 u118 118),Z3570,Z3570⟩⟩,⟨⟨Z689,Z5788,Z689,Z689⟩,⟨Z1540,(R Z6757 u108 108),Z1540,Z1540⟩,⟨Z2764,Z7127,Z2764,Z2764⟩,⟨Z3833,(R (R Z7824 u108 108) u118 118),Z3833,Z3833⟩⟩,⟨⟨(R u91 Z967 91),(R Z6036 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6865 u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7274 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z5038 u120 120)⟩⟩,⟨⟨⟨Z176,Z5383,Z176,Z176⟩,⟨Z1193,(R Z6404 u85 85),Z1193,Z1193⟩,⟨Z2332,(R (R Z6970 u70 70) u85 85),Z2332,Z2332⟩,⟨(R Z3312 u120 120),(R (R Z7571 u85 85) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z5601,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R Z6658 u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2626,Z7048,Z2626,Z2626⟩,⟨Z3637,(R Z7686 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z768,(R Z5828 u120 120),Z768,Z768⟩,⟨(R u27 Z1572 27),Z6802,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z7153 u108 108),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,Z3883⟩,⟨⟨Z1015,(R Z6068 u70 70),Z1015,Z1015⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6884 u70 70),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z3103 u108 108),(R Z7336 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5139,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R (R Z6092 u70 70) u118 118),Z1041,Z1041⟩,⟨Z2119,(R (R Z6907 u70 70) u98 98),Z2119,Z2119⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7490 u85 85),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z343,Z5431,Z343,Z343⟩,⟨(R (R Z1250 u72 72) u120 120),Z6491,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6992 u70 70) u98 98),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3415,(R (R Z7614 u85 85) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z637,Z5724,Z637,Z637⟩,⟨Z1483,(R Z6722 u70 70),Z1483,Z1483⟩,⟨Z2659,Z7094,Z2659,Z2659⟩,⟨Z3742,(R (R Z7749 u98 98) u108 108),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z866 65),(R Z5942 u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1643,(R Z6826 u118 118),Z1643,Z1643⟩,⟨(R u121 Z2935 121),Z7211,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4948 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z6132 u98 98),Z1105,Z1105⟩,⟨(R Z2220 u108 108),(R (R Z6926 u70 70) u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3265,(R Z7519 u118 118),Z3265,Z3265⟩⟩,⟨⟨(R u1 Z411 1),Z5464,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1344,(R Z6550 u98 98),Z1344,Z1344⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R Z7017 u70 70) u108 108),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3515,Z7642,Z3515,Z3515⟩⟩,⟨⟨(R u16 Z675 16),Z5755,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1515,(R Z6741 u108 108),Z1515,Z1515⟩,⟨(R Z2696 u120 120),Z7113,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3814,(R (R Z7776 u108 108) u110 110),Z3814,Z3814⟩⟩,⟨⟨Z929,(R Z6006 u110 110),Z929,Z929⟩,⟨(R Z1735 u38 38),(R (R Z6845 u98 98) u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2973 121),(R Z7242 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z5019⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R Z6352 u85 85),Z1148,Z1148⟩,⟨Z2243,(R Z6957 u70 70),Z2243,Z2243⟩,⟨Z3281,(R Z7553 u110 110),Z3281,Z3281⟩⟩,⟨⟨Z498,(R Z5495 u120 120),Z498,Z498⟩,⟨(R u91 Z1384 91),Z6596,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2582,(R Z7033 u70 70),Z2582,Z2582⟩,⟨Z3591,(R (R Z7670 u108 108) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z5797,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1544,Z6767,Z1544,Z1544⟩,⟨(R Z2774 u38 38),(R Z7132 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3854,(R (R Z7830 u108 108) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z6049 u70 70) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1822,(R Z6869 u110 110),Z1822,Z1822⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7280 u110 110) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z5042⟩⟩,⟨⟨⟨Z187,Z5390,Z187,Z187⟩,⟨(R Z1198 u85 85),(R (R Z6438 u85 85) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2342,(R (R Z6975 u70 70) u108 108),Z2342,Z2342⟩,⟨Z3317,(R (R Z7575 u85 85) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z555 91),Z5635,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),Z6674,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2642,Z7052,Z2642,Z2642⟩,⟨Z3644,(R Z7717 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u16 Z778 16),(R Z5847 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1586 91),(R (R Z6808 u85 85) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2860,(R Z7157 u108 108),Z2860,Z2860⟩,Z4513⟩,⟨⟨Z1022,(R (R Z6076 u70 70) u108 108),Z1022,Z1022⟩,⟨(R u37 Z1885 37),(R Z6889 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z3132 121),(R Z7340 u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5149,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R Z6098 u70 70),Z1067,Z1067⟩,⟨Z2132,(R Z6912 u70 70),Z2132,Z2132⟩,⟨Z3219,(R (R Z7498 u85 85) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5443,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6520,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z6997 u70 70) u98 98),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3443,(R (R (R Z7620 u85 85) u110 110) u118 118),Z3443,Z3443⟩⟩,⟨⟨Z645,Z5737,Z645,Z645⟩,⟨(R Z1499 u85 85),(R Z6727 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2663,(R Z7098 u85 85),Z2663,Z2663⟩,⟨Z3747,(R (R Z7753 u98 98) u108 108),Z3747,Z3747⟩⟩,⟨⟨Z906,(R Z5956 u70 70),Z906,Z906⟩,⟨(R Z1653 u80 80),Z6830,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2939 121),(R (R Z7217 u85 85) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4961⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5187 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,Z6150,Z1109,Z1109⟩,⟨Z2226,(R Z6930 u70 70),Z2226,Z2226⟩,⟨Z3269,(R (R Z7525 u98 98) u110 110),Z3269,Z3269⟩⟩,⟨⟨(R u65 Z443 65),Z5475,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1350,(R (R Z6558 u98 98) u118 118),Z1350,Z1350⟩,⟨(R u121 Z2516 121),(R (R Z7021 u70 70) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3524,(R Z7647 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z681,Z5774,Z681,Z681⟩,⟨Z1524,(R Z6745 u118 118),Z1524,Z1524⟩,⟨(R u37 Z2703 37),Z7117,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3820,(R Z7780 u108 108),Z3820,Z3820⟩⟩,⟨⟨Z933,(R Z6017 u118 118),Z933,Z933⟩,⟨Z1786,(R Z6850 u110 110),Z1786,Z1786⟩,⟨(R u121 Z2977 121),(R Z7248 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z5024⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5367,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1164,(R Z6364 u98 98),Z1164,Z1164⟩,⟨Z2248,(R (R (R Z6961 u70 70) u85 85) u98 98),Z2248,Z2248⟩,⟨Z3290,(R Z7561 u118 118),Z3290,Z3290⟩⟩,⟨⟨Z506,(R Z5505 u120 120),Z506,Z506⟩,⟨(R u91 Z1389 91),(R Z6638 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2591 u98 98),Z7039,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3603,(R Z7676 u110 110),Z3603,Z3603⟩⟩,⟨⟨(R u16 Z726 16),(R Z5803 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1548,(R Z6773 u110 110),Z1548,Z1548⟩,⟨Z2806,(R Z7136 u98 98),Z2806,Z2806⟩,⟨Z3861,(R Z7838 u110 110),Z3861,Z3861⟩⟩,⟨⟨Z989,(R Z6053 u70 70),Z989,Z989⟩,⟨Z1832,(R Z6873 u110 110),Z1832,Z1832⟩,⟨Z3069,Z7316,Z3069,Z3069⟩,Z5048⟩⟩,⟨⟨⟨Z191,Z5400,Z191,Z191⟩,⟨Z1208,(R Z6454 u98 98),Z1208,Z1208⟩,⟨(R Z2351 u38 38),(R (R Z6979 u70 70) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3339,(R (R Z7585 u85 85) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z576 16),(R Z5676 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1425 91),(R Z6702 u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2647,(R Z7058 u98 98),Z2647,Z2647⟩,⟨Z3651,(R Z7727 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5851,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u91 Z1596 91),(R Z6813 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2866,(R Z7161 u110 110),Z2866,Z2866⟩,Z4912⟩,⟨⟨Z1028,(R (R Z6080 u70 70) u110 110),Z1028,Z1028⟩,⟨(R u37 Z1971 37),(R (R Z6894 u70 70) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3166,Z7352,Z3166,Z3166⟩,Z5099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5120,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1033,(R Z6085 u70 70),Z1033,Z1033⟩,⟨(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R Z6899 u70 70),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120)⟩,⟨Z3175,(R Z7360 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5405,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1220 8),(R Z6472 u110 110),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2403,(R (R Z6985 u70 70) u108 108),Z2403,Z2403⟩,⟨Z3375,(R (R Z7592 u85 85) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z605,Z5715,Z605,Z605⟩,⟨(R u91 Z1430 91),(R Z6714 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2652,Z7086,Z2652,Z2652⟩,⟨Z3668,(R (R Z7734 u98 98) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5858 u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1620 16),Z6818,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2884 u40 40),(R Z7167 u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z4937⟩⟩,⟨⟨⟨Z35,Z5159,Z35,Z35⟩,⟨Z1098,Z6114,Z1098,Z1098⟩,⟨Z2170,(R Z6918 u70 70),Z2170,Z2170⟩,⟨Z3247,(R Z7506 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5457,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6532,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u16 Z2442 16),(R (R Z7003 u70 70) u110 110),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3472,(R Z7632 u85 85),Z3472,Z3472⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5748 u120 120),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1505,Z6732,Z1505,Z1505⟩,⟨Z2670,(R (R Z7104 u85 85) u118 118),Z2670,Z2670⟩,⟨Z3754,(R Z7759 u98 98),Z3754,Z3754⟩⟩,⟨⟨Z914,Z5982,Z914,Z914⟩,⟨(R Z1658 u80 80),(R Z6836 u118 118),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2944 121),(R Z7228 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4993⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5271,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z6194 u98 98),Z1114,Z1114⟩,⟨Z2233,(R (R Z6949 u70 70) u98 98),Z2233,Z2233⟩,⟨Z3274,(R Z7530 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z482,Z5485,Z482,Z482⟩,⟨(R u27 Z1377 27),(R Z6568 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2547,(R (R Z7026 u70 70) u110 110),Z2547,Z2547⟩,⟨Z3563,(R Z7653 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z686 16),(R Z5783 u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1537,Z6753,Z1537,Z1537⟩,⟨(R u37 Z2720 37),Z7123,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3825,(R (R Z7818 u108 108) u110 110),Z3825,Z3825⟩⟩,⟨⟨(R u27 Z945 27),(R Z6030 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6855,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2998,(R Z7255 u98 98),Z2998,Z2998⟩,(R Z5032 u120 120)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5378 u120 120),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1182,(R Z6401 u85 85),Z1182,Z1182⟩,⟨(R u37 Z2285 37),(R (R Z6967 u70 70) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3306,(R Z7567 u85 85),Z3306,Z3306⟩⟩,⟨⟨Z511,Z5587,Z511,Z511⟩,⟨(R u27 Z1395 27),(R Z6650 u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2600,Z7044,Z2600,Z2600⟩,⟨Z3632,(R Z7682 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z764,(R Z5813 u120 120),Z764,Z764⟩,⟨(R u27 Z1564 27),Z6797,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2832,(R Z7142 u118 118),Z2832,Z2832⟩,⟨Z3874,(R Z7850 u118 118),Z3874,Z3874⟩⟩,⟨⟨Z1008,(R (R Z6062 u70 70) u98 98),Z1008,Z1008⟩,⟨(R u104 Z1851 104),Z6879,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3100,Z7332,Z3100,Z3100⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5133,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1038,(R (R Z6089 u70 70) u118 118),Z1038,Z1038⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6904 u70 70) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3197,(R (R Z7385 u110 110) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z300,(R Z5413 u120 120),Z300,Z300⟩,⟨Z1229,(R Z6484 u118 118),Z1229,Z1229⟩,⟨Z2415,(R (R Z6989 u70 70) u118 118),Z2415,Z2415⟩,⟨Z3382,(R (R Z7598 u85 85) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5719,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1456,(R Z6719 u70 70),Z1456,Z1456⟩,⟨Z2656,Z7091,Z2656,Z2656⟩,⟨Z3726,(R Z7739 u98 98),Z3726,Z3726⟩⟩,⟨⟨Z830,(R Z5871 u120 120),Z830,Z830⟩,⟨Z1628,(R Z6823 u110 110),Z1628,Z1628⟩,⟨(R u121 Z2932 121),(R Z7182 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4945⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5164,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R Z6129 u98 98),Z1102,Z1102⟩,⟨Z2214,(R (R Z6922 u70 70) u98 98),Z2214,Z2214⟩,⟨Z3262,Z7511,Z3262,Z3262⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5461,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1328,(R (R Z6544 u98 98) u108 108),Z1328,Z1328⟩,⟨(R u16 Z2451 16),(R Z7007 u70 70),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3496,(R Z7637 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u16 Z672 16),Z5752,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1510,Z6737,Z1510,Z1510⟩,⟨Z2693,Z7109,Z2693,Z2693⟩,⟨Z3810,(R Z7765 u98 98),Z3810,Z3810⟩⟩,⟨⟨Z921,(R Z5992 u98 98),Z921,Z921⟩,⟨Z1726,(R (R Z6842 u98 98) u110 110),Z1726,Z1726⟩,⟨(R u57 Z2950 57),Z7233,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z5012⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5321,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z6212 u110 110),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2238,(R Z6954 u70 70),Z2238,Z2238⟩,⟨Z3278,(R Z7548 u108 108),Z3278,Z3278⟩⟩,⟨⟨Z488,Z5491,Z488,Z488⟩,⟨(R u91 Z1381 91),Z6588,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2558,(R Z7030 u70 70),Z2558,Z2558⟩,⟨Z3575,Z7659,Z3575,Z3575⟩⟩,⟨⟨Z690,Z5789,Z690,Z690⟩,⟨Z1541,(R Z6758 u110 110),Z1541,Z1541⟩,⟨Z2766,(R Z7128 u98 98),Z2766,Z2766⟩,⟨Z3835,(R Z7826 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u91 Z970 91),(R Z6038 u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,(R (R Z6866 u108 108) u118 118),Z1818,Z1818⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7275 u108 108) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z5039⟩⟩,⟨⟨⟨Z177,Z5384,Z177,Z177⟩,⟨Z1194,(R (R Z6410 u85 85) u98 98),Z1194,Z1194⟩,⟨Z2335,(R Z6971 u70 70),Z2335,Z2335⟩,⟨(R Z3314 u120 120),(R (R Z7572 u85 85) u110 110),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z5606,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R Z6660 u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2627,Z7049,Z2627,Z2627⟩,⟨Z3639,(R Z7696 u98 98),Z3639,Z3639⟩⟩,⟨⟨Z770,Z5829,Z770,Z770⟩,⟨(R u91 Z1580 91),(R Z6803 u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z7154 u108 108),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,Z3891⟩,⟨⟨Z1016,(R (R Z6073 u70 70) u108 108),Z1016,Z1016⟩,⟨(R u37 Z1879 37),(R Z6885 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z3106 57),(R Z7337 u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R Z5084 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5141,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,(R Z6094 u70 70),Z1063,Z1063⟩,⟨Z2128,(R Z6908 u70 70),Z2128,Z2128⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R Z7491 u85 85) u98 98),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5432,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6492,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R (R Z6994 u70 70) u98 98) u108 108),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3417,(R (R (R Z7615 u85 85) u108 108) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z640,(R Z5734 u120 120),Z640,Z640⟩,⟨(R Z1494 u85 85),(R (R Z6724 u70 70) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2660,(R Z7095 u85 85),Z2660,Z2660⟩,⟨Z3743,(R (R Z7750 u98 98) u108 108),Z3743,Z3743⟩⟩,⟨⟨(R Z878 u85 85),(R Z5953 u70 70),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1645,Z6827,Z1645,Z1645⟩,⟨(R u121 Z2936 121),(R Z7212 u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4957⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5177,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z6134,Z1106,Z1106⟩,⟨(R Z2221 u108 108),(R Z6927 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3266,Z7521,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z434 65),Z5467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R Z6552 u98 98),Z1345,Z1345⟩,⟨(R u57 Z2490 57),(R (R Z7018 u70 70) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3517,(R Z7643 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z676,(R Z5757 u120 120),Z676,Z676⟩,⟨Z1517,(R Z6742 u110 110),Z1517,Z1517⟩,⟨Z2697,Z7114,Z2697,Z2697⟩,⟨Z3816,(R Z7777 u108 108),Z3816,Z3816⟩⟩,⟨⟨Z930,(R Z6008 u110 110),Z930,Z930⟩,⟨Z1736,(R Z6846 u98 98),Z1736,Z1736⟩,⟨(R u121 Z2974 121),Z7244,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z5021⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5364,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1152,Z6354,Z1152,Z1152⟩,⟨Z2244,(R Z6958 u70 70),Z2244,Z2244⟩,⟨Z3282,(R (R Z7554 u110 110) u118 118),Z3282,Z3282⟩⟩,⟨⟨Z499,Z5497,Z499,Z499⟩,⟨(R u91 Z1385 91),(R (R Z6630 u108 108) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R Z7034 u70 70) u118 118),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3593,(R Z7672 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z5798 u120 120),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1545,(R Z6769 u98 98),Z1545,Z1545⟩,⟨(R Z2776 u38 38),(R Z7133 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3858,(R (R Z7831 u108 108) u118 118),Z3858,Z3858⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z6050 u70 70) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1826,(R Z6870 u110 110),Z1826,Z1826⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7287 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z5043 u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5392,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z6440 u85 85) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2345,(R (R Z6976 u70 70) u110 110),Z2345,Z2345⟩,⟨Z3318,(R (R Z7578 u85 85) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u91 Z557 91),Z5636,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R Z6680 u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2644,Z7054,Z2644,Z2644⟩,⟨Z3645,(R (R Z7720 u110 110) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z5848 u120 120),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1590 91),(R Z6809 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2861,(R Z7158 u110 110),Z2861,Z2861⟩,Z4597⟩,⟨⟨Z1025,(R (R Z6077 u70 70) u110 110),Z1025,Z1025⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6890 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z3138 121),Z7342,(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5153 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1068,(R Z6099 u70 70),Z1068,Z1068⟩,⟨Z2135,(R Z6913 u70 70),Z2135,Z2135⟩,⟨Z3233,(R Z7499 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u8 Z354 8),Z5445,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6524 u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2435,(R (R (R Z6998 u70 70) u98 98) u118 118),Z2435,Z2435⟩,⟨Z3445,(R (R Z7624 u85 85) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z647,Z5738,Z647,Z647⟩,⟨Z1500,(R (R Z6728 u70 70) u118 118),Z1500,Z1500⟩,⟨Z2664,(R (R Z7100 u85 85) u108 108),Z2664,Z2664⟩,⟨Z3749,(R (R Z7755 u98 98) u110 110),Z3749,Z3749⟩⟩,⟨⟨Z908,Z5958,Z908,Z908⟩,⟨Z1654,(R Z6832 u108 108),Z1654,Z1654⟩,⟨(R u121 Z2940 121),(R (R Z7221 u85 85) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4963⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5188 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z6154,Z1110,Z1110⟩,⟨Z2227,(R Z6931 u70 70),Z2227,Z2227⟩,⟨Z3270,(R Z7526 u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z450 65),(R Z5477 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1352,(R (R Z6560 u98 98) u118 118),Z1352,Z1352⟩,⟨(R u121 Z2523 121),(R (R Z7022 u70 70) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3525,(R Z7648 u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u16 Z682 16),(R Z5775 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1529,Z6746,Z1529,Z1529⟩,⟨(R u37 Z2706 37),(R Z7118 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3821,(R Z7781 u108 108),Z3821,Z3821⟩⟩,⟨⟨Z934,(R Z6018 u118 118),Z934,Z934⟩,⟨Z1787,Z6851,Z1787,Z1787⟩,⟨(R u121 Z2978 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5370,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,Z6386,Z1169,Z1169⟩,⟨Z2249,(R (R Z6962 u70 70) u85 85),Z2249,Z2249⟩,⟨Z3293,Z7562,Z3293,Z3293⟩⟩,⟨⟨Z507,Z5506,Z507,Z507⟩,⟨(R u91 Z1390 91),(R Z6640 u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z7040 u85 85),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3613,(R Z7677 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z728 16),Z5804,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1549,(R Z6776 u118 118),Z1549,Z1549⟩,⟨Z2813,(R Z7138 u108 108),Z2813,Z2813⟩,⟨Z3862,(R Z7839 u110 110),Z3862,Z3862⟩⟩,⟨⟨Z1001,(R Z6054 u70 70),Z1001,Z1001⟩,⟨Z1833,Z6874,Z1833,Z1833⟩,⟨Z3074,(R Z7317 u118 118),Z3074,Z3074⟩,(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5401,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1213 8),(R Z6456 u98 98),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2353 u38 38),(R Z6980 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3341,(R Z7586 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z578 16),Z5690,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u91 Z1426 91),(R Z6704 u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2648,(R Z7065 u118 118),Z2648,Z2648⟩,⟨Z3661,Z7728,Z3661,Z3661⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5852,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u91 Z1597 91),(R Z6814 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2870,(R Z7162 u110 110),Z2870,Z2870⟩,Z4915⟩,⟨⟨Z1029,(R Z6081 u70 70),Z1029,Z1029⟩,⟨(R u37 Z1972 37),(R (R Z6895 u70 70) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3167,(R Z7353 u98 98),Z3167,Z3167⟩,Z5100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27689 ok27689)
