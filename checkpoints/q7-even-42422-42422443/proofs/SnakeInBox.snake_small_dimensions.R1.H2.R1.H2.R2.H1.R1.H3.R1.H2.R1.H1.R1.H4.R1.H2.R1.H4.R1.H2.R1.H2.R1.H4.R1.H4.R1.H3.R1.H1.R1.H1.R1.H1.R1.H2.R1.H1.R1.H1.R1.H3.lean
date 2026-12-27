import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 8707745998485074772004) (lf 57349)) (node (lf 125905424130211) (lf 1116999920441557020) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325167) (lf 9150395794262824747036) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 7674737324360576057356) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3244301) (lf 130857453863016) (lf 106507)) (node (lf 59926403915789) (lf 1135014320024813612) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 8486511167091189219358) (lf 15638077641) (lf 15638077641)) (node (lf 57731273269289) (lf 8191147080333092323342) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6641530511650192507012) (lf 3260741) (lf 8781695121958818873412) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 963880284506996808) (lf 132504104607913) (lf 132504104607913)) (node (lf 46734814781461) (lf 9297996781644673400884) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057873069) (lf 7231916391796985692180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 103914386186381) (lf 3424627) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 6641530511643681980440) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 8190993956846249820172) (lf 139103322218709) (lf 139103322218709)) (node (lf 132507057856721) (lf 8117360110635189665818) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204359) (lf 139104664527069) (lf 8781650068370359042084) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1008913529518686238) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115490054320) (lf 8412616103305648078876) (lf 106115490054320) (lf 106115490054320)) (node (lf 130307497681093) (lf 8707863078881247084556) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9961593105863866925062) (lf 3522841) (lf 8191291214212866113584) (lf 9961593105863866925062)) (node (lf 1062952877763625100) (lf 1116999921649516590) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053962173398139018) (lf 9371810772940340330536) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 128108608659625) (lf 8117459183229922230286) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671546503) (lf 3342673) (lf 127557308317776) (lf 10671546503)) (node (lf 134702322458773) (lf 1117009268907638868) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 9298239982621621616704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856897071) (lf 8117450179329202356244) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6375596059) (lf 3359103) (lf 6375596059) (lf 6375596059)) (node (lf 33538661785629) (lf 9150395792063801491480) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 8707529812508821061644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056419) (lf 8781532969282489057306) (lf 2056419) (lf 2056419)))) (node (node (node (lf 4630814725) (lf 140204511576254) (lf 129754989428796) (lf 4630814725)) (node (lf 31339370061861) (lf 878304193193394216) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276696404162) (lf 9371954881531346681884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003056068993060733092) (lf 6493947546356924235790) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 114361021612172) (lf 3408175) (lf 8117450201319434911804) (lf 114361021612172)) (node (lf 1071961176731410598) (lf 864793392365174842) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 9372080988917983051816) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052579048063144) (lf 6051225691885624573972) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 120407194837147) (lf 3342685) (lf 8707908158857985982556) (lf 120407194837147)) (node (lf 3825639465) (lf 1117015862219309152) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 9150620998433449492552) (lf 6376104027) (lf 6376104027)) (node (lf 9372026984762366017742) (lf 8560280123490093989908) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 999903581552427150) (lf 1026904287253135384) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472885) (lf 9150296715071022415900) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699514015) (lf 7674584201973245181964) (lf 140202699514015) (lf 140202699514015)) (node (lf 16712114405) (lf 8781650062872800903194) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1171591) (lf 8389533761) (lf 120960238452816) (lf 1171591)) (node (lf 128105521160357) (lf 783720902490964012) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 6862999530218191224862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 8781388847497343172622) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801187861) (lf 3473719) (lf 108864805060676) (lf 46732801187861)) (node (lf 11216124826914795126824) (lf 963875882702389312) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16174948553) (lf 8412679162496524402732) (lf 16174948553) (lf 16174948553)) (node (lf 16846282987) (lf 90169885884436) (lf 16846282987) (lf 16846282987))) (node (node (lf 33537051025421) (lf 3309929) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416524441) (lf 1117019164512288870) (lf 12416524441) (lf 12416524441)) (node (lf 53332555817045) (lf 8855473108646722584676) (lf 53332555817045) (lf 53332555817045)) (node (lf 7584194665) (lf 8707601877799440515098) (lf 7584194665) (lf 7584194665))) (node (node (lf 15235063971) (lf 878304192388087836) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 7379472334386467536924) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 130851279847436) (lf 794717) (lf 794717)) (node (lf 16712007864) (lf 7674638258362913259556) (lf 16712007864) (lf 16712007864))))) (node (node (node (node (lf 548869) (lf 8389615725) (lf 114360215797796) (lf 548869)) (node (lf 99517413531813) (lf 1144021518205829148) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575921) (lf 8412553052910864777244) (lf 4362575921) (lf 4362575921)) (node (lf 55531981545509) (lf 8560181039900245147660) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1171595) (lf 3162383) (lf 7305793455477668479024) (lf 1171595)) (node (lf 130304007577765) (lf 864786795295408174) (lf 130304007577765) (lf 130304007577765)) (node (lf 647179) (lf 9371954882630858309662) (lf 647179) (lf 647179)) (node (lf 66527500738633) (lf 7231970431693979353102) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 120959567364166) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1080973871060746312) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057823917) (lf 8117360107336654782484) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506572181645) (lf 3252619) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504365) (lf 9150287705672744402968) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 5682263784414951669772) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1085498367919587536) (lf 8781442897289941483546) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335435) (lf 1139548161054703836) (lf 108863462883376) (lf 1335435)) (node (lf 6912598055) (lf 1080950781316562974) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 9298059818845317169180) (lf 811075) (lf 811075)) (node (lf 130307766132933) (lf 6051198666989325418510) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13892837519) (lf 3326235) (lf 129754184122416) (lf 13892837519)) (node (lf 61027123601455) (lf 878307492533633076) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449747535) (lf 9150485872852442087464) (lf 7449747535) (lf 7449747535)) (node (lf 136904835915977) (lf 122055320911886) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1253401) (lf 3490133) (lf 122060555403356) (lf 1253401)) (node (lf 1098979476296204436) (lf 1026938372113596502) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1540282755446358038) (lf 9372081002112122585152) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 69826438291503) (lf 7674737328758622568468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52228882915343) (lf 702645114081869848) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 8412724187497681911832) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862875) (lf 6936669403027247153164) (lf 140202833862875) (lf 140202833862875)) (node (lf 2007157) (lf 8117504225823265783834) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1613957) (lf 8523849825) (lf 1605700) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 900827139132686376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1026937276495052932) (lf 9298185919634883772444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273482311) (lf 8191048001141289992206) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1812127763) (lf 3211569) (lf 8560181066288524214332) (lf 1812127763)) (node (lf 1450033) (lf 1008908580441292858) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 9297969755648862617644) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052578913616040) (lf 7231817312605183361044) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 8043492070650799079562) (lf 3293535) (lf 8781713150650979549278) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 1144037459983581280) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 9372081006510169096264) (lf 6376087579) (lf 6376087579)) (node (lf 9372026984762097385646) (lf 8707863083279293595668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362330137) (lf 1116999920173121560) (lf 4362330137) (lf 4362330137)) (node (lf 103915996946589) (lf 6862945485923151052828) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161129118) (lf 8560027917512914272268) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980549845) (lf 96768029491236) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10134610055) (lf 8120967233) (lf 1818718) (lf 10134610055)) (node (lf 15637815465) (lf 878304193461829676) (lf 15637815465) (lf 15637815465)) (node (lf 57729259987013) (lf 9150395795362336374814) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071984270166769830) (lf 108861181181966) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 83418980840616371454885892) (lf 3391803) (lf 122058944790596) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 1026926277485690944) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 8486529189186280128556) (lf 6107603027) (lf 6107603027)) (node (lf 68726792478821) (lf 8781388850795878055956) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (node (lf 1531963) (lf 1117024662070427760) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 9150666050922397696102) (lf 68725987057693) (lf 68725987057693)) (node (lf 7584194609) (lf 107762474844186) (lf 7584194609) (lf 7584194609))) (node (node (lf 29140078370853) (lf 900827138327379996) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 8855211860285916020764) (lf 8523341883) (lf 8523341883)) (node (lf 123709958095056) (lf 8707655913298387664908) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389615675) (lf 8707655926492527198244) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 286739) (lf 8389500989) (lf 122056797306916) (lf 286739)) (node (lf 99517413499013) (lf 878300893987373086) (lf 99517413499013) (lf 99517413499013)) (node (lf 532529) (lf 9297996768450533867548) (lf 532529) (lf 532529)) (node (lf 57731139018789) (lf 8707800028486463782924) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1206988890263601156) (lf 3293455) (lf 8560172052492199690288) (lf 1206988890263601156)) (node (lf 103915460010125) (lf 954870335063883822) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 8412490009113151242280) (lf 1794255) (lf 1794255)) (node (lf 66528037642281) (lf 7305793436785970806798) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838675991) (lf 3162443) (lf 130855172161606) (lf 5838675991)) (node (lf 11363716799950966136852) (lf 1135017070347386952) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 117112149942421) (lf 9150593969139103825978) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080994218402152620) (lf 8781442893991406600212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 990878240020267148) (lf 3473785) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570860077) (lf 6862900447727854010392) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 6936642381429482881036) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1085498367650955440) (lf 8117414153830718210074) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597603) (lf 1139544861982818492) (lf 127555160834096) (lf 1597603)) (node (lf 15503532199) (lf 1134993976845107230) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 9298113862040845713436) (lf 1859779) (lf 1859779)) (node (lf 128108474179749) (lf 7231790287708884205582) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026924173) (lf 3326241) (lf 8781641067768174051376) (lf 14026924173)) (node (lf 91277957943850287122137102) (lf 1008913530995081268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 9298167911833444024360) (lf 5302181903) (lf 5302181903)) (node (lf 132506789388457) (lf 8191345238716696985614) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12416393365) (lf 3424599) (lf 127558247841886) (lf 12416393365)) (node (lf 1515687) (lf 1135024766928781398) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 9371909869724328706120) (lf 118211661586583) (lf 118211661586583)) (node (lf 110621361578709332299202606) (lf 8117504222524730900500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 122606218076303) (lf 837753102903230488) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187741) (lf 6641539521041959993372) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 8117261023746805940236) (lf 123710025162911) (lf 123710025162911)) (node (lf 8121131061) (lf 127553684439066) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 11074183301) (lf 8523817025) (lf 129755526299716) (lf 11074183301)) (node (lf 11342766245) (lf 1026927928699289640) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 9298275991627431346204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 6493992582353198022670) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10403111059) (lf 3391797) (lf 127555966140476) (lf 10403111059)) (node (lf 35737416622121) (lf 1035935129162006586) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 9150449846254446313516) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8255283307) (lf 8117261028144852451348) (lf 8255283307) (lf 8255283307))) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 1080989267981631588) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 9150612004428334268512) (lf 14832853147) (lf 14832853147)) (node (lf 7584211053) (lf 90170288537626) (lf 7584211053) (lf 7584211053))) (node (node (lf 6509797401) (lf 711654512359882780) (lf 6509797401) (lf 6509797401)) (node (lf 7084401006900703232156) (lf 8412471988117571960860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 103363488743436) (lf 53332690051153) (lf 53332690051153)) (node (lf 16443416757) (lf 114360215797796) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13356032135) (lf 14167657960940944228416) (lf 122060555403356) (lf 13356032135)) (node (lf 33538393350181) (lf 954870334929666092) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614661) (lf 7379562407478526738462) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755045) (lf 122055320911886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626131) (lf 3195197) (lf 8191345268403510935620) (lf 99516339626131)) (node (lf 132504104607919) (lf 1080971125838446656) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 9372062976718496792620) (lf 14295916691) (lf 14295916691)) (node (lf 68727060930605) (lf 108861583835156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (node (lf 138001528627387) (lf 1144046259834699888) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441861148) (lf 9372081032898448162936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 62129454063665) (lf 120956614574106) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88253503491431971867082756) (lf 1008892087766876188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 6862972507520915324956) (lf 12953575611) (lf 12953575611)) (node (lf 15101296848) (lf 8117414146134136815628) (lf 15101296848) (lf 15101296848)) (node (lf 8255135803) (lf 103365099356196) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 1204357) (lf 114852565098911132447113276) (lf 8191345250811324891172) (lf 1204357)) (node (lf 8412526040113757855906) (lf 900827138461597726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305118384) (lf 9150449837458353291292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280612) (lf 129751768203276) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11611119757) (lf 3277077) (lf 8191246178216592326704) (lf 11611119757)) (node (lf 846773498580074636) (lf 1035935128356700206) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925315) (lf 8264979106917989695528) (lf 1925315) (lf 1925315)) (node (lf 108807751488355205353373736) (lf 8560172033800502018062) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893319) (lf 3211601) (lf 8707863110767084290118) (lf 10268893319)) (node (lf 101716973625493) (lf 1026937272601968724) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 9150593972437638709312) (lf 134704470204565) (lf 134704470204565)) (node (lf 1957999) (lf 8560136008302017871892) (lf 1957999) (lf 1957999))) (node (node (lf 990895282651824268) (lf 3219847) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723839311925) (lf 8264898033328603856920) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 81373255860236) (lf 53332690001951) (lf 53332690001951)) (node (lf 1666398940121808978) (lf 8117450182627737239578) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 108864268189756) (lf 2483134469)) (node (lf 15503515783) (lf 878296496611885096) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 8486511165991677591580) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134705543946405) (lf 8707529813608332689422) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1450125) (lf 3408169) (lf 8781695110963702595632) (lf 1450125)) (node (lf 131403519221903) (lf 1080971125033140276) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 8855473075661373751336) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803241) (lf 8781650056275731136526) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 85232590831888008332066826) (lf 3178845) (lf 130857453863016) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 1035951072684589152) (lf 1368215) (lf 1368215)) (node (lf 118211594469526) (lf 8855464086054305038408) (lf 118211594469526) (lf 118211594469526)) (node (lf 132507192058031) (lf 122055723565076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 855771350710796430) (lf 900827138058944536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021045) (lf 7895918118056491204636) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 90169349013516) (lf 140202699612375) (lf 140202699612375)) (node (lf 7852564565) (lf 8707854079378573721626) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1543626759) (lf 8389599345) (lf 122059079008326) (lf 1543626759)) (node (lf 101716705222821) (lf 1116999921246863400) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 6862945487022662680606) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608643271) (lf 90169483231246) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1220629) (lf 3522869) (lf 8560280145480326545468) (lf 1220629)) (node (lf 62125695672361) (lf 1144021520219095098) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206735) (lf 8855337969871575646252) (lf 15101206735) (lf 15101206735)) (node (lf 16040960235) (lf 6493992585651732906004) (lf 16040960235) (lf 16040960235))) (node (node (lf 6241361947) (lf 3408231) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 1135032463510175844) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 9372026976508780085344) (lf 14698569883) (lf 14698569883)) (node (lf 62129856913457) (lf 7305649328194964455450) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1297089473536049180) (lf 878296495806578716) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298010295745849426076) (lf 9297915703657241051164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510338129) (lf 120955675049996) (lf 6510338129) (lf 6510338129)) (node (lf 16712106216) (lf 129753378816036) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1384601) (lf 3547567) (lf 127558247841886) (lf 1384601)) (node (lf 59927477755949) (lf 1026927928967725100) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012103) (lf 9371846796239801221150) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 7231916388498450808846) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516071190661) (lf 3547567) (lf 8560289157077627813956) (lf 99516071190661)) (node (lf 12953460909) (lf 1135014321366990912) (lf 12953460909) (lf 12953460909)) (node (lf 8043744303020015894674) (lf 9371846805035894243374) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788193594314407980) (lf 122055723565076) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 51131384569869) (lf 3342703) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004373065261210) (lf 1144050657881211000) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218715) (lf 78074720927756) (lf 139103322218715) (lf 139103322218715)) (node (lf 132507192107185) (lf 130852219371546) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274414894044026257412) (lf 1035935127148740636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 7084360458003596869660) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 8117450174931155845132) (lf 15772459235) (lf 15772459235)) (node (lf 16980598971) (lf 7305793448880598712356) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 90117) (lf 16846119099) (lf 8781532974780047196196) (lf 90117)) (node (lf 99517413499043) (lf 1134992877333479452) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325151) (lf 9297969746852769595420) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 122891) (lf 3260685) (lf 130857722298476) (lf 122891)) (node (lf 59927477723149) (lf 1144021519279570988) (lf 59927477723149) (lf 59927477723149)) (node (lf 1044949476249747652) (lf 8855446048566051340318) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642341) (lf 8560081961807954444302) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822122132367603810436) (lf 3293509) (lf 8781713136357328388164) (lf 7822122132367603810436)) (node (lf 16174686377) (lf 1008916280780783688) (lf 16174686377) (lf 16174686377)) (node (lf 64327672045637) (lf 8265006135112823734324) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127639781) (lf 7305703368091958116372) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121506572230797) (lf 3473779) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 6862891440528599253016) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 8559928838321111941132) (lf 123709890928797) (lf 123709890928797)) (node (lf 132507057856689) (lf 8191147086930162090010) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335431) (lf 139104664527037) (lf 8781713118765142343716) (lf 1335431)) (node (lf 1368103) (lf 1026907585788018718) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 8486403079600620503068) (lf 565315) (lf 565315)) (node (lf 130307497681061) (lf 8781650055176219508748) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9961593105864873598986) (lf 3162395) (lf 120958090969136) (lf 9961593105864873598986)) (node (lf 1433647) (lf 1135014320159031342) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8412616109902717845544) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 114358739402766) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14429708439) (lf 3342675) (lf 129756331606096) (lf 14429708439)) (node (lf 846777897163456660) (lf 1135023667417153620) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9003002017000365523092) (lf 9372026958916594040896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826572574767) (lf 8191237155624174780436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080563215) (lf 3383707) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 8264979098121896673304) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 6051225687487578062860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2056403) (lf 108861986488346) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1155205) (lf 140203706269886) (lf 130854501072956) (lf 1155205)) (node (lf 57727649128485) (lf 864783496760524840) (lf 57727649128485) (lf 57727649128485)) (node (lf 954873085387358340) (lf 8486529180390187106332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074083391570215076) (lf 6936669404126758780942) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3440943) (lf 8560172059089269456956) (lf 1204243)) (node (lf 1071953480082833550) (lf 878307492936286266) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 6862999537914772619308) (lf 13893165199) (lf 13893165199)) (node (lf 8855486620552901755048) (lf 84672327663636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 102815008776339) (lf 3162463) (lf 8781695135152958406748) (lf 102815008776339)) (node (lf 3825639449) (lf 1117015865977405536) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 9371981927318366765128) (lf 6241869907) (lf 6241869907)) (node (lf 9372026984762366017710) (lf 8707854076080038838292) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080612377) (lf 1026927927625547800) (lf 2080612377) (lf 2080612377)) (node (lf 106115557073053) (lf 9371657643955939688476) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194702) (lf 90169349013516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16712114389) (lf 8707908122574102265882) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1237127) (lf 8389402689) (lf 129756331606096) (lf 1237127)) (node (lf 15637749925) (lf 878297596391964716) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 8264952079822667284510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 96766553096206) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 83417800140907063963435012) (lf 3506487) (lf 8560181070686570725444) (lf 83417800140907063963435012)) (node (lf 11216124835161333678124) (lf 963877535526600768) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16175079633) (lf 8412724198492798189612) (lf 16175079633) (lf 16175079633)) (node (lf 1941613) (lf 8117306064141126238228) (lf 1941613) (lf 1941613))) (node (node (lf 51129237069837) (lf 3441003) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622825) (lf 1135033563021803622) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 9150621013826612281444) (lf 51133398294557) (lf 51133398294557)) (node (lf 62129722695761) (lf 8781388854094412939290) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15235080355) (lf 864776899690758172) (lf 15235080355) (lf 15235080355)) (node (lf 4362592287) (lf 7822194192156302082076) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 96766418878476) (lf 794705) (lf 794705)) (node (lf 2056315) (lf 96768029491236) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155655) (lf 68727732019293) (lf 8117504231320823922724) (lf 155655)) (node (lf 95119098552453) (lf 878294296917508126) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575921) (lf 8486340029205837201436) (lf 4362575921) (lf 4362575921)) (node (lf 59930430971973) (lf 8117504218126684389388) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1269899) (lf 3211535) (lf 107763951239216) (lf 1269899)) (node (lf 103915728511117) (lf 878307492130979886) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 8855464062964560855070) (lf 876635) (lf 876635)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230220957885309060) (lf 3227975) (lf 122059079008326) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 1080973874818842696) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 8265006138411358617658) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104396091565) (lf 8191147083631627206676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121508719730837) (lf 3375481) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 9297861658262689251352) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 6051198665889813790732) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1085498367919587504) (lf 7231970438291049119770) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597579) (lf 1139548161054703804) (lf 1441840) (lf 1597579)) (node (lf 11342766243) (lf 1080971123556745246) (lf 11342766243) (lf 11342766243)) (node (lf 1614019) (lf 9371846795140289593372) (lf 1614019) (lf 1614019)) (node (lf 130307766132901) (lf 81373390077966) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7600842271574514024582) (lf 3178785) (lf 130853695766576) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 900827139937992756) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 9371846801737359360040) (lf 5436465167) (lf 5436465167)) (node (lf 136904835915945) (lf 127552879132686) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825410069) (lf 3539285) (lf 127558113624156) (lf 3825410069)) (node (lf 1098981675319459988) (lf 1026938375871692886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1540278906820018198) (lf 8265096218100487585864) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 110621361578709332567834702) (lf 8117459186528457113620) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 52228882882575) (lf 878287699444989976) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714830349899516968988) (lf 8486511163792654336024) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025195679) (lf 7231817308207136849932) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389599349) (lf 8707800036183045177370) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10000375941) (lf 8523849793) (lf 120959433146436) (lf 10000375941)) (node (lf 10920940896786378440740) (lf 954870334661230632) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1630279) (lf 9150620974244193681436) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 8559982882616152113166) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 10134659219) (lf 3309873) (lf 114361826410556) (lf 10134659219)) (node (lf 26941189365801) (lf 1008913531397734458) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 7084387488397454164012) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 7305604288900155785236) (lf 1925227) (lf 1925227))) (node (node (lf 8043618172539944263818) (lf 3318163) (lf 8781713156148537688168) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 1144037463741677664) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 8412724220483030745172) (lf 14967087323) (lf 14967087323)) (node (lf 9372022478413690945710) (lf 8707908119275567382548) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509813785) (lf 1134990678310223896) (lf 6509813785) (lf 6509813785)) (node (lf 139100905971885) (lf 7379454319987958022172) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918370892693662) (lf 8707601870102859120652) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980549813) (lf 103365099356196) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11208351879) (lf 7584096321) (lf 1900648) (lf 11208351879)) (node (lf 15637881001) (lf 864785695783780396) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874311) (lf 8264979101420431556638) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 114358739402766) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 86321931657363) (lf 3440955) (lf 127556503011396) (lf 86321931657363)) (node (lf 106114751783081) (lf 1026927930309902400) (lf 106114751783081) (lf 106114751783081)) (node (lf 102157552558725185994768402) (lf 9150611975841031946284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68726792478765) (lf 96766955749396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6241361941) (lf 3244397) (lf 6241361941) (lf 6241361941)) (node (lf 1414197357364871227) (lf 1135039056821846128) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 68725718556701) (lf 9298276037806919712880) (lf 68725718556701) (lf 68725718556701)) (node (lf 62129722499121) (lf 108861986488346) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 55528357437477) (lf 954848892238331932) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 9150359765465805717532) (lf 4228243487) (lf 4228243487)) (node (lf 15101313244) (lf 8781442889593360089100) (lf 15101313244) (lf 15101313244)) (node (lf 8523833435) (lf 8781442902787499622436) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 548883) (lf 8389369917) (lf 127554355527716) (lf 548883)) (node (lf 125906229502117) (lf 878304192522305566) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 7379562406379015110684) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745918533) (lf 120955675049996) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1206988891270258698) (lf 3326223) (lf 8707746005082144538672) (lf 1206988891270258698)) (node (lf 130304812884133) (lf 1008913530592428078) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925327) (lf 6862972514117985091624) (lf 1925327) (lf 1925327)) (node (lf 62129453998121) (lf 107761669537806) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5838725143) (lf 3195211) (lf 8191345269503022563398) (lf 5838725143)) (node (lf 11363716797751741415444) (lf 1144024269602144328) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705007206597) (lf 9298167921729048674362) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135039063399415980) (lf 7231970434992514236436) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 990895282651873428) (lf 3506553) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570860061) (lf 8264852997332330070040) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 1085497268139327664) (lf 8560136011600552755226) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 129754184122416) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1135014319085289502) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 8265105201110486532124) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 81373390077966) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1450127) (lf 3195173) (lf 8707863098672456384560) (lf 1450127)) (node (lf 11142328850567594819598) (lf 1026919680415924276) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449862223) (lf 8486529186987256873000) (lf 7449862223) (lf 7449862223)) (node (lf 136904835899593) (lf 8560280120191559106574) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101165338640532) (lf 3473751) (lf 129757271130206) (lf 101165338640532)) (node (lf 1515671) (lf 1144031966183538774) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 9298167929425630068808) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192090855) (lf 8707800032884510294036) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 122608365592731) (lf 878304192119652376) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 6862900449926877265948) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862863) (lf 8191048000041778364428) (lf 140202833862863) (lf 140202833862863)) (node (lf 8389566565) (lf 129752707727386) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13221666949) (lf 8523751521) (lf 130855037943876) (lf 13221666949)) (node (lf 128104447402149) (lf 1035935127954047016) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 9372062967922403770396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208364209916567371814) (lf 6936714440123032567822) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 14161207443) (lf 3424565) (lf 129754989428796) (lf 14161207443)) (node (lf 62125695688745) (lf 1080971125435793466) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271052884099144) (lf 9298023798844391161900) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7449960547) (lf 8191048004439824875540) (lf 7449960547) (lf 7449960547))) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 1117018061242564708) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 9298185957018279116896) (lf 14967070931) (lf 14967070931)) (node (lf 62129856946257) (lf 6493992588950267789338) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6510092313) (lf 878288799225069596) (lf 6510092313) (lf 6510092313)) (node (lf 9298023808194401697964) (lf 8486258964412544385052) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 107761535320076) (lf 6510338141) (lf 6510338141)) (node (lf 9298276040562678857908) (lf 1343524) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1253511) (lf 3252619) (lf 127558113624156) (lf 1253511)) (node (lf 26941055082509) (lf 1008900883859898412) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 8265006123018195828766) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 127552879132686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 86321931657349) (lf 3277117) (lf 8560280149878373056580) (lf 86321931657349)) (node (lf 16174686383) (lf 1116998270033264704) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 9372080991117006307372) (lf 14698602707) (lf 14698602707)) (node (lf 68726792429613) (lf 114359142055956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 33537050976269) (lf 3162479) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 1135043454868357240) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043740) (lf 5460875833932270125068) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 7583965233) (lf 122056126218266) (lf 7583965233) (lf 7583965233))) (node (node (lf 88255274414894044227608610) (lf 1008913529384468508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 8855220867485170778140) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8560136003903971360780) (lf 6913040483) (lf 6913040483)) (node (lf 17114833147) (lf 8117414159328276348964) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335429) (lf 139105067180253) (lf 8707854084876131860516) (lf 1335429)) (node (lf 8412490009117514285188) (lf 954870333990141982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 9298023790048298139676) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307766132963) (lf 130851279847436) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 774704907278172292) (lf 3375385) (lf 8560181059691454447664) (lf 774704907278172292)) (node (lf 1062952877965025444) (lf 1080959577409585198) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925339) (lf 8486340035802906968104) (lf 1925339) (lf 1925339)) (node (lf 132506789404901) (lf 8707745986390446866446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429659287) (lf 3244369) (lf 8707908146763358076998) (lf 14429659287)) (node (lf 103915996881045) (lf 1026937276360065108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 9298167925027583557696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826572574827) (lf 8707709960891962720276) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 6862999526919656341528) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 8117234002149041668108) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056437) (lf 8191237158922709663770) (lf 2056437) (lf 2056437)))) (node (node (node (lf 4630618117) (lf 140204578824415) (lf 1540156) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 783718703467708456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 8855446047466539712540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229124) (lf 8781316789903305113614) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1712269) (lf 3424553) (lf 8781713125362212110384) (lf 1712269)) (node (lf 131403384938639) (lf 1116999922052169780) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 9150620980841263448104) (lf 14966989007) (lf 14966989007)) (node (lf 132506789159081) (lf 8707908115977032499214) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 85232590957989897477251082) (lf 3195229) (lf 130857722298476) (lf 85232590957989897477251082)) (node (lf 104465954029718) (lf 1080987065200279648) (lf 104465954029718) (lf 104465954029718)) (node (lf 122060220711062) (lf 9150611991234194735176) (lf 122060220711062) (lf 122060220711062)) (node (lf 140203907735759) (lf 127553281785876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 999886538786652302) (lf 954870333587488792) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021037) (lf 8264852999531353325596) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245099679) (lf 6936714439023520940044) (lf 122610245099679) (lf 122610245099679)) (node (lf 7852564533) (lf 8781641055673546145818) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617368583) (lf 8389599329) (lf 127556637229126) (lf 2617368583)) (node (lf 11879653541) (lf 1134999474403246120) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093634) (lf 8264898036627138740254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777095) (lf 8117306060842591354894) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 29139004497941) (lf 3359031) (lf 8781641074365243818044) (lf 29139004497941)) (node (lf 62126769446957) (lf 900827140743299136) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 9371846803936382615596) (lf 16174948559) (lf 16174948559)) (node (lf 15906726115) (lf 6936714443421567451156) (lf 15906726115) (lf 15906726115))) (node (node (lf 15944730714125) (lf 3457383) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 1144039659006836836) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 9298276029010826690656) (lf 16846119067) (lf 16846119067)) (node (lf 7584211025) (lf 90170288537626) (lf 7584211025) (lf 7584211025))) (node (node (lf 1297089473536049176) (lf 783712106397941788) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9298023808193998979228) (lf 6641602571436743295004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 122055186694156) (lf 794719) (lf 794719)) (node (lf 136905574121656) (lf 130852890460196) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1646745) (lf 3383707) (lf 129757271130206) (lf 1646745)) (node (lf 59926672416781) (lf 1080958477897957420) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 8265096195010743402526) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243881) (lf 7305703364793423233038) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108257235077) (lf 3178821) (lf 8707863109667572662340) (lf 117108257235077)) (node (lf 132504104607917) (lf 1144019867797536832) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 8855446057362144362542) (lf 1744981) (lf 1744981)) (node (lf 13429788191944845590572) (lf 127553281785876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86322065875085) (lf 3482023) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451571470490) (lf 1144052853146370172) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053766869) (lf 6936615359831718608908) (lf 139103053766869) (lf 139103053766869)) (node (lf 132507192074449) (lf 6936768489915630878746) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274414894044227608580) (lf 1080949681804935196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 8264952078723155656732) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 8191237151226128269324) (lf 15369789603) (lf 15369789603)) (node (lf 17114816747) (lf 107763145932836) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155653) (lf 9372081034554964132026) (lf 108862657576996) (lf 155653)) (node (lf 125905692565667) (lf 1135014318951071772) (lf 125905692565667) (lf 125905692565667)) (node (lf 9371810785588751483038) (lf 7084387479601361141788) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139264581) (lf 8117459182130410602508) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 221195) (lf 3293453) (lf 103365904662576) (lf 221195)) (node (lf 103915728511141) (lf 878300895061114926) (lf 103915728511141) (lf 103915728511141)) (node (lf 745551) (lf 9150593953745941037086) (lf 745551) (lf 745551)) (node (lf 62129454227529) (lf 8707655914397899292686) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7822230220957885309074) (lf 3342661) (lf 114362497499206) (lf 7822230220957885309074)) (node (lf 16174817457) (lf 1026930679290298440) (lf 16174817457) (lf 16174817457)) (node (lf 51132995510293) (lf 9371846808334429126708) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127639725) (lf 7674638249566820237332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 121508719730843) (lf 3506547) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 8264843990133075312664) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 8707502790911056789516) (lf 139103322218653) (lf 139103322218653)) (node (lf 132507057660081) (lf 8560081968405024210970) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597575) (lf 139104664395965) (lf 103365904662576) (lf 1597575)) (node (lf 3154452519) (lf 1026927928028200990) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 8855337961075482624028) (lf 581699) (lf 581699)) (node (lf 125909316706469) (lf 8707908114877520871436) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10671480967) (lf 3195163) (lf 122057602613296) (lf 10671480967)) (node (lf 26941189316623) (lf 1144021519413788718) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 8486403086197690269736) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404873) (lf 8707800029585975410702) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14429642887) (lf 3375445) (lf 8707863116264642429008) (lf 14429642887)) (node (lf 1098981675520925860) (lf 1144030866671910996) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653250196) (lf 9298276011418640646208) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 61030076833839) (lf 8560172037099036901396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 4228112399) (lf 3408255) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 9150422813661565763608) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424395685918) (lf 84671790792716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1859795) (lf 8707755000186771390490) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1220741) (lf 8523849849) (lf 108864805060676) (lf 1220741)) (node (lf 57728185999397) (lf 878307491728326696) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 8855464061865049227292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 7231817309306648477710) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1812111379) (lf 3457327) (lf 8781532987974186729532) (lf 1812111379)) (node (lf 1071961176731410574) (lf 900827140340645946) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 7084360466799689891884) (lf 16040845519) (lf 16040845519)) (node (lf 9150634525732254580904) (lf 6493947549655459119124) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 120407194820755) (lf 3211615) (lf 8707908159957497610334) (lf 120407194820755)) (node (lf 8120639541) (lf 1135030260728823904) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 9150666034429723279432) (lf 8255152219) (lf 8255152219)) (node (lf 8855513644349823500462) (lf 8781641052375011262484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4362330141) (lf 1080971123154092056) (lf 4362330141) (lf 4362330141)) (node (lf 139101174472877) (lf 6346436651858344083484) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265145767599913156766) (lf 8117306059743079727116) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16712114357) (lf 8781695098869074690074) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1368199) (lf 8121098337) (lf 130855843250256) (lf 1368199)) (node (lf 12416589993) (lf 810742500255236140) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 8412526032412612132894) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999206) (lf 103363622961166) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 8560226106682844512324) (lf 83418980732527781374738436)) (node (lf 11216124835161333661736) (lf 1008911878976176192) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 8855446056262632734764) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722712165) (lf 8191093040436098662420) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 51131384569883) (lf 3539307) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 1144040762276560998) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 9150666049822886068324) (lf 68725987057749) (lf 68725987057749)) (node (lf 62129722695729) (lf 96767358402586) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 124255955353763) (lf 878307490923020316) (lf 124255955353763) (lf 124255955353763)) (node (lf 4228341807) (lf 8264916049926136627228) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 8191147079233580695564) (lf 123710025212113) (lf 123710025212113)) (node (lf 8523849851) (lf 8117360116132747804708) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 286727) (lf 68727732019261) (lf 8707800041680603316260) (lf 286727)) (node (lf 125905692598437) (lf 878296495940796446) (lf 125905692598437) (lf 125905692598437)) (node (lf 532541) (lf 8855274910680699322396) (lf 532541) (lf 532541)) (node (lf 59930430971941) (lf 8191291194421656813580) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1155085) (lf 3244303) (lf 8117450194722365145136) (lf 1155085)) (node (lf 130304812916909) (lf 900815592314437678) (lf 130304812916909) (lf 130304812916909)) (node (lf 12175328519692063621130) (lf 9150611968144450551838) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 57731139051561) (lf 8117414147233648443406) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1237015) (lf 3408201) (lf 127556637229126) (lf 1237015)) (node (lf 33538661720085) (lf 1117002668079775816) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 9371846811632964010042) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104127590573) (lf 8560081965106489327636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121508719730829) (lf 3408249) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 6198817661073102192664) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 81373255860236) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8892402629997261095088) (lf 7305757414586021543962) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1335443) (lf 1139548161054572732) (lf 120958090969136) (lf 1335443)) (node (lf 11745435815) (lf 1116979578335592478) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 8265096193911231774748) (lf 1630403) (lf 1630403)) (node (lf 134705812644037) (lf 6493920524759159963662) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1171597) (lf 3211553) (lf 8191345257408394657840) (lf 1171597)) (node (lf 11142112670088899641358) (lf 954870335466537012) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 8265096200508301541416) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803301) (lf 129751902421006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1261038683667218452) (lf 3359063) (lf 129757136912476) (lf 1261038683667218452)) (node (lf 1396149973103722518) (lf 1080981571400237142) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1540282755446259734) (lf 9298113886230101524552) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 110620845065368920025317422) (lf 8707754996888236507156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87421577519247) (lf 711652313336627224) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 8855446045267516456984) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162959) (lf 7674539165976971395084) (lf 123710025162959) (lf 123710025162959)) (node (lf 8121131109) (lf 120956614574106) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11074117765) (lf 8523817073) (lf 122058944790596) (lf 11074117765)) (node (lf 10920940896786848227366) (lf 1008913530189774888) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 56630687899719) (lf 9150666010240467468316) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 8707556835206096961550) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403094675) (lf 3326257) (lf 120958896275516) (lf 10403094675)) (node (lf 35737416622125) (lf 1026922978950807610) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 9297996777246626889772) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449976939) (lf 7674539170375017906196) (lf 7449976939) (lf 7449976939))) (node (node (lf 8043618171440365453450) (lf 3342687) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825541145) (lf 1035953271707844708) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 9298167936022699835476) (lf 14832853203) (lf 14832853203)) (node (lf 1974385) (lf 8781695095570539806740) (lf 1974385) (lf 1974385))) (node (node (lf 6510092319) (lf 1135014318682636312) (lf 6510092319) (lf 6510092319)) (node (lf 139100905971869) (lf 7822176177757792567324) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 8781388846397831544844) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16443547861) (lf 107763145932836) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355835527) (lf 14167666970339759226976) (lf 1933420) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 878307491996762156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 8486340030305348829214) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1163278) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3473723) (lf 129755526299716) (lf 99516071190675)) (node (lf 132503030849705) (lf 1035935129564659776) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 9298185928430976794668) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930661) (lf 103364025614356) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 4093878285) (lf 3260781) (lf 4093878285) (lf 4093878285)) (node (lf 11585104751533025091610) (lf 1135039060579942512) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441861204) (lf 9372063014101892137072) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7584161873) (lf 114359544709146) (lf 7584161873) (lf 7584161873))) (node (node (lf 55528894308389) (lf 954870333855924252) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 9297933718055750565916) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 7231970430594467725324) (lf 123709958095056) (lf 123709958095056)) (node (lf 8523833403) (lf 7231970443788607258660) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1106053) (lf 68727329366109) (lf 129753378816036) (lf 1106053)) (node (lf 125906229436549) (lf 864777999202385950) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 8265006121918684200988) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 122055186694156) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9887652997285959254020) (lf 3195157) (lf 8781532981377116962864) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 1026916381881040942) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695883) (lf 9150368779262130241576) (lf 1695883) (lf 1695883)) (node (lf 66527500509225) (lf 8117450176030667472910) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268893331) (lf 3342667) (lf 8560280150977884684358) (lf 10268893331)) (node (lf 103916265447589) (lf 963886881576763476) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 9371846814931498893376) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135037413930598572) (lf 7305757411287486660628) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 990895282651873420) (lf 3539321) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977645) (lf 8412426949922274918424) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 7305577262904345001996) (lf 53332690034719) (lf 53332690034719)) (node (lf 1007733) (lf 8781496940485470027802) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1089541) (lf 8523833439) (lf 130853695766576) (lf 1089541)) (node (lf 15503515811) (lf 1144021518340046878) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 9371909845535072895004) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 8117234003248553295886) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1712271) (lf 3309861) (lf 8781650074967428808752) (lf 1712271)) (node (lf 131403519221927) (lf 1026927929504596020) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 8855464068462118993960) (lf 6375989263) (lf 6375989263)) (node (lf 136904835899561) (lf 8707854072781503954958) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269787) (lf 3490135) (lf 130856782774366) (lf 1269787)) (node (lf 1564839) (lf 1026943869671735392) (lf 1564839) (lf 1564839)) (node (lf 122060220809414) (lf 9371954905720602493000) (lf 122060220809414) (lf 122060220809414)) (node (lf 140203907735787) (lf 8781587009179482718228) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 122606218043535) (lf 864774700667502616) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 7084261378811794538524) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025097375) (lf 8559982881516640485388) (lf 123710025097375) (lf 123710025097375)) (node (lf 8389566549) (lf 130852219371546) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13221798021) (lf 8523751489) (lf 114362497499206) (lf 13221798021)) (node (lf 11879653543) (lf 1080956278874701864) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 9372080982320913285148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208337187768711561254) (lf 7231862345302922264590) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 14161240211) (lf 3473717) (lf 130854501072956) (lf 14161240211)) (node (lf 62126769446959) (lf 1116999922454822970) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756686) (lf 9371810775139363586092) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255299691) (lf 8559982885914686996500) (lf 8255299691) (lf 8255299691))) (node (node (lf 1946378253) (lf 3457381) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 1117018065000661092) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 9150666047623862812768) (lf 16846151899) (lf 16846151899)) (node (lf 62129856946225) (lf 6936714446720102334490) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1297071879068287000) (lf 756690508633669660) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808194401697948) (lf 8855193845887406506012) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338141) (lf 108861046964236) (lf 6510338141) (lf 6510338141)) (node (lf 2039929) (lf 120957285662756) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11342651527) (lf 3318163) (lf 129757136912476) (lf 11342651527)) (node (lf 59926672416805) (lf 1008913530458210348) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 8855301933377975222302) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498665) (lf 129751902421006) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339658901) (lf 3309885) (lf 8707854102468317904964) (lf 99516339658901)) (node (lf 11879686313) (lf 1116999922857476160) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 8486340039101441851438) (lf 14430134419) (lf 14430134419)) (node (lf 13429788193594314408036) (lf 1212436) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129237020685) (lf 3285391) (lf 51129237020685) (lf 51129237020685)) (node (lf 104466222637210) (lf 1135043458626453624) (lf 104466222637210) (lf 104466222637210)) (node (lf 12839492374438441811996) (lf 5682236762817187397644) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 132507192107241) (lf 127553684439066) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274378863047984037892) (lf 1026906486276390940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 9297942725255005323292) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 8707709956493916209164) (lf 7181475939) (lf 7181475939)) (node (lf 16980599019) (lf 8707709969688055742500) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597573) (lf 139105067180221) (lf 8781641061171104284708) (lf 1597573)) (node (lf 8412526037914533249156) (lf 963857191004717086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304816) (lf 7822320292945868685340) (lf 106115624304816) (lf 106115624304816)) (node (lf 128108474425541) (lf 8560280119092047478796) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1171471) (lf 3408153) (lf 114361021104176) (lf 1171471)) (node (lf 1062946280693858444) (lf 1080971124630487086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794187) (lf 8265006128515753967656) (lf 1794187) (lf 1794187)) (node (lf 136904835916005) (lf 8781532962685419290638) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671546515) (lf 3260753) (lf 120960238452816) (lf 10671546515)) (node (lf 134702859460773) (lf 1035944475614822484) (lf 134702859460773) (lf 134702859460773)) (node (lf 990909030104334484) (lf 9371954901322555981888) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856929839) (lf 8781496937186935144468) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080595991) (lf 3416479) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311917) (lf 7896017195049270280216) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 8191020978444014092300) (lf 69825364418591) (lf 69825364418591)) (node (lf 2007267) (lf 8560172040397571784730) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483200005) (lf 140204511707358) (lf 120958896275516) (lf 2483200005)) (node (lf 1384489) (lf 878297596123529256) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 9150593952646429409308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229092) (lf 6051225688587089690638) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027202701) (lf 3457321) (lf 7305793462074738245692) (lf 14027202701)) (node (lf 131404458745999) (lf 1135014320561684532) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 9150666016837537234984) (lf 16040730831) (lf 16040730831)) (node (lf 136904835670185) (lf 8781695092272004923406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 85232590957988797898440714) (lf 3277149) (lf 8560289170271767347292) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 1080987063388209219) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 9371972920119112007752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203907735727) (lf 129752305074196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999903581552459926) (lf 1008889888743620632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138605) (lf 8412426952121298173980) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612319) (lf 7231862344203410636812) (lf 140202699612319) (lf 140202699612319)) (node (lf 7852433461) (lf 8560289133987883630618) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 8389599297) (lf 129755660517446) (lf 4764852231)) (node (lf 128104984289445) (lf 1135014319756378152) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 9150341752166807830558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 8191093037137563779086) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46731190542357) (lf 3408183) (lf 8781695117560772362300) (lf 46731190542357)) (node (lf 62126769446953) (lf 954868683447631936) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 8265096202707324796972) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 33537051025429) (lf 3506535) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526425) (lf 1144039662764933220) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 9372063005305799114848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7584210993) (lf 8117306067439661121562) (lf 7584210993) (lf 7584210993))) (node (node (lf 1297089473536032792) (lf 878297595318222876) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1564735) (lf 6862963500321660567580) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 127552744914956) (lf 6510321745) (lf 6510321745)) (node (lf 16712106168) (lf 7231916400593078714404) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 1646761) (lf 3178765) (lf 130856782774366) (lf 1646761)) (node (lf 33538124849165) (lf 1080971124496269356) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 8265105202209998159902) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 96766553096206) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136316053) (lf 3195205) (lf 8781650085962545086532) (lf 117110136316053)) (node (lf 16174686381) (lf 1144021520621748288) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 7084387492795500675124) (lf 51132995625029) (lf 51132995625029)) (node (lf 13429788193594314358828) (lf 129752305074196) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 103914386186389) (lf 3359091) (lf 103914386186389) (lf 103914386186389)) (node (lf 137451705688218) (lf 1144052856904466556) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733455517) (lf 7674485122781442850828) (lf 121510733455517) (lf 121510733455517)) (node (lf 132507192074417) (lf 7231916395095520575514) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95119098552483) (lf 1080971123422527516) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 8486313007608072929308) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 8560172032700990390284) (lf 15772475619) (lf 15772475619)) (node (lf 17114816731) (lf 8117450188125295378468) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 286725) (lf 2072701) (lf 8781541981979301953572) (lf 286725)) (node (lf 125906229436579) (lf 1144000076588236828) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 8264979100320919928860) (lf 1581121) (lf 1581121)) (node (lf 59930162520133) (lf 8191246158425383026700) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1155211) (lf 3326221) (lf 8707709976285125509168) (lf 1155211)) (node (lf 97318390243469) (lf 878304193596047406) (lf 97318390243469) (lf 97318390243469)) (node (lf 876623) (lf 9298167906335885885470) (lf 876623) (lf 876623)) (node (lf 62129454227497) (lf 8781442890692871716878) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7822230218758660702340) (lf 3162439) (lf 8707800060372300988486) (lf 7822230218758660702340)) (node (lf 8855301943827497320616) (lf 1035937878545055816) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327672045589) (lf 8855446060660679245876) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104396091621) (lf 96766955749396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 103914386137229) (lf 3539315) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 8412417942723020161048) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 8781289767206029213708) (lf 139103053717661) (lf 139103053717661)) (node (lf 132506789224625) (lf 8707655920994969059354) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1204363) (lf 139104127525053) (lf 107763951239216) (lf 1204363)) (node (lf 6912548903) (lf 1035935127282958366) (lf 6912548903) (lf 6912548903)) (node (lf 680003) (lf 9150485866255372320796) (lf 680003) (lf 680003)) (node (lf 134706081112293) (lf 5682263785514463297550) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11745353871) (lf 3277083) (lf 127555160834096) (lf 11745353871)) (node (lf 34637904994319) (lf 878304193998700596) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005711) (lf 8855337967672552390696) (lf 6376005711) (lf 6376005711)) (node (lf 132506789404841) (lf 120955809267726) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7895918115861830975622) (lf 3391829) (lf 8707908152260916215888) (lf 7895918115861830975622)) (node (lf 1098981675520925844) (lf 1008923977362178134) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 9372062987713613070400) (lf 1761367) (lf 1761367)) (node (lf 69826438324271) (lf 8781532965983954173972) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6375596047) (lf 3309953) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899919622172) (lf 9371846792941266337816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025195735) (lf 6493947545257412608012) (lf 123710025195735) (lf 123710025195735)) (node (lf 137455329886418) (lf 114359544709146) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 1351813) (lf 8523849841) (lf 114362363281476) (lf 1351813)) (node (lf 10920724719606218145828) (lf 900812293779554344) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670170696942895236) (lf 9150611967044938924060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 84671925010446) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3178801) (lf 108864268189756) (lf 5570207763)) (node (lf 1071961176664227982) (lf 954870335869190202) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 8264952087519248678956) (lf 14966972559) (lf 14966972559)) (node (lf 9150666052579047833768) (lf 6936669407425293664276) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6862900449933387776138) (lf 3277151) (lf 8781695136252470034526) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 1135030264486920288) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 9372026963314640552008) (lf 6241869851) (lf 6241869851)) (node (lf 9372026984762365821102) (lf 8560289130689348747284) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6509813789) (lf 1116976279800709144) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472861) (lf 6420223628153316507676) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 8191093036038052151308) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549861) (lf 8781713113267584204826) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1630343) (lf 8121098305) (lf 1802332) (lf 1630343)) (node (lf 128105521225897) (lf 878300894926897196) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120453701) (lf 8486313008707584557086) (lf 44535120453701) (lf 44535120453701)) (node (lf 1044962122311188646) (lf 107761669537806) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 83418980840614172431630340) (lf 3359035) (lf 120959433146436) (lf 83418980840614172431630340)) (node (lf 11879702701) (lf 1008913531800387648) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 9298167914032467279916) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930667) (lf 8707601874500905631764) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946329101) (lf 3178861) (lf 1946329101) (lf 1946329101)) (node (lf 9150449853405299277976) (lf 1117024658312331376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555767837) (lf 9372081021903331885156) (lf 53332555767837) (lf 53332555767837)) (node (lf 7584194641) (lf 103364428267546) (lf 7584194641) (lf 7584194641))) (node (node (lf 1351717) (lf 900805696709787676) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 8412490002516081475612) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095056) (lf 8560081960708442816524) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389615723) (lf 8191147092427720228900) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 548871) (lf 8389501021) (lf 120957285662756) (lf 548871)) (node (lf 125906229469349) (lf 878297595452440606) (lf 125906229469349) (lf 125906229469349)) (node (lf 532537) (lf 9150422815860589019164) (lf 532537) (lf 532537)) (node (lf 64328477483077) (lf 8560226075896518934540) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 1206980094170578948) (lf 3260687) (lf 8191237171017337569328) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 900827139535339566) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695939) (lf 9150620975343705309214) (lf 1695939) (lf 1695939)) (node (lf 66528037642313) (lf 8560136005003482988558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080579607) (lf 3457353) (lf 129755660517446) (lf 2080579607)) (node (lf 11363716799950966136868) (lf 1117002671837872200) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510330785941) (lf 8486511182484352008250) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135039063399416036) (lf 8707655917696434176020) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 846763051944411276) (lf 3449251) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064438813) (lf 6641539518842936737816) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 6493920523659648335884) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1085498367919390896) (lf 103364428267546) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1597587) (lf 1139548160517701820) (lf 122057602613296) (lf 1597587)) (node (lf 11342766215) (lf 1116999920575774750) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 8412670146501176623132) (lf 1728707) (lf 1728707)) (node (lf 134705812644005) (lf 6936642382528994508814) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879440525) (lf 3277089) (lf 8560280138883256778800) (lf 11879440525)) (node (lf 11142328850567662002214) (lf 963877534721294388) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 9298113868637915480104) (lf 7449731143) (lf 7449731143)) (node (lf 132506789388489) (lf 130851414065166) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268893333) (lf 3408215) (lf 130856648556636) (lf 10268893333)) (node (lf 1564857) (lf 1117010368419266646) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 9371900862525073948744) (lf 122609976631495) (lf 122609976631495)) (node (lf 110621361578709332567638062) (lf 114359142055956) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 105014032031887) (lf 878300893584719896) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 6198817663272125448220) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 84671790792716) (lf 140202833862871) (lf 140202833862871)) (node (lf 8121131093) (lf 122056126218266) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13221601413) (lf 8523817057) (lf 127556503011396) (lf 13221601413)) (node (lf 97318121824421) (lf 1026913083346157608) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821735768226848834) (lf 9372026939125384740892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731273252903) (lf 90169483231246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161191059) (lf 3375413) (lf 122058407919676) (lf 14161191059)) (node (lf 62125695688749) (lf 1026927929907249210) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078771784) (lf 8265006130714777223212) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7315742819) (lf 84672327663636) (lf 7315742819) (lf 7315742819))) (node (node (lf 8043618172539877081226) (lf 3514795) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 1080989264223535204) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 9298185950421209350228) (lf 16846135515) (lf 16846135515)) (node (lf 62129856946281) (lf 8781713109969049321492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4362313753) (lf 1144021517937393688) (lf 4362313753) (lf 4362313753)) (node (lf 139100905906333) (lf 8264898035527627112476) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (node (lf 16443547829) (lf 108862657576996) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355901063) (lf 14167666970339222224960) (lf 1949806) (lf 13355901063)) (node (lf 1417261) (lf 900827139401121836) (lf 1417261) (lf 1417261)) (node (lf 1477237857751474246) (lf 9150422816960100646942) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 62129454243941) (lf 120955809267726) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117108257235091) (lf 3522875) (lf 130855037943876) (lf 117108257235091)) (node (lf 12953460911) (lf 1080969473014235200) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 9298276000423524368428) (lf 14698586323) (lf 14698586323)) (node (lf 62129722662957) (lf 107762072190996) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6241361933) (lf 3309933) (lf 6241361933) (lf 6241361933)) (node (lf 105016045559963) (lf 1144046256076603504) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 9372081028500401651824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 7584161841) (lf 1261594) (lf 7584161841) (lf 7584161841))) (node (node (lf 55528894341157) (lf 963877533110681628) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 9371720694350722990108) (lf 8523341855) (lf 8523341855)) (node (lf 15101313232) (lf 103363488743436) (lf 15101313232) (lf 15101313232)) (node (lf 8255266875) (lf 7305757420083579682852) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1138821) (lf 68726792364093) (lf 130852890460196) (lf 1138821)) (node (lf 6641602578041397330052) (lf 878307491057238046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305118384) (lf 8855301932278463594524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 64328208785445) (lf 127552744914956) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11610988677) (lf 3227925) (lf 108863462883376) (lf 11610988677)) (node (lf 130304812884109) (lf 1026927929101942830) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 7084360464600666636328) (lf 1794243) (lf 1794243)) (node (lf 108807456308923179341512744) (lf 8191237152325639897102) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671562903) (lf 3178833) (lf 8560289158177139441734) (lf 10671562903)) (node (lf 103916265447573) (lf 1008922877850550356) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 8855446067257749012544) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135039063399366828) (lf 8117414150532183326740) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 8117414155484147122316) (lf 3187075) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221977629) (lf 8486213926217247342616) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 7674512144379207122956) (lf 69825498701911) (lf 69825498701911)) (node (lf 958563) (lf 107762474844186) (lf 958563) (lf 958563)))) (node (node (node (lf 1409392645) (lf 8523735135) (lf 107764756545596) (lf 1409392645)) (node (lf 15503581351) (lf 774711504212951080) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266882) (lf 8412724189696705167388) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 130307497435301) (lf 8191020979543525720078) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14027202703) (lf 3375401) (lf 8707908134668730171440) (lf 14027202703)) (node (lf 131404458762415) (lf 1035935128759353396) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 9150611973642008690728) (lf 7449731087) (lf 7449731087)) (node (lf 136905372803273) (lf 8781641049076476379150) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 32437673631771) (lf 3539287) (lf 129757942218856) (lf 32437673631771)) (node (lf 1564823) (lf 1026943873429831776) (lf 1564823) (lf 1564823)) (node (lf 122060220809366) (lf 8486529204579442917448) (lf 122060220809366) (lf 122060220809366)) (node (lf 140203907735783) (lf 120956211920916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 122608365592719) (lf 878307490654584856) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665309) (lf 7822131141761518780444) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862815) (lf 8707556834106585333772) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389566517) (lf 8560280126788628873242) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 8523620417) (lf 1622086) (lf 1105927)) (node (lf 128104984289447) (lf 1080971124227833896) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007083520135) (lf 6641584558137745408030) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777123) (lf 7305649321597894688782) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 945840594210685075) (lf 3506485) (lf 8191345264005464424508) (lf 945840594210685075)) (node (lf 35737416605737) (lf 1135014320964337722) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271053890756680) (lf 8412616112101741101100) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13355992209000642732130) (lf 90169885884436) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 4093878299) (lf 3359079) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 1135032459752079460) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 9298240000213807661152) (lf 14967070875) (lf 14967070875)) (node (lf 62129856913489) (lf 7231862351899992031258) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1297089471254331416) (lf 878294296783290396) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401632412) (lf 9150341751067296202780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338129) (lf 1146892) (lf 6510338129) (lf 6510338129)) (node (lf 1693419988130267192) (lf 122056797306916) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 1253509) (lf 3514795) (lf 130856648556636) (lf 1253509)) (node (lf 33538393350157) (lf 1026915282369413164) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 9150449838557864919070) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642343) (lf 130851414065166) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525703317) (lf 3350935) (lf 8781641078763290329156) (lf 117108525703317)) (node (lf 132503030833321) (lf 1135012668542779456) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 9150422825756193669166) (lf 14698569875) (lf 14698569875)) (node (lf 13429734148749317144620) (lf 120956211920916) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 51131384569877) (lf 3309935) (lf 51131384569877) (lf 51131384569877)) (node (lf 137451705696443) (lf 1144050654123114616) (lf 137451705696443) (lf 137451705696443)) (node (lf 123709890978005) (lf 6051171644292049518604) (lf 123709890978005) (lf 123709890978005)) (node (lf 132507192107217) (lf 129752707727386) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274414891845003001860) (lf 1026927927893983260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 6862999529118679597084) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 107761535320076) (lf 15504023779) (lf 15504023779)) (node (lf 16980599003) (lf 8781496945983028166692) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1138823) (lf 139105067049149) (lf 8707863092075386617892) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1008893187278503966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624272048) (lf 8265042150715703230492) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474425509) (lf 8560289126291302236172) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9961593097067773902854) (lf 3490073) (lf 8117504237917893689392) (lf 9961593097067773902854)) (node (lf 1062952877965025420) (lf 1116988374428614702) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925259) (lf 9150449844055423057960) (lf 1925259) (lf 1925259)) (node (lf 128108608659657) (lf 108861181181966) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429642899) (lf 3293521) (lf 122059750096976) (lf 14429642899)) (node (lf 134702859460757) (lf 1080980471888609364) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 9150666030031676768320) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574823) (lf 107762072190996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080595983) (lf 3539325) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311901) (lf 8486313005409049673752) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186958) (lf 8559955859918876213260) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2007251) (lf 8707745992987516633114) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630683653) (lf 140204511707326) (lf 127555966140476) (lf 4630683653)) (node (lf 26940786663461) (lf 878300894658461736) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 9298167905236374257692) (lf 125908377215173) (lf 125908377215173)) (node (lf 8707908163813707907236) (lf 84671925010446) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1712305) (lf 3522857) (lf 107764756545596) (lf 1712305)) (node (lf 855780697969049742) (lf 1144021519816441908) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 9298275998224501112872) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052579048063176) (lf 8781713106670514438158) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87421711769747) (lf 3293533) (lf 8781650099156684619868) (lf 87421711769747)) (node (lf 4362543157) (lf 1080987068958376032) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 8855473093253559795784) (lf 1794139) (lf 1794139)) (node (lf 140203773452463) (lf 130851816718356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552459918) (lf 1008913529116033048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557138589) (lf 8855148809891132719132) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579551) (lf 7305649320498383061004) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980582645) (lf 8707863086577828479002) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4764917767) (lf 8389533793) (lf 1704016) (lf 4764917767)) (node (lf 12416524453) (lf 1144021519011135528) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 9297915704756752678942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 8707601871202370748430) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801155093) (lf 3424567) (lf 7674737355146901635140) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 954870336271843392) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206729) (lf 9298113870836938735660) (lf 15101206729) (lf 15101206729)) (node (lf 16040943843) (lf 7305649324896429572116) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129237069845) (lf 3539303) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711688377) (lf 1080990367493259366) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 9372081019704308629600) (lf 1810525) (lf 1810525)) (node (lf 62129856716849) (lf 8191093043734633545754) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11208532131) (lf 878300893853155356) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 7084324429206577840156) (lf 4362592315) (lf 4362592315)) (node (lf 6510321745) (lf 129751768203276) (lf 6510321745) (lf 6510321745)) (node (lf 136905574121656) (lf 7305703376888051138596) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 900812294652477572) (lf 3195149) (lf 129757942218856) (lf 900812294652477572)) (node (lf 59927477723173) (lf 1116999921515298860) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012101) (lf 8412724190796216795166) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 8117360104038119899150) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136348821) (lf 3227973) (lf 8707908145663846449220) (lf 117110136348821)) (node (lf 12953460905) (lf 954873085252239432) (lf 12953460905) (lf 12953460905)) (node (lf 51132995624981) (lf 8264979113515059462196) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104396091627) (lf 130851816718356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121506572230805) (lf 3391859) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 6198808653873847435288) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 78074720927756) (lf 139103053766813) (lf 139103053766813)) (node (lf 132507191877809) (lf 96767358402586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99517145063587) (lf 1116978478823964700) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819226783) (lf 8855247889082935050268) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 8707745985290935238668) (lf 15504007331) (lf 15504007331)) (node (lf 17114816699) (lf 8191237164420267802660) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p38173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a261fd8374a50f0d643ee5285826e3e02501ca0313fd4a0e1af87e18d6e1f82940c2bf046e1d024dec49d092a17244de85c2a4ff26644b4525181160224928523f810e022491f524b86ca45fa90dc19113a126f6045808907ea048c0dc49ad935a2b9492589bc935b486c4d689b4a437074c90d527d8d7246ba5b7c84510b22dba5bbcb77108e2d9a93dc1e91f9149e600b801f09be01fa916c08907e648b293bc16f1f0149d609b836ca4e7022c044925f86660cbc0dc49a38116022492f49a193462682938c08724df0224060526d89c617ba935c1bf15e549a62a481a90271499e19b841ea4cb031409c5263a4a6024247ec99911f949864b5843aa4bf0fd420f83330371497609c925ba2d221f292ad255011d496635e91b8a4af13b429c52558872494e44388f7120949461ff82bf067206e2446c90b13122232927c943132e245a469c98f11a5493606f831091cf268c47349ad839a26b2925c1c903a6287a924c22d057e0cbc136524786060302922c6a70461472604583b9239108c61188666a47b27fc4268a06a467186c3d35205a40a0c428f7c36323dd4036266900ca4532d9c5bb8853168148763e387071051481e1a29206a3cb0d8c3df86b90fb52cee200874495df479459d8b6710d22bba8f2d1e5243a2194572521d90ce21a459d520b8f8e482a8dbc9f113c621a44ff4b49969246da90bd21d10ca213c5b7492d8f5e457c3eb923312592d2690b8b4894b705dc6d84a0393e2216c501489fa47a227a521ca5b10ba290a46cc3fd245121e643c88d89da71fcc41e4d9d8116021c9228d9d02aa3b4a922c08b0112069c0d08e26924f2674493524393c6219c4fd5241940621744f1523d8116021c91e523f89c6030290cd219025947b62c291eca47b059c91dc15302d636c291cc3c106a648de3e58326a3db022c04391ec96131a4434a8b08a46b022c0438027002e040c08383cd0329236e19687d711b648ce4d1898aa46348c442e885915dd48c65b5886715ed48be0e4922b1461484e1a79212917b25ec45e522d883e0cc415f522b811602242db81baa453022c913c7ff06f948966ec81591b49488e501885913f52876088810f14394886385882e96932bec4348b48968b48845a488451689488642d884f16f5487e3e3882ca43b2cec4268b48a437072c50a521990ee264a90bc84f10a22b9290ac4e10f25484e12692118fae483e45e897b132148361a983269d8f0554763520b8e0e20aa904c34f0f6207a4903c7d7061e4816468898c837f06fc5a2885d15c906fe42d886915ed06ee0dd8337037d478617e8792913f022c043889f23c1480e0eb887f133222b2900cec702c63c5a8ffc7cb10594786045808723fd227e44f91e0a3ff227c76851fd87ee107a8fdcfb702aa38728fcc93312b725ec4ad51f78f8247d419887da92fb1f141ac87da90f721ec4be87989137473444d489d91a222728fac5f70ccd23464ce88d0a3e71ffc42051f190f6236c19648bb931e22ea4abc9a312ad45c61969171113547be3df87daa3db0f1c0ca51eb8fe61e9a8f4c7cf0651479e3f98829051a20b28f2caf310d62d028f1c2170c8547860b78d88913f05540ac8d9a90ef21dc44f51df8ffe1e9a532ca6503d607a45594a6594ee07b453251dd810e00a400b821d04360f2c14f51db810e47667e490330502373a8ebcb7316ee212c5795025850640928eac3e523a71fa41b551d190c62dca8e7c1eb049147364d1892c858b1fcc41f42c385860cd4162489992ea22628e5c4ed0a4120c62a88148905f20c43cd882ea3931fe41bd4c9786960d1464b51c7823632862768536993f1f048d74645846a17fc332463f8f361e8c28f44218c7e1e74322441d88420cbc20e4c9d994232744278c9ea38b0d8c3e187dea38734746ac88671ab935ae68f8d6b109635b28e0c7cd0c7525861fb884090eb21d44b0496b92d623fe4c488fea37f0d7c3f051bd809e11128ddc2b1065a230c4c788de88bf10b422f51b986c61f828dbcb771682215c57951b1a3620cdc42151b58e6a128427985b90ffa149629b83371081147628e879f0a4946ce3cd87a30a3523164bd88c4a36314dc3d1883c8cd308c433451af86c61f7a8d6c0fd0a4146ae1b287e0a3530d943ef51a7846e46962fb8664a3471f043ec51a1824616fc20185370f4621028cfc03904e602448cec2e1233721fc4cc88c890e70244440887311fe10ea8ccc60b0ded465e1a9841aa32b220c8c9c975127946462118615008210ea8c7c23504661d128c6c6d9094122d64a588b4a317154c3d351898eee1b64388518780ba461615580a0a307155c2504091810202428c0c7810e2145fe3df87dc8143020c050517d8bfe08d40f2517b86ba107a8bcc5290f3224bc8bbc99d12fd241e4cb8906a2eb1d5437b5173865a233c8b8c9a311b545be02e80a0a2db100c3f980f2a2d721f4444c997111145a64cb88a2a2cf22944cc888aa2cb25bc4a58884a2c7183437b516187be0e0c1b5515f89ce14a2079c5b7108103ae07580f300654576118833aa2b70ff41be515987fa1ffc1bc5157899202aa8aac73f22a708dc3355151a2a235a43438cbaa2a319bc33a8cbca29f08c4332514d8cde17cc30c4267823614da12bc26704ae0cea67bc3df07c233da105c5f30ca507f60fe820b00652e8619f83491741) (ReplayFast.packedGroup 6 0x11725bbc7ff07fa0dda5b7c2ab22dd269e0d48923133b002c04f472f8d9a0aac39742658cb6117a12ac25504ca0cea4ccc73b2369265e0409254931f021495a498981024a5a439c03b10e5261e01b925c930b129498a498384f24c124c0c42325f525ee3d8920692e7108c98f426b808a09aa4a7cb6f16ed248e042926891f31f448d64439884610e221ec423087910de21184368877108c21d4455884a115209ec0850279113e212844e88a710942294139810a04e2051c0830145027e041809e88a31094228408f8102023a049c08101250256040809491df23e447748bf91f222fa450c8f9114123de4c7892291bf263c46f48a991ee22a2449c8f7112512364cc848c916726644594935929e24d2494c94f125125564bd8954921f25ec4874969933a25a24a9c99d12a523a64ce88e89297252c4d348f5929623d2485c9891215238e4cb88e292cb265c4b94943932e250a3ccc9870f31258e4c28798924726043cc491393061e6236bc9650dad24464b186d689d7248c275448d92261232471c91109190cb6471832c91c3238419648dd91ba0cb2996c08b011206ea8b7c4b1010645ba8fbc049088947ce27a91f28b9710ac2e5469d8d3a47da418c08b1061325e1a78c968297022c0a541478116051a0a6c08b0299053e045814e88c710b4231445b885a116a8abc08922ad02ae04480aa97430d2c5d041498116052227cc42f09f1026e043809a88c310b4230445d885a1172300c4310c0111062158440889310ac22444478856111a222c42b08894ca62159328a53f10ac94f4c9f8d6a327a8dec42b237925d627d858a928f25d44a3525d8102056c062925d01294cae330823aa6530154289863908914c9e26084a0a61f153c98753258922162a4bbc94b12ed4c8e30e862d0f4d4c8641b872ea63f00ec140861510e54c76031806506754c6e366872ea63325ac37b531788ce00ec269891910fe023a98ac46b09a54c4e40b8570a2ef0cb43cc917711b90886130833a8433088400d8218a62306b419d530f8a9a1e9a49fc93f0df50ace0b682b291cb0cb447c88e4914b2664452530d805a041a985c6c90d8e17dc33544438856110a984d3071b5205646f8530782aa05bc7c8530584f6374243fc99910fd4c0e21784a0a60309ec82052fd8856015422252bf81164afa967cae715fa213c57a493d927a25d448052cd8a96162a960c7fd1081330640b86f8997f32fc658884f19814aae19782c0a337466c171437987f60de26d8c16d02ae05c46d8497f890e121440b897ea24b1e8437086670e953ea628b87a725ce10c42504ea586be1f7a708c42f0a71383620482e29afb204437c48cd91ee23324b7c4ed0f4d04ee82b813b12dd25fe96686f892df1294865496992fe1e62479c04b02f6033408448cb82ae05c47d448a38bc215c2251c02304351226415858e8567055c6d6413ba0ae04ec25284b11cd504ee05684b1094a121c159813b1afa3a9413d881125564b02159c4ad094a121c706912504f6204495592fc827712bc25884a5094610241598e1104ee4b04442894b11960b8c15192cb033606c409d8faa85671024252848704f24b3c0cd81b110221be44b3896912da25bc4cb899912ea252c45188c911e6221496082e505c636b40ab8225095e12c42448485074e0eac1a083e50272032415952cf84f21024251848725960a8c40886f912d2266496741d5885611fc94f413b82ae1024244848504ee4b04442887d10fe252c4cb89991196228c45682e305ca04e409d81d5044a0f94064834d05654bfe0ab81691d994bf625684a52582383297dc03b0c1621ca97cc02509414bde2b792f592762462979c9691332246244ac999112949868cc860b24c14bbe21592ef0b114bc6289850d25cd4bbe289850d25d14bb63bd84e4912f262444b4931931e24c2116c22d05814bae0ea88a3132e22aa458c8f711614ba625092e78dc21b7c3d352cb81124b2a972c40903b14b8e01784a0a5c30fec96fc7f906ed4b7621887a691e3266447852db86ba105a96cc5d30ae14b5e1ad8418a5ab04c419d52658912121493252d3885611f494f488791ee221a960c48925814b460ec88af92ea22ba967c8c905c524ee4cc893a8567237c4c788c30565237e46f832ca59b25b48c98570a597018405552c989563a7a963c1710ae14b16215804f0c621112961c08b019a20c2960c16d01254afe066855702914af6952891ea57712a483752b984be01fa95bc103077e041a95ac155253a031492e48a792ea229a959c04900fd4ac6033847308bd4abe15f874aa33f090c8cf52ad902e0a0c0bc86f922ca024a49fd295127d4aae8b286f8a553177c89452a7900e1be2952c94b11954a8e490894109a212142b7525580764952950c0270032026a135c26b026201fa94fc0530a2a110a94ec081006e059c047529b844e082a94cc5df09ad4a5e01b809522ca1bda94ac94b12dd172e02a84468b8f172c24885c6a4d7124c24d85c4a4631cec39a84a0a3e7047c29b51d787fa47ca8e8c7f910550ed61da8327064a0dd40288203019a00ca5b3c0f515f70d5c1934af7a3ae2d9c57b884515f52d9e428885d16f528c69188af316e621845b341bfa4d606fc8e88b40945b2854518885d1459245648a848ca52723f448c529180764a3e048928d89a24a2e44388f71241)) (q (ReplayFast.packedGroup 6 0x1742284573a60a03a41c68572a6a3151c9a848a99152250249ec439127a15baa74d28b09a9539e2339476862f04c418b8100a9cb000404f54e3806e05d404754e1a52610e2a6fc03b011d2276189889d0259537611386750495536e10b821b0d5a25f2a6cc79b0fb9535e34a9212a9ab1fcca69c5af12c153462ab814a8fef16bc4b087a304cd08ce019823306751fd63fa87f70941533e338820aa99b0054011821ea99711e40338264a993119c26851c5993e4714223546980721834a3454c78fe620a2a62c7b10fad530e1df841aa9831ed41a48399249952fe200873d058914963cd879f0b5e1492a5ec737108552ee918883ea9730f345b34d379a6e32a46528671194534dea5c868b0cfe34daa5ccd410cea34eaa5bc4871236134aa5ac4ab09a651f405054b38db21c4aa58c7f3108152be3c084e4a5b3150496c54ad8a96131425054ab80720a0404854a98002023aa53c4a90eae134aa52d47d22dd0a1e143809aa94705bca389476a94313e49d1549f8d96201c389549d89f24e92a4dc6d90e1d526645e88d4a843508494b54918492524430c5497a79a0522a4ac49b0e21524e2a8858aa923254c45c548f8936162aa46c04b0312026a99dc5192675522e2ab948982f64a5aa43c16f011d52162a8814ca7471c5c38887f52745520e1409040a9031b7436d851328ff14343d3547d91262482a3dc8e3122d51e60cf809ea8ef177c26853f58c6e4fd2a3ad2df029d51ce2ac84f89217242c48d5471a516023aa37d2f50ae951b694a946b923e134aa34c6f722ca0242a33d28b012151962a3848ca8c700dc048546185c2028ca2fc889118d517621685fb0bee00cc230845f097e47ca95cc1312571516e25a81a70145516625f91c6a86310b4a185457897e117aa2ac3570265514e4449438a8a3008403f544f8aae0702a26c2130209512e36c8746a89306c495f5447892202a494b54378f9e50daa22c37710021282a21c8070e2951061f291baa87f15542a9941ca87b23944ca543b8082185421e543980ba12c404f543784260c92a1ac5f7046a08140f253b988fe4ee2a19c5a10a4e1172a18c4c125d150be15580a2a85b05349708148a30b12dc8c2542b901e17842ba54298b1a162c3e487f50f4d509e062806aa84b1ffca11c3fd107d50861fd814ca6f300fc9bc53e5834e17549f2541f8ab61564a0ec6210c661e9aa0dd35f27b250664498940a82f067c25b80a30e5a25dc44854158c2a45d2a09c473253d504629f88e2a81f048c29d51758d9a45d2a06c87f2539502e3e3863ca7574eac04a5409886a2baa15dc2bb057a0ceaa03c50f274906d60da81b706754d7e2ea935ea80b05fca01c0cd02995006250814d10020dda9ffc54b0b114ff606793fb8a5e13e29fcc207006523be477879880d706842a4813880d301a4035833aa5f712bc97d5311835e4c429fbc14d035e4b7a4b1c92912c54fd61448218a7e74e94250492789ce14a42858927125d4d3e2a3819f269e04e29f8c02304394fbe8f888b704994fb69739182a7d71d1c34d874aa7d317c42e253e791ca24da998c42d26614f969ec81d727c722bc44751b582fe46d29f0c04700fe096c06053df825e0cea9eec07106754f6625a93d8a4cb067c932809ea7b7031407253d9834e027a9ebc3fb06ed4f1623493c4a7ab0174258819f02aa4f4e04f916b011d4f4641085170b1d4f3e36c91838116460a9e6c58f27974b840a653c98c6e4d929e3c63724d14f1601d860b27874eac047534d8c064d32132c4c104c94f062e9856ca77f0a54026809aa6631b649935253a4a64cc29dec08f1132220a9ddc27301214a1e3e29286a77318a48fb53b7a75245ba9dac1ff00654ece08087d102050de63fc8378a76312bc326844ea75f00ec1398611275b02449d5d25308754ea644593a790fe02429d2c6dd27471b6c3d353a18202040c3e88324a73f085c10d8635064d4e7622982a30c8e1d129cdc55b252d4e6698787a70dba12829cbc68917ad4e5621584a0a7271e443885383896a4e0a9c8c0cf09f1042e016821a820b042c00c8104a71f1884319843f261e163c381c70309414e362ac87a6a71725644a98618a7131c3c981c82110364c3c98187a6a70f0fe496f53658db20a249b2538582ea14144cb53838352027a488c8f712214e06234937aa6ff11cc9bec63723ed4dee308843aa6f3141421c5377911621fc0495375900e1c3a9b9c87d01294dc602a8637089148ce3139232a6df18644aa8912a6db124c388536b92b623829b4c8070ae54d9e36c93658ef21c429b1c7830c814d8636c87750e214d7e2a0856ea6bb14cc093535b920a4d66443808ea6af1e0c3158710a6ab18cc38a87c908914d4e3e4882ca6a303140af8138a69f229c447809ea69b201c37d534b901e1da437e5183898a460a9a4c7cd0c794d1e01e81fb01d2180c9a2c4fb08914d0e40787690df14d0649c856ea4ab078492a533f92d225622e3c74b0b8e191c2938454a67b077c019533b8a221e9a99cc05308914cde37c9335891615c2999c6250c721e9a998c50508794c568b48547262a04e2997c4fb0add4c7e8b48547027a4c5600988e2a60b151c062813ca5f7193422952b591de0daa94bc0cd029149a6029851508914976260845ca4ab187c32b8600a40f130c03680aaa36b033408151ad80f6) (q (ReplayFast.packedGroup 6 0x4cb44d6560986b20c9ab03c3590f8a0c92b02c4b1273945c68b8812cac070f2c2c75243a48627fab00c8df11860aba17bc49f010e0d54104829905420c9417b87cf0f961c3aaffc7d101fe4832afec15502de3eb2afdc1551f1d57be0aa81671d9d0f760ad8f6e81c7038c04580871ede05546eb40e381c603d404583dd13a257bcafcc19f1edd57be0448e6c87bb038c07e80172bde022407a807b0886279c03c89d5025e022c0dc83dd07fe0fd44ed89e3068e39b41128087011203041648dd720be412425594df08da21f41268889116e56dc8f855ef81163dbcafc811701c603d4045808903720ffc1fa95ef02aa276c4f180bf00f240ac16889d4abf3021c6eb93bd01c603d4afbc0891cda57d60aa819f13a157ce0cf81a11d5157c613d906cabdf021c6eb40e3810e375c04580e31edd57b64138712a77b022c7b740e3861204a477a8037018a056c9de80e2abd710b4217953cabd31f0c8d4488d911a4beaaf3c3370a6d56aead585a0abcb224c4a655e387861072af0c0a328be0b8aaefc81310dd57760b78092abb7011c18a825f042d5296a528984abb30b841a382e2abaf09c470655d5831a571aae9c18301354eee01c93baaba320943d340c98192043c09c55cf84e25602ae6d45f05c1571e02695c6ab97177c26a55c989321d2aae3c291013557162f18c1486470d5c19155c3894e135448c887f114a023c002806aa573011c95c55c183ca00ca398c06d123e1cc44bb848b0e5556fe02e92faab7b04a40ee55bba5ea15c2adcc499006551eea3d84ceab6f01640d1809eab6b4ecc28d81028947005425155b38046191422f55b1897211dcad7c06708bd56b62fb8662ab572534449809eab5305c497255a78636085a132c06d04c956960be9448ab4709440ef8216ab43032c0978106a32b4654049559f8c6a188c3d3559da9d2538a398c4c3123e245c4bb89430b46167c0cd85270156118c15186470e61566e2e89599894e1352acbc5e309ad56561f388e4ab27089cac8c5f30ca9563e1e2882eab1b12a43a984d4ab171dc426b52e38116156c1b992e2a9d712c4a7555898952134a9b7c6cd0daa4dbaac3c46d2a365482ac2c62b052a4d829cec05d1112241c9ce80a0ab07086c10c81e1063a1e9aac0c40905c955fe2a38159027155f60b885d50a824c4aabdd2f30ded55e601d8438aaef11fc8fb55058be6182c368933f041550ce2a08943111217549ec81a700ae50caa75c90711120174a75809f0a4e5412abac49b0dfe163aab9c27b012125d60a88974a9771feca5d5571824614daab7c62b0e2d55b62388442a6b305bc2b89359128155ae06a84f8aad31f2428f525ba4b6023aa7ed4fd0125559e089915ea7bb01bc9ee5565806e023c9459516a10f103484354938306524a891c0bf2245558e4ca87d6a5af0bfc96b5561809e1122aafc82120d95576016801b020d4c36028930d043d556e9088248aab3026414f55578d121f5aaaac3050839554e273850aaaa35264189554f86ee0532aa6c8af2a97247426850878822421a946d28d011d55263b984d6a64f10b499351778be645daaa3c15529bd551603684c308b9550e0898926aa83138c364553f86ba106aa9ec11b0a71136622e84d9097e17ba1d5c1eb03da0eaa971d2e302994fc600a93f0aa7712a43af84d2aa730be420e53d7829a4f5c0a4553780a2041ca9ac02d043954ce0248448aa6312c4a75552f89561342a92c18b0209515e2c087c910513fa62db8d418806210a67ec30509c6030420e85f1198b063404d40fb8a72515c29b40ef81f603bc0194cc383be125c24e804700ca00ca5efd33300aa11221cdc39b07420e3c67e4bdb998632a45ed838117bd32a6661838507163312652cd41195219dc6524df5851252ca665d07f050640fa661cbdd19860e5c6654de984ee40948194ccd999a54946fa4ccd999a40946e74ccd9fd237a2664d52f19a633241c08cccaa5f54bc665838d198954be1c38399198554b613c82751f9554ae089892c9feb03f47fa4119889a443208ac119022a00caa94d29309a1549e01d8090aa4b09ec7f44dfd8c2a18346fe49a7a2d2222425a89a6914f229c48e552390fe246426955218c1611b421d53c380764f0aa8fc11f0065546632f84629feb1f441944fe99fea421c13e8fe89feb09dc1398ff49beb54646fa82711b9537266e486151c494ebe25580a29c834ebc720551d8956134aa8dd29309a534e601f8438994734e4651551984f609d413c8dba9a831a4433d8d408cf319e434786931975498e01d92630871545e25284d2aa2b01bc22f546b80a20402439c42310e504ee171813b254a51aaa89c6a90fbd248e8b389228d3f1a7c8fa4d3b88da11ac8704d399a7234ec3498685196d34ee69c8cbd0d1a359269cc68f0d2a1a2465a4ca3994634ec69c868b1a8934ee34386911a75328e6538ca90d06328aa88c7711309543e43e8090aa1b1b3425488e2aa171dac26a550989ae1bdc2328603088d541e0cd85270b490ea61d483a7067e0c4aa82c19b0b89540e4ce8138aa03058c2a38138a9ff05d4a7194fda32a15baa7dd4e708ce53e648c88fd26f153de2a084a7091953d694594dea9e7220443f88ff123210e426884fb0b9e1642a78c05d08a5505e1559416a9df055413d8092a9cb21fc44494e5011d53b601d9486a9d7) (ReplayFast.packedGroup 6 0x13c04d52c382fe4b0a9edc47323ed4f3623e91f6a77b53e4a3b538784ea505299ec551030a163a8c3d293099d223602e84b1111a461a984c66b0d854bb61b287dca5d31dac13d92ddab964a2caee5281a74a510a93cc4b908b9229e57b88a723cd498625f84a0a483119c8c8523d81da00ca2bcc579094148be25385d109a12bde2538af6a45b4a1c36452298942488e21792dca42f12f497651ed831203342a893cd2911479e0a99426a3bb0a5438a51db890a13428e4c15327b546de3e187d89b1f24ec93f856f09161bda2bbc42b0a1a15dc9744ccd89521d4c2694b7b88f62d6e31892fc96af1d143a184030dc203ca5a9c60308812d3e07f8218968b11ec3148444966b15bc25391932a952ca625a943296330124239844295ef17642684ae9834e12d42ea85412b552b3625594769567012c04d4a958846498253bc46b25f529963b189848e930eec9c347438e92124c3a14a4f819a051a516c42d00e24cf2511c11b0265280e3dd831093eb022c04389c19b624c224d1c5992acd23663e880fd15f5227e114872104151e160f7830e85b7127c24a808925020b0a162c8e7119d091e1238b5305b60b1452782ff15d20c0c5bd42c5913e005c014823d0436091c5a9834f05b629dc24f89a326ce1c4438a8785060a0bcc5748a9510d221441f08225166a2d6c8b688d91da60b145118acd0b5e0cbc1c18b29022617c446e882711a22b8457b49a3848e2d4c16d89a3169e0c14574885d10d221445ab8b3516b6138c8b68a230be216140e289f49347091c5a9834f10ce21643488865109a2ba45ab8b3516b653548b683f70fe652c45948a2328ae164c089892d1631091e44f849f250e091c5a7871113462d5c56e87bf15d221544358b5b166a23643f994c7105616141e849a3848e2d3c16d89c1149e0bfc4d149c1938219b444f8a77048e2d3c9438ab30f6e0e8c16d82c90682299418788d510c222f4574824905de089454a49c1848e2d3c8df89a390c22ba2123d28715660b6c164889f14ee0c0c18282f3149e2ba454a834714ca0e5411289a316ae1edc18788d5117a091a4d1c2db0606005c00f89c085b7227c24f8017003e0b6c388871513462d4c5a089c18f7e492c3ec86b700fd268e24f889f05b61c444e0889f093e0b6c38a8711010e0224434884f15d22d6c1fb82c50eee030216dc89f0052005c16d80e3043d0b6e16d8ae9134648b454a49a3945a021c44f8a77199a0b6c57482cf169e280c1e389f5134648fc51181c71669280e16d8ae9145a227c53b82cb149e0d6c1678b4f14062d4c91f91fd1689280e16d8ae9113e29dc815922d152a0b2c1678d8e85b7227c53b8029002e280c5a99287043e28b416b82db1b1f293c5a08b4e9407219c4348b4f138348fc59a489f913e2ba44e08b532392227c57489c116a646dc0438a031b1e0a72501c89f15d227045a98a031b1f1c2c5bd4a0393822d4c44f8ae914062dee4338b4e940746dc44f8ae913822d4c5018869166a138c13187929407021c4338b4f0e16477414e49c1913e2ba48db808b010e00a400b802701124a1c55991db140645fc92583cf06620cbc1b189c113ea040415f8a4f043a036c54a829d05a2209c7848ec502c6363a501d287236e021c014801716f62d0410e829d23ce46ac50151e7810e02243c080c096f72d5c44f8b7b15d1476e943849f010e00a400b829f0532087450e83630d7245fc387489fa36e127c0438029002e49e48ed8b5315ba0d7c8df87dd0f86227c14f82990e1e1ae410e489f893a005c01383c313ea04242c7889ea3b746dca9c83c516ae476c91f8859169d476e5ab885b1669472642e8b56a36f0be457482fd169e46dc4338b52a36f46dc5ab82f915d20bf45a787bf10aa21ac5ad8b352392479c2c289f4a393492c0e789c0a36f0be457482fd16f721845a74b73844a09225b5c7b706212d0635c91b895ef0d3c5598a6515e71ec41874ae586a62b863e5832495bb0d7c8bf4ac98b0a17c2560cfcb29063742544c25b043529ce3df87d8948710044214a2d810e476c14e8a7687f30fe43a34a1d8052005c94391b90439038e0438dd701c605549de4a078b1e180c27d843c9407021c00b801f01120bf406084e100fd271ea068918936b0c6c0c8494f834e3eba17bc6f121a5038e071808b010e4a1c17b894f136a58445189243079a586a4dac0e305ee253c94389b5037e2d243e591c90fe646dc1e6882b140e280c5a081d3138d281e5358ae52c321e142f1905e940721a45398ac913970e0c81d49b581c60bdc4a792870116138c2f889b50b0a27fc4f18851140e3dbc91595f6936b138c2f88af7245628b45018583136a2bcc0e489c6936b138c2f785af245623642c9923f05e60c0c52189b510ba48bc4e549b5ac2626d45608a8915c22b7450e83e7044a4f9cab34a03a48227fa4a7d287002e02241a9894f077e0f044ff8a0319fa488a4a7c41d08360c141fb894f242e48a48f68b7316d621345bd5229a47a27ea90bd21724510bde17b9279877a54e217bd2872c3a0bf491f9279037e0f2c17b561da50e022c043961114620f2c921961b8b0a065293cc087002e007c04480c124f201fc27096109beb1de46fa5619a05609dc81d5617a116585623690a6ac270d341a389b4ac234a1c577560f8c064f0ab06c3f50835582e3b884d2935b)))) (q (q (ReplayFast.packedGroup 6 0x5a2e18d968aad2b05fcb4a53ff8bca4ffab2ad2932ca90996132902aaa371d4c254951aae530554a3857278ea612a4b2e426584ca417ab92c27304f64052132d7272d025c948368265007655cc43f89190bc65634837426588ce11941329056acd7155cb355727ad0241b43b5803b2ae621fc48c9596ae4b5a0401d906d2ae6220447f952120d55bb606596ecae470fc41d992deae434c44903525b82aa496cb8b571f88220772b8ec43103c200caac3c7692b0d5c6e0c78590ae331a2c622571782aa01aab86c7c70c8546768ce9572a8cf12a4b86536fa8ce545a39fc73f0b851b4e369936eae2b0d4c19d4fc985023f22353c6a70f195c4e2539148ae2307843354a958ec62a52b87c0cf0a3533063aa86cd26f225ac66048a9ae1222a49a8570d8d9a1cb2b85c527033653e2b84c5470a0a057c2b757078a721732326c64d0d2d5c1640b81650ae15c0e088915eae034bcc37e56ff89da099c08052eb83424bac8f356fd8f9a146ab7dc02d28d55be636684af091945e628184fd22f15bde1fb8842adeb546c8c856f389f64a9e0c1855101364a9c2c756f192324a62b77c5df21455bb606681bcadcb4c648075581a91a5b94953c26f254d45c63b582792b010aa60f08600847f10240b895cf2bae56a40ee8241047e0aa4087917092c7139c4b19552add71b3437c533784f2205c0b89336add320ec40256e7821e2272b71d6e304395b960c4858eadc700b408456e1821200b410f540382f6500a9c5c5f32716194a98cc76b26315b7e4b4895925355b764ab96bb93161f5a098c1312d750f261e4821cadb7240c94a86fcadb3461c8c856d78c2a3f8ab6ac4a5094e4262b69c6cd20695b462ef90acad9f00fca1342e189a64af417056cd80824deab65c045025e032c08156c98ee6561ab63c771130a4a4c9ae56c584be094419d56c38a2e1e9ab60c17d02995afe49a915ead7b045c19d56bb863251aa706c2791c195ae609780cb024d5ade0d096aaad6b05a497254b7a526464298cd1910082185413a88ff296e4c62b59c7630ea642e2b58c75f0ee2452ab57c4a70bb2133ab49c04704be5a4ab56c02d042d5aae0ab92e4836f06dcb54c2bd240d330613c8cc0ad4f47cc01956038a8e5a9a8f6c8f302f61544a46960323d903a600880e8ad4f05642b756a5822e034441856a38822176c0ec53418a8217540b5850526815a8604285472b965a7ea868916ad3b0a44a2142538bc6345a110c25304415a6eae58ca9122d5a662338e02ad2f060cb4ac5510b1d5a4e18c8216ad2306842a485a0ad1f49fc464535f82d64d7ab46c0cd02f6040ab45c0cd02fa51aa9afc50526bd5a260c18551029558b62ab962cad0f0c6c09956858c5e1e9ab41c61504ea1bdaa14d42909415a060568dd6acff119c886567d82f6293ab3dc41105c955eeabd9598853b011c14e567992ca259ab3bc46d1c2d50162a89404aceb1784b39c40d03b159c60b3815502de3b429fcc21527f1042e00c810aa60f096418c82189d8f05b40b38ec69b6302346d89306acdf09f47e8566d833258b40ca566b8362455c010814eacd3126c3895575aaea05840bc8fbaaaeb3e540b190daa8931c5caba8714a1af05440b68167260e435ca248f16accf13b428d5663acc63f6ab32c4a9094e44fab31c27d20855986146965f904e1c5ab2ed46709a558fe413963f2cb70a34af6565982de4d7ab2bc70f09361622b2ac4a90eae133a9fbc0cd27ee4a5ab29d61115ed55be3c1956eaca30964b17564f8ae215d4242843509a159362ef85d920e1592e08e811728d5592623384d2ac1711b4b05564788ce545ab21c0cd02fa590ab22c0cd2c87014418d8108ac83156c9c6563f89361632accc5d92b3158f621c963ba526135ab1cc49b0e2958de48c959aac6b53a40475633803a00c410b5631898e02aab17c315043158b6066814eac57124c38a49c7938e135ab14c7cf0649589e091833aac4b1844abc532189664c82aabc03b08ce5844a8b54e7822e04caa63c31b04311c9e2438726a69f047ca63489d86862272932c15324c94c7e0ac934ea62b021498f4ca9810a4c521cdc39b1951530e25294e6a8d30a04a34472f8eaa1cba956c0812559008e1448022943b468c50e50258f5a555a6f4c37f1bd1329613d90248cf319e46524317808a0c5a9c0c35329854d76020938080df01bc9ae535785124d5a9c2c423270913ae21384eaac470fd4a9f489f8cde227aad0c0452b412bce1a28af2ab47011cad154f1896253c2ac9c6752b2554662609518aa271f0ca8954c5868a5312982c15f26094a6e33a929aa6334c6421d55ff877e57fa572c3c115c9588602784429feb0d5c7fa54b98f9652e292bc11b24ad495636f9254ac3f124c389561d88764a4ca8e561b8b9e1632b09c4d32c234a4c21d402384d21e0c023862b04324d9410d81df03c21c5cb0880232b4d584623c95f78cd64a1c36055a7ab4e01faadac117038156ae403858eab4f492c36445a58bb620dc2d2558788220b8aabcc46d08764a4ca53554b88da529aa7cc5410b41535639185a28e4f15042e8871d0e4e566c92785a2a98f046c29895b4a9071f3c31d4b3b96761d02544c04715111a862fb86a1229d510e02895a6a4a700ec92994e2a84f1d8cac345cb8c62172a4bad57912ea537aa0ac423132d50362ef856ea7cf) (q (ReplayFast.packedGroup 6 0x1143c180cd00660794144821901ea4f2a82ac28d24961c5a075c99700764eb40754f6d80765c9c04840eb932e597c07587832eaa39b47b6803b012221fc48c974120a93db6b1f803b27aa3db2135cadd060d03ae3c1802304d20114216847900ce1b0c364807f04d6196432e926303ca13ec8bf870f2e8a127c07557458f065d449259744a7470cbc1634e6ba746033c7355755a80a4b0c1fd9754aecf178c9485755acc20ddc96f86dd0e1d5d469438104ae8b1c3cb5fc49b0b1d3ae62548eb8ac7f00ec048888111fe10ec43f891910fa241c44492632e722494a974997a0d6597c4cb80bf004609f4137803b02da4f0c047860310fe24649b38fdb134659bab07c8130ae9265e05f8996ab130544b07554382de419a966c5e5259952860aa8fb89cd75254a5049979cd6265c868954322425e1cac4818b2255562613792c92f0e44aa964c03b2b12180c21d88ff123654bca8e85cf0e9a58fa4cbc3a900764b2486590d3132e0544ba84997af0e265c86653cb819a10ec30194950e2e4f2c94b49978f0609bc01d84232e8a3d9c0aa89972786023c27d860310fe525448c96bf0b155d163c1826f258650141fd97550c065d1421d5755a5be1c5a964c269008a09bc01d84232cbe1e0c9648151132e4f0c04784fb0c0621f443f87171112241c48c83c7079a0c1c151916f2e825d54083802100fe11e488252c9a592417abaad24b0d921b0423c864729e24412964c03b25925d46047972790fe2464ba052c9807609bc9648783008a05540b78f712e4e5d1647f891b2e83178ca975727819a10ec21c860309f6525438b814d07720422b2fc3a920d9593e23c845c924b5dfc49252c98f0624acb1f86030b9e10ec949952e9cd739cc745826f075239ac964563b8c565cf2b0dd63b087539aeb0d93c31cd6180c495561b8f0609bc0aa816f1cde38fc49588272cb6189ca03933cab13209cb3093a7120a1d3424d84fb2c3658f2aa1c3a920fd4e9e4138714a5930ea473a4e6b8076023c43f89191106464c301826f1cea1e0c38b88071cde39ac2ee964e93471d6cac4492b8f06597a482c8272891203640686f890e7069ca1c43a9817e21cc1d4977890e7241414190cb01660a0c1d48905007624ac949887292570a0c3718ccb2ea23992439d521207d0ea605f83a88fe30d9409943a98166417c1d487f11cda21cc01d809110fa21fc48c866d0e32498c44489072a5e2494a659056924b53c4a98943922de08a410591f913451fc6bb383a9875224141418eed2f163992372d2870fba1f0410e43a9875202fc82f456187ee1d1a285c03b274d0ea6ba0977b120a02cc01d809110fe2464441919310fa221447a88730c0e184c93180d903ce108c040856102da5dd428584a507524dba285c0d903ce1b94a6592c90a151b9601d972703ce142c2558eae8a1700ec43980911106464c43f891902da5dd443e888511ea181c309926308460204b2e83a98dca1bb447184e90a162494495887907521fc443d45618076024443f891910fa241c44488730c265c9c93184230102550c252936f29921b9447185611d15550e86a94cb218d15862b094392a621654aa15741920a0a0cba080bf21955d0605997551232222c141977b04d22414ba093c32e8a532c73290392a5e071ca1c5745aeaa246414189052e895d56bbd804704d209bc1418905007621fc47e94ed011e10ec21c815102aa180c27d93070436042cb6581df1ece40f419d8551029a0fec0a45745999a4352ba0c2830c061bbca8e9740a73b12c4262939c856b0ad4bc64905816639b405f905f120a00ecba2574f82fa4a5a482c0b3120959162c1851c920b02fc4828e6d20be5e24830c1671de92416baa825b04de1b8c219973d0c064f0c48281512ee5241612d826f288600ecb9e8603087623fc48d8905110e00b418d95a3008e0dfc9e194ed02a2055408083172c8a04bcba790611eda0cec1b79404af1b0adc19d578b82ce5e2601d808f278621fc37789192a395e1e5669785a51653b2bc1d4cb1cad5e0627d93feaeff45bc39094f0930f067c4c352e1a58650149709694aefb0444493576bae7a40eab22c25d1cca38fc7379741280a5dacb22577b92e63f4abbcc98120d55dde5169310aeeb177c40b964eaee7014418d973d288600b40f091c102115dc601d84ab284e41aabb7c4ab284d5db61428185021620c2bb5c50f0a2e187c1b987a6aed3180caab576780765c9c83757658ece565ab75c8112dd559461429650aab70d3caad5763a8ce25dc48f8cccaec30a047ed575fa25611a4884575d896a238abadc80f2dd55d661428306aeaf1f3c57d446180ce1182baac2811fa55d4e9ee853308c55d463b1951cae9f1d9ca8e574d8d9a1d4437a574b8c2a182c809569fad3e3332b7dc31b2df5006e016801b02115afe2e7952e92bb5afc4ae5749850640eaba3c48b0ad95beeb7d9442ae8b1d9cb9c574385063992b6dc6152db64642b75c7512dd55d06732973d850a531a9d6c603275959feb3f973cae7f5cd489c573da2425cee2349104ae7312acb2e57378d9a1d4c37c57358d9a1d4c37b533fac82053a751cea308ce3a7a3f5c7eb267d5386a7084d28c5f18bc3e58218ae671b2436385f70c8525d643f88fd12e95cc6036845cae5f05bc451572d83425a8a451c80f11455cae2a881850b19) (ReplayFast.packedGroup 6 0x14548f641a983524d448b39438b05b180c9d3582b8aa205fc2c54941acb205bca0d89410002221ca4356c18ab65b02c14d3db08e6019ca2e93488adf059c901929c85ab069c2e885410ade24e44a09193111222c448e80a303b20b54acd58278c06558231ed56127ce1c342c745f9809247dc22187cd0bf218f2c12c4c50f261d12c11c6dd0926019c58c97f509da1172c10c557011649862169260b03f0a5c662581d8ebe222448b95cab0372294444899cb03322248c249099116242448c9818802b005403891a508896066bbf951cb02f1d9cae5581583621722c09c0872c424bc697897f2b023177c3b595cb123224ec93f9336ae5f09ecaee888511064a548c9934309165cbac07c4fb2cb14d269ed9349163160363af84a909a9602e0c095c6ac630184b185809846a17fc3335335833e50e237dc093110a220c94a9193266a1beac03c0b301d5601608795952ac5600e1af87c10fb960061ae8a22afff0c3ca4c824aaffb086438b9014aff70d0c06f8312aff31ab48d156df8be65b7aaa7c4e10e25313e28e80cd0262022c8d98047263a313c07e812f06765b140ef821d00661f349114c4f8a3a03348d993b32d16146c277954e980b18dc9e64bdb989e31344278c3a87372f6c1cd8c0517ee0e0c5fc4c05872a0e2460243a187422feabfbd7f72ff2346442a8d5caff3214c4358d26afef219c432884d1a394aa6028831b043d36a66f88d9102be36a288ec5d30bae447288fd2a9223d0e861c483a1180d180636d8600afeb50749ed57f3885652b2bf8d47d09ad5fbebf78e1d02ce3d02bf7c16b02de367a3f6c7ed06d516ce2d985a909415fb631b805504355fae0b1808eae3f1784b8f57e989ea047c06b4287809a0a1abf3c7c30fb95f961fb83f110095f8e3b18039050251a4243965cafc301b4261845ea5f3022426492f922ad5f7e144825d0c560862beec7dd0d815f6e36c94acafb302cc13257d78bba15d2beac4cb01815f4e04e80c0afa301848ab57cf890a572aa79c03b278602440a894f2a77b05040ca493d8bbe00fc9de8505090a24f2be6c46726315efe02e97bea9f71294a7d57cb84c618eabe4d45f1c195f1e8b594dea9cb2464a728916ae7300f4b9c57c5927612ac04185df02b2151cae5848d0dce15c2be1c9172b19514ea29887ca51b00dc9464c1b98360e3460257c1852e026abdfc0c5263d5cc608183570211570603684c3085a0224b98845f23e61974ae057bd8c4e4e62bddc281295645968b29734af730cc419a841aad4f01b4261842d01125cc4ad996a6ad370564b4d57b782aa3d72bdac1551f155e36254978caf6705b481b57b190fa53b2bd7c8ab03ad5b0606683732d815dee0b8977aadd70a0cb7557ad8bbe384abd5cca10b1d5ea62fe8664af4f1f3c3d357a58806481abb4c74d2ed156b6409840d10dd19a633495ad0c8a086abd1c1551f315e86248858eaf3f0974318973cac770974b1d579d8c1a09fcb9a9295123e529abcdc811074d5e6627d9620af2f06c405556558bbe59549bc5795904e265abc9c5df2b395e464038574acaf180cb2b578f86d2053abc6c5e30eb613521d5c80707555e2e06696c0a4f3204493c5789901e5d32bc2c34f04915dee40b8574aef34e949d3577590fe4a7478f5729ae525662bb9c5e309a94beea8b890b25f55d56232860323ed1936235864caea311acab2574594ce07b453c5741ab3243a2b9dd03704fa3f32b9cc30d03f158969799734a20f58948938469220d5896233846d2235546e0209624a323546c8c85293a5265b32b95c0b91b855c9eb668e169c4712a42538e229f23055c6f9415b82b63e42a50c16f2941480608b93a09da348040b081791da1265e01d887f11fa023c21d843902a2265ab70c16702de05b478b567f8dba20fab37d7852985435e0b790d6acc707b4345897aacc31d34b2e55d183da404aac4c8272e5554be2d88536903f207cae854c983da25eaa27cc15187e212c62054498bc6432a9e5d4e901213db6b3f846d2e7535160b7816d1d1934fe18d8f6c994f19e46a28d3f0cfe329a7b6c0511ed94b263d28640a4f310341d35105a89e053278dc16702da3c6a127c259049e0cea4cec19f133a55fa7b6c43b0872180c27d96e09e5f0ec40a740eb81d641aa779c06708ee49e24d1c43b0872265e30184fb289103ae05f80ea92570ce4198813281d703ac736892b132e4e1483349979e5e5e1c77b492b9cda597c779892b1eda417a495c023132e24acb3790ca925709bc882892a932f008c3c1910504de265c9b3966313464a72779d65f004639b407592c91eda3bca964d2c904de1e0c4cb8ef2a7471294a6452c99dda09f476b49a390fe24644d151058c06059c9e1505586624e8a4cbd6612b124b22135c7172cd256242c640eba0d602fcb2f8e6d132e00ec07593ad2796415413480450f0600ec046809124c621f427d8889120e54bc882916f29e20a8c32386c30d8201ecba88195019a041cb03828904d655baa97c03b012221fc48c963f159a44229e5d05504d21e0c14687170076024443e8889120e3db4882916f29e20a8c323830715ba1b0282ac269008a1e0c01d842d08f2019c36186c900fe196432e8091110223fc82a93cb2a5e417a9e5c08b279554be01d809110fe2464a979739011a36c40ca8be105f221ac60953cb84d2))) (q (ReplayFast.packedGroup 6 0x307660e8c290aca307a311c6231f26056486c4ca786ae096c192462382e2055c7db44578cda25f41ab82ff060a115c19387cf00f6328a22bc2ff060a115c311832100f603e433688d9194619e42fb84430c75188e18282ff0c4601ec33c462388ae0bfc17c830506ae329c07c8cb90c460bbc336953f066a58a4c508664997319b45e1821b26ce1912653c32724721f3c38b46799976329c33c867d0d2a32e2c52ca2d0cc9628633086d90982358c3a35629a3ea0cd4a9f549d8e2659a4a4e4d8987ea32da611cc230cfa1a545e94c23979619fc6114d698b1e17c26b3c4f9100a1e9a6b1c3f72e2934de427885b1acd32f61f982372e2932ee65386791ad21a0465e4cb7a20a06e265ac3f5149e270261acc2717ae1a046254c338c0630d46194a5b996a296c6c481651b35296e0ae8a5a996b05cc7684cb397961a2c613479d996634da22bc0e306ae0c943ce83232c0e58a43368cb505fe115a659ccb30ce61a343448cba996732cc33e8681196d32ce65986951ac5115ec508667085a0c14651845722fa08bac51c1551ea932d61ab832301ea03b407c8ae52c0e58a42cd8cb5045608e4c50c305178561e62ee90cca2a3312c33a8bd6a20b44140a34d65989230241c88be6847308d411c4cb585fe0c1424c870f05f2026c6198c35159e29e45ac8391158130d6345868314ad30ce52c8b690d0e2d525e1ccb522a23594c3c8d628b3b15ac2b48b16847308e4117459b87e254fa2cbc5970b3630cc2ce8c408b37166c2cc8c348b2f2eec5dc85971785627e5f28bed0aca2f8a91ed3f92c5108be07c923c845708bc11547ed91ce1fb2460c8e911815e662329798b13b11ac4c2890b2a61626e0cf89a72f5d626639e82c0b12f1b8425054d5834e150425585df111624644a280a329aa572aa0dc16b28351b9e37392d8ac4b5894666551d80ba11ac53b87572a3962568b593d8a75300ec9d493d8b1272ceca5858918fb2468c3df870eaf8b12ac0cf931f013e004c4458889122e5f12c47c1a7285d623625588fb11fe2224483891b287254c42cc84d0a5f71d5c97d588b88d643262629605122e1db44c24a37a06e432c51b90c907523742864c46b08da42f251bd0c3219251bc6f94209841228da115c22b006562262c0851ca9ff1414a7f58878eee139273dd4cb1cf557ce25487572b952f7e9998bdf0f4e1f4410f546f88ce0ea28c6c089099246328b2c5df28de51da4a7d165012507eeaf9894f1c8d04768eb840303760704960811d029907ce2c283c7105d001e0fd800703e539367df81a71c9962162fd81e4b10734241c08d1aa81f16c4a0758818f361e84321587f8f4a1e7428d587d822e61ee2db81bcb0f319ec65b5877885a61da6b0c1a7033e3ef265ad8791ac232d43388cb89ac31a2c33f8d60b0f31a4433b8683196561de25c84a08a771aac1184459a3e600cc22c81250a7561d634695d094c3061c53053f3885650fc9f954458aae5224a0181b330165112914c4ab30362b32492d41527864c5c43f8925245161ce2e79871a87251f49d1522992324e8a37fc81b0dfe2084914586f8db213149ca4ae9896a05bc574586d80a65074222586b82aa61aabe1c001284d5436a8697c2b0d7269c43e9546a40706840aa92032a8d4e3e248938eb0d30174c32551d92165472c33d6252b19615ea7591cf893658128abc5e5156712ec2724a9b8c2a5eea492c87d120e2224c2b8924857b0af48ab4a7b8ab615649914a61852e2aca52ac2250596473a51bc35515c10b3e51b8a6114760b3c52a4a6185b20b2c54d4a3794f628dc1698a609adf0e0c1ce83951a0135ae6908d6b1ade348ac32caf728fa4f62c14c0493051618e9ec947d2b31612e024847300ce01fa6f4c16f02ce3c5a652cde9194934864198d20b0632144c184fc984f63f22b58c76b2d615ace3b596b28e5f12dc39746018c461802bfdc0b1309550860669420ad731ef4bfd47ed87d21fb29fec55327f9018e03196b8b0c31f0cb33556f851255ba650c123194104ee265813a8b8f13142e355058c265412a00c08b28014e3e215938e8e6312cc39854a98ff61282a19c0cd2842313a574d43315d221f4a54585f89f62502c2ec9192b156076252981d16dd616e4449334b0b303340bd855703360522a84c4b501062224471800f27b1519e3a994669ef73dec0598e42a08353f4442887f09f64a5448c9508994b3294820585790fa220448388ff29e219bc21d563f88ce58fa9b7c03b08ce4dbac2ac63127b54b1623f92c4b0372464c0d8916b0a711b4949960ab0a3010423687710c22586ac27c19f17755ef630d97bc8c03078432f8600b09b1d6c157584b815e0992c24c1510ae9467e3ac82ab233d611e3b7967ab08b1e943ce851eb08711ec90b584188ea485aa17c4b7285d60fe383940a994316c4650583d8956509c00094b4b0770cdc15f5839a50e0402ae6c275269533a613a8dc287930f2410d4ce18e7a100441f4cd799c25734674811919ad60de176822cb06b35bc6b58d719ade35c2690d8351ad635bc6905835909a21544238d249ae321846b84d6f90ce21446b74d21909a21146904d6f90ba35bac19c8491a3160c6422884f1a354d6e84590a30a0a3c1a6e4d82f1b9110f601d935b087960be30586111b9557366748cd70cfa33aa9f2d5cd014147b60b593e4a2cf) (q (ReplayFast.packedGroup 6 0x1afc2cd80f9088e0dfc3f6816f00ea107c1fa8a4f2f4626043058ceb0d2a32422ffc66d1946138c2ff47f7afb203023f6cbeb17ce2f745e2868d0f5a0d3c3eb91fd13161fb45f7459b8d7e023403d81e502ea0efc1ab87f728aa03e418d8bd90d1a2f34140859b0f492f6604682ff0f492f3604683bf0d1a1e942098305045641fa2cdc3bd08260c1411590130b365c523fbc07502ea0d5c0b787f704f60a045e6831b1fa92f360468079205a104c182822b19465fba4b9c98d0fad1fde03a81e520e91afe3e283570fb9187e1329092893f352c6174255b13e127c12a8ce6893f15ac2b48cdc859f127c16785690aca2f3224fccaf1962159c5ec4489af165b049c642cf995a2f3a12ac56719bd08e6167902a8467127cadc422f893a125c019422b8d92457435f407586ae08bca2a8175063e1f74115854b00ea01e42f784812a8108ae0ba83c1264a0efc2c7407780f61b1203ac357091208bc0ba83bf078201d403b85e504ce13ccbd5407786ae05d41e083bf045e4c9403a83bd2f4201dc2f785b1083e0fcc65d407786ae05d41e083bf045e4c9465e80752bd6600418d80f904560eb4a02831f12fa1fdc1de8cd72a665e84b5f81e5082602cc2f79715263a078c2d38239046620143a587a70f124ff45e184830c3d01d6117932502ea0efc1e0807507ee01dc2f292c10b1d01de0ba83ad00ea0fdc1df8357083e02cc882928704aa4c746b183bd19ae0f0499295332f4201dc03d83050b361174651861fa026377430f8f6d21d5187e30f80eb02aa3e7203ac17506ae25cc03a4cd78086331265dc077198a4e5a4b9c31f026517fe20f8793066a09b4651407582ea0f041df822f264a32f4a9997a12d7e173c0f283bd075a0d5c0948cbb086201d419480f9280a52343ee822b03c60fcc20984a10a9601cc2ff47a5ae4a47622ffc431006617fc231874b0f162f0c8098ddd0f4a1194875897319ad1e9687590130f4a335e7e1920322891e967e4861519ad078e2189715263a078c019422b84565c54209826c80eb1e8421887a5008e560c03a8cbd893a163a65dd30f1acd1646128859a845f05d41df83c1264a164203ac04700ea4ed20f2c175077a0efc0f29325120907960ba83bf077a32ec11781e49977010c04d422f82ea0f041d683bf077a49d4b1c814b07ea5c520f2c22f02ea0f041de92751ac64d9c1ab962b2c72556c38b830503ca4e5c1f9971483cb01ec039807907820ef438b911d241e447c1df83570f021c544be86db0d1a07945118cba845f0d5c0ba83c1077a58acb1c92751ac64d9caad87172a7e25f48fd830500f201ec3ce8cbd272e1ddcbd4871483cb0c6c0f2822eaab70fd4b1385c3037954feb15871706ae1e0c3c0841f07ea0fcc9cbc0c100e602aa9b3c17507820ef438b84e30be14c961ab80fd026549d60ba83bd07821c5c182833506ae107a8fdd1fb02b23ec291ec5051f5948ee2828ecea41f127c38a5151a476366288fc4990e294476b1596390b9130be6248c2f0aca30da7c9c3e724e9091e4fb824700653e467c89151188d3e466218bd10ce22f4a621c67f0d16310a768c48f2b913b3661687af18792fb65f68bef108a2faa6a9c7af0f6a31426a7d20f19670d3c112824a94ab0d3c52a44578596115a61ac85b1092314a610c29b01351a363468c209847308c61a468d99661a349cb4cb3988e1a545e84c21996630820bac1750839352e6a585670ad2353a6a5cd4b0ad6354a6d4c1e10f4d3596865817702ca3b32656ccad0ad632c262ad0cf0bae432a622c3f50379307e88e911e94b7213c62a48d9987a30fc4228c408b5b02cc6c198071d31166e0ef821a8b17125c2c542f782b2390a0bac07b05ed056e52d859b1da205d40ad459b94b636a2244c0ed02650bde071830505ed115e112955a86470894bc2834f0f5e484217bc4570b36236424487cb0f8a1f3c2d6832301f203d42238c1f280a31146b282f905fe1b2417b90129acb32e465ac2690d91329e15990ca988b0be4a464c1f89121f3c46c85ad064603e422380f50f8a1f2c22b859b05fe0be4364901305ee188cb118a4e85ef1c5c30f8be9188a2f9c6b282f718912fa660f8bed17c62fa43768bda983f07ac5ea8bcd0dde2f6e21a90fe8c3f2f2c61081eb17c1095e12b86c88b5b1224190945489130be422b8357064e166c5ed940516ce0c9405c88d901da02cc6c4861f1972329c94f825b209e32d454484a303be078405f8d6305de307c7b68db5261e16b4ad987470dc212222d6d3250b5a17ba6dac46108ba13043224cb586ae0c9419380ed16ce32d230fc3570fba096c07686c90c3e4c3c03980bf27f2123c91195eb0b16163c3f985cd0bdd329e1ab83270b362f6ca028b67064a115c9df8023194e32e665c8f911b6932e60aa816d1f25329e1ab832500460c9c94f904f06ae0c9419380ed16ce008c6538cb580e602fc65c93f8994f4efc1448a8926da4d9405f95b31eda307ec038ddc97b70d5c19380ed01f22d9c19284570b362364b11953f07ee329c05c9287196a307c5ed828900e602fc2f88c29209e32e491e8717292a4db441685c90f46099c65dc59720f132e62168f6d13d130a631586c8983f10ac223807327f12f6e417859b16ce54fc1ab8327017232d494383f717b602fc2f84bdb97b6307c42f88471881307e6288865187d) (ReplayFast.packedGroup 6 0x4b9c9ca4cf381723c1a678c333065e0702677c0e10621334e1bf91d1073533466778cd3108a3342677c851109633ba66accf319aa217467855b98a9a127424897bca87f50fcc3755ab830e571aab8c35306b60872aadc26f2cb955469e08712aa834f04149911eaa7f0a4c95453c1903a208c911490189161bd244cc541101e4f022b9c0c50a8e14149bc88fb120245a444c91930ae50a2e0c0828b27cd4eb601d88272bda1c3c13793ac8b7716ecab8551f844a0b4cbc2550f84521ca4105549f87ea0702a4ec22505a20922a34c6d90eee62422fac7b30fce17d43cc51db8956027ca3e8acc9237240447f91931236476c2b64a9588da2a52a2ac93b091a527c2b8428f851e026a9fec5411a9948962ab8148966b17442a08b34a39f131447d91cf24492d4e27d8b528e9f1b343a7496784f645d44b389711112221c8c280012ae54fce43f96f0a7cb05fc2a892c3284207029dac5a3054620cc3a3538d80ce11e403f52fb88d64bea9b3c551019a50b29b1c27521094c962e79866a63b37bc9dd8ff0a5df50e4a3e8a64a4eb12ec250522d8786106a912c46711f623fca75891b0b9e4e8a901c0cf2405483e2978462a40701440c5831b0a1e04228f4c4bb0aa61282629d1e918a6215c61e51e990a221a462051d989364f44a034fc980763f22038c0710cc2117a8e5c7770e8d454628a92690c061894882c6fd261e56aa2bec4c90af93f26b02950e9f730aac3b5896712e24a544b288cd123e1cbc17188572b1937fe1208007067e0b9208ac11502652d6e23f8b5a8afb160c2be858725dd37f636c87792cb515de28985769bcf4f342fb93488e9f1d3ca344d67afea144458c4d53903a1e9a6a6c0832eb9352e1f1917319d534de1af97e69a670fdc9604c5fafb659fc2d94baf98be0e945d74d2d86360144b714d2b8f5e139c4b44ced87fe5af2675c7b707320c3a674c7c325d9338e1e691fe99bf02640cc4cdd8f8a582265fc7c506b20ca265ec7ad0fad0496092951e9977255446a4cb1822204b244dc11109ce037c295889b025932be3e191ca995b1eec0f69551049503ee27680fa993b12a43ad95ca99234efc31b93712902161c8ee4c4989f6609a618c103020e0c6c0ca4c2f897211dc2724c1d8b02146a5fac46501d5245636684b712292fbe69098351a512fb6301973497d719d4ae84a7780ba29da5f4cc9d197e212c42e88631ab92f8e15584b727c92f2e02e98188d1b19f45aa45fba5e6542a2dcc5bf0806048c42087a30a7916461f5810f23e1104e31993f2846b16e4960422f887e147210ac21517ae309c3498c4c842b08545e5868f17a9085634a8691184905d6813827b1ba501ce0ba83572d0e01ca07cc42f0856163429140ed842a081c3e793f9046608bc11c407590b62fd2039c357046a01d40398305083e0cd4c42407386ae05d41d6807523d203b411a80f907820c148fe87cf01c601cc1178233006608e64029222846b0d5c03a91e901da03e47fa8079250e1f3c0ba83bd078208e4209859100f61b1cb8a931d046a08cc221871317c516460ba835700ea47a407683c1077a1f3c03c8ff501f208e403d84130f9e5c540328a4f0d1a17dc2fd823a8473107c1f9823900e60cd42c8988500652f9e3d28dd697c75ccc2104be182de48925eed3630c852f6e3c8862b0f1d2f6621587130c852f36b5f95ec978b354c3d58c30949f0fcc177841e93030fcc178841e8fdb0c148fe479d869e1a543eb46bf87ca0daa346c4430c811646af585908bff37642cdd02d04e63f522c8c42b08625274321449face24542244c7fd231501d6992807484ab011c2c8422b82b2613a0f2c15902d63b2203ac175077a0efca2a80f9013601d2052c22b183901d62cd807b28aa05d418d80ed014a01d40f283bd077e0eb41e0835700f2095424f92870d1a12247128ca3060a17fa244c49f00f21afc2098305194612248fd880f18911afe2ff8de72026203c13a8cec84ab515407c8175063601e42cd807b088e029403a81e5077a0efc1e082551b7a37fc6fe87ed0d1b1e742f8425583ca02940ba9455063601ec03c859b1b921afc12a879d0d1909561de83bf0782095437985e11a6610d46a646bf83ca05d4a2a831b014a372403d80790b360ef41df83c11b961afc3ce87ed84aa07ac167479d89c648b235fc07900f60794346c7f7060a48b22cdc0a500ea37640ba945501f20ef41df809a8ad333a48ec422b845615ac2b38d32845734b42b48d2a814b0d5c052813283c705bc0b38f20814b166c35f807b00ea07940ba83bd077e0eb41e0835701f203b418d844700f2078c05286c9060a08aa052c4470d1a5284527978b1b120294117917d0f3a05bc8a0468d97c22f9c5f1868d17b508ae04686c923fa43b43fb84e304aa107c1fa8bed02aa293c7dc41e380f603e42238175063603b42cd86bf011a01d40f283bd077e0eb41e0835703c6104c182822b1946404c24491fb17c22fa45f34489816644120f1c07b01f2111c0ba831b01da166c35f807503ca0ef41df83ad07820dfc1ab87ed02de260424481e3178a1b220f1c31f011a0efc1d680c10fee02240f197a2978b47f4271841f07ea293cbd18bc50c2a5eda5e2cceb1a6e338a244c175063e03b407c808d077e0eb41ab91fb0116078e527848907ea078a4c0c35702ea0eb41df83bd00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc3eb898d11a2280c5d887fd171d071e0e3878b03962dfa03ac2cf1362071c3c58b7f00ea2f14114822517a526c63bd89b313622e5c5e08b8c936731745e08c8e93631eb43eb898b239a1ff45dc9703176d1ff65d7943d17822e7a3bdcbbd18ca3234a1e8b94859f041439d82cf0ef62f0463f477b844e25646a88bc517510b3e1678bcf1f5a054c79b473b98722eaa26dc73b0e6a1cf40a585c50b1a48c497c8c1f03f62882115c735046a48c49938e10814b0c143c7808707ee107c1ad917b014a08d4918802500fd0296182879307ee107c1af835b0f1e1cdc362873b0e6a021c8bd845b09b6125c69987fd0aa6155ca569323015a01fc01081010a3a419c052877b04561e867cb8fa308ce3e9a3bdcea31d25136e39d85c524622584215988083cb07b451281c3138507464eb89df03da27da07cc3f7060a107c1ad917b01f213840f281d11a665bdc918829d804a007403f41d1860a0fdc8bd841f06b603e427081e5066602c40e887fd107e1ddc14e830507ee1064a9c83c322f602c420f833306b60d7c07c84e103ca07443fe883f0e6e1dec271854b075e534405a807f0042040424f8c231f623aac895822b8bc208aa0e8c1d1093252ea0e8c4e309b6171493a842f03a1079600f801700fd0746c3b853881f30fdc182841f066202c406080f92dee0b04b1840f98e7a5f42058d53907860ebc1fb8305083e0ccc93980b101f232dca4f802f0b7a48c207cc0b10e7a0fdc182841f24e60d6c19e8333015245eca9c83c507860ebc20c80f9108216f42db85bf2cd6074439e873724621634017801d085604040f289f913ae27bc4d589dd178e277c33f811107ca2ff20f2c49f052e5fec0f28f2102a63e620e8c3f7060a54e41e1917b083e0ccc05880f9108216dc2de927306be48c44e48a0103a22d0a3c5cc4b17ae311c5e38c010b831eec0f697fe81f31cec39a883b25c606f2058c3f7060a107c939835f06b60cc4199917b2a720f141e183af08325bdc41f8fe90b82164c2de85bf0f361e843fd802f003a2e246c4814d0202163407c80b1157627245008b75165e2c8406d87b70b3a5df2058c37f190202c43848297093e277c4fb8c43299102c6215878f0f162e74058866d0c86127c0f3897b13bd02a65c089b107ee0c1420f927306b60cf4199917b2a720f141e183af06fe10645c387fb136607040de80a925c526ce18283f71362107c93983310f421ff43fd8b8917020d6c19e917b2a720f0c1d7837f083220ec2e08a4115a226cc5538b9113c12e1e420883f0b7a16dc5c389b324612e1e5c38bf703a233fa5c3c7370f622e1c06d81d10622326468788d10cfe2634a624b8187ee0c144d8841f06be45eca9c83c3075e2e946078b81108216dc0e88d10970354e41fb83051362107c1af83af15aa49cc3fe92310b831fec3fe83f7060a107c93996f70b8212824d8d53907860ebc4d88b81171631bc0e18c0e97170c145094b8381b62daa5c0d539075e0c141fb917b13622e94509c35f23f926c61fb830522f62e0441f873719c22104a9c83c507860ebc1bf8419083e0cf41ad89b11706138c91f8b8b1736070c5094b839706340442d8cfe97072e0c5c3cc1110b6301a5c1c7b101b60c444678b831936316464982290b212e0e3d880db0622233c5c88c6d19ea08942c849b193662e0c4d88b9b170e2e8a5cdc7350b652e06a9c83af060a0fdc20c8b81068a0d445cd4b818ff61ff43d0953907860ebc1bf830507ee10645c084e3083e48fc198835b17122e2c5d989b30be217bc62f883b0f1d2ece0e18c6118b231b45c8c7b101b619fc6344b8b97ee2e0c6058bb31792089c33f87b10fae25ec4c581ed0b2230245f887090e7a1e3a5c0d53907860ebc5c08b871706072c5d94b8783a2071c5c84b81aa720ebc1e18c0718d6070c5d14b7f96fe2e1c5c58b8103da0e344bd4bc7844e08a45e34c57821e56525d7cc57175e50f25e2c10f038656545e2956299032974633c85b14992e7e5cf8c66987332040e18c38973b1e3c3c584e10d892e2639b94bd24c219aa4acc2272536257caca810f02262e7494d895713162564468867503da1eec187838b298a2e22a1ec7b101b631a690294c4978319d494d895912ae23444c58bc1197a31a25e0c7bb03da0c3c1c594c517812ff6a1e94c4973f2ff40e18b9e88330d4c1de8418ae6b13743578482846f1d0411b8746ae6718dc3884d9182d605c46c855e5807209f4048471db012199c21880328e37150425580830bbe5354a7b871d0e36028caf285a2ae4b12acc0d84d4ae2b0f84112834727dd3ea636c87750e81311608b8c448a1f143c7d4534b84e6374a3d2c2ab20a515a63d2856899ab01242214cd199a233522fdc5dd0bf64d2ab78d223261e4632b71d5b923192fd63c3866d22ae02dc5fa56bd82da40eab43c2930e2d59fe01d9572979b209c5e6567185265de28ecd1d92d7d2f36af691d9179954fe18d801b2a7d58a640e882326e218dc2888da92a7d4f2e25593caa9d335546ab885d1a2d5176a7493ba893b2c64286851327b6019c2398049093a153ca2e87a6a51755cc945950aac47012423f957708861874316850d261e207c2c656098eea52caa14c50d261e50a223ac781097211d42724d5f84e659726aec91904de265a68ecd5d1abe217468e55c98ef252ca8e8d30f0a1a) (ReplayFast.packedGroup 6 0xd4465e4c1d8f9230727d3cb7910962dd27ccce0b10ba212c7f48b789dbf2be457a884510b62bf47f48ae68f4b399c3d290269b5b38446d68a5c9c23295c1ad8af09c1721744318b429bd3272442e89b69b5b216452c4d978e6e198a6c8c431085a2bb41188a449aa310c42168b4d0462294229ac5af0a6934365b08683169931866308d0d16d13526337867514ad351e3f992229a872bd43388aea99d70cfc6754d158932123c5b9835b13021d2a346cd150d1a2c1268ac6731a2934f657f8673163534d6270848298cf13842718d3514ba319c52c4d358cfe1a0458740ed875a03b2699cb0f162221145894ad195a22a2a680cd0114b934c6218842b00620074a6d8d2f8f82190268ac671161d344664f82169a1f2da45af8d0d8cfe295a682ca9d154221645514cf999f22d8a680ca4510ba296267ccb6110ba2bb267acadb161e21745884c8f991e2dc45b4885115e133b652b81ed1571336e24c849706be5f9420d4cbb991a2db45b4885d15e132b664d8b43168e216459f4cab940a27f442c8a009937326c5b6886516e9326e42f885b16d132665818b1110be2c2a647cc8f10aa219c5bc4c93992621544308b7c99272dc44258b6c991f2bf44268af4991b323457c885915e93236433886116e932064338b4298ff069c9e941cbae1247240e5935098f3125c24795eb0b9931be9b5865298db27e422689ee98d71d7cb2e4c699112241cbbf4c6580ba4ea2630c6770cf6296262fc4e115b531763e5821c98b7502456f4c598b0603dc28e4c4b96a229443488b549887310c1c183871501310e536839115f130e661c8a6d07122aa261cc3830702299a61bcc2b14d20e8c56b4c2b87120e345404c238bbe5c9260dc2d914d930463af964883e300440f8492588ce12c401d8081124a537a607c499051a5542605c7d10a413026216842b090515ce0ae857297fb10c4217881e8ae700fc2b94bf18f8e18ea1c9c9e515860e4c57c4be3898e02242aa9896842304bc0374203840608440194bd38666499a5e4c0672c9d2f1e6d68d9702be382a5e2c7670eb642ea5e0cc1b07020e646084bbd811615449984bb9aa9e120a5dbc6d9097a472a5d9c5dd2c1d2ec65d293d6975f00bca1644ad895a01740d3809f27c64b925d5c1052e1e04025d4c62b1c2d2e9e64f94da974b0354acf4ba387422f924d9c9b302da05c40b48d9a973f08dc8fa87409737132c2f34b998aa6567a5cbc5552b3d2e569e18e16972350fc2224b8f8eaa09ec5f182ab000246725c6d89525392e2693f893b0bba203cba39342970f497cb064b818fe61efc4154b7f81be02a25b9c35b060247f252ac68b14a92b46551885d1541280eb49802d026127761ab8216936737a46c88df093630d4490c87fc935f155c263981492b3429c0598eaa925310fc3e694312e691ff63d787d68e770d343d6868b0fad0bae1f982eb083d074e1af81d30fb91aae3db81e9061e52642d44655877e4832294c30f197645320e9c7c50f82341469e81d306ca14a468a86ab19560d040f691ab0cda1cec3518d43044e260467c87fd01b204cc32a88b729b91ff61a08cac8e77351c3558cab0f521f1468287c11a7a074c1b285291a2a46ac33681ed0682293c67c82d3044a092445b88b90caa234409980d9062514a63e08d3d0f8a34143df8d49067e14a467581ed0d5632aa294c1d323561efc6a4852919561ae44308d468a53233c4ab852918f2074c8d587bf1a921f14682833f0f8234f43cf81ed10c2351c3518d432b26089c2258d4b2a7a044c69846ab80f2074a294c1d3235619b43e28d05067e0d943e08d3d29ce03642948079195514a639d8cac83a71f1468287c31a5e2e9c06f87bf1a921ea43cf86ab1a2a530446788d7239a24a40e981c91a6a31e43fe8d3109ce044429495530b26157c2f547fd824654ba355c7c51a0a2e9c3e18d2f01be1f0469e87bf1a921ea41af91bf0ffa02a446a887912aa267c355895918f20fd4b0683c3075e30ac686856b0fd220643768d4705f6107a4acc959078654e2355c66d0f8234f43e28d050f7e35243d48cdb0de607bc30c85f31a861a8c35597fc92b32e9c0e18c2a8ffb0dfc1c68d0d07e2106a3ddc58524411e2e05382be84130f2c1044655821a045c32a91f08ef7138c3c7473b844608946768cf88cab0fac63c45a985962dca26dc3470be6089c0f687bb061e233c46a895712aa22f494d86550c320924a4e86cd095e0b5c98d96790df10b3e1138681049508ae2a5858c83cb548c04940f9889a02c619689350a5901a603480aa81530d0c5b540a581c203744d74097a2e62daa03ac0b1060a0fdc8bd9539078a0f0c1d78419083e0d6c1af80f9010e0a5c148809701761e3c3c9873700ea173c052814b246200bc08085ef0be220ec2c7922309f61f3421586c508ca02a42159047201207440f286151e66054c7d541e5956a079452841c7887234e40208edf1d824cd471440a98e9a135c48c88fd209210e469c80411dc102962d48d3280eb0c14a9c80f9052e0fdc20c83af07860f1405480b10522025c05d87930f1e1cd439e87370e32021c20f835f06b60cf4199917b06fe0294357822b09b6125c69985530aae52b42c9866d08fe01d428e851b01b21ea40e3873b059e1dec4ac8ba9038630da3bdcbcf03862e62167cc7f1782316a0e3c1c70ef6)) (q (ReplayFast.packedGroup 6 0xb3435f88eb11da23141568223045219ac67c42ad91be068c15643e19c1628bc1f18fa7080e32ec24787190e6e1cf467c8ad10452138c1cf8a7f059a1afc46082ae873f0bf404c939686db101c42e8fa7056228bc1f18cbb0692043c1b688df073e1cdc39e8cf904522b421cfc223197610c4216866b19f208a41138ad11a021004c1b436d90ba0ac4517838707c623ac8e942b19f4e382c2038cbb10ba10b42018f9924ce16dc2dc94bd0e321cf456a8b2f19f22b4467b87e9070e08a41cf84071976382c7d385b7080652f467c822906c2045c09a81c106da02744768079118a340416882b0873f27241a4811111ba23a48ea40dd90ba03741cf83e1039e27221f0c151073e382c7d3970910ba0d840e28a2e873f054400e802f073e33a49438108873f054400e802f30710d86201987c81e7100c07940dd81ba266c2b5885d2cf20d845338aba86c305447058fa72e12101c65d839f10ba10c4215842f085a0cfc5b588cf039e37a492b8b2f0a421e6c3e68ce116aa2b441f08dab1a0249141b08cf91eb208a48f8456b82a2217424b858f164215ac77b499b81ba05444308031003a5c3cb3c9287133636546cd86b30d6e1af45a8821d163e2ae452b81ed0ad63b8a6cdc1512e1e59e443097470176366c407856b1b421e0458f574782a25c3cb3c88632e8e17c4581574790c617c4aa0d27510d62c5c3569107886a2cda78bd275193e1ae46cfcb51086a2c7a6cac99b01ba0544b87839f24ea00742168f1728465d1c6ca8f411e32367c40797c10176441a6cac46908da365405d8f289e2f4a1c0a8970f2cf20e7c43184070b3a3c5c7a0954107a9508e215842d2ef9266e06e928702a25c3cb3c839f10c621842039275085610b44cd94231e563c5c7a083d508d25d1caa0977d89be120aaa0d275086210bc85d91df0f822cdc30586111e8655047715747a356073c4dc542382a249d4216859d0ad6058c58f8b252aa65c2457f8ecb08d23b524cdc0dd02a25c3cb3c8861085a266c2ce856b02c62c7c59286a30d6e5c245578b1d15fe3b2c2268b1493370544b878f3681bb266c943815110ba101c93a8cbb1c163e9cb848a6728462c8406e8de92e8e1f3c5aa9779886a33d4baec4dd0be15d1e1ab815115f60ca4ae3849ea84710ac2178c0b8fa2148a533c151092e10ac2178c0a93370e7c0a8885d080e49d424b8431085610bc2168a670abe16342c7970f19763e9c55d9709067e1edc06d8de924ae2cbc290879b0f9a33845aa8ad107c236ac680924506c233e41148f5923e22394467899b12be33ac30a86111032082c3f4871928462b527acc10d026536ae1f0833f03da089467588cf23e204340898a2f080661ea533c39f02a2218c4308031003a10b46d5975d2cf25d1c05283652ef25c24557955325da46ac53387c116821b94351856b02be2c5458d8aad15fe292c58e81ed089a3d62bbccab101c22c5a533c0a5085a554c97691ab0f521f045a0866d0d465de40708a6722115de658d8aad14962c7419f81ed044e5ffabaec85d08562aec070851d164102960528aad01b626eaba3cb1f01c22ae2b3cc42b0a3936ae215851d2cf1364e85d8afd15f221245734161ac1a2bf44298af082bb05841ee8ded02ba36aa0b0cf131d9205846c957458f7e351ab87c497085610bc2c787c30a4121aeb878b6d10d62d1ab87c86110c62cfab24c7c91a8d4b3eb2492ceae13125c017814d24ce05227d3cfa710ba21445be4c0b9816163ab81c7c9085610bc28d56939422038450d5679964a038455f566b8f961fe41dc882aa90710c42159482ac9f10c421587c10d5a18eab06d60d10d621545a54d1180620074688821e9903593c6408b3eac9f21ac4348b68ac9359245a5885116855926434885716f1583e526886914b158365b88857167d558e59b886916a9554e215842d0d6e527626e8482956f026415043c98062007435686b907912abe217842d0a69299e217842d15622afc55b8aab089a14d45574a6394fe299c51c8a790696214443387b124321a2c5418a7d061e52fc46a8a63117a5272aa8c4010e7a60daaa7c431085607a40f58abd16b254be3e786428ea3255c3a8929aaa471f0c28d54d9886210ac3e08642a9a310c4215863b0c861ad4b1954c9892e10ac00e842f005e28142c7885d140233a494387c3247d53065b48b71108a2db2a5dc84f16d1527e42f89f298bb00c400e87c718b9526653a886514fd465e1e09196a87b0974b1954098932123c2b0c3f30ac14f8e1af83f729b220fa9ebc6ed14f14ea600e82f901354d0e540931b94fe216453e52f994ea29345498ab10d562d1a93ac42b2091499e2db91d69b2f10c42168d96a4c329745888b5930ea2af2625cb510de62db2619cc3318950c76218842b00620074210863b063a085a687c431085a0cc41ad86671a1d05d60ba90eca47f04042905231a46248fc5a58845168d48fe427885b16f948c65ba8b7910922d0a8a9c431085a1ce48a95219ae8a07a40f58ab4a3972be4217842d19762bc434e885f108e2bb45738afd089a14d4571514d95b645343598cbaa33b453465d86b31615453635786ad19e9189e313862b003a0094357870900fe0f4c1eb835701ea0ca285dd0bb16fa215c5a350bb90c6212c5a55047a50e2af2705ce0b16ea21a45a34fab80620074315821c997b) (q (ReplayFast.packedGroup 6 0x2d6203bc40700ee2df407c8cbb16ea02c45ac82ed0cda19c46cb8cf885db01dc5be80f9080e2dd41a580b116b21eb417696dd02310bb603b8b7d01f2382c2038b75069602c45ac83df19ea2abc5988cbb09ba1eb47f48a3307c6044c46d8223997610c42168223069219ac6808cf90d7608a43c882ed15a10f7e5ba842f085a1a24812898b132a255c8e681191fd228cca128ad707be14d459843df822656541a3c431085a088c3358cf904521134568852d0b26290a08cccbb0e321cf439b8ad119f208a410540b187be101c07c807716fa32ec1e48cf91c162dd41a58347023234041a48cf508021cf44218fe90b2616bc5198b3107c6113408980b087bf101c07c807716fa32ec1e48cf91c162dd41a58347023234041a48cf50d2a2b4416883e115020934207871907bd103e45f8995116e255c32987970fad0f8616886950696093434a834b116e22fc47389950fae10c421787950f5245848ef8ad687bf1c2417e877a87931a6c6cb43499976089c1128cf922a62b4208cccbb086210b49228cf9023208a4aa88ad082332dd467a8cbb086210b49228cf90d620d2433e842d2bd604621a4cb7519ea32ec218842d248a33e433e86b1139a0d2459187fd132a0f2408cc11916610f2621685af0b72475c5198c5715ad0d263588431085610bc3e691c123be19043848ad703ce083c621897b15790d1e07c8e0b080e32ec215842d2e6903e603b8b7d086210bc21680f9193e1f0434e82e914ba477c5b1886b16da0d1c16e822715ae19ec55792ed07be2cc44e6811127dd03e603b927516b203e44358b6d055a2c8c3dc84351622508c92c866d0d5229749438b63068e0b741138abd0be607b412494910ea222da156c42b003a10bc0178ce90f865f9c1b68359247d03e603b8b7d048e2d8c5ac9275086210bc15686b90d6e2974588843516461f0c8ef80f915ad0ab603b8b7d048e2d8c4be82ad1622496455e8b590062007452e821d17d50ab64be8b5924ea00c400e8465086a2c8c3e1927d043a4982123c6a31b2d043e35b91b681f333a44e68349208e037633a82270702170203bc431085a218c06e8077021e03e44f990bb10d6455467082e916721e6c3ff8b3724fa2b2c52682ad070e0d1c11386750d6e2c0caa085c115620d6407f832707920ca207cc10f01ba01dc93a8627048e0f84aa99153073e2abc200873d19c23fa4421879b0fc61ffc2c992ed24fa103c15883e30ad6292c58e89bb01f22c522b5c43514a22d344e18b2b01f30d1c113811101f1103e5248aff160a26e45808ac5160e0d1c11387b50222139c1ef917687c3091c4309275086210b46498b1f16a2367c55791550f6a2c2c5968b5f24b2139c6a485f314ae4a1c55c81ed19d6233c46a887b12aa202430c424790c2101c218842f085a327c3e0869d25da0ba46498b1f14ae27145af8aaf23be1ed41a38227165a2b4c273811107be0e1c8f8832d119e24d4926852b157211348ce897c821f037403b886124ea043c123862707c2103c649955305d20e7a207c86124ea1264247842d155e3fa4079879b0fc64bb42b5840f0d3a0ba43a2456b891e508caa986a916ad103e38c840f1616292457f8b0516021cdc3da84e72dbe2c1a207cd9f0e6e15ac21a8a9714a22d344e18b2b05a21a04207456b9522292c58e89bb1a7a2c54168840f82225c521f0d275193e49641cf80f30f3649f48d78f1716150e7e5898b5d086a2c92123c863085a42ec4358a930b722c9c5a0886b217629341568347044a0b4433686a30d5a1adc59c8b3716061134ac8895f117e0932087c0dd00ee218c12390bb10d62a4c5108b41149a043c156c2ad166e0ba61cf82e8821f0b44435866d0d6e2c0caa08ce9137e043cb8a42ad8c062934018801d12fa365c10e8ab117d62ce2123c0dd00ee0ab45a080dd00ee189c156824704de0ba41ce955324ea0f8433686a3081e2a5c52883470d564a1c55a440f8f661bcc20784350ad5189e215842f0f860db4a64851a881f2924547840f160d15ae5488a4b163a103e1668347044a07ac2f9949087c3037415680772aa6007401291ab00fd0ba664f86ad1a610ab603b886113fa324c54e8a2b06da2abc58f8b2d02260ab45a887c125da07244e242ad90c249d421a8b0b24b2295c9438347044a2ae40f68d4a848f037403b9275085600c400e842f004a00bcaa982ad299227644f4839f048e10d4a9189ec855b037403b9553004a123c05582ad05d2327c35c84e3248e0c0c04c911f0f250ab61568a6e873f1c24b27436d885610bc2c1952285d3554c93a801d004a138c1b682fd05d10db693a801d004a030404c82e980fe33a49768a710f8210d453c42b1944a10d450d422d886210b45839245149101de42e8407004a123c5008cbb1c163e9c1588a2f00ee2b543ff91d707fa33842d7883f15a202ac5978737022633e4114822d14fe0ab627182fd01320302116c4071f4e0ff43ff8e0b197621745bb837d076e060455d833f1a9607a427192471a0101de158840710ba1fa41c3836d1bd2103c1f08e0b06d2101c7d38cbb086210b4156915508020e7c53f82e924ea0b0c11684e304ca1e443848076873f3e9c7058407197649d424c826f2aa2340416b84e305e60b0c13290850f22189c38a42ad87c2382c51783e3080e32ec218848f085a2b44271839f14fe) (ReplayFast.packedGroup 6 0x285c0e189b6849701dc9438af50f56216c5738119197649d424b87d10f9e2b7c2c7977915d5046603b8cbb01da2bf4215842d059e2b7c1258cf509ba2abc57184e70f361f3c0798aeb142e044c241807715ea32ec0768afd0cda1aec680834f0fae24b44c5859312ae046441e44e795ea33d45578ae31976488c3f184e70cda453435d86a515d6340467c85f3069e34ac4b944e78a6a32ea125c077059e2b7c65d92750496139a167c42b085e03fc2c18c0a849701dc57a8cbb01da2bf493a8431085e10d457583c90f9e1ac467c922323be3404561834f0f3a264445e824b136e03d41ab832903ce0b3a125ccbb0d6234041a4807715ea0d3c336842b300a092c50b81e71dbe1dd4c4043e985d22bac93a836519d22b7c21a87e115b50f7e2b280df1e6d0c3e53a885f14f90b065b8885f169509261fb922681db01dc419824924620f7ca6080ed108a2bd43568845060a1f9416083f115761edc018801d005e107420f837f075e0ec41ad835d14fe026c5008a59042e2724080830f03d2036c43c8ed91b16267c0b7827b10310b064228abb0fca125c218802f085a2b541f48305083a0b041e18a01029a14f452c835b248a34544c0841f16c22a841fa8729145e04dc7bc453d97a60e343db842d06821bcc55082250a7a107c1fa8a2f1f2623ac46988df038633bc08989c91642495c597453d865e0d744e480db16d6233c2c8853d23e11bce1a0838d07e6454c4c08b6106ba089c4e480db16d6233c47391f11f2614f60888a2f165e16c40de42c1908a2b541828bd315760e341f487b70fca10bc2168a7f0de62a841f9915313022d84198833d06b60d7418782c114b227244678719044e268441c91f10b26044429e8b2e8de7211453f8ad5060a2aec1c683e90f6e1f9424b8431005e10b48ea88eb11d2234c4d2830f083e0fd4517814f0dca491468a8b610e5220e40d08f788dcb29fc55d8031003a296410b86b9859649ea187c33d06b60c3c0f48a588d5b092403b80ed108a2bd441983df29821ab41a9884514020c1420f8bd307ea01cc51781c31391103e1a983f1075a106a076c24910660f7ca60807715f2103c07686ad877e5552076c24910660f7ca60923101da137435684971ad103b63568b2300ee2be42078353049220cc1ef94c124ea10c4215802b004a00bc699843516b21f3c33d841f083603b45ee46ad849201dc57c883307be5304182883300ee2be420787d10cf60d4c20f467b8932125c1f882388c4f10ac21788f8881f09245ba807715f220cc1ef94c1086210b455e8345081e0d6c9228b630c4e19b435886bb16b234cc812898b12ae543c1758aa28c4f092441983df298210b491892750a6a19ea207c24910660f7ca60923124ea103c29a8d3309cf10b42734535885610b4a4e440f94ba09245ba8abd0f620d1403b8af910660f7ca6092310cda103c5ac81ed0a6a1a9426e8b630be6537445b88b912ae254ca87929b0c322a8c38c86e305e21e3a29aca5d16b207b45ba87b1068a34cc362902522a626444c68aa3117a234452a830f0c4e2a02207c40f1646092403b8af910660f7ca609231093210ac00e842f091e00bc216869b0d5e1f345b18d330a42146c2c1810106ba495c4c08b3115461d2c29a46a3866a0cc4182841e881f09245ba883307be53049189275085610b420786a32e6a1a6c33d46a3886210b49228a5d157a00c400e8b59043a10d434581ed16221a94809440f849220cc1ef94c1246249d4215842d081e1a8c5ac843516221aeca4e46a3849220cc1ef94c1246249d4215842d2e6a1ac433dcd3309cf138c7b6440f96c62af4124883307be5304918842b085a297420797351a6609245ba87b10f3a26344688991117a089c33f834500ee2be4167921303d20b2454084e70622189e1bf953889cf01dc57c80e12bc62812207cb6314ba2dd433f8abd0f620d145ac81ed242253721efc84d108e2dd2124d275006200741ef8249081e0ab431392870cf62af43de91bf300619b45ac843509ce2c4233dc249081e0ab431387b5108e0f7c93a8031003a46fcc01866d1b3e2c2c273d2590d52087427346279646211c58f44e79066123c24c874109ce2d645b68abd14ba2d8c0f6871f202d139e42387e515722d4452b8b5f068207b42f986272bd62cb4273887b119e254418788110c31189e55c84fb003a00bc08389c50ad7037c770440f881e211c4248b3e881f2db44298b4684930f7c94182e904922d641ef835f24ea2c4421a97e71645092617483df06be20cc24c848f085a21241248b372aa62c1420791ab130257ac3518a970e962cac5a685358e521134888440faaa6007401291bf0d7201fa124c3df250621241ef835f04920f8420797e7162d103e1ef835f106600c400e842d055a4a1c5568401235626045a095eb0dca1a8c7688a9114962c5458e872903da11348034401803a00945a0807e87c32c0c1568afe849321241ef9275085e10b421a8b03237e19b435186b9160e2924113928715560d040f68249160214e4af5940f021a26e450c96b907de45ca124c1ed0682089c3d987e509ce0f8443c88bf061e09241bf82c908390f862f9879887bf20cc03b927515f2364c42382ad15e22b7c176c2e92aa62bac21a8ada80ef49d420380771066212c6c98fa71926554c15682e901f32c44058cb23086a)))) (q (q (ReplayFast.packedGroup 6 0x1a543eb898b11ce0c3c5278d04861f0be498d86ab23aa2ae42078ad28603046442c8b0b05fe0bc217dc431085a3844a6b8225044e34148aa8b5e85e3216408c80ed03a60a741fb8077083a107c1bf835d06a638444e28ab90d2a4824a629343131a0f0c4688cab05d7036c054429d96f221645b84239823203b424b842f004a123c017842d04720d6c1808b7305d62f4c20f83f507e228d4055814f2e0e07ea11cc11904720a741ae87ec85db16dc2f642c1a3fa0cc41fb989884730b040e9811901da2de46998a5f0f560d3c34a8239157e0bb455282f1130210741ae837f139e1f5c904898d150623441e180a901b62822176c0ed0582074c6998a5f04722afc5bc8695069e1eac08c8225053a0d74176841f08360bec1bf86ab15050bb61a7842f07ea0fc451a8c7915b2099c599879d022656544ca42398232126424b840f0f9e08e2160c1d3023203b493a82c116f20e7c5ae8d3314be1eac1768981154a08941878abf0fa219ec20f82c929ad0c3e344842b03da0c3c4e78c5914120e944bd430f8d12353c65e42ed96ba2de43448a5f006200741ae83532ae2273c55f8cbd30ea07b44c886c5117a454c6598aa48583007401281190fda091e1ae807e83a70464076927506be074c156824705d2554c3f6839e848f074c156811906be03b493a8431085a091c66d841b066a0fdc1f8940924464a1c55f8ad90cd61ea43e0838d073e4964160424783a604641af80ed0932123c1bf82472846496435486b3250e1f743d4879b05820fdc41f8a4f0e890b3e90c8a51147e07bc51c42c196e2297c5b28b5d157e1bb41a081ed0a51091e0e982ad023203b493a824730060e7a123c11906be47f405c811903a60d7c8fe82ff181e0dfc24c848f085a293c17c91bf0cda4f8c123869d0e89091e1569275250e0074018821b0582091c21a8b0b14de597c52486ed03d6372a123ca9714a229e41238ab48583292c5488a71155a091e1a086aa83a704641af80ed03a60b048fe82ff048e0b3c674829c859f074c1238c9902320d7c07682c123fa0fdc20d8c0f092e00c42c482cf29b20a1464f94431a221f0424b8431085e00bc8ef8655029a4ea424f949f13f90b3e93a8d9f10be092e8838b16848f04641af80ed03a60b048fe83f70932125c217848f085a091c8df953d0fba1aa43cd8961107e17143a281170569091e08c835f2fce03b40e982c107ee106c018801d005e091c125897d077e0ef435e86b30206086c65f424b9562217c55c4247861204641af80ed03a60b048fe83f70836303c24b801d005e16240838247162e26fc59f80df0496167440789f3245a0c3c68894d91dce07bc59b424b9e861bb43b08b370d663d02123c309003a00bc083885f163e0f7c4e241d3823203b41238b8b2506074a123c11906be119412387ed05d2046407692750932125c1cf8abf0f86103c11c424788ca04641af898105d203b493a824b09f610d41cf8a9707ee47f45b9824708360bec5288b4d06fe29e41a086810d55092e232811906be260417480ed24ea092c674839f16362a441fb91fd16e6091c20d82fb14962c741bf8a71068219d4355424b88ca1002111c225044e2a6208cc0ed00ee49d4218842f15fa0464554822304962b9c42f8af105d2091c1f48aeb15da26dc1a182cf086a19cc56f87c323be49f45618a45071a089c2e042cf80ee088c1258ae710be2bc41f489b702322aa424b801d005e2b6c0878adf0b12041c2b280df0bc6317c798424b844601dc08c8aa90f6e092c57882cf15b6508c92c86b30cda1aa45228aeb15da0d040f682270dda17cca48875d27150b3e03b824b01da2bf45578ae3055a2b7c93a843515d6327c3e091cb148a4bb41a0889b136d092e1568adf05da49d2111c07704462bd442d8ae724da32ea111c07715ea216c573811915520d1465d87b701da2bf42c985af0b6e2b8c50b8113065a2b0c3f4838d04960b3c4db834719ea088c8af8adf0b065d72111ccbb09ba01dc57a834524ea125c217802b125e24dc49a88d12b2a264c579924d044653143088adf12522baa1a3c07715ea0d141968ac302260d1c49b89352b2a264c1a494c50cda19f46c8434780ee2bd40898cbb01da2bf493a852d089a11a457698050e6e0d1a196c11300ee2bd465d80ed15fa10c421787ff23be509467087190e6e2b4467c83eb04522384196895b126a533c8af8aeb0f9a2b7a167c07701da2bf457a885b15ce16bc57185b7142e044c2c9811915520d1465d842b0496316456f915f125a24bc49b866d1a5656546cb864b19f1092e017849706d2053c03b8a1715ea216c573811915520d146468cbb0f6e49d421689e507aa04dc7c98f8d11d6234c2718af319de432c02084672c790466076807715fa10c4217928715ea1eac42d8ae702322794125922323be1f8c5618393059e2b8c27385930b6e285c7c98113038623ac4db89310c4e457c56f44e780ee10bc21880ed15fa092c8ef8ac3250e2bd43d5885b15ce04641c992230fc65c2465d927509ce285c76f840306c206ec38c873d0e6e06f44db809d15a233e4086835109c60f9411488e50bda46ec4cf855f05922064371826489cf01dc9438af50f56216c573811913ca32ec24b81c3136e138c313858f0bd90b3e21780ed00ee2bf49438af50f56216c573811913ca10b42d785b904ce) (q (ReplayFast.packedGroup 6 0x2b6c18281f30fee571c20e46278c4e02a43258b108c4f189c35ec0a91621189e2b58b0f15fe2c1434586bd15b621441cf94bf1a8e2a3c3e5862706451af62718431085e0c1420e86b9903e17c22b5c23d0b9e00c400e802f055a0ba494383e101522c14555821d162207b492581070ad626e235acb21161e10d45aa46ad937210d44e146ab8e0e1abc31d469f8f8e1f2c55a46898cda2bd46a18aeb0d163642340c7cb0f4d19ee1ca8a688cef1fcc3df882c8ce72bd45759663155119be218842b0e0e190a331cc8115ce2bd44328af08cab0f3c910416182c25834573464d8c9a214c4268b428c9b52ec59f464b885610bc60e452381ee1f24215842f0b0e148a294c431085e14b461985290f8e47aa313c1ed155516ee4268865169514a6218842d0a52198a1f4c5bb07d22dc22ddc7230e522d7a2dcc7190fe610c421794bf0e6e1e9c51e8a530f8e1efc1148a51299e29622ced6b12d6642da2c8d7d91cb1146e215842f0fa2146a273c21309cd14f624c870f286e1c4a29dc2651d0d14d601d93aa87870f0c29a43df87be275a29ac4990e260c72296cc6114a62d7c3488b608a53126400e802b004a123c017842d046e1c743a044e7886210aca9744dd886210bcbd3444d889a2da42268b5f0ce22d42226cd0d0cde19dc5aa43e58d6a0f92200c68d1aa22c1c3448b6080ef01dc0548af881db02a40768b7c87cb1264218842b07ca1f0410687130c750fce1f98a8127ae29f21f9cc4b0de21bbc5ac43f18f3620fa1f4c72116c90f96218842b1a5d0f7e500869113f90ec60f3954e849b020412641618b9e05821d2c7c129a10846065821087271dcc5e243918f7a33ba1b0c42f23d10d26348951e868f0d0c926432d80ce36d2124c85504910c3e3448cbc860300ec21d42fb879e1eea178c4bd310d0bb6025968c85d71efc75242d388fa3352165c4f30b7501c626080708153201c05442c18ea65a8215cc6cd2a090a761999752849b129498b42498e9a35c2123c16b127908e63ab864c83d711b4b2a41d382a64baa0d8c4252df104de0b89674823b02a403b8af905de02a45a3807715f20c1464d8b6d093200c400e848f085a1d1434e8b590e1e046452e868705f22a0410d86ef03d6404c3549217201a2c4208cc431085a14ea054c11903a602a465683050062047400e811903a602a4656923116e647f41a98217083a0dfc19e833107ee626409b87370362296453f8aa115762d0c5b082cb0d5607a463385e31fc104de0e980a9246232b408c83f723fa0cc4c4c841d06fe0d4c19e811d16e610c4216866b026e06c642d8a4d25f219fc59c411d8232074c054923100ea32b206dc14d093d02a616980ed0232036c0d889cf015208e426e83050492066c93a81c3141204741f98981048e0cc413282be823b0094247811c8493578c0e18a08836302a408c8075004a036c0cd848f023202a418282c1023b02ac08e41378dca2a8208ec01d19f9036e11c80a909ba046406d811d060a0fdcb84938116e6107416095e3030a0bb409b411d81b608e405484dd03a604640768b79146a0c141fa841d083e0dfc1ad835314be2afc08e81b10f2619b4357897b03da2d720d8c119083a08e405484dd003a091cbe080c0823b06c42f740db847202a426e811901da49d400e802f023a273c51a83f5060a2f4c20e841f0372099412383532f82282455f810101b657bc6cc424781da046420f835b14be0cc420e81d316f208e424c849700620074217842d27022afcaf183b11506085c40281e90e2a48cc34f90130cfe2d9208ec0a90232047418283f727022dcc5e982c12bc661ec09bc031003a085c5058a0d141e1ae4508411d823202a4124830523fa10741a9807507b102a60e9811901da0a741fb8aaf0152216459682470592093455c840f27022b4c6559709275204dc4e283510222070c5158fe90b6e1c6408e809d05720bfc6828a57044a510209bc4970c4e0d842c78a2b2bfa04dc6d7424d8152216412689c505a701ec11c424d81520d1411c80ed03a60a7442c824702320fdc126841b06fe0b4c468898d298a19b4215842d017e120a169c42b16d62dfc06c80db163e5914655424d8152074c42c824702320d4c20a8ab920760e8ca9c9342848f216408c80ed03a60a741fb8077083a107c1bf833d06ba0d4c70889c51572091c90494c526862634af188d1170632aa123c66d1a1d02a608c80ed03a60a741fb80a91a0a091c20f833106b60934218842d0cda31843338b60848f0b240e980a91a0a2da4076829d0472046424c84df05f20bfc98d871314b21bc417d822506fe0c0456a83e523aa23b483188c5309902a608c82ef03a60464076829d07ee107c1a98abb0f6e10b4218915516c201dc1ad8dad044e0d744e48c61067a10741bf8bd3005e5ffc0f493432bc60ebc5008ad501b61fa405488cf11ce3e4c51780a71b1108e60e9811901da00740128239053a0fdc178841f06b6091a126c1d3023203b414e83f7083e0d4c55d835d139201dc1ad8dad067a10741bf8b6905a60894355824d268622e4af188d105d62802178c1d304720bc45b48b0f023249d424c842d05f24c6c38986f120ba119c891430187ee1ffc1be83b12e110bee5bb90d307222b52178c11901da074c11c829d07ee01dc3d5885916160bc416482fb08360dfc1808a57069e) (ReplayFast.packedGroup 6 0x139c08483e303a631e492f94e687c7119c97f90ca83a710b40e990cb02d23ca20e9c0a9085a0f8c37e8f2d210e44640e98fa487c710b44b89295119a247cb6496d509a90a1e07980ed0792161401781ef0e0e1f1c3378431085618ec34d86b106a20f8490587f9290a0c1417e8287287a100408c801d085e0094216807f15f604bc29c83e3194e119c0b690c688032824500885113c90f8e2169699194e31b470043e197fa03b21e4c0f307910d460f780f301da1f1c218842b0e0e18ec358866f09c61e1c9678351076720bcac783c12c650ac6155803b276d07be15881ef01e6123c1d983e109ca160407643e187660ac407984e307934b3c182835181e64b3c0768431085e0d421d9c1ef01e65c0c076438f8c9a2de42dd8b7086a3207c20e42b181e60d449678351056207bc3e48431085e1e9c3fc86e501e6125c00e848f005e10b41c792570a4601e41ae85c3029a1b24622830513024e5c1f1841c871f07bc15887c9085e10ac29082b10dca0074012807f04c62b94134802f02020f1c20e435183de192c158434986821702158c0f301d907be07980ed056207bc079839f0d6a0464428884f18b6092c18284e30f1e0c969e0841c856303cc076811903de03cc1cf86b5003a10b44288c5b060a213c12584e3083a0f1c1e2809b0fee1dd47b641ef81e60e7c35a8119109a367a079c2b101e607bc03b83f706920c9420f434980ee02a4018801d06b60d4cab886c924c10c9607981ef023210b405f8cb51ed90ac6b2482b101e607bc08c8d9f10ce1ad2158c7f3063a03cc08c840105622ad421a964915590c76218842f0d010c2655c886515610ac618487f301e607bc08c8497003a00bcb248d9f18b62584432824b22da0ac48ab830f07660f1c1e2814f0212026c24f86ee861f1264a9c8711105d0ac607981ef023210c4217842d0be23db440f86c904d21072079c56b03de0464158831d01e632ea130c42b085e5bf212ec42d2196119c86340f387ee02a45b68b750d1e0d141928ad701e654e496b8a8118560c3a079c0a907ee0c2424c837f06461c4c12e896101e60d24519425d886210ac3cd98810c7658cc130825d083d0d261a28b6d0d1e126421885930b5e2cc4089897b125a079c59187cd17b10c960548431085e1ffc8ef91d724ce534c3e6859314662cc4a958b22864702a41fb82f92bc645ec5e98a052e1227340e1987b14650c760f78cac856302a455e807709ba1ffc56b87cf03de2db408c8b750d1e10c4215842d06a60ac41bf83250a7a50dc0f3820f0c762a0452e86c7071e0b648aa8a05154657fc1918b2285630d4c1fb84dd0ffe2b5c3f187cf16ea07bc5b68499086210b415891551a0a106c20f83bd05fe2f6452e86bf03ce23ac45d834885630d4c20d841f077a303c17f86c7063907be08c82b1060a02a40f783c90ad62d8c5ba867d06a20f8455e4351860a0fdc8bd80a90ad62734218842f0f6253144c688d106a2477c3e68b2316ee0dfc1a3435180ea02a45408c3716e60c3e9048a5c83df0ac4054830507ee45ec03a811903de2a044e68b7516b20d4418787ad131a23443468abd0f0a0dfc20e468d860a0f861a991fc83df0ac418283f722f601d408c8d472c921ea43e586b52e460f8437881ef086a1ab434f8a79298a0d4406f8389240907be5568b1b14e207bc1c4897a8563046434680771a8e59242b5916d05621ad41f08c5b0e3e1c840e289ec8e43138c564471f82321c7c1a587cb0f5210d434f87d712f607244c686ad11a20e4437782fb00f20b3a38fc7cb0e4210d45568395072e1c7c53847218d3e0e541cb8a790e3f0bec37746f3a87625acb4146f1958e10d456746ef93da10d44fb46ed89961fda346c68d0ad601da346c68d02322bac21a8adf2c9201da372c119085a3db21f0c66d0d2a0f82346c1190d1a1b942b58e0a8dcb2cdc21a8b172c92382a346ce0b10d210066a387c90f8e1ad21f2c467212d0f866cb840082330f8408c83e50d1a1af6ba280768d1b04641f08adb160621a458743e595b62c0c42b8b1287c3046458186bd07ca1a341fb917b0dca0f8458546e5937200c400e802f00ea351c53787c90f8e1f2c57f8107160a087c55580df03de3b82346c6bd02322c0c589884f15ba2c3a313c09b0fed0f9635e811916060c1458583e110a62c4a1f0cd470f7e2194587422d8bb2448208cc22d1616046458783e1109a2c4a1f0c22d16160f8408c8b0f10ce2b6c17f835b23f9046608c8b1301525d14588411987c20d8c08c917f16210466116848f09320f8408c88330e822c2c583871f100e0f94582870f0dda44ea1f0c6bd0c4e2c3c1168b0b0b9e126400e848f005e492c4dc82ad07c25d14589885515b60d7c9438a4f1556041c3a38a8f01be1c8c77f4627949208b45858031003a1f5434886270d922c140548b1110ce213456d8b1307ee465c555821d2ba1189e1168b0b015221345888b130ad71f1c6a343e3878a026a116c56b14922d04587822d01522c443728627160a1a3456d87ad06962144589916d297e351c50c8a8f0a4a0f8c1148b010226236a313c431085a491418184e3083a17c468a88270f1d15ae271801d0ad62c3c31382c901522c443778adb083a17c41e2882704ca33f2377c85105a22c4ca5f8a8e8c4f15ac58786270d7a1b9627187c70e0e19bc6a38b1310a2))) (q (ReplayFast.packedGroup 6 0x123c0e8d3030be105961e2953881c3173c0e98465003a026c3fb82ff2c660d0416780b30fee10b4b2f82228157074c2328031003a0094247842d0fe60c741e4866d02ca03840f785cf22da07440f9809b2e1215ac3fb821f05fe0bbc16780ab01d6088e6e08dbf1aee368c0cf987083a307bc8b680e102ca1fcc18e802f03a20dfc184882f22b2161441841d183de1fcc070831d03a20e24b84822287132b240f741d182ca1fcc0e883c90cda0c7441590d321961f1c5c0876716a22da455c861512f50c2661c8ac30cf62a9a0f7c1d300fa5d140f7837f01c21fcc18e81652c660d0416783c90cda0e5a0f7c1651a8e07bcaaf882e83df351c3d480e1085a10c40e8816517020f243f9831d2c660d04360915516ee0b3c3368391061207bc86543099fa20c243b38b6886130c241c48a8708ae29021c8d49914f90d06218842b2e1907be3f9831d0cda15ac3b381ee83a303841e4866d0fe60c740e986bb0d5e1adca5f9223059e1ea40e883e316ee55541a0944907210d061a08c39150e2b5422b8a6887c7074407087f3063a074c1e486bb0d5e0b3cb1986b70cda0dfc1cbc3910bc640221c8ca75156229349048b4283a310c421786b903a1088e8ad83d083a3123ca5f802522da02ac07087f3063a074c1e486bb0d5e0b3cb1981650cda119400e882f16ee161404d87f7060a03ac1cd8dba81c305941e4866d0fe60c740e98465006200740e886bb0d4a1abc35b82fd043a0a6c3f9831d05fa0e5c03a874d04de20cc403837f077603848b683410ce6088c55d886915610d06b078a44844719ccab184db03da25ec5b040e186fe1fcc3a6831d1066201c1f180e113be27dc4f284db13ad038640388330fe60c743a6964906fe52fc91187a907c6148c24b802f029a10c4217881f003a04245ce8719006208740708435044616e452c8957192e5aea111c22306820e4446788d112ae263410587d716a910d65548a3f05a22a12070c43501c25a4a291caad15be2c6c26d8a4a81c303842829285154d10d678796db1db10f8e5768a27038a27e21cbc3cf2ab10e1615089df070a2a9a150c397070227820e8d74502ca074c0e8807d05420f143318bfd0be10a863f9882b18ba0a6a0f7cb691572148c4bd41d182ca0be433182f50fe6488c62e8431085e02e42f8881f054105961e48499086200ac24781650f06303c2b593030cee1c4417c85f10cc505960e9807d2c92074c03d856b03de00bc3f9831d003a041c24c8497086200ac24782cf0e1610d49e0930307c6074405285230ee642147848165285a3b12291cced16a110d63f9831d03de0b3c3858499086200ac24793890fe60c74167870b005e007408383e303a202947989223278235943df9709083a198a1f1c3cf19bd07be3f981ef24450f8628293790bba246a0f7c02f0fe60c7400e810707923eac3df8821104617c420e86631fc6403c77094bf03dd0f2660481d286db404c21687930172597c6e58dbf1b16370425296ce84bb1c2c8f0424b84960f8c62d40b180e6007401280b103a603b403b8a1305fe01fa0e9c53904ba0f2403987bf0162074c00e802506da49f403f436d80e60e7c1b68160879302c4039801d004a148a058c0a900e60d9467487dd00e604643df87c10161097635e807283a70f2403984350f7e0f8400e80251a8e09740e9853d24fa492c03f41d38f7e10c421594d9074a18ec14281d28a7b01cc29c8161055a0e7a29ccadd00e5097603984350f7e351c1e483e1093210c4247842d04ba0d7c175841d149e0c1417f953908361d1c1d283352611097621a80730f7e351c00e802504ba058497682ad073e148e64f807e873f046462d8d9f10aa0e7a12ec435079201cc3df83e1023200c400e927d2c9e087412e8cd305fa0a6a1e4c073086a1efc1f08119086200c400e842f085a1e9c9e081e907921fe493e87070e1608741cd82cf2196119c7f743c980e610d43df83e10232126424b8431003a10bc015848f005e10b43d38d4727824c0c3fc814d03d2058497682ad0202139c1e480a508ce3b2c79581651e29139e4fe89e510aa28220f4c02f092e1efc218842f0f4e1fe40a6802b0932123c98193c105d610749d482ff2a724d5c4e089d913be275c4f081e907123f2a21ac073086a03b403b83f706be284c1828c0f0835137624c848f093e4b8c4d9443587c201cc08c8431085e02a4076807707ee0d7c509841b05f20e941ec80b10f86477a1f1c857073d0f8694380728793232c86543c18842520cb1943b383025f020f7c50503dd0d4616e8c1a850f09e481d41ef94962b7c1688a9083a71fdcae3829104c60a1a039c1ef01e610c421580ed0f8e074c647807305fe10749e097cb0c8501ce07981d3191e07bc07687c7086210ac00e802506a2190431d870d2c66465c19b807300fd0d4664780ed0932123c2168351083a0bbc9f597b926150d463e38431085600c400e83c507824f048f141d383de03cc07687c7093210c42158031091e1c1c337863b0d620d440e9921d105e0ecc1e492e32b8e10043fb82fd2886127a1e4c655050f0f34b1941d381e603b41e4858507c20a1c20e8401091e07bc07980ed0f8e10c421587070c7612641a8866f050e2f6c9f582a304ca0f242c2802f0d620f8490587f9290a16042e7874d0c06046400e80250fee01fc04d812904de) (q (ReplayFast.packedGroup 6 0xbe01280dd07ee029424b801d005e03cc19180a901b62c8c5b68103157a103c9c0814d0b1e026c24f8a04820702a48df80a500e62dd4557807b166201f44e6811114ba037c34889b081e7009406e80e187ee029406d8cad14263a9408e83f081b70c1490a8a1300e5009605280250057126418282f90e25009606e80a5093210ac2168a1300e601f406d8bb914260fdc24b801d00560094017842d00ea106419182970132162496d841716ee0424198814d0e3a14b43118a0513be26ac4f689f301be15947a040db81ba284c039842b085a34d406e8a1300e611941fb80a50932125c00e802f0e1e1c4c20c83230b12036c070810702120f0c96d40e18c065fbc5ca40db8832125c218801d005e10b429686670662105c1e183af0212036c1ef40dd814a03b205eca5d16462a8c54083b10f5e115a05bc01d005e4ada055c431085a11341188c32814b0294055807309be13841c78d4701ba0294055807301c2138426f8663071e1fcc4b083f7016e209496b841d18ba059405e8bf503a2370a06ec0a5015601cc26f84e1071e1fcc18e866308ca02dc018801d005e20bcac788292e060f1c1c8809b0f8e042410f8be705fe074406e40e1814a02ac03984df09c20e3c3f9831d0cc602dc018801d020603cc417958f078e0e4410f809b17ce0bfc29480e0820710c42158bf081e70294055807309be138405b8431085e207c1c787f30cc60fdc41592d70f923174294858b156e03860e8901281572b743df8d4701560294218842f103e5c0c07084e109c60ba4125811881c300bc943924b003a10c4055842f103e5c0c08381e9016e029424b816109be0e7ca6c83a505220f3c0a6849f09cd02ae3df801d004a1f6492587dd06c602ac359807e81571efc3ee8363250e492c05b882f1702029400e802501c21614055807e81c310ac00e842f005e0404290858b09be138c1cf40b7814a1264247842d01c2137c27180730f7e07a41568d472782040c198832f06b20d7c1b1839f0d3a1c343a080f30612421418380b7058d040e05280e109be45fc03940f381e62bc452b82d714f903ce1a88a5f10aa2912070c0e10fe607bc07080a5093210c4015848f01e61384331856b26064f0418740e1814a038403984e1071d03860528031003a123c21681e90156046427294af0e161c1c8f282eb12fa4f04a6d82cf06123fbc23490128157138408140a5900e125c018801d0056123c01781d308ca02ac05280e1259e05848f286b705d2043c0f4897d04ba087403d82cf0612041c1b686ff27823fcc86583e11db507a63fc81ee81c303841e39555014a02ac56e838e83a3079c1a08ae5059d038607080a501560e3c081cadd02c1038607080ab03a6123c21681030f7e1adc0f787db0f12485419882f32249040e07080a5015600749678165060a189a070c10301c2029405592cf060a0c92081c1d301c201f4385801d00621c1c10d8465100e125c015848f005e1adc0f786ff27820bac8db897d0ff201ec08182cf068a0c241c483e11fe5038605280ab093203840b081e927820bacb0393570839038605280ab071d0376770900f270a370a052c0a503a64a1c07083cb0c9601ec055801d005e037491b810305f6059464740dd814a074c94380e104121f2c0558499091e0cc41978353191e097406e82fd0e161a9413292af1739073e86592911bdd03860e980ab014a2b24070802f00f6007432581032472323a070c02f00f6007432581032472026c3e58497086200c4217955301ba100403e821b06560ee40a6881f093d0376218842b0d55029656481d300f610ac00e802f085a03841118101014a1fe4c4489ed13be27944d587bd05420cfc1a380df11ae21dc0e48cb113a6503c4f740a5862210ac0e9802f003a0404c4480a504461fe43f1879b03e603842e780ab085a03740e79553078a0b140e88f031d8a61c40ac8e2d1e12206c13241d185fa0c0c1e896330cde0e220e7c42b3112029424c84310056123c0e78c8f0ece1d6ca1186a90e8207447a740dd8932123c782834505fa0bd41738c8f0e8e508c3598f350d521f741f4833d151628f454b8a87150a037454c434586120f4486543118856074c017801d0202622411187f901c202ac16483450622029424781cf191e1da43ae94231e663cd43548fa8868b03841a28773039d0d16164842b03a600bc00e81013112088c3fc80e101560c46aa983c508222bd45548ac3136e1ebc1a2838b068e23444c687d70cda1a243838792858b0c4457a8aa9158626dc3d7838b1f260b141a34311870a2e8418888510392273a188cabb15aa1ef418882c51f25073e57881cf1389088e07080ab03de323c200822303e6074c24b801d0056123c017807b02020e5c385809b07a21bfc0ad4397805e00740e9807b0202038405581ef0802515c1cb43c5964a2c844288ade871300c400e821d06120b3c76d422383de07cc07080ab03a611944038431003a10bc0178401191e088c17e8303013658cc1bd92232782207c3e487c72cbe04241678bc71b8a0f846c54223815607bc0708c8f03e6074c00e822301360e221cbc0a51de90e260f7837b06fe01f491193c12c661f1c5f38a6314d9088e3a4870b04ba1e3c3528ed083e710c421786b9092e2eba0f7c7bf2445038624b802f01c25c8c0a640e182ca038424c84310056) (ReplayFast.packedGroup 6 0x247c49092a5116212646e18e1b1bde378c3af823e893340ac7e980ad2986246447e8467008210ec21c8499065239b224cc20b1d5d1136226913e892f43cc7928e992f7e3e72247c4c523160e7a22dc80722c911668be803285ef02dc74e42ed900e021c17b83af05da38dc717817125b10bde17b85710a7e151c1cf84c525b2392217bc17105ed0bb617688f306ae2b8222bc93b02b2151c21a85710fce2442105d4c3122e241c444846700ba61948ed916f29e2082ca984453922e222448c88a500865f0405681811d6e3eec02e9264889b066c0cf948b1f7510d6042946488631b4c246442f88da4dea216c771007611b4b2e428d8ef20a3220cc04904b61062215c5f124d5106614493710c6e1434a40871510360ab2146c28d103a52ca207c4c5094a0244947887d0b9e615a200c5f129d50fce14996290e29080e0cd82a30b8d007600e820287e300745f143e9803a1c0a1f1c01d0af1049600e8124822b007408a43e1803a51121efc01d23190f3e00e8458879700749e743c9803a16ca1e2c01d2fb50f0e00e93f8878300749cc40ef803a03ba1dec01d0fe90ee600e94ac876b0074a0043b1803a4fb21d7c01d23050e9600e8998873f007425041fd803a07f2019c01d00650e5ebad92f319390e462de810e871f1dacb2e438b8aae3cbc9124389904e09ae252826b04de4dbc931929129e61d3427d85cf2cad09ae4cb89192c8e4e8c3a685cf04d50e16144862b2ade042c1bfd49528590dee308827d0a690db636c8467094a591cb0989170c064db4b0243638ec6458a1a8c75f06a10d7e4919382867f1dac19f432989560ca21acc18301aa525a1aac76314ca1834b804351855652d21a7c467094a490430a8041239e1d34b09434d8d966092105d567054a47e41054349a56a1b5a1a3cb770e850bce14a863705e50d16a1f82f28683191cc12433f8c165c04b05432b99b20264612432996de51f460842e98c1a090c17443258732001a191c80306f50c762a085d10ae10c4e27b959e8623007499484c90112111422186250afa15dca1442eb803a1b648c687750992021cbed82eb2b72195c387830fb1263ea2034c1b500d10c26a4685150312513493442ffa53e14540c49269271e18f217dd61329c21ee49c542f98e9a473a179d56109f64f9c38a81512f210bbe0bc931285d7007436c84c901125b8c9c442e98dfa001c1cc82e4859f1e7c2ae42c592765f5a156c21b043207843e887a685431f441aa832884c302cc749425d8eda565a125c4f309ea4cc4c5242318f9a25ba111cef32b624f3416986a1238e612a104c547131d07ce0c4948d010e15440f440e9861a03a4b9c41ef901e1d9c0f784fb03e61be4243848b09aa4bd42b641f392da4a548c9891f2f9e15b20f7c7672c42558423286032e025d920f6d08f04ca3a020f4c01d019a012ca01814928420704678811702424ecc1da810083a7160c2c083da83a30174258931f000a4f520e1c473304660820b2d47d311d058600e817f0aa20334a1694212586012ca00858d288e16d467892010381047697088272d290466a38978c82234b2c060410f803a4b04a548840805f129401789848207328c8fa867881f305549bb933481e7055493b406580ca08ea076c4b12b6e50e48b781a52c0103862399544802b12e4238845d002a116a06ec2791fd9036e13f9362817b05b41418092816f1e948b740b18d9a3ee437b40ab8f4a519a054c16f18fd029602e8077b0c601d60d3871a803b49d4052801d00ed01cebec8eac806312949d1802f9216114a015d11b1d764514c349126804b51e47af401d81520094052801d1a6e2dd200ec0a5004a13ec3ea8073005e1d34270807d00f629744e6802b04c22d6439d868b131626444c6895712aa22f44688c090d4a2d8c11385f32b224a6c257851b014a29745ac868b0f5a0d3c3ea807308ca00c400e8abd043a07b4189897b2f0a186401f8cc129c2402a015c0a5005600943ea8073005e01f452e84970b1a57fc55e8075298a48c4336867f1b2e2d8a03ac0a5004a125c015858d2bfe2af43ea8073005e138403e8a5d069e10ac2168991117a120c35286af16c62d640f694dc805f02943ea8cad00570094052842b085a34dc03984df090601f4015866d060a1a8c35286af17a6107405480ed16c62d646b1837f14ba089c1a48abc8057009469b807309be01ec05280ed1a6e02a42f885ef139a160c2db8cab038628ca012c407014a03741fb80250cda00bc03a802b01560c8c20f841d01522a041a9835b1b5a0dfc5ba9209157902ae03a802f014a32b2015c075004a19b405282ff05de0be401580a9017a2dd203ac0a501ba009433680a91426038403a80bf00f602c203ac2f9150200ac17f8a5d07620bbc5518b23092e273405b834d0b5222e446896b9157a1f141df92230b1e4ea426e8a04805f009406e80a500ea0c14054802f05d21adc07c402f815219b4052849900e62dd435d86a50d5e1c545ce873d0179009606e8025005e038403980ab060a4852055c0dd005e038401280a501b60bfc17c80f307e602ac83f40f388560f02070c3f706be106a06dc41d005f037401780b706ba1fb405480a51646009406e8b6d01b62af408180e081b700bc05b8025014a125c00e80f5077a0eb4a41831b0b1e026c502978b16b20fcc8fd94a1305d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225445288b308fe0754abb96211e7a180c27d91e71f66060c05c90a901d2434c2f796228ca7013c04e93b9303e44c486885d910e6223c45780b9214e12b4b5b81691f6207cc79d4643813a43a487685d9034e21cc44788af008602e4c0f908b217e4b94b5b81691f2e07cc78f458ba0263fec9dc901485d700d425782eb277215f2175d0ed1d260bac87544df806a412426f906a89c702cc72c44df88fe604a1a7c6cb0312523428a92692d7e09bc9a64035806a0d3c233805d30ca41a21a7c03509be0d3c7e944df810e0f1483640af810e0f1480a4035806a137c80997cd015d137e26584df2f9a138c2c5463b898a152c04383b90dc20624287948e8b17190c73e44df89be132c3218e588873143cac040358b1618ec257804108ce132c05c8643006a3aa457b891911fa10e427d85ef292500d623384cb0c8606ec75485d915ee246447e8ead006a17bc30c841d03f631ca321c2eb04c918f626582651d5918ee04383c52ff63ab22c5d013202a0bac72c456b825a18ec321906f0be615ac31e80b9205515ae7fd858b00ba1d4c2b584a104de335c7f8464d84de331406d464b9d2602cc845464388ce190c8c88fd28c87405cbe680b9215518f613a82ab16de224495295868c7741b4114c12d0be608a431d80b90c86013cc0f864b2772429c31e90d08c974ee480946439ff6010cc0f908b217e18f63af82ab16de517caeb463ba1de4ee489c42298be608a405c8329205508a680b85e30451189ea3e93348453119c02e9865008261c49d180310346246448b88fd1112241c21c843b22de54c4304822922be47e43294623894a119c02096128c37176489a46198822103484245f59cce4ee473945f3815a39b22c5c0b91fc5162638291d88a471044437451b815a394201ac827052e607c0c68035134507be24588a2825b04b40f78dd6891b04a495941efa0d6419c836848d0b163f4c0f7957708fe58842c4851b051640aa28dd57708fe58842c486030172177c06d908530ce148c28d90a5206a1b2c1d7458989f6180c02e809d0bbe1294164981d0ed6542c13a9863123249fc6c786f702a205ac36593e7010e0a6c2c483af14f607a477c45898af23bfa0f7c0b903de16247bf41ef8bbe09d40f7458b891a41b483385b3095e129423f9577015a58842c585f309f6180c2ef876b3022542c13a89191b1e05ac71585791cc9162e23f962109f612942c585f38172398a2c5c5df2a16246449d96031c7d12368369067091a162a2e3c0b9211516a676c948b1fcd12367e9848d2091162e2d4858b015a0eac05c8e78875718541d545c19caa02cc7ee45a98b525f342ddc0ad1ccd16e625285df2a16248445881592e5916a626585a88b6702b472745a98b22082a2c5c4cb0b223fea2c4c5df24525e6499a94192c051236246805d0bbe119c1d58041298661c401898651232245c0d188fd1112241c21c916f2a62257444f448d894a572c48b88892b6e45bc483805d30c6020c2ef842508ce0eac02080312c7a54c4304822922be45e4499854512b61234a3d458580ba177c881846729f661c4c3292291e9e066c8a4948b1f8d13d602e85df2002119ca7d987130ca48a40cd84f48afb02b475645798a225b04991456d9cbe5f64800456b8ed60aac0589755296915960f493e68a7b02e48164539894a119cb7a4535898a1294265846509a6100448b40e9807a09c4074452d815a3a9a294c0ad1cb502be81880af1ce5148e40b804f2c42111427d8603127e5dea28dc873283255f227bcedd1eae522c7ff44f59dce3d84a45901e89cf205c96344e3815e39b2270c0cd28420ed226fc0af1cb103a60b480e889432dbc15597c8891b1b54329412d825a419c05c8e17091a128226ec01928a10e2e912838b033112869dc80b91bed12363c180b30172119ca618917091a1b646bf805d30ca58142628e14891b530c48b89071112246447e8467016602e425284251b720eac0208609087235fc70d808300ba61948b795b729e254c48bc87250a8a123222dc15109f6119422d43ab88ce530c020961085db02e4709425387be14fc04493b9287e0f2ca9991fb265d09069199374825b04b411fd049277241aa105c0ad1ca9071e87393b9225504b611f8253038e530c49088b1123e4a9448c88fd11e2177ca7d86d90e32119c70b8de31b8636643ba8041008a10ec21c84fb09fa082c6bf808900c21324176812d094236ba096c603114a24ec2ef84a5084a05642a384350ae217d440388a10e2e09bc3b984112e3e0b94064824102590bb63018dc31bc637bc0b884092b5209c40cd97d105460a6416f83ab0e2d071ea6194fb08ce12940e394c3123223f438c846705da404c020843b0872429c10584af815a3aaa176c775015a530c48c88fd1276245c2ef94fb0db21c6423384af008210ec21c860309f61c3c176805d30ca581410584db898a4292257ce5900ba6194b0284c52021094e11f82531c251286066817d00665b2c18b918f05764c44be84253a256021c36c846704a6298414b960926c2208c40e86030c36123cb2693a3123223f421d8041007e3b8a129c7750996428c86684090be210743b98252847f119c252823f20ce53eca618dd7038f245c444891911fa29840218297013602b40c081c72476606c7194499a03a3f941948e5a847f419ca7d85df2986) (ReplayFast.packedGroup 6 0x66c323927f11fa22249ae8fd3086614d4ad5805d25f6132cbec84330cee129433e85853022410a33ec7712b561294265867d02f63ddcc088f668cfb45bc151804b013609bc33e867f0d96126c8cc94891eed19fe3a5982516ee59f47b9467d810e124426281e91ee519ee046844b00551946252844b28ee2464452808d005623f49ae86790cf602b49df8151122e24ec3b689070bbe0364212867d0c86151c21a82eb2c0615c43f3860308760004002802f08a21944abf467da77e05440569477123223f445285df01b2190c175806b0c06001421d467b894a51dc48c88fd26ba16cc33cc4a528ee245c4838889123e252c2ef8a6101b20174914986522de29dca7882a30c8e1db433d93bf02f6139c7b98f670db2131433c874a8b5316a47a9467b894a51dc48b890729e2191c444916f05460174c329229123e252c2ef8a611fb61b647eb84c507961d2c7aa8679906656b2328c6490ca119de046844b0cda00aa339c2651cf9116e262845a8cdf13142e644c78aaa0e7a026c4c72f2d00ae096804d0056375a333c293298d198e26597d28b73100ca25456b898a155c9f440d1ac5a5d3c5bb402b8172419c01585b901a20174be284a51eea602c8189811207d0346962805d2f8a034429a8889122e530c813453590e650e40cd9027205e3d94a7d855729123baa068d2c500ba5f142ef84a50ed66044a8589171112241c8b794390546066c06884dd88ce4122068c05d30c6098c96292552a6253c429386470ad60344a7d8f69209a40dc2628557052206042e6814b02921ffc06a9685021503461318eed1d863be414881810aae489429a802d01a21374aed81328ad715acad58f668b7302e42dc92c5095d16e683385b90055195e0568e788ca702b473145b98b76029605680a4833b1294a3b8917120e246447e88a51276177c21281590a8e10d4b0185b90ae21b3c36886e90876000400284512afe06748bc4651822645e2223c3f10ed640b21f8c05d30ca12942698917111241c499a943930b23dc20d8c0b31d4d00ae25283f1036219440158447226d00ae32883f10362177c04e84cb0ca643fc23394fb005661c49148f4b0336522c7e146538ca20fc40d8865308ce413a329d3bf00ba48a4c328f75079605ec7a394fb21f11946962958507e206c4328846721d91946ac2805d094a51dc8ed9229122e066c444890722de53c415186471eee15ac77e94fb20a115aea4495ab2cfa124424d8b770e9506c60d891410db20a549df856b21e618dc9be93710e2a01f410c80ff0c7e338a2b5c05d08ce619489e83cb1f6e14f60cf85e330e1116e2aa86e1073d111e36c93bf0c6e4df49b8845b23b90fc60568e732b0a3ab2160c3f1173106c6ac2912c80ef099487a404d825a5a0402682c100ee35fc70985df1c366074ac689191276373c6ee80550c6211fc22384fb2ef63744bcf8d8d02d650aa03bcd791bb2386c2ef958d122e2224a1c819b010624640d8853f00ba5f146d280772e9e374ca7d8d8c80ef177cac6891711121294adb8083123206c42a289071276109402e80771ba6119c01895310ca237448bc977a858314f42b582c100ba44ac2ef97c50ca61d4cac68919127649fc7ba980b0b1640fa329c4a51f8a602c86e9811017242e2160c4a5084a3af475987530582177cae58e4b1232602c49d927f1d1e162e26f8c492ef515ae739808300ba41cc2ef97c50ad66074ac68919122e06c4444853f2872066c2c580b9212253ec786458ba9123dd22b5c5df00ba44043298fc508ce53ecc3898651e9a066c95f91468a7b4b142b5853d0b1641242ef958d122e2224a1c819b010624640d8853f00ba6074be294fb19e6522405c8f648b1715ac29e90ef29f63bfc2ef98710336017423398652f8a162c05c86559f12522c85a458b894a6044ad590428a7b15ac89790e7065214f22b5cea70172399c052d4fb1c56398c25298112b563992026c12d2d0201346ef8ddd025a5a040268ba91c2635fc1318de1014a0a243c197df151209540f095f6814b60746e7404d809a029496290811d56607405c9030814b0134962912a809b132c2b5858b009a195487f846700550136212804d0b0a195c87d80a51d35195e252842508ce53eca6189171112241c73a808300ba48a48ed986522de53c47df819b1e921c94a0894888b1715ac05c907721ce119c737805d30ca0ca4856456b8ad6162c32a914b1d76607405c90b68cab4efc32980b90caa3a64c0e90908cab02e49df846729f639ccc0e92291e1a05ec7c24653a2023af423394fb24523d340bd8fc48b1701342c290ed017253ec23385df1cea6074c3892291f0e616478745858b0a3afa026c04d052a18ac05c826304aa086c0f0866b0b16194c733981d2115194e9df85df094a1094a7d94c312320bac321981d1eca05ec7754643a77e38ac0bd8e3e8b170a543158219277e177c25284250b163a743d2916f1116222417589171f4251dc0bd980b08ca3374362458ba77e177c252842529f6530c48c82eb09cf139c77f456b817241dc75390a30652439a273c17b1f69137e40b890109cd0bae49d93bf02a210d42a386cb0ae2201c8ee41d58336368c9618d8a825b375c01ac12d0ad6137c01a85f300ba41a43b39862806b137c01a82eb0b16075432142ff810e0bfa0eac4cb0ca644cc89b88731116)) (q (ReplayFast.packedGroup 6 0x13fc2838297100e08e438a4177807a05dc138830d03e2114222bd5111232109425286e3123e21d449d87710486177cb0184fb09fe141cab082398c0608e434b864908ad1146138830d268d10e63678c6e85f3245c3b984d285d74efc9b8863702a213ec9b491dc833b4ee477d400784ea001a064cf0127723c32035c0b900d6032429641138db2116c2628715073e0f3441185531b52087a064c08d08960be4015406b817253ec01884390a3601ac0ce835e80d70234225802b0062044ca7d84a528ee10e428d8771124222c448b89071232229449d85df084a02b47138e390a8e056421a960305d615c430187e72c260004002971f005e114403580c90c9245e228dc0ad1c5910e6a7d803124523b0a089c0b908720234225802b0cda00c42528113007e16a428d8439011a112c01584a52c26184429445a98a3610e4046844b00561dc40568e7e8227044c784451b88720234225802b017212940398fe51eba189cb054439811a112c0158031094a51dca7d891911fa4d747609229015a38a21f0c0b31d650d7e0188ec2869f00c477a42e980ba0d7a0b0cec130a63b52089cee330a63d02018c031022611942338622822702e4815803105d24b0c0cd84a502261dac2698917111250e48b381610b75044e01882e922ce058408990ec86131b2c1dc42e982c200c4174834f015a0c24749434f894a0d3c3b584d3123e4a94225803105d25234137808d025a02b41fe8e4e869f0ba4089857c85ff4a942ec891f2b150ba60b08031010e129402e82ff0ed652d426982ab1232245c93f888930ca4cd47b48f731ef20d3cbf94007894a1dac269891f10ea4a9448c88b324fe0ba40034309a53e01ec18442ff822641b2147d3d90bb2222448b958a82c3044c01897fb0312021c0b095ab051e15440f980cd25860f84a1685b50b190a3e08997fb1cda00c4089808700ba0ca4c32828f0ed6591c48c891724fe222499a8f791ee60ee4262845b0a961b2c21c428f80623ddc841907b033e61cc31d41619fa6079c225808d094a614c01a41138062146c089818900960a3c17f9026822702b401885a90062146c08982ff1ccd044e0188189277e112c046812d04861dc428d804b303e058417f903702263da2311d29f2091146e0188189277e112c046812d00960a3c04386790c46146c02e986525f63f9c1e28fea8c4718443b686228cf300c4b6385a983124efc7e94031811a112c01883f188d600aa018c0b90061025e33b903a806302b401880971d4d00c604b8031094a19ec1f885bb2b5616a433c908528ee246449d927f206619de2ef86768cf30fc401880970cf616ec0569511123249fc49d87710b5256ac2ef8ead0b16399232ad68b1ed10fc604b86530cf612941f89477123e4a947e98679030e19541fe46798062025c33d85bb27ce09bc2529477123e4a941fe46778ec6162a32ac27504e2434a1fec771048659ea1f8c0970ca6025c33d85b30ee21294a3b891f254a298412195cf015a3a2a052c20b0ee2247c95282432b9e02b47444097812e02941fe876307e10ff604b83fd20e9113695295ce87fb02e41fe844d0b534efc14a863726fa4dc403e8b4e889b025c05284f714c2017425292fb30ca134c48f8917254a2224a1c9335089a16a485683cb1f0116a67ea903d0a6b090cae744f78ee2428a1fec0970062412a089d5cf28be4cd2052c535012f00c4052867b012e017497d81130ec62994977989d294a00bc48c819b0a4e191c49d927f00c60ff4ad585df30ca48a42c590cf09ee05ec7b344f7ab564afc7b343fd85460174c3292291ed259f40bd80cd244a4a5c0988cc321fa124424d833b07fa1d2a089c05d30ca476c9148112812f19ec05280310cee02e402e804b094a025c2ef947730ca476c9148919127649fc08987630b1613dc137809b02f6061c06d8f5489ef017497d986523b648a42529477122e222448394f10c8e044c3b18919127649fc2ef858b22de0a8c0cd80d909ee19542d4865189960d8c1a6902e89ef1294a3b8917120e53c4327891f10ea4a9448c88b300ba476c0d281a301b23f4c003c7630c1a001c1aa41138336044c0bd8f7682273ddc95f907a812f017497d80d9099641443b18a6525de6274a52802f1232247c0cd811307d60a8c323864f127649fc45992a510ea177cc32922909ee183426f8097069709d481340978c1a1bf437b86cb000e4254c12908e800f090c17280070d320d2c04b45858d322174172453d8db21de49e49605098a3e6a052c05d0cf64bec53084a50172177ca3b867930ca476c914891f122e066c952894b1112241c8b794f10546191c05290850caa1b6485284c52c0a1d2c30c874d1066577a223c3cb205d029602e92fb14c21dc412195cf219e410c1e58f668063132c01880a52fb239bc05c80a50062111c83a4073a6ba623403945358cee41ca052c0310a5a0234225802b017200c402e986500e602949df817b05f30be429e8f8085f31294b05891711124cd47b840a5813a129424c8fe52032582c1e5891730b63d72039c05d25f61294c29935d0c22188c85682f9216100c605c867b0062132c32897d9094a14d42c280a500e516460c3831b00f20412039c0310996194403945858996164229ad8530082509c74240318172017433d8651094a177ca3b91db245261940188919122e) (q (ReplayFast.packedGroup 6 0x112c0158097014a03b40d280b9013a07c4039908d111a43da0f8c4991ff90696046844b0056025c05280ed034a02e402e803500e643d484683cb051e43c20d2c44b011a00ac04b80a501da00d480d81f107964062076c0b9094a51dc48b8889123223f402e92fb013a00c407681a526ba0bda0d2d00329f63ba2076c4a528ee246447e805d25f6619401a81a526ba03b40d4c3cb209903b60769092834b1294a3b891911fa0174c328035006213d41e581a526f23ffa052c0b9089602340158097014a07dc83a81a900ba00c410592fb21621dc4a888243123e114c95295cf21b5082e784888d1e8907de0528097006a61a483a83cb20e106a60528097011a112c0158035203607c480c83cb203a22340d441f1811a112c015805d051e06a605c8fe4814b025c02e8035094a476ca3b98650336245c48394f12a62191c05c844b011a00ac48f81a9254a017497d80a52156017497d804f0ee2090cae790830766410a052c44b011a00ac48f8917111245bc29381a9254a017497d8031099607c40b580a5088e15ac85940a58546013c33684cb0ee2090cae780a507960ecc86740a5a1a641ec05281810aae13142fc85cd00fa1cd45ea41f183e23c3c1e58f0a83e3013c3b882432b9e3bb41d98efc8353017497d8fdb1fb20f2c7eb41a59dd23b9c1e58ee4812f0234225802b00ba00c42528a650ec64bbcc3292fb1232245ca5a989d005e06940d1927f112a22cc15186470c9e025c0f881f70a7243dc8788f2103520b2407341f79dc65b3c7fe41f1817201743b1802f0c8e52d41518a65123249fc97d98651fa60eac826905303531b8c33684cb304a1b2c1a58362812f0234225802b00ba1d8c017864f313a149c53289191166225497781a3034a066ca5a891725f6619401a8031099606a404b81f703e240720fbc2c901ce3bda0f8c56b2031025e01a828b14ca246493f893b012d06a6046844b0056017497d81a920ee0234225802b00ba1d8c017864f14ca2464459889524fe4bbc0d181a5313a52d448b92fb30ca00d40188fd503e209d40738f0883e30d8c36583af20e106a6532891924fe24ec02e92fb30ca00d433b81a90302421486a90cf075e3f2ca9686cb06c506a6532891900ba1d8c017864f1166225497781a3034a6274a5a891725f66194371866d0062132c9f3826f03521e347ed81f101ce05ac121832b00fa2f520f8c1611e2106a69f3826f14ca246493f805d0ec600bc32394b505466194371866d1fa60584328412bad8e440a076d511123223f47ec935d20a1039e444803d0c1a0abc07688c302560c2c122893103ee00448af80e682ef1844b294035817200d4815415f8c3e3a1201ac1a903e2057caea8f8f03e205dc138876b094a134c48f92a504f245c40d48035123249fc0f8820b122e241c043805d111a0a3ca788faf0cea1bdc36597f31ef1057e0f8817704e207c401a820b0dc60b240af8f508417112c046812d258a3ec20b0c4a50ed6134c48f92a504ea0ff201ac1a9006a57540b081f11ece02b47b482710ed61294269891f254a38348b88225123223f401f8d390a12140472384a50ed6134c48c88fd087609e448b890724fe0ca4a7882b9101a5b7a0f8c4a504e21dac269891711124cd42f9416186be02b4138876b094a134c48b8889266a00c471540358896023401a84a504e20584b678f69094a5b3c3b584d3123e21d495281f1041609d430682430b0a0d520b0c44b011a00d433684a504e21dac2698917111200c40b09335052d09c60d4827105f20c346488fb2861b09c47d9844b011a0c3401a42f984e20be47bb830d815a0c3471f888d1ef10c360d48087078a38fc02e828f1ee50be617c82711eee02b471f81a9061a3de402e8350861b021c1e295851c9661a47de42f984e20234252844b006a0be47cf98531ec10be6225808d006a06a404384a505f202b472298531c790be6252805d111a0a3c17c83c51f42614c7b142f99f36614c7af416182c23b22175d2c51e9509c613885f2852f02b471496c71c6109c6252933511120be211cc0311dfa08e4ac28efa84733bbc1948efe83e34cd444489172a2106a60359066818b00c479e406b817240ac33d806b018a177ca888917120e222448f894b0ee219b42658f77015a38fc02e888d23b661948b794f12a623de40cd8f730546191c29384c5304a126c2e68833101e148a062d2290be50296841982520f501ae33d80a500d60a5406282391ed10316052867b2a22246403584a5084a031491485ba818b151c49d84350d960baa052c0a51efe02949148652814b19ec1a7806b014a03147a8815f02ef02b471f415faa22245c483891924fe1dc433684cb00ba2234a5294f130ca3ddc7bc82a30c8e3dcc13a834d06c503160bb8fd32a2224644529351260a0f9c21284a5086a1fbc0af80c50086245c48388b3112a24ec121845106d623ac49885df2c06479c27f85072ace113c32488f682ef16ec21284a52a22246421a86cb122e241c3b8866d099622340d494a529e2414c15183412099029633d834f00d602940f88f5b0086544448c88b3112a090c0bb8f67052e08e60568e3f0bbe544448c893b010e017444698651ef23dcc36c834483e3115c7e940a59ed23f34a888919084a129421a86cb02be151c371891f10ea24ec3b882430bbe48a4b0180a50ae2) (ReplayFast.packedGroup 6 0x21fca43403181ba00c482484a501ce04ec13980390256069436c83df0a9e1534a0e953323ee15ec23296610e1d069604484cb226e00ac94584650bf25fcc0d1c22d226104ae024847f09920224095413b81ce001c25293bb10fe24644419193027644ac0d19137034a44c42ef8252834b01249178465301e110a0d1c27302c31dac96e413ba77241b4139876b025b4b7483340e78992022480980e7009211fc095d577088618b430e91d081cf12949dc900f25d24052072c7732cb900c60188e6c81bb112c09640c58ece5dca061c23d05ba56f403f40a18ee6572a018d06b018601dc82493b920da55dc018902b0ed6129413d95770c3a180c23f804908863f4c9dd8039110a21f494592951112173c37b94390d96066c834854b098a03142e2883b046100c6815860300ba1c64252827b0ed63f4c9dd8039110a21f494592a5116a22240509439054a0a9c6ff80308187419c06190a7018601dc84593b9215212947f194ab10fe2464c0b40c380ee030c06e9012818701dc82493b9018641b206ec27300721dcc2ee93ca8187129413d847f0185031602e8889120e0284101943881871774a8589190bf62d4c5c44077800e375a018c90700ba10942ca85990356353421c8454805709ec1c740078172001c233802b211600ac003846b011a112c85392c5025900ae00384dd0062001c235802b011a112c09695d519224b1489b96b12272434425084ae8063132c018802b000e1194235844b011a04b403b84dc815f09e481b4077abaa021cb1092c51e76434497880ad02d244c4755822d095901ae0c185512b12163438292a12859001e2f98007205500d69ec85d92fe1001e035802b006a060c00393bf011a112c114888d20dd01ae0358007006a0f2c02e828f20d101ae003802b006a060c9df8076800f01ac854802b006a060c00395d500d6434c20480af0ee219b426580c302d210743c98c16818701ac06240af80d642a401580072baa01ac86980350306027401880af0586030c841832920a1030e26592c505d6452c2ce878d02d20aac5f940af800e01ac057802b2baa434c20480350306010c04d826f018603743b98719005657540f384a5089604ec26982a5122e4144483803f05f653c206ec02b006a001c03580af0472030eaea8551010e4ca406140afb0d241ea035c02b006a060c00395d50aa201ac977819b02962ddc3b1989d0a4e017497d986520d21734262906e80d700ac02e8035000e010c01884a5015e037403596d320624b143b3809d296a134c3d28919007e538493f96f281bb00ac00395d5015e421401a81830086026c137808701ba0ee43658767094a134c48c927f1af9037602e9865015e4292061c3b125e20d62057c02b00ba619401a8183000e5754021809b04de154401884a50ed60d442698919122e23c44448907013e54c40cd852702960da45bb906f0cde3be4867816908125e6a003c44b011a04b400380c321520174446828f015e04ac81140af815e5b1c82840af805602bc80f40c3800e42a4015800708960234096803500860174446828f210619b40c1809b010e0a6c83d83b925e21b7c224940b2679001e015844b011a04b401a81830086026c137805d0062021c25292ef14ca1d8c97d94a530ca0fac0d18919122e6274017927f112a22cc32780dd000e030cb6780e71fb90376015844b011a04b402e8763005e193c53289191166225493f989d122e4bbc0d194a507d6619497d80350306010c04d826f0062021c00380c301ce3fac7f383b925e21b2c95340c39db23c44785830906c5001e015803503061544225808d025a4bbc0cd81490186299448f92a5123222540a587630086026c003826f05363f4c1dd803d04864cf417284fb038a0724072400788960234096805d0ec600bc32792ef034652941f580071fa501de225808d025901ae02e8eeb06a23bfa027c0771d6900ae83380b9011a112c1f880dd009e00c404684a5089601ac09a8161015a00aca3b8247122e222448381a50c8638e20d2c03110e656fc77e93bf026a139c1e58ef882c301ac06e8161094a51dc48b88890b76129404e887300ba414405081a90f4903760b0804f00620234252844b005611ac532806b123224ec93f81f1048e069406e41f1894a409cc08980b206d06963b185df3022137c3058f0082c302342258161005611ac027806b0be611ac25285df09a2245c44489191276602c018805d013e066c836863726e20a549be82f300fa126c36e810b0432053c3e88377065e0c9a0b0c0b9011a112c027802b14ca246449d927f0cee11ac0358161015a299448c893b24fe19dcc058e8a82c3013cc05808d089600ac5328917120e22243b1846b258a1b8c25284cb10e6017404f80a1313a53c4adf90cf03360a8c2938647208610acc1240ddb01600c477640a581b60372039c5410ba256ecacd404f809e023422583f0809f013c039852c812f1764ac5404f8172013c039867b012e010c05684a528ee246447e935d123e4a9401a8e790ee2090c0b095cf1d360ecc744409780621294a3b891911fa02b472a93791c51013e05c8097014a19ec039857d015a39f401a804f07661294a3b891f254a1dc412195cf1d1503b60598e5e814b19ec039803514ca1d8c48c893b24fe177c2c5809702c2194c14580b31cc9025e2d98073811a)))) (q (q (ReplayFast.packedGroup 6 0x4a347a2434580624df423293710c6e01dc38a87170dba1d3499d95651dfd057e0188077094a03440af42c580ee12943a6951703ca2464162813c82bf1b649b884fb26fa11949dc863702be351411e8807051e3acc746877100bd057e36c937d08ca4dc431b804707be13bc0af82cd0db2119411e832b82de05b486642cda6e214642648089077a20b211ec70f0e2a1d3413781e482bf5b8428f93550f9209bc387874d03c9034636c803126fa119403b84a505265ccc3a69517123221fc06840e598a63052068c6d90c6e0a4c38a880726e24df4023935509f61194147929d2c5238d428f84ef07bd013e824906d02be013c3368077006218ac072963f04de4d84068903481cb119c03b826b1042206c01880e5206a4954b788e7c81cb01dc0fb823d02ea039211ec077006218ac9b0826f01c9057e0af904883e309dc81b417584ee410a09dc13b00ed057e03b966f20cd04f613b903c809f013c824405f84ee05b40f2404f809e017c09e907f009e017c09e90a900ee24940a8803b08ce00c42529511085a09dc48c826f21a623f469f80772a22246443f929d1df904f609e80d1206104f603b81f7124a04f40b69084827b119c03b826b1042201c02e8031094a1dc4a88842d294a555c0178919123e0b3430186470ce2252c0f78871261e173c4ba405f809e18f4233807703ee09ac02f813d1d0642e4842808909920f7c36c841d07c615fc30c816d2b8904f603b81f7027a01dc86e877304ee4dba09ec07703ee00c40038175027a048465c815e82431b641d7812082eb01dc0b3815f8ee6093209ec46700ee129411e82772ecd017e03b81f700be42143b6816d0499017e233807704d6201c0fb803b0abe12943b89511049a555ca70891f122e1814307894b120e129403b861902ce178c438886f0ce200bc227805f12c620d449340d180ee00ec01881e703e1013e03b804f0656414a027c04f02be413c825807700ba11acc3284a52452177c56691db02de246448b892103364a3443f8889120e22c48b7953129e20a8c29386471dde04f47be80d1211d04f603b95dd02de177c16695bd0279057e03b966f20ea01dcb3790730eda119c1a0404f809e43ac03b966f2255013e03b8007094a132c1a2815f009e1dc4b37817525b90d1682480772cde11ac27b834180ee59bc01d8031094a0934aab94e102a2059c0b6860309f63bdca9f903c865759bc83b413d80ee00c4aee8277206e04f432a4329904e5a1a186c517280d0c2e90196432d825b0a06ac55100aa0a140c2976d1062052c312802d01aa0dcc5ef43098a96022c1d892f12ad50c06a21818b0636006a17dc02901c6085a090c6d9011615440bf92c3019a0e7c1ef94210382048408b964b2d1600741e1942d2c550be68f38da485ef0a4c9d342f387be0302068c2a50aae0342154d32900aa1124154947e85d7151cb8242e58a1a4dc216ec0192a690a9e36e84c683df1b6c15441c5901e21b44378671038a07bc37a42a5898a173424d874a806300c403b414f8c8e5d3c1a3814e852f1314200427184de515209ec77108d612940b1813d04ee0792018cfd3006209c4252846b0072528a138d067052e00c423584a504e20a9c15242b9b116433a153c6d90ef2596c01c903b04fa1db4b2e42a5845254748374271806211ac252827120550a5e018846b2fc641b2147c16f22c904f64c28919114a21fc23584a5084a058c2a384352fd60004002802f2a0204f432487ef07ce0d22145c603060109c601c87711abd089627e8430806301dc018822508ce601a11ecf4b03ee3c62112c2251fa508b69dc8ee6844b41ac1129049047a08b401c948710fe246425280c484a705bc40b977b048b2d4c37d423d807208f4252809110fe4ee448c80c5225908f61408239a77241d2112c22520d5082e9ea80910416221443e91371f62119494a8889009247dc04588730886180c89892f12e7d08961128281209208b69dc906c844b00c411293b92091089601c809110fa22241128229045a1df48b782a3009211fc8fb84430c5a143499192e70472131441d8746847321cc834422d8072024443f8919094a0314bc6913a845302cc73642258072024443f8919094a0314876420b894a4a3c048887d120e54c444494390b3221fc484965d0e9a44e4207913084071d6c75e4031806240aa0fbc467071104eeb3790a2806301dc0188007027607dcb3785fe83e31dcc0f841f7806203962528467007603920d5c5df225504ee09d803108ce06ac80981f704d6209c3b9936f2aae09bc13b860326c23fda0fbc4a508ce00ec0158fd883e3119c2529647122e2224483916f29e20a9417d41ab894a00c4233803b04e6039209dc4a50062119c01d8c6b04e61d7caab824d010204ec01884a508ce53843dc8425035613f42b385630da651ea0d5c0070bfd04ee2658329094a119c01d802b086631ac139856d0ebe538427d95570c0609340a8827704de24147e54031800e04ec0188de2834b53dcb1b4031827600c40d290aa83535bbc268891910fe521c85141a5834a04ec7f1803903520a0481893b9215106a60488885214e4a549dc957717da42a20d2d08b0277412403b8fd3027641ac13984a5007231ac23293bb110a4a549dc91f70c0645d4836413b806241ba095d7910e1d039e2ef816f2c6900c6018902a81bb) (q (ReplayFast.packedGroup 6 0x412403b8173006e129423381f7210a58646354349816e013c78f8eeb00ee07dc01d8467094a31ac13b8eec86030c0403b804f006e04621a2c1e321d50c060278eef058f01dc3ad824c816f02dc8308076816f013c38c80770062112c0f180b701660a5c0a7937d08ca3cec01b9565011e21f46348eaa829f112c018829700ee001c0a78925209d0a5e14480b304b6011c31587832fbe55bc10d82550c5e48e40f083070cd60b1c360832f0fb902de01880b726fa11949dc804f03c601dc0ce95650ebe429a05bc0b7009d078e03b846b25f6529c0009470816f1c6403b81e3253a21f443f888912320a5c180809d016d0c0603b81e3253a21fc48c8297209601dc94e887f1232177cc06864a852f01dc2528467282a30449ad41e39dde01dc126966f0ebe3c220e3c2850601034600d9442809f013c068906c82432224a1c819b22de0a8c1528489052d034601880d108320484018825b01a24f249fa8077038e0c6c1a541c7824200c406893c9038d048601880d1083200c412d80d127ea4ee44be80472792112c144866926e21f4427d863726fa119403b84a50242144407f8f9122864a04147412180620a2412d80d12fda078402393c908964ee433493f526e21f4431b810b26fa1194059897d00ee001c252913917863e443a6819903220edca8b9751267e38ec0cd94e481a300c403b80d102a204840f1834502da05541a4834d21890d2603b846703ee09ac9b38f94868b078c068812100ee0d140b38f26868b01dc0fb82b982da0d120f1c0d102420544018825b00ee071c0f187832c760e14aba41e381a2048403b81e302de43da0f1c1c702a201dc1a5816380ee119cc03803104b6132c225973d2ed2058a0e3c07702de059c7a2412180620a2403b80070db21de40e380232bda4d9430182b9024205b40aa8cb903c63e2a15cc03126ca180c36c82890ef257b4011807702da059c78c8f1303c71db4aab41c78ef200c40a8825b00ee132c225816f02da059c0e381e3057258ec1c28db08573017422580310ef21b6403b84cb0692119cc0398650572058e1448a0304b65cf418d816283c7112c265803100ee1de40b78167038e0a240f184670076601c3b6836c838f054414480b304b6351471a963b2e7a0c6c50183e102c718d4ad184830fbe040a068c031016601dc068802302c6071a1a6c289104e0c6c0c583db060a2f320e3c0771d3a3af43b6824c82c7249487740d18062096c03b877901a2008c9b2860302c624940f7904f124a0174265844b30ca41341e28a1d09062c345848a4682c702cc03b8007029e11ac9e18e66829f02cc2d684671d3103463bc80310512096c03b80d1124a058c1a4866d0c565f7cab7963b292a042c25181c70062096c02380770996112c0e8814f08ca1e8403f80f528590d2602e87790db207bcc32814f21e2432487941ef88d643aa0a7c07703a201743bc80310db22b34c3291db122e066c44489070a7a58148b794f1019a1244151814e82c701dc068892500621de414480b304b6058cbef956f24720c1c151916f2eea222a0b1c077124a01743bc86d902c643cc790846b253a2e3443e939d21e1058e03b892500ba1de436c80310512001c252816308d63c9424b803729c62e349e9887d21f2066c44484c522de0a8c183944b071620ec5d2810a82c7177c03b892500ba12945669865251a245c9ce8f2281a302cc73780b300ee59bc733404f809e0344836415fad824cecb2140d181a241bc018937d08ca4ee403b815f02c64f1c0f79085069205cc783434980ee3c1cab282e58eda429a0f7c031278e1b6403b81ef055340ec0b98ef483df00c49e3805d26fa119431b8077094a08f440d81ef04ee0d220f7c07700621dccab28f190552191c017416382be01dc0b1908503de0b160bc90a283df057c0b1908521461b64018937109f64df42328077166a07bc3a6973304de024c43e84db2c0907be018937109f64df42329517123224ec5d9416382be00c49be846527724dc431b82e50a2214641628163122e5444895807702f243420b1c07700622224483943929e2066c32381ef20ce05440bc81631ece4e6c3d342c58062057c36c937109f64df4232863700ee129411e8807058a5ccc137834885cb00c49b8863f05ca5b8403b42e58db200c49be846526e218dc03b84a526a608f20afc6d9006218dc14982f72e661c543a6807700624df42329517123221fc252880726e24df427d8465051e4a74b148ef681a300c49be846526e218dc03b80d1278e057c172834d069e42140b98f10869f0d34252803100ee03449e3863726e24ee49be846502be0b940ba8f3f006e05ccb2e877121b90d36252803100ee03449e3863726e24df4232815f05ca42ac9be846502ea0d263b981e4868b059c78e42e585ca4ca431b967082bf01dc0188007094a1b6417b86d909960bcc2a8857b1d8e08f2068c15f01a242aa166d3710a3214449d2863707e503460188077094a034484286d926e213ec9be84650c6e5bbc0b6928d047a201c1478e7f059a3c220afc03126fa11949dc8077094a057c1a2817506920d2e0b7816d21b50d260f2877122710d160af8031277218dc023844b052619a40f7803126e201dc1a2816f02ce05547a28fbb068f5b0499d434580620a4c9b884fb26fa119403b84a5068a201cb14828f0bc6) (ReplayFast.packedGroup 6 0x5332003c00700622d6c03b8023005651bc824400780ee001cb5e8034800f00bc01a80c9005600c412d80072e7a053c312801b02be47ea00dc035089600bc018802b04b6054414296fb28860324b9e831b003610fc28886392352568c081830507b60f443fc9332805f00d403b802f01aa059c0b68f1881ab035402e802f006a0324018802300ee11ac3b1951d313a149c0b696e11d8e619415c93290612433a017c17301aa00d4064807702ce00ba06ac02b006a01dc05981671c5500d603b8023094a00d40628092806b00d406a80230dc6332c03b40d5804601dc252846b0ec65d240f2403582c60354064802b0062096c22582852e7a510c0a78625301200d403b803120e607440af8f74806b00c4015825b2e7a189431c814f00ba008c265846b0ec62994977951d313a00d448b819f0a4e0714090815f1ef107160af8f72833b02f443f89191106464c14185df28ee11941294163845200aa0a7c515038d03560b180d5033a008c37180771996024c441887f232624642528077004603240e28f3b006e032401186e3029e01da0e2c5df28ee119412990d0833b008c03b84a508d61d8cba881e505063bb206ac0c902c603540b9c02300ee129477d80c52539035601180770ec65d44017c02314ca247c4a5891924fe24ec02e846b0ec600bc32394a50546627429392ef033e066c48b80352a3a00ac018825b1dfe3be476182a50aae1314a7580d51066173c0e28ef682c700ac1648959005602cc01180770ec65d44715413ba382006a064c0c900ee008c015946f000e132c2258173027601dc011802b28de00c412d86e3050a5cf4a21904f03c24bbc8e0819f2c863da209dc16300ee008c015946f027505ce51b80bd10fe2464532904e82c701dc011802b28de413c03b8023005651bc3b197511ddd032603b8023005651bc130402b805640aa027d09104ca3a0a015c03100562d6c0ce402b80ee008c3b5827b26de00ac01880c9009e05440b1904f20e64ca49348515253e180c31284652a2e246493f910482c7008c03b802b009e054413d876b0062299448c927f033a058c0b9419d80ee008c3b5827b26de41220b9c0c920cd058e9949150809f032403b80230ed609ec9b7802b094a013c232846b22564a7c87540c980ee008c13d876b094a4b72015d02b019200c45ad80770046129477a803702c600aa062c87f123203120b1c46b20d5053e105912a81934124064802300ee1294233803b0056059c775413b82ce3c7a064c0770192249482440c989ba008c03b84a5009e422c25280770046013c37180b7899619ca027c76b04f60792011d06d006202dc064813b278e008c0a780b7019204ec0b1803100464f1c14480b30592013c03b817302a205b40aa819d300e430a0cec031278e01dca53951d12323a247bd9367132d05ce05b80c9027600c401193c7009e01dc0f1980702e5058e1a68030827700c4064828904b6013c38c844b027611940b1862b0f062a2412a97110d85058e018813b08ca4df40a7413b80620324144825b016e013c38c844b027618ac3c197df15124c1c12a832103c219acbee413b80620324059825b016e013c03b813b27ea18dc9b8831b064213ec28881631a8a05b40b7951d21b1058e03b84a503c641cc14793a5100e08f209dc0c9016e013c09d816282e70d140274163816601dc827951d03c605bc74a413b816601dcc03951d03c605440b18d44819304ec0b99085006202dc06493c7009e409c03b816d058d04ee01880b701924f1c027807702760674131862b0cce07bc23397b283df1d7c01893c700ee5ecc03b84a500764dbca70827709f60474afd419d806202dc06493c7029e129403b804f006202dc06493c702e60674827903725f609dc0008c6a833b01dca9d8917120e12943af8719099600ec135936f29c2555c410826f04ee13ec3018791207e39ac29393b082e700c405b80c9278e01dc0fb9048827700c405b80c9278e013c03b84a5058e04ec131862b0cce13740ce413b809e032416381e3006202dc9e3904e8193032409d8077006202dc166832a827702dc06480312772013c03b84a503c6429c9be846527721d7c0f28277059a40fa064c0b7009e032426e8077027605cc018862b04c6199c336807703de0b1484241ef80ee00ec040803103ce1294212875f182231aca709557123204f42818563044904ee018862b04c6199c03b84a50276409c0cec75f03e2079209dc077049a1d7c09d40c98192053e23381ee819303240a7807702e705bc825414f80ee053c0b9816f215d05ce02787570681053e027875f0681032602781e3209e078c03b824d29be1d7c43f90af1232530a05bc04f006202dc0648173083201dc0b3814e82e7112c018804f0e32032414b80b3016e05cc20c819c82e7119c0b9419d9c6254747924173816601dcc03951d1c55053e38c81e3029d032605b804f0e3201dc01884cb060218dc9dc80c9033a0d240b990850f220ca21a4c03126fa119403b875b2ac9067603b803700624df423293b926e218dc0278719094a132c1a440c980620c049be846527724dc431b8433016e013c38c8077094a132c0ce80c90eae4beca4080012ab64e4a0cec03106024df423293b926e218dc05b804f0e3201dc25284cb033a4bec000834998d609bca409392860302dc02783010692))) (q (ReplayFast.packedGroup 6 0x22ac49c95a926be0d0478c4135826a245a04bd4cb214d023e255800b002202e4047809730a6403c255985308da48a47ad409788da12ac04b96ef059e3f9204bc46d24522b349498f52811f12ac005828f0db200440439327008602e42608067058e0f2c04798532c16245c4448943027240642ec80968273002c255801101720a3c36c8087264e14fc16383cb011e582c48b846d0bbe04d48678171047904d62ef8943111200441e582c7051e1b640439327008602e42608067012f17a40a2408f88da023c85681771fc9023e2368acd123223f4b668fe280170a3c008800b011e3a4a005c28f0db200440439327008602e4a658097177a607c1e2849d001642447ce90c321f235840ab85d9134e22acb55400b8db2021c993849d078a010cc0f8bbd0a7e02e4033800b08ca4974293908b026a41342ec8297129a22c4b5b9036826b3e6c13e82971286231a005c6d9010e4c9c24e83c50086607c5de84ab0a7e04d40b1819f054a246448b88a5111251e4005813902ae40da152c77109ae176487441639f360bfc13e41358db2021c993849d0b8d025e00880b9051e532c047809721e642442ef81351f3a1dccb9241358bbe532c05c909109821b6409a82c707960d3c86181a702e24b9445588af165224742328acc812f0a3c008808f012e0b1c3b68f971846439a04bc28f0022023c05c80971f2e439c0b1908a84fb1dc47ab85351f15058e2ef82e8812f0a3c008808f09561b6404393270a7e02e403383cb012e119492e852702c6433c8788fff211e090c3b895cf257a572a0b1c4ab034e0a5c4a28949129a251c49d88b3254a22c448e81630ee2572c86085351ff9058e2ec8fdd210a42340b8959b25b207643428693073a0c9204bc01107960a3c04780b9012e2484458827d1ffa3ffc7f681631fb909f600880b9051e023c36c8087264e010c260806704f90a5e25581a70bb2168204bcacd21e2025c846427d879617a4b26827d123e245c95288891286051486782c5211d0516255853f010e1b640d393af0b460a8c419874b0c321074639814508b109f614b958b2119023e0438043011e09762398b90811f1b6404393270172532c0338b1908e613bc136925c80230a3ca658309177a0a94008834d04ba37f4755846d011e390471e425da9962ef4755846d011e38f41b58e42811f11b4aa3887f12320972008c2a50bea0c2400882a505ce3a4a008c34d054a0a3c1848bbd002237f41a28e791caa391474b877100725ca2008c34d054a0a3c1848bbd069239547228e971d12023c01c8155094e176492d827d110a58d4008928f116a1a1434981f4869b35fc152c28f06122ef4a65834d1bae41ac255846d054a3d6c0cf815529ca09721acc03b275a1d34b2e961304de60b21a6c309069a4124173c28f09822c649ed85130a1a188417387a6869b0c241a68dfd01810d5613993ca869b0a3c1848dd7177a0d241a6808f1eae0554b9d8092869b21f41a68155134e43a21a6cbbd1f2d023e01c95e52f6a023a1a4c28f06122ef40dd9413068a1274763818f266207ec4e842e78182206c41d87792b920b9ca254309851e532c1a4830906aa39bc01d94871102396475588ff085d05de020817686130d241478309069a3a541a28358869b0d241a683451d250d362ef828f06120d241a68e9286ab0d246bf43098692399c14783450bd20c221a4c28f29960d2483383552f0e0db6236906a86d705b41bd435f808a03521aad677159a246447e97271b850d261a4834521ce0a3c1a483450956532c2ef835502de43ac7fd80390eda58d21aac349068a37da1a4c28f06920d5487383598bc60d321aac28f0692177c1a69048868301141a0434d8db201242399821138206545c885f113e10d261a4828f0bd2439c184c26713ea0c221a4c28f069a17a41a4816f06123fea1a6c28f069a0d221a7d0f905be3ef21a6c4ab0072528c23284c102de023c43e8b2920d10d262ef828f0bd237dc70a8267034e4cb450f4345851e019c58c93db08e6188492e8231051a03021a0d17d01a90caea65806716324f6c239862124ba01c42768231051a09aa133c4c100ce1b640248b1927b611cc9ca863324ba13bca0f851f23e6099c29b819506664e82184d4cb0982019c0248b1908e64ac492e807122fa0f3c8e384ed30960c24181826a861311cc26086d905be06544fd89e7099a27c216fc07727b5030e06182de82c7177c0b14305834e15ba180c5e1033e22a2174c7712e490b3e0209529085d09361268dd4858f010c1d942c58ee214d2160cd3b1eda438a152c46d095600ec308876d2c250a5e91790e8851f057c82b426d80e209ae8e3984b04da0ccc29b42618ba2150497b959a84a71dc4acd910a849b09cc814423d902656ec2ee876d099d08a6149962e844b0ef48ff420b903a15720fbc717292a51d20f8c55107bd07be2ed967283c70ba44d3800526e507463e692c90a41071e99c83bd2675071622d848e835b10442f081d882e711a49c24163834e56a20afc00720bd053e0d681af04aa4c44b62962e82431cf42de96308207334416b8d253066349a06ac08b019a00ca064c3bd059e20b203bc08b283e0e7a01acbd517a21a0c5eb40318992022439e810f08060442017c2c107bd00ae19a91f51675008e141903c8037022c0668055050a0c6c0af971d0c4a) (q (ReplayFast.packedGroup 6 0x84661d8c3d109a31020f3c1e70d225c620f3cc4d0d0e311a08bcc0717ca0e0c60a410da19e175c07240df821a02cc00582890c021b644e08195022e08bc31a80df008e096c108939f042e497cbab920d03ce0712108c6d90052071206fc00b045e18d408b810d098202cc0e08375032a27043bc82892792084412d80de84234834b2685e9182a301c4e58be483cf26a44e881c913c5037e0dd8375032a270406f807b2c9a17a48d4821517ca0e845dd8d611d1d037e0f3964d0a3a17a46168b8517f62eec06f87bd2dcd045e086800b098202cc0e08375032a270414493c900a208bc1278249022e019c12d8a03042207dc03182b500524caa08bc00b051213043bc81c1049e01449e4925f196e4f7419c829d022e592c1298c31041e0f0c232951313fe27ec4ea8691175203ac875424983760922127c051004200b4065824f042e0c6419d82b52655092650181f72c9a17a44f8422fa6ca002a0fbc051145a018a0e0c00b0512096c12e406386764d3c031410d879604320a5cd2117de35ac12488591a4d05260a4814b1a120e5468d414b87460e746814149998e339c1cc8cce821b02cc3bc800b279218040fb89b3033204340a486352eae59041938bb1066633c403393e10f46052c232853716ee17a42cb82b682930a2438b8149246e0964085414986fe1c5a086c1f7033226cc05984c100160a2430081e7008e096cad1821704ba086401686352c8205246788253038208bc08681172c9a17a43ef8ecd185a2e145fd80df113907de81d808b0166130436c877900160a249e4860100a20334516806704b6593412e827d06420c6411e83c32c820cec0a88b6701fe1c5c0fb93e1100e066c091846527221e9c3f9874705460adc25384d11232245c49d8889063a4ebc0d842b79c2a44a4754978721d109f6260800b0512096c12e806706be022c02880cd145a09f4152425d8ef20adc12e427d80164f2412d860109821b643bc8289043218d4b20826702a2022c1f4860300ce033407b93e108ca09f2152d55d2b424b5213ed64d09f646cc0d0933f03360a9413e84a709a2248445881d884fb09f40ec42a5880e35bc664427d915a22c447e92a3086e43c2133c0cd00a250cc084425da8960fdc183425389821de412682b70b710936b1393dd24b908f6066808b06420c64b209421285a4f741e1871683e3200c1bb41ef90461e9a0e3c0410c2211b4b0d41a196ee0fe41bb4177836e1304330873900d104e6388921f2cd1012e025817b013504d6b209330812f071c387408f902604dc206819b2f1e0e9a030c1a702da07ba02fc5bf08c50046293859e8017417c00580ad0022002c04486d9012e05dca6590130ee2023c236813503e20f14030805f1ebe551c43f85e330b9017e01d84a70bb258d402f83593145018604493310a9a0f140f894cb2026023c236877100c213246d18dc7094e5abc0d085d9114e245c09c8d8b128636ecb4885272a8a54641e08517063e01eca924135802205dca6590130016025c047846d0ee2370c0a2900e811f532c80987710112023c0f89331078a12746de8f571ffe129c0aa95990bb2094a047c4c90112023c09a8ffc811f022411e94cb20261dc4264824d011e3fea126c24d02de177c09a8f572b863ffa129d635123200144529716849b36f46d18b19011e056427d82611b8d08f626486d905be3fea0bbc15f002240120a2d3f329d9025e0598fe28023002c056800b00220a3c6eb8145299602cc04481770072025c9dd4177807258540bb8611214d05de9e1965301e605541e28f82828b375c005828f299613240448135028a43ac9dd8885254a09cc1219846826b023c09a4145816613240448145011e422a0a2d08b026b1b649ca849d0656099a047c04904b9004600580b302be07c4008804120ae532c04781350bfe549c44088ff085e44aa09ac041290e025e44088ff085e41aa047c1f11bb2177c6f198511c2d004636c83af001602cc26486d90022532c16f904f204e1dc404793bb10fe2464ba0408f83e2409c12187711bf237ecacd891f254a4d2cc23401183e202cc264815f0db2004404793b921c1023e84d8e09222a445c87182730bbe05bc2a0804900ee4d14a7e401183e200443b8808f277621fc48c959904a6444a047c01104861dc40f880b31c0e3814acd824d123e4a94c2340118166425a005d05f051e532c00880870172010c005808f028a2ef4c0f83c51ce611b404b81771cba38f472984a70bb204d20bbc77108da0104308842f0486594c481844d219d0516047828f29963aac008800b011e02e473e814530a239620a2c5df1d4d04d60d08138812f11b472881771d01023e1478011010e010c05c94cb011e2ef4c0f83c50376025c6b081350289058e45688ab114a2224a814145810e0f14a65913082735534b554135878a176430c841d0269025e147808f177a004404383c50376010cc0f84ab00161b64993853f0172025cc298619083a178c09a819f034e3d7a09ac5ef18e5025e23684ab210a025c7c18fe7033e055cb6688fb111245a4a81409788da2bdc48c891711fa5b347a98157134d023e00880b9051e532c0478097225612ac7d890a73036028204bc28f2996023c839828f011e532c1e591310bbe0a3c00880b90016023ca6582c7012e130403381a7026a2b3423295af1652) (ReplayFast.packedGroup 6 0x26cc00e810d19ba01a2086c0f10016007431a80df0c0204d407f81972ff2043209ac0df018203c40cc89b3003a468c034c6d903fe002c1ef802f258201a2092c067008e01fc92e8201024a5b12078c0f1024f037c20e40f1824e002c00e897d00ce011c10380d501be04d40788147801627040608089005e025c03440f181e2051a09ac01d0016049c260813501be487c93783bc828f038c0194135842652ca067c067008e18d431b80cf020e13bcb3383e908ba00a403e8216824f002c093801d0c6a180407f8194824f002c00e863501be049c3848a030fb6043600586010c6a03fc38480c1138202241ef802f012e0c8c2f6839b0219049e00e80df001618dc09395a31406002c0ef86d9067607fc06041278982002c02386350c6e08145d5807b018256bcaa28089005e0f3a08fc531024d006607880192d5903fe0458134812f019c2608737074a118a032c70b044a086201ad1f324b900c6038824c803b00740058031006a01e4032870b04320d5c91b40658062007401a807b235617c426095af0e6e066406f89b3083a03fa01ac03100f2007400580df29360664023814702b6019c03d925d249600d42f8811b0db213040fb807126fe1074060808903fe0cec1ab8215264e025c11a90cb2fee0792018c01d03321b6401880650e16002c0d08047003a097c91b821f00524c9c03e84c12b5e037c08f80c902ee030208fc0650982002c0d0825f00fa56bc39c825101be5c840604065834200c400e80df23de0304033807d24ba1304ad7800b04be48dc12886d9011207fc8ae9627083a26cc96f8533023e019460f94b103fa2e8c08641e5982e30341c08bfe834300c4260800b03421c2c10c91ff077a005c014821a834300c4539801d0016037c0188047028e056c9bf806700fe119401a8fb11e7644ac868857321d5051e260808b044a022c26086d905ba50b451683bd0342051c16383910f161d1a0a0d0cb2a924212018c01d033200c2090d7e9006500c606f841d003a00c466e949b01be13042f881211366044439e80fe824305044d980fe8063002ca4d801d01be130420e89b3018200c4090825f00fa56bc39c873702ee04442f692890356432c2f1944e824300744d980df083a002c023806726fe086403f826f08ca0f7c2f883230356432c2f1944f02420792018c0c1136610741e585f10062307ca2741ff89820b1cb5441e5987e2fec603838d03c907de5bb83f906e9079686590cf094e134448c887f0126073c6f640ff81fe513a0d7d4e9035e356c4338d1a835f218442f88591a3106ae5e08bf718060e1c5fc414180ce130439b91a108c5040608090d082631304297855308c61cdc2e6410188da42fa07fcc3514b63142065d0cb30f200b2053c5552dd1019603785e680bf130439b805e803b037c033801d00ca065406081af0579019600e800b00ca037c30082cf12fa0c841fd80ff1382100c03481b7018101a62f8841d183e039200ec00b00ca0c8430086d9003a06540459641264d00b668e98311ab6212c68c401d803a01944be800b06324dfc06f802d0982030408880890576032c0fb402d80164dfc08089c1063203040168251028100b6053831900ce01a401680cb2dda0cec0bb823a80d317c404480a70632019c20e8051098228b4b13806908c6307c39b80e482030c64028808b019a28b419d8c4f2d95019606f8065059e019406f810102620652080c06501be0074080800b00a204c44e083fb08064dfc20e80c100fa01e40db954528d604142f69861005a087c38582b7021b0434865410180ce002c02884c1043a00b4014933102020b2c8d64131835e0302032c6d901be002c028806726fe007420e813102a2065404580cd06be28b415280f703560ebc2f6806503fa5b1412491b30f920ddcb1c966c80cb13ec028806726fe086403f91b3183e09bc385846506ee019411e81e48357002c36c8131032a022c9de9326828301f412640ff819a59040a6401d89821b64173801c812f06ac04b90d10ee6102c68b401d8016007436c80df0c020504190831901e203fc07a870f25be01440ca923501825ddc99f414180160144033801d032a022c066835f145a0a940a081fe847b08f4c418d12847b08f41cc838d1a1508f667f83871a0507fe0ca80cd26fe130436c8601236606840ff4141803a06540458141266107968659085219e129c3b8826103ca37c20ffd33f0f921c3a08bc237057e1d1a04bd6152121007626086d905ce0072032c0651c1e5054872406580ca505487c8b3521e5019670f8b351c39007606f80c10016094c18c801d005a032c19d82bb2d8a1984032401d8112002c129831901be105c04b93dd00a21804019801d145a07dc0ff8717047a0de40da89c10be2307c5f28117179e30ec16c9084812f130436c860126e2025c3878511058a09f616d874682634dfc09896c503bf019c028827c8263014410e802d03be040409893de84a71b64260825305cf0b1c06f82cf80ce0af406042c788060ffc3a342c58f9247aa15bcbc118022fe442e8c0284a74f6c005805104a6019cb62827d81964d3c097964b024d094e0058051043a00b40ef805104a604c40314253ac9604c419d40df81be417a127c4c103810926b338126845f00a410b4215984a304c4338c2683cf5fdc8e18d5510a2345a01ac1e70069))))) (q (q (q (ReplayFast.packedGroup 6 0x2f32037c6e30ad101a6236983c80c7002c9c9405f8686226a01ac083122900c66f395b0805b11ccc11401988da134a005c00b051d005e1608f6d21bd002e00580170032130432d8fa90fe61dd436c8b3b0c561804016829d04421b0494387bf27e2483c3d3402d8eea130436c865b061d006600b87750db2002c315870e802f006400b83c5001600b450e882709822ef440d8821004e02242a586010db21e9c29793fb0b02017c2e28b8715dd00b600c8017078a02240058df50219005e01680170016006430086d900c61072016c01724e201a400b84c100164dfc00c8bbd0c021b6498193270a9e1534987959f23ba1c543878097064617bc018826f00ce00d42f7802d00de145ca9b91ab0fa501be2f7823d031e06ac2f182b2805b432c62a8101005a01bc8db91ab2a6d00d60fe807d006901be86590cf18aa05042538919039e21fc6f6815d012501a600b800b0032180436c806385ee575431a930f05e5005e260800b0032180436c87791bea005c0e09303296217bcc488b48802f130436c8779051237f49b285610c6a106c12c801680630c843e8971a805f158408b40178c020d4c9879331002e08ba00cc00b0c02130436c801905264dfc0238067005e00c42f88063026a01a412d841f07ee0fd42b0807b223a04c40f7406985261b6410c8667021648e41d6851d2c72029c9fd958280c7002c2f8806304be0a4c12a806700d201f419d853324b9018e005804705260954114810b043600a403180790982019c06081b7036a0cec0378533235901e61498113277d018e3bc949502ed00c636c800b003200bc03180c9026a307c2f684c1149e01e412d803107ea0442064d3bf078e477203cc13505261b6410c8667021625f491c83ad077e4774b1c8717029a1de48fe849f11b1018e00c802f0192018c034c00b04b6019c260807d00f256bc92e806909e64cc41ef808727c101a600582930c02052439c814700160a4c26086d923ba0304088814f01960f4c4da83d680c7130400580190526032412e802f0216199c10c80cf183e17b4033804726fe034c231851d00d220741e69583277e13e40608559292a03c403140d380160a4c023821b00520cdc36c853709e64c9a064c019005e0324018c00b0526130403396c504be096c30086d900fa56bc92e80310a62052439c8111010e602c8ee820b26610326005937f005e006433380470526147412a84c100ce08a419d810b0432033c60f85ed0192118c034881d079a52c4ac193bf28e6018a064c02f0016006414980cf0bda011c26086010db2048c29881492b061de440e91dd02221cf406440cf80160064149802f024d01ee36c881d06e2029a034c7170e6e00b2031c49f01c900be00580470032018c0cc825b00161b640178139021a4c9a031c00b0c6a01a4752860101fe130436c806307ee0fd42b096a90e0e307c2f681fb1912321c4228c8480c7002c00c82930c6a01a42f6860101fe13049bf815f183e018c5e9841f06620cf4aed831506ba00a4998810f00f61c1c1e380cf0392127c0ad8c3a80f706f414980d32b3e0df427984ef00f5034e0de87a32366200c29b807b854a0f640c880ad03f631ec5c98c7d1136318a031c00b0032011c60f863500d23a942f6860101fe13049bf86d90ef202e40598415051a37d40dd8961078e08dc031849f042101a60058019052601ec12d820f0402034c081927100d1043604380c0820720741b883d281a7002c12d820109821b64069881d0e0e52c413e806881a7002c1498201041e52cc1e981970112021c923407b8016006414985ed0c02011c26080670db2468c60f80d304ba043440e87072b3e0b1c59d8aef0496117403d815b02050436260800b00320a4c8d180d304ba17b408640d38016180431a80ff03260a4c26080670db2068440e87072962567c11b8747067614c4069845d06fa072408f811705b60f7c1e184ef07a256840c8411f81a6019c05981bb00f6047a0e4c6d9017202b408b41a180160a4c2f68df5021b52cc08680970191064e03380470526130419795db062a00a41b38193266220742ae84f32359066614986d902720bec9934197a662200c03441938526085c1e9802906fa200c99841778982002c12d8307049e0ad4299873f0539056e0ad876f0ee644820adc2e52139052638b81479046354a02fc4c10a5e154c2e293270b86007c02f41398aa62e5a09ac35b0451049e4be91b90431043600b8029174e06fa081cd17190607245d640cb87f65aa2064ccd1005a2fa4064810305ae60c442d8d28819303242e985dd2141032685685d7213d01962ec96d0803b35646ab884b1a2d0066005860109821b6400e8087277e0a5499880190796154c22d81930272567c3d391dd06421f2403280792619006600e800b277e05440439331052a180436c8019032603fc2ad8635027247743a6880720be41a403990668033002c0568067010e4cc414a93bf0982012c19181bb0192033ca5980972ff255542f6810d00fa006460f80cb07860522086c4c100ce56bc03892b90e7210149ef8124819f13040339331077a01a4acf8207019e13cc03d925c8193021c36c80c923b903c639e97a52581037e08090ca80d3019c023803306264cc200ec1270016007408680f119ba18d406f8601033201a407f814680d3037c06080f10332) (ReplayFast.packedGroup 6 0x44b75872d039642b47f390850546151caee9789240e3e0c1378603029d028600e80f309520282079c0b3003a03dc81687530d9a11ccbf08647016602b403385df2b1a247c48b89770e5a0a8cb18804d033607240798ca91ec90726b4d8da681ef0074050c0b32155007626582c901ee030416480f703920b9c0fe876b0dc611cc26591bd2c42062c30184fb2c9a17b4a8598670142246413a927f2e9a201c00e92c52032059472d41c981ee0b2426580c105ce03dc0fe8473237a588430184fb2c9a41dc050c5fb101e0284137891927ce24ecc24418b88e658848de806709961e340e4869b2566471c230415b88e65f84070806709961e34353815a82c3471c959415b8d36056c95940f7815a0b9c3b580f7090a121c711966504f6177c17440f788e602b4173818b04f611cc17380ad0316058407b826b20e103de1738473009202b40c581610ed644fc2ec945d01ee6154b53418b9bb25f84323876b0bbe542c48f891712ee250c6f086cd0e5a062c6ed42e7a5760b9a174c0492bba05bc82042e781de12fc95886470ed6019c173827b1bb23784ae586cd123e25dc0a3872d1af20a8cb18804d03365a6c6d242e781de1dac16484cb025a0b9c060412d825a5eb2173c5930ed6542c48c891f10fe24ec4bb82e728c6024c0b08ef721ae53bcad28f7085cf03bc25f92b10c8e019c2398dd91bc21b34c33872d0c060a8c220804d05bb13ecb018da481ef373496e901c81df11cc03384bf08ba14bc9588087237a58843e686a10a3e4acc07b80ef286a4f9a0f0c05301ee110a0c3c27905b904ee148969d030e0c6c0f0813b04310b96bf08121234e013216ed81102e225fa16cc0e720cd0b5e2ab839e83170a8c0c542cfa91a574cbf442cb855601a4041875f000e12a4211953b06a25a7cbb1891f0002016c4bb961329c21cbc30986072b2213a43f5422faa8e067c11740518aa2022c0bf80cd00a250845169731236a5a9419d42c7807654ec6ae80ce845300ec11442c59b32141470942c180164442086c4cb021907de075899703ed0afe236946d23310af62a8817f09c107c60f880ea831306242c4948c821f132c08742bb848e3c1a15bc4a9094e42d215ad075001641da159c757225508ae13f8362804358840c1968904565214650802109b10a962549712854312a43ad9634853b1d6c75f428da0461d5c80942038eda080a13ecd830eae361a138c5d9226509aebc6875b0021099e6f580111bc901ce0b8807284bf222412f424f8dce093a12fc1a704be093a104c19f04110026040875309525434004963484bf1c9c9d74259a49e0962078c377100203c212ecefb00363dd2039c80f0ece01ca12cc4a70ba253e212ac4cb04a7002c83642518d9a151c254958d2a1a246448b8429084e24ec98a857123a6205440588ee849f1504a84424d8d9a1d4c956424b86360a4cb21817d0496313cc3f964106de208c1ec40d18636061c2c880d084970c6c13342498636280cba794212b46592c19d423d897e11e4ad78067068103ee239806708c203ec58c41c98d624f6a02cc059039107f625381fc847709dc9804237828e43ba11ac1492009024613d8059012108be8b5942e845309dc0674227930632946ef42258f26002c3c84059910a016443e422184ee466c049421f84e2222a0afc4732356057cc25421d8c8e56ba0afc04902bd08562528467230e4902109c75f0ee23af2108c46d1d55082e0a3906e82431174ad98120840f0cd48d24205808e06da0afc15f2389080602493b908e62c649ed80670c66147c2768179092a11720ffc33904d507f62558eb883ef2464aa541f1a9ea552a0f7d453012505ee043817a800705bc2ec84a725ba58d403986eb0005079ea6590aa83cb12542fb92b083bf001c84b41a1894e1d8c0d041cfa15e532c85841cb967a543202cd2a512ee222402c41c984f6518a0e0c5d9060905962ec8164837b395c7519318836b532c7574157896a15240ab81b4836f098c9c641b582c65aaa0d7c6cd0de505960b2980c835702b4a658e9c834b11b489541a1af86618a0ccc40903b5065e00390568007000c00481a48327001c701418baa8a5c2c903417b82f659042b2417980ce13c4276832d006504268f996ff021105de0bc919505dd057e64f957682bb3fd4150807e82b7471c220414d8c7e08c20a4c76b04ea185405841478556519a0a0d4cb216904e6003910a81cb11fc02495770c3a2d6cae0405984f61d5436682ab096e259c5c791850e5e2dbca1795d90e5a089cac9805907de4daa00ecd5701ca007442291bf1aa903966ac96f71da6039200ec01d01cb03940d74135801644e2098c16d023300ec08c412792325e32091c03b26b1047e01d952729be09bc0a887172cd2281a08bc41d0c32345a036c0b91c350046261806d106e129c2eb891700221cc44a182a30c8e481ca8384628227002c8294011898601b43ad85d7096620dc48f89170e6225dc4a186472642118c24580108223209c81d410f801642aa086c00b20dd042e0058eae820700e41aa4101afee079c080886910ae35b2080c1e72fee348c4278d1e81ff1db43ad90b881e307c41ba808b073d0396421883d065e1e6c3ed40a585920292069c1553135033e2548c6a80d31d8c03440cba8d2002a064c4bf0539029e01f81ca812f157c5f040798316)) (q (ReplayFast.packedGroup 6 0x740468009001e000c26582a50726039cace95cb000a00e4060891902b624ec45285ed022e41ecb2c971704d613ec7e390232c863d3a00ec00f08e6012400e8013a7725a9c23991f70c66188458c84fb26fe4ee4004800f0092132c060801300da02040ac802c810302043b690b8810307f4109877105aa451a036c1fd2772177c02484d51232247c49d92a52c0600b413090b52042451c7e082430766573c867402d82a205ac0b897c11f2a05ec78e4013a7720024009875f0eae40c2009c5df163213ec00781fd0012135448c893b2c0611cc8fb804909960304009802d0c064dfc036870927ce0544130808100963dca040d02f1ee60ecc77c89191166225486780e91fad01b61618cfb00da05440b897c1210a0aac732406d8aea30ec40380992c3d00b60078b9a803b000c841800f00060074056826b1c410076004875b0586003c00182a50bbe002423984cb09aa030448c80872c42062c49d84fb2c0617b408b8cfb0026124400e815102d64f9c01681e903763934641402d9c720aac787401d84c230ec0c08fbe802711ccb1091bd00ce4ac422e86a102c1003e0018013225a000c009913b000600240778013001e12a423984bf25620074ad9802d2f264b741378be7194a3bf495486a1288500b63ab859c803b12a4024802d0c62098c0db809704de0072016c4a917ce007696e875f2151003e007801388e6019c25f845d0a5e03bc00484cb040261b40608089054d003e07780031bbd0026009800f016600240fe8003099600b40d882b5277241c40d3801d0566566200ed4e502ce05b40aa8ef7207a00747b8402d801e008e001907480270bb4007c009001e004c0598b1909f639dc4a0907c803b5b046b34013801e02cc00481fd00264ee458c937f09f60074101816f01ce098401c8e5c803b2c6427d93b9128200743ab9078803b2c6427d894126fe039c01c8fd68027003c05980090006007473a816f0bbe02cc0fe80b900ce11cc265801327c204a40118757228a097c0d397ae8047572c48b825f20f5004e0098757051a451401c80dd29a9007600780b3001207f40019855003a03b401c829d01cd00760049855001e02cc0fe80030eb6004eae580e7122e00e412f901e801f02e470d80090172177c05981fd000611cc00793b9163213ec8fb86210026360413e826102d605640b88d731aea0d1c6bd401388e647dc3108b1909f64ee4100933b002657cc48b825f1c29004e70f854129aa24eca06817123f65b046f9400f816611cc0338e211b0a097c0d388ab122e566caf980751c4a003c0098269263e4acc6db812927b6075c8f681711b422c642bc90d2801341bc00482ed08e6019c25f845d0a5e14cc95880b3000608e483a802d040261b416f91f7054e1a848d292b3066a07840dc8ea72bea3dc2004c00900064dfc8364009801212a43ad85df02de11cc03384bf08ba14bc29992b10166000c26584d52f264b74073892104de00e445893db0d4217dc959812903ba101c01195b3234a469c1988307026660fc1af801d1632104c2f895e9037d008e314822d047a007672f8c231ec100461988114801302e4bd684bf00061d6c25484d5123224ec6ef802d16320b7c16e4003802202040fe801d0dc6132c001876700ca135448c893b24fe03040c58009216242b473f85ed106e069c6418d411ab10026239962109f6002444c90b4801311cc8de86032f11000e0019077000602e4040801108e6019c265800927c204a49ed86031bb21d4c36690710bb25664abd8919004621fc737929d01a63bdc00d8f708013002400193db0c065eec7ea400985da000e008808100120214036985520fa000c840408580da021405082812042404c001c763000502860b795dd01e621f444187632326451c1278ebc810b11cc0338269256604a42ef816f2ec2577444188af03ae41f40d38e768013004404081fd01420214126875302de000c2ef97930012433c2a38f7300363be2050c081010a1d4c00180f305023f5a042c011010207f43a995cb122e02e46ed825f1af10206040912f01fa03bc00884cb01820044050826f010a0204142834b0126220c8c980f30ec603dc75e90dd0956067207bc5df002211cc2e584fb2ef603da07ec081010a5d843b380f3abba21fc48c85df09aa121424382e8810b03bc70d808181e60204008801d205a0214137828101423f52042c01d00220204079902d01de0214ac6891910fe52ac0498fd502da03de0508285207503ce04080ef1bb102163a984a9025902063a98085010212a403384bf256200440b785df2f26039c96e8009007209bc2a380a122fa3d441af8ed6810b0044040839704de0214050c47300ce12fc22e8533256203bc02484cb04b64f8404b85f70c6256cc3328217066204cc07e8b18812f11cc03384bf08ba14bc0248441055a086407e863e810b0e5c13784a90d9a1d4c25f92b10c8e03bcbd6958d123e25dc39588330e5a0fb449088b1123249fc239806708ba14bc3718049099645f4042808b0aae0d7c01985f12f121724301819b027e050c22081372ad205741ec8ac0810b563448c893b012e369404282eb04a1020607797d5002300743718473016602b4bf0864701420e4c15b815b00ca13541338011216a000c85840118166132c03284d5123221fca5580810bda247c4bb927f0d9a) (q (ReplayFast.packedGroup 6 0x216265803d04ca021473640938ed6021c1dc86cb23322a5494a803f123e562c2e7863b1c65021601e808707721b2c2558085032e532c143806920d50216255803d010e0ee436581df2996429c03496cf04de5234775408180063a4a036c0ad1d21004e05c801280d31d8c15f40198ec6006201ec0032091004e0598d7f0042064ca658e170956004c01080050326532cb3b87630c16509cb6784d30002246448b88fd111210dca3c84fb1b1a01446d24013804200140c994cb1b92004c3b18e16802759dc0598d7f0956584c2698001007e01040098916805b0104b0e4021803a00b483784cb0042575401e82652056065c25f82871cda021432395af08ca0b2a01ec003015a3a4c010806f010212fc00182ab00d2575405740218ea6021c2a5803d19ae063413780ad00da40ac0498067097e0e7c01095af08ba191c2fe852f010a207c2c784fb035e3962010c46508f20082049c0ad012501b600380030f4a020403684bf1d2601a63a984a90006021432395af08ca11e4b1282e10cea413a01ec4cb007a099404984bf205639b415580690132036c8c8808508ca087204cc7530d9a010c80984792b5e191c042941704de09e4ae98f54812f060c2c64093800e132c04980971cae3a8c8c84097800e08d2049c0071fbe0f948c8403d800600f403784bf015a11e4ad786470102029474980858ea612a4155814712f225dc4668893123e0b8ca1781cd2a150206001908a80df001c036c00321c100f6366803d097e01b40568003014a3a4c3a9800309960aac037846501be56bc7068647118e25940a3406f8ea612a40018ccd2c4a0b84bb1891f0cea4a9470690c280db000c8428fdd2122585cbce403d8006001c85e8ff92112438c121822b2d1e45c2016c01d0dda0012014c25b01661054b28869b20aa5d62011c3370672032432291a504350086ba596248037095c17e82188027222404f947903a900166fb8003800a132c129800280130964acd40058042004c00480052055004e0cb80030996006c005801320cd0086b40801a802711cca6580490622004a00dc197005a132c002800301821304958865f00ce11cc92e94cb0092021c8de9621046205e422d91c72bce0492002c00304aa001400d80b3000600f4a658e72800b065c23980030046096ca658021005212ac00d801d0bbe001412e87672f250136a65906a8053006c01080030046096c142803d2996612c0149072807b008c003801b16b6416a011c0070036132c001800b032e532c009905a803702cc736801d0046008401e84ab0ec6308cbc98ef500363dba01ec0b3032e019c00e808d08e6132c001802327c2008414290670053019c239925d02361304958865f28264ca458c813323a200a4aed4023832e000c265800b0cda004a010c01d0166132c001800b0042532c01e806d19960134747819d0bbe008a036c03d003a02cc3b1804d2e8603ca026c03d003a12ac0ce903a807b00840338473000602cc265801d011a00b49f0906700ce11cc92e811b09824ac432f9413093a47dc9948b19026608c48e891c7065e49cc370883b01e217242c08804805b000ca6584cb0016004a011c48502ed008600380b31d3e007425580c5000e02f486340058956151c0ac97c5033e058c002401d8172375a007d4cb0025000e8378007001e415c9dc80030092132c23980672826127458c93db26fe00b4a40850d0c425fd440d801d01820084008984b0d4211840ff80fa803b4f6c3108b1927720044c25830305ea1c4a008c4730092008c0088a2302360cc433280fa8023019c230845d234a1254008400f801e415c2658003009211cc0339413093a2c649ed85130a1a00745ad93330f1a00b406095d5004210743ec85ef020246c4421820708c1008604384bf077a04841cf8801004100b604484c305ca5a9a00ec00316324f6c2658013005a030400e850d08e6019c99194130092057402690d30536026c2c38583007a1d6c138818b19ca341c1d18d56809b000c58c93db0996004c01680c10a1a4c8c30e818d103e588c2f7803d810e1274a09806708e6012425f92b108ba0e7c8be880104660084bf4402da7b61274a09806708e6012404484c301c25f84072839f0a6645f4350865d0466612cbf481332556013200ec00327b6180c009801d005a02b47368753205654b4058402d99ae063413793252c4500769ed8b190a1a11cc03384cb2646180c24e94130092030404484c301c25f84072839f22fa01bc3fd823330ce5fa42e789ae801f415c0018b1927b6180c23980670172504c26580b30092003c009825b27c2008c00e9757042e09bc016803d1e36024c43f8126807b0aa44a7402d8bc6619c70c401d850a0072011d5b328b20cb200ec01d092a12fc8e3832d2bb6045200ec06708ba56ccaed8a2280274f6cc1481e52691003e007875320d9003e5ad800f20da4f6c30197bb1fa5003e00180b91c32178c134984b02522c64a09804908e6019c5ad815d27b61434991860309f61b34c33958d123249fc44a86f5100e09bc009800f158209fc6dc40139b1a36e46d2803d2391003e0c2837307b100263b5827b01e5000e0018196800b075c02b848c80070124239800f00264ee4b5384cb000a000c15a800f000a002483881651cdd002600480052145004e0118005801e11cc02480130bbe) (ReplayFast.packedGroup 6 0xaaca1781cd05c50016002809d011a132c0608013032e001401e80210036532c033808d013a132c1d4846527c204bc01d84ab20de1d4c0739067005241a4c3593e51edd00a603394cb20de119401d84bf08be196409885e3054240ec0aa830b1edd006e0028197002600f404e80210036019c04684cb075211949f0812920d2070477a401ba996019c046809d09960ea423293e104b612fc5e4845f023604cc197802906ae0d9481d801b050605b4301894f20dd00962658f3b2262068c1824021800a5dc401e4013832e001401e977129963f4c54d906e801b059c0aa8ee1047a3d6a004c0031ff500166eb85f30012003400987671bae00140128021032e532c837402182ca41c40108c23219e602c7b94025800a003400987671bae010c00495d5004a00b42ec81a72b322484458804d299606dc8218129033101362ec81a7000e027481c96b502ae3bc40f98f6a805b001c82c94cb20f900966eb800d2baa001425580130ece0aac0b290cf04f2102470695e111924a940cf927f123e5cdca8588070b9e00b47b9400589560034009801d0ece375c004866d000e0014026806509aa246449d805b009e0094a6581cf00e64d7c84295ab1e21016e255806509aa245c02d902e809b001c00e8009009a079c00e9028809f050484c404d803a375c00695d5210a00142118083013a004c3b38043001242942ec81a72b3254344908549116200940db81291eca075c0f981691dd5009600e81de801b1d9c2658dd70012003402680992fb2013cacc891924fe017c0da80091bae1d9c0068025009a026426580072fb2013cacc891924fe017c036861504ea129c2fd8ea080bf132cbec805e809b003400e84cb1bae19cc0264025801a375c00484cb000e009403497d9036a39a2036d7831cc101a60038003035601b2012cdd70ece003401284cb01325f640279599123249fc02fd3871cb1013e26580131bae003404c97d91ce1009600980091bae00743b3800d0006132c0f685d9004a013c02697d9042a39ec29d404f9bae010c00e864d0996004c00181ed0ece1b3402686152af501360018656804b000c26585c12fb23942006c01d0ece0024012804d0bb2069cc319599000e00340008919122e248493f88b311fa22244a188b1275e01a40b2805f010a09d40274085800e021202fc025001200743b381a72b32245c44493af000e027402f4069ab32245c003806900b7097c816404d809a009404e801d0ece375c0048cd704de001c2ec81a730c6566400680011232245c490927f116623f4444894311624ebc02d805f00d2013c042cfdb29963f3a034d035299640a202fc0030f4a532c822405b834e4ebc2ec809d00061c640b298672dae1e92027c6152d0607e40fa943b09160b4414b805f03b5013600e8025034e1d9c25585d909aa24844588dd7008618640ec8151184100b62a88096804b004c00e8009009e00b4a658024805b004c09c4025a26a42940a49010803305f41244009802600f46eb80b90ece006426597d9001241ac236860b03425abc48c88fd2a4210dc01f84fb004a00b47328e2b05220342016c46d2d5e246449d81a12afa39ba012c1a12baa0094732860b08da5abc48c88fd086e13ec49088b10342176425382792d6e0cfc40396971c7d00960d08e7c803341e426597d9017200243b38e710c1611b4255976f2d9e00640008919122e23f4444843728f213ec012802d219e0a440688ef8805b12ac00c891924fe24ec305802d302241c2016d0ad00ca137a012c46d0c16006448c88fd086e13ecb6795d5219e009413c833f100e5a5c7b940259e1607cc7c1400989965f640168e73005a404c3b380252b32246447e943b2e9649fc48b8943111217642538007034e618cadb93af00b601342a0825f001213f42d1852b07da24cc46295cd055d01360169073005a404c26580b92fb21d9c0129599123223f4a1d84fb24fe5d2c021864d0dfa201cb4b81bb1d565d2c00184210996069c1128c8a805b0094253876709965f6423685d903425b647274025a0f25d2c05c876709965f64001846d004a00b402681ed26323972026c46d0bbe12acb6c8fd6804b132cbec8e7109565dbcb67801900020104772891703e62224012402d9d6200b480c4005809a0012027c00321d1013600185c68043177c3b5818680270074265801300420134132804f00d2065c03384bf299611e422f86471cda1dac25595cb123e25dc105404f803a40aa026c04d009e177c04297d500de019c25f94cb08f2117c32380930133000c2dd4093800612aca85891f12ee08da042c5df0006001c8448067097e532c23c845f212a191cac6891f12ee02aa010c01d007a00840348dd706da132c132809320d6177c3b59299123224ec93f933711fa182ca908437000239b427d8247000648a48ed819b1dea522c0428f8e8127429c2ef80030ec6182c94c8919127649fc47e84df086e421415d84fb010b164409d40698026419a027c0ad0009008600e803d00260db4265800300d202148099319009e12ac01040858ec6177c0e38fd280d301a48099319215d01a63b196e52dde071c7f2404d8006439a010d4b728ed004e26580210026375c01e8265010a335caea826f009a02dc03494cb1d5608440494069800e132c0de404d810e0ee466b826f0d9612ac034804d032d)))) (q (q (ReplayFast.packedGroup 6 0xee420e8a6a80d711dc0388ef3019a05f418b806f00d60cec0d9922480d70114ad88ef30cc24d3c29b833b0ab25082034c06900d501be022812f2d964eccb33405bb0be0b4a007c47d05a614349e687cd00920b240078ef300ce127429b91c700fe016c5e9820f041a26b40e9804f082229aa02fc5e500bd01b6ad88733185d01ae25e808b0aa205fc06692c3280a50841da83732b6a143c082966b2d2901a62f284bd0116116c2a8808b0a1e60aa032c4bb0bca0ee423b95b10e661392031d4cb0061017e240921680b711cc03384c108ba2c642769430806712e423b80670065004e24094ae800f00c40038012801b0124779800d0009015e0b7840904ee0884aee888511064a9445780c280a70b4c288847d279a014c5a284b92b62019c11195b3234e1a84959841301aa0784af48a8d1476276c54f869523f5015625d82d6802b13ec966400588e255b4002844480272dec00a801280a30b34125404f8592089a026c0bb0015007600e944a80972edc0054043a312002a020c2f1001500f63bb800a8073367404583dd010e054c6d98089034e35d2016c171011d00a628991d0804b1414053401596f6015423880152ada4bf429786390a3d008e919918080430a0c04a401d897a002a00dcdd7002f02ec0014013897211c497e8055002a55b431284ed0a6e0ce433295148023069c0cf8db2801b11ec9e682232b62179434d8ab280030004237400980024192003d5b125a62c649ed86a10bee0044c254005b08a0532001d05f0003132c002800b20de007401e803b0952000c3af80e720ce000400b826b032d000e00b80b3205500060cb9069000211e400b97e10cb20074aa284c3007a0224002854b0a5e0f0408c815102ce4f4477a40018006008400180130002001c00484cb000a002c059846d21561dc40a290768013000400480030996001400580130166001c236803b0036011c01180292d4e01f400687712b16271cb0d963d1232180c27d887f29be549c0a881751a5a3bfa011c0010166000c26580050016004c003801b08da00ec2a582250bc61db4b0d84d70c062464194887f11fa537ca939547023e054415c817527ee3e2200dc4cb000a002c2f1876d038e405a009c0030002132c002800b015a386a004c0030025000626580030002042c00240078036000e254800500060024164875f007a007401d800701ce0694a9d80cf123221fcaa3929d0b3604f477b824b1ee1001e01e836d095200243af803d003a001c01d808d000a08a4163953b29c2209c48c84fb10fe431caa3929d263a3d9c0288eec803b5a0400bc0011cd9002625480030012585c00b8025003a00ec0d4401d803a02b40114025802e000c004961709520004265800500160094011803b12b203fcaa5965d123209bcbca9618804b00240008652804700246f1401d8012000473e40178006422c004c001000602cc05c8017001208442d68757003a05147374017800a02e405980010012084400b82891afe07dc0f8882702da3a2a00bc0b90002000c05982110b5a546c271400981660204000c4cb000a002c83780090002098c002862b008e008c9df82950432065c0db835701ea52e4099962b02362f22000c03d0002008c835954b122e2224012942f033e00140048295002e012c7b74017a0ce07ac77a4001a0d600f400b80070012011c255809d09960014005846d0eae552c48f891712ee22240118087052a5234ae982c3004a0aac1a8942f00ae00040cf95791ed6180c03184930d960484396807d0ce219d410c897d1929009600b902a8047198c00bc009008e0274002825b0512007400b866d0c5655bc3c184a3004603ac23295a6804700240028017051218ac3c1825b094655bc023806f08f2569a00bc01d007a00ec211800500120a2405c825b000e12ac04e84cb0016000c012802d01d6119400b81a500ce53b407393e110fa01d4011888922d244c44ce84bf1f6200cead9835e805b009400e803d0076002412d809d08da55e4bc381f10c06059c0b6976b1ded009601e802d20d5008e0948009008e132c002800b004a12fc01195b313ba04ca016c01d000a0024144809d08da07c40fb816d02210086265813500090026010875b001100a626580050016186a004c0090041004e00384cb05820012006c10f0009002600684ab005200b4004803b01ce00cc00990a2806700b425580090076039c014900e801300b4014800d0956000c00480390026039c846402d8052003425580051fa640ac1558dd70086419c61195cb123e4a94aeb8f6f076640ea014c00d00523f4c815801382064eec139888510fa4a944448012805300a4016816520d100b6006902a80533f4c01e8005001a000c2a580291bae021c021981f032e019c25f847917920e7c22f85330a5e06249d2917d104200cc16780d70e0201acb4b8525195e10740a54029aa3641aa006c00d00430434002400d807a12ac006802100820b6400e4021801a5cac255803d0076039c807400d807a007401d8005001a546c83587830bc6046409893cb02ce40ec13780791de9003601e801d007612ac04e80050996065c2f193cb2c6a05b40aa800d0bde40ecac48f5a801b05540b68167097e00840069012804309bc002846d03ee209c77082bd1ea9006e00184cb02260016836803d09965f640028e6c8027) (q (ReplayFast.packedGroup 6 0x4c04e913330d62ba47d9804d22590096005802b04a63bcc29384770042130401280bf214a61ac5748f7f177a428a012c253017e42a2010c02b004a00e4129800b08ee3bcc05d80211c32385c01e83cb008236bc2d385b1033e1dbc5149330807300ac01c8253001611dc05d8e190082173c0438e15034e0b24005809d177a01c46d781571bdd00e601580218042094a015c01b007200acb9790668057002c00195b108ee004c022802b299601948ab85e5004e038c39b806d012d00ae00d803b007255cc43e800300161304009809d20d200ac23b804d1652419a01cc089205500ae7b7986b20d10096a65800a804302fc04d400b8016006c010905680474f547b74021abf2010a005c00b079641b482b801b0006002c824809d0026013400985570076008c02e84b1207605b4141802127a622140cd88f52c5a0da4015402380ba12c4ba7819b2a864f4a005c03f0036027400581fb009650e4445887f004657f4a6f8024804702740fd9439111e22bc445887f0026005487690e900723e5c0aa81e304de01e403090be802b551ca6f95271f6605b4137803d00f23e3a005c03f0036000c25e8013013a013400590e1221e442c884803d0029002e0458003097a009401d805f0db200f4005839f08ca11a429f855b0ab201042e78023002a048c1209130804744a4baf8c6504de008a012d0ed21d2439c01c802480bf01742589133015244b2026c08b097a01a42a886d9073d00fe04e803f03f6006c021804b81564382021d439111621fc82495471edd00fe00980030dc60274034801b007e09ec0258043034e41a2025d72f2211010e0f7943902de222c28590e6807f004c00186e3013a01a400d84bd20ce00fc870910b212e1dfc00a403f896201748249069007602a200ac423002900e601e90ec805705b493c40258baa0092005c00b097a1b6401c402582de017425884250106069c2a093d9043e07ba00ad7b1128622249fe86cb0141004e824801300be00ac1e580251d9e00f400586d92bde067caa3801511063cdc05f88af035a3c1a01ccfc92c0a09bc47d828b008500ae009805f007200ac79c8f370baa069c2a0809329d900ae01c803b0026017c00584bd0db2025476793d5005500e6009802580be01346cc401380be00f400586d900260f2c01c808d07ba005428e8191007e4a7444191931102225c43e916907960f7400584bd0db2012c2829385004a27ac2328fa3073e01042d38ef280970f2c005803d22123eb477980bf299630bc0cf85b1214644ac3b78bbe807f4a7443e888907960f7401f800b097a00f436c960527aa45bc232923d054601044f583c900950056046915708ca4eb4a0a818f002900e602f8013001600e405d83cb1c260c046d7403980be002c01e86d90bca455c1dc8481017e6244040841d15dd004e02f80130072002c01e84bd0132023436c929d02ce21f4441919300ee44a4885850524a630bc30185cf025501de4a18889001612f401e86d900ee02846179108813302ec70a8e131c0611dc04c40398026029c015c08d013a017c00584bd0db2025401580390157442cc358fa2814f027402f800b097a1b6404a804d1c0600ac01cc0710071004e02f80a70156017400584bd171a44a40b991310bd6004a055c05d001602ec70a82c52836384a053c05d096200fc00584bd0db2027404a81fb014e0f749e940a7813a002c25e86d9012a07eca1c888b114a013417c8e1480ef22242e7800b097a1b640d3945b00ee0a8c29f804b073e022c915921a80bf412402f8ef4814312d40d385d50a824ed4a2d405f8142415c00d80a720da059c9e280ad20d64a74441919302ce017c0559066815b01745c6906881571414a1540a781420a3a052c61124a5028e0d396a28143412483680a12996006c04480a30abe5cbc78390a726b6059c305843c814740ac77a80a302ce3bcc29795b10cbe532c046906720d6013c305881f2f0210f2051d67f110622bc83481a720c25a8a050c01b0112027e04697d2813702ec6f1409996524d02044c0bf0005012623e8041180a01245a2803d0db202fc16993cd097a08047798511010a169c2d7815f2662012c017924905b6612c04481e113ea490a04bc9bd169102560458551073d024e03b887c811f1b6400584bd007a2e7c41d986c811301eca0e406f801600f477980bf185e169c20e861900de4cc200ec00b097a00f436c85ab0b6e0e7c928801c810f002c01e85eb185d004604e81bb008a532c7798477021225f420e8619010e32e404481a7002205b4867408998e231dc3478c74810f306460b8c13176a1a3c6b0402b817e002a00fc00b097a00f436c820100ea02fc02493cd08fa301416987a3173e00ac277896129620e7ca59829906fa007c0ae83d4810b0b4c23e80bf04da3bca040c00b007a1b6441395ed27fe1c3c14981d08073063c04e81bb0db2002c25e803d29963bccad88c2f0cbe032c20e861900720e7c1f1930f0a4a052a01cc9e300722852038c6d9007a57b4149800b104e1c3ca658ef308ee56c40388c2f0cbe19043cf85250a6e60ec00e407d8aa2022c1cf830d02390146028917c80ef12d401e88891286028c2d182a31066007203ad3cd05a618cc28f40738db2002c25e8077279901be04589f5032a278a036d1ab236e041a027c2c9009e0a7c20885e500da) (ReplayFast.packedGroup 5 0xd43038613004900a62828423096e020c3048617004a238c36a8969018e13aa012c5430a8a244a007d2530a0a4a740b388832326007c00184750b9e53fc2ba85430a8a1ecc7e986091225001e8378005000e003c83580a51fa5003e0028003201e44ac8cf80bf2145001e06c8003003e001c00790e6800f0804003400f8006007c83780051de6149c25c847701b208245748029001e43ac89880251f6100a67fd8f5b202200960e18006801f001400f800301b21d3c8cf800f006243b2007c0bf0402422a002c01f000a532c0124005808e007c00180bf097256c477980d9011a00b401280130022197c85493cd05a600140078639046200a42f287d91076025a012c02520dd00b60128003003e11dc9be801120dd009600f800301b200b40468167004a02fcad884771de612e4299802f040a098c3c087f1185100be04e87190586011c033802f30420484071902b0556276c0c8818f05260bdcad191a4805f1b6cbd4914f125601fa016c003017e00ae815805920d9009694e887d1112000c05f8023a056623c834401f81120094009906d00060044011816701b2023401e86d9277200ac0c8801f08fa4f3403a8ab323460d8400e89fb13ce27fcafa868f1f61007e0c8801f002100ae0018011097a1b6406c808b073e156403a40238006009425e802b0db2025482b8037004500ae012801320d9009683780252055009e219800b20dd009694e887d11122dbc82b40098012004c1294021802641ba00dd7c716dd004e00d80131fa6022481593bb1106464c43e88890022000c04686e317ce018c23e82d320ae017407c93d91ede41a4045805525e217e4833816f08f6610c2e7880f048a50aa009c0130112006c833972f2055005685189412149004e008800305a614349e6860325a64ca40448b7b097a006c835902b1dea4b9c13d876502ce02544c48f6f0916261a008d0490017005400880210056094c00584c1013a11dc77995b10a5e197c00986d9007a02fc02085a70b5e4cc43a3802f05b61b6400594cb007a0234c48806f00f61e9c4118a30802700ac1298015004200ec89680bf02de521c8548883115e004c7d9819f0359004e010802b007600548969487110622bc44288f50026002c1298011017e42a4066855700d6434c11d802c802b0044010802b0026094c00585e53082023402284771de656c403280bf185e0104297865f004e038c8548737009e207c03689bd037d00460158253001611dc01c80410bd60274009802b04a601340fd800b08ee0094164803900e201042e7803d0042023400a80110c32220c0a892d08073002c01582531de6149c23b80210982))) (q (ReplayFast.packedGroup 4 0x4f3416987cd000257c489d800f22660ec40b795dd1f66220c0cf88af03590056815808d013a030400a904900023bd41558719011a4b4c0298c0527723f4c9dd919f10fa2f2c8864015a0924f34301896720d900360008593013e00348458f0705a64b4c27d801480273cfc0098f3c801b027c2c98001013a00340128013002212f400f847d05a6010427d894100e606ec0148f371d9e15dc2c195f480534b4c2f54025800243bc79f82d325a613ec4a0912e803f0004876805b001d003604f800d2be2623c44892a5111621fc15580012bba561c007cf3d21da4b4c896400d8002027cc47888b10fe003caee801f005200340124029848608fa007c00f013d007e00f8759047d00967708ffb25a6403a00fc2ab034e027c25a9461001f09cc7e9800d980a4122003c0011de900162f580408003007c00180d91de611dc00280010022532c0188b190402010427685e501090006001801f1de6149c0008007253a21f44a19069096e069c2d240078002000c05f90ab253a220c4578167014644d2000d06f0006000400f8007017e11dc25c85e5295e00aa003c005000602fc8378fd32056467c8354001803e000c06c906f000e000400690488003419c94e888710fa108c3368005003e000c779852708964e149298001121a243c0078029202a) (q (ReplayFast.packedGroup 3 0x2d473680171bae000c05f800320560004219800b20de001c000822f000a3f4c13993bb233e0ac443e88891ede415c835823d00450016000822f0556001c02280050866002c004806708ee56c425c8f6f00660d7c03e847500a2419c2e7805720750026000822f1ede415c00d82b102de09bcb0c90670aa20062002c001004e0004815906d00760242000c01500120004006801520560044046847d279a0b4c3e6800f0c42001479f8f39007a1b640208073038a00748ab8ecf032257d2002d3cd27720b4c23e809d25a6144483780050092023a002c47d0009003e0088001001e004a008c01121dd003e16985110042) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38173 : (runProg 6 (evenMask 217) (s38173,get4 s38173 0) p38173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h68 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s38173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3149 121),Z7528,(R u1 Z3 1)⟩,⟨Z913,Z4180,Z913,Z913⟩,⟨(R u91 Z1597 91),Z5124,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,Z7001,Z2537,Z2537⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3375,(R (R Z7628 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,Z4364,Z1114,Z1114⟩,⟨(R u68 Z1863 68),Z5293,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2657,Z7113,Z2657,Z2657⟩⟩,⟨⟨Z506,Z3637,Z7764,Z506⟩,⟨Z1245,Z4560,Z1245,Z1245⟩,⟨Z2126,Z5596,Z2126,Z2126⟩,⟨Z2783,Z7228,Z2783,Z2783⟩⟩,⟨⟨Z705,Z3837,Z705,Z705⟩,⟨Z1501,Z4908,Z1501,Z1501⟩,⟨Z2367,Z6896,Z2367,Z2367⟩,⟨Z2897,Z7337,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3201,Z7559,(R u65 Z25 65)⟩,⟨Z935,Z4228,Z935,Z935⟩,⟨(R (R Z1658 u80 80) u128 128),Z5151,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2573,Z7028,Z2573,Z2573⟩⟩,⟨⟨(R Z323 u8 8),Z3439,Z7662,(R Z323 u8 8)⟩,⟨(R Z1146 u85 85),Z4412,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5372,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2677,Z7139,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z555 91),Z3696,(R (R Z7799 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1353,Z4612,Z1353,Z1353⟩,⟨(R Z2167 u108 108),Z5748,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2813,Z7251,Z2813,Z2813⟩⟩,⟨⟨(R u16 Z728 16),Z3880,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1517,Z4988,Z1517,Z1517⟩,⟨Z2404,Z6914,Z2404,Z2404⟩,⟨(R u121 Z2939 121),Z7360,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3260 u123 123) u128 128),(R (R Z7585 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1000,Z4268,Z1000,Z1000⟩,⟨(R Z1759 u102 102),Z5177,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2591,Z7056,Z2591,Z2591⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3538,Z7691,(R (R u72 Z403 72) u80 80)⟩,⟨(R Z1196 u85 85),Z4470,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),Z5417,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2695,Z7174,Z2695,Z2695⟩⟩,⟨⟨Z648,Z3749,Z7837,Z648⟩,⟨(R u27 Z1396 27),Z4662,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z5780,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2853,Z7279,Z2853,Z2853⟩⟩,⟨⟨(R Z775 u80 80),Z4098,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1539,Z5070,Z1539,Z1539⟩,⟨Z2428,Z6951,Z2428,Z2428⟩,⟨(R u121 Z2974 121),Z7390,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3279 64),(R (R Z7606 u21 21) u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1030,Z4314,Z1030,Z1030⟩,⟨Z1815,Z5235,Z1815,Z1815⟩,⟨Z2639,Z7093,Z2639,Z2639⟩⟩,⟨⟨Z478,Z3577,(R (R Z7734 u44 44) u108 108),Z478⟩,⟨(R Z1224 u8 8),Z4522,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u72 Z2056 72),Z5482,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u101 Z2740 101),(R (R Z7208 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z679,Z3799,Z679,Z679⟩,⟨(R u91 Z1428 91),Z4700,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2330,Z5853,Z2330,Z2330⟩,⟨(R u64 Z2870 64),Z7317,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u65 Z866 65),Z4144,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z5092,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u64 (R u16 Z2451 16) 64),(R (R Z6969 u21 21) u85 85),(R u64 (R u16 Z2451 16) 64),(R u64 (R u16 Z2451 16) 64)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7504,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3160 64),(R (R Z7539 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z920,Z4188,Z920,Z920⟩,⟨(R u16 Z1620 16),Z5132,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2551,Z7005,Z2551,Z2551⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3382,Z7643,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1134,Z4378,Z1134,Z1134⟩,⟨(R u37 Z1881 37),Z5297,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2661,Z7118,Z2661,Z2661⟩⟩,⟨⟨Z510,Z3644,(R (R Z7776 u44 44) u108 108),Z510⟩,⟨Z1307,Z4574,Z1307,Z1307⟩,⟨Z2137,Z5636,Z2137,Z2137⟩,⟨Z2792,Z7232,Z2792,Z2792⟩⟩,⟨⟨Z715,Z3854,Z715,Z715⟩,⟨Z1505,Z4918,Z1505,Z1505⟩,⟨(R Z2376 u102 102),Z6901,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z2906 u128 128),Z7341,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3205 u128 128),(R (R Z7569 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4238,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5155,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2579,Z7039,Z2579,Z2579⟩⟩,⟨⟨(R u72 Z335 72),Z3449,(R (R Z7670 u44 44) u108 108),(R u72 Z335 72)⟩,⟨Z1157,Z4428,Z1157,Z1157⟩,⟨(R u37 Z1961 37),Z5379,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2681,(R (R Z7153 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z565,Z3713,(R (R Z7818 u44 44) u108 108),Z565⟩,⟨(R Z1357 u89 89),Z4626,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5752,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2824,Z7257,Z2824,Z2824⟩⟩,⟨⟨Z739,Z4050,Z739,Z739⟩,⟨Z1525,Z5036,Z1525,Z1525⟩,⟨Z2411,Z6921,Z2411,Z2411⟩,⟨Z2946,Z7371,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3267 64),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1011,Z4276,Z1011,Z1011⟩,⟨(R Z1763 u102 102),Z5181,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2597,Z7063,Z2597,Z2597⟩⟩,⟨⟨(R u1 Z417 1),Z3546,Z7701,(R u1 Z417 1)⟩,⟨Z1201,Z4486,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z5441,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2699,Z7178,Z2699,Z2699⟩⟩,⟨⟨Z666,Z3755,Z7846,Z666⟩,⟨(R u27 Z1400 27),Z4670,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z5788,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2857,Z7284,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z783 16),Z4112,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1543,Z5076,Z1543,Z1543⟩,⟨Z2432,Z6955,Z2432,Z2432⟩,⟨(R u121 Z2978 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3283 64),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u65 Z125 65)⟩,⟨(R u68 Z1034 68),Z4324,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1821,Z5244,Z1821,Z1821⟩,⟨(R Z2645 u123 123),(R (R Z7098 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z484,Z3591,(R (R Z7749 u44 44) u108 108),Z484⟩,⟨Z1231,Z4530,Z1231,Z1231⟩,⟨(R u57 Z2070 57),Z5494,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2758,Z7213,Z2758,Z2758⟩⟩,⟨⟨(R u16 Z683 16),Z3811,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1447,Z4712,Z1447,Z1447⟩,⟨Z2345,Z5863,Z2345,Z2345⟩,⟨(R u64 Z2874 64),(R (R Z7322 u21 21) u85 85),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,⟨(R u27 Z1566 27),Z5098,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6979,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨(R u57 Z3112 57),Z7509,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3173 64),(R (R Z7547 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z926,Z4204,Z926,Z926⟩,⟨(R u64 (R u16 Z1626 16) 64),Z5136,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨Z2557,Z7013,Z2557,Z2557⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3388,Z7648,(R (R Z270 u8 8) u38 38)⟩,⟨Z1138,Z4388,Z1138,Z1138⟩,⟨(R u101 Z1895 101),Z5321,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2665,Z7128,Z2665,Z2665⟩⟩,⟨⟨(R u27 Z522 27),Z3661,(R (R Z7780 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R Z1330 u25 25),Z4584,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2152,Z5690,Z2152,Z2152⟩,⟨(R Z2802 u102 102),Z7236,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z719 u80 80),Z3862,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1509,Z4925,Z1509,Z1509⟩,⟨(R Z2381 u102 102),Z6906,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z2910 u128 128),Z7347,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3210 u128 128),(R (R Z7574 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4246,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5163,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2583,Z7043,Z2583,Z2583⟩⟩,⟨⟨(R u72 Z383 72),Z3475,Z7676,(R u72 Z383 72)⟩,⟨Z1173,Z4444,Z1173,Z1173⟩,⟨(R u37 Z1971 37),Z5401,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2686,Z7158,Z2686,Z2686⟩⟩,⟨⟨(R u68 Z605 68),Z3719,(R (R Z7823 u44 44) u108 108),(R u68 Z605 68)⟩,⟨(R u91 Z1380 91),Z4644,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z5767,Z2211,Z2211⟩,⟨Z2831,Z7266,Z2831,Z2831⟩⟩,⟨⟨Z765,Z4074,Z765,Z765⟩,⟨Z1529,Z5060,Z1529,Z1529⟩,⟨Z2415,Z6926,Z2415,Z2415⟩,⟨(R u57 Z2950 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3271 64),(R (R Z7594 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R u68 Z1018 68),Z4292,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1787,Z5190,Z1787,Z1787⟩,⟨Z2606,Z7083,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z443 65),Z3564,(R (R Z7714 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1206,Z4496,Z1206,Z1206⟩,⟨(R (R Z2033 u8 8) u38 38),Z5461,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u37 Z2708 37),Z7182,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z671,Z3775,Z671,Z671⟩,⟨(R u27 Z1404 27),Z4680,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z5840,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u64 Z2861 64),(R (R Z7307 u21 21) u85 85),(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R u16 Z790 16),Z4122,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1547,Z5082,Z1547,Z1547⟩,⟨Z2437,(R (R Z6960 u21 21) u85 85),Z2437,Z2437⟩,⟨(R u121 Z2982 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3290 64),(R (R Z7618 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z1106,Z4336,Z1106,Z1106⟩,⟨Z1845,Z5258,Z1845,Z1845⟩,⟨Z2649,(R (R Z7102 u21 21) u85 85),Z2649,Z2649⟩⟩,⟨⟨Z491,Z3599,Z7754,Z491⟩,⟨Z1236,Z4540,Z1236,Z1236⟩,⟨(R u121 Z2100 121),Z5507,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2768,(R (R Z7218 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z687 16),Z3817,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1477,Z4720,Z1477,Z1477⟩,⟨(R Z2353 u38 38),Z5872,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2878,(R (R Z7326 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z904,Z4162,Z904,Z904⟩,⟨(R u91 Z1580 91),Z5103,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6986,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨(R u57 Z3124 57),(R (R Z7515 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3183,Z7552,(R u65 Z21 65)⟩,⟨Z931,Z4216,Z931,Z931⟩,⟨(R Z1654 u128 128),Z5145,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2563,(R (R Z7019 u44 44) u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u72 Z287 72),Z3417,Z7655,(R u72 Z287 72)⟩,⟨(R Z1142 u85 85),Z4404,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1899 101),Z5356,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2673,Z7133,Z2673,Z2673⟩⟩,⟨⟨(R u91 Z546 91),Z3690,Z7788,(R u91 Z546 91)⟩,⟨Z1347,Z4598,Z1347,Z1347⟩,⟨Z2163,Z5735,Z2163,Z2163⟩,⟨Z2806,Z7244,Z2806,Z2806⟩⟩,⟨⟨(R Z723 u80 80),Z3868,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1513,Z4945,Z1513,Z1513⟩,⟨Z2389,(R (R Z6910 u44 44) u108 108),Z2389,Z2389⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7356,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3237 u59 59),(R (R Z7579 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4256,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),Z5173,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2587,Z7050,Z2587,Z2587⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3509,Z7683,(R u72 (R u68 Z391 68) 72)⟩,⟨Z1184,Z4456,Z1184,Z1184⟩,⟨(R u101 Z1985 101),Z5408,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2691,Z7165,Z2691,Z2691⟩⟩,⟨⟨Z640,Z3742,(R (R Z7828 u44 44) u108 108),Z640⟩,⟨(R u91 Z1390 91),Z4656,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5775,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2839,(R (R Z7273 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R Z771 u80 80),Z4084,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1533,Z5065,Z1533,Z1533⟩,⟨Z2420,(R (R Z6946 u21 21) u85 85),Z2420,Z2420⟩,⟨(R u57 Z2954 57),Z7385,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3275 64),(R (R Z7600 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z1026,Z4304,Z1026,Z1026⟩,⟨Z1811,Z5196,Z1811,Z1811⟩,⟨Z2623,(R (R Z7088 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z459,Z3570,Z7719,Z459⟩,⟨Z1214,Z4512,Z1214,Z1214⟩,⟨(R u72 Z2046 72),Z5469,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u101 Z2729 101),Z7203,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u16 Z675 16),Z3786,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1424 91),Z4688,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z5849,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2866,Z7311,Z2866,Z2866⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4132,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1551,Z5086,Z1551,Z1551⟩,⟨(R u16 Z2444 16),(R (R Z6965 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R Z7498 u21 21) u85 85),(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3339,(R (R Z7623 u21 21) u85 85),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1110,Z4348,Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z5276,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2653,Z7108,Z2653,Z2653⟩⟩,⟨⟨Z499,Z3620,Z7759,Z499⟩,⟨(R u72 Z1241 72),Z4548,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2112,Z5550,Z2112,Z2112⟩,⟨(R Z2777 u38 38),(R (R Z7222 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z691,Z3825,Z691,Z691⟩,⟨(R Z1496 u89 89),Z4728,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2358,(R (R Z6888 u21 21) u85 85),Z2358,Z2358⟩,⟨Z2889,(R (R Z7330 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z908,Z4172,Z908,Z908⟩,⟨(R u91 Z1590 91),Z5116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),Z6995,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 Z3138 121),Z7522,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3150 121),Z7529,(R u1 Z4 1)⟩,⟨Z914,Z4182,Z914,Z914⟩,⟨(R u91 Z1598 91),Z5125,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R (R Z7002 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3376,(R (R Z7630 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1115,Z4368,Z1115,Z1115⟩,⟨(R Z1865 u108 108),Z5294,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2658,Z7114,Z2658,Z2658⟩⟩,⟨⟨Z507,Z3639,Z7766,Z507⟩,⟨(R u72 Z1246 72),Z4564,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2134,Z5601,Z2134,Z2134⟩,⟨Z2784,Z7229,Z2784,Z2784⟩⟩,⟨⟨Z706,Z3839,Z706,Z706⟩,⟨Z1502,Z4909,Z1502,Z1502⟩,⟨Z2368,Z6897,Z2368,Z2368⟩,⟨Z2898,Z7338,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3202,Z7564,(R u65 Z26 65)⟩,⟨Z936,Z4230,Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5152,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2574,Z7029,Z2574,Z2574⟩⟩,⟨⟨(R Z324 u8 8),Z3441,(R (R Z7667 u44 44) u108 108),(R Z324 u8 8)⟩,⟨Z1148,Z4416,Z1148,Z1148⟩,⟨Z1958,Z5376,Z1958,Z1958⟩,⟨Z2678,(R (R Z7145 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u91 Z557 91),Z3706,(R (R Z7800 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R Z1354 u89 89),Z4616,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2168,Z5749,Z2168,Z2168⟩,⟨Z2815,Z7252,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z729 16),Z3881,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,Z4995,Z1518,Z1518⟩,⟨Z2406,Z6918,Z2406,Z2406⟩,⟨(R u121 Z2940 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3262 u123 123) u128 128),(R (R Z7586 u21 21) u85 85),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1002,Z4270,Z1002,Z1002⟩,⟨(R Z1760 u102 102),Z5178,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2592,Z7057,Z2592,Z2592⟩⟩,⟨⟨Z406,Z3539,Z7693,Z406⟩,⟨(R Z1197 u85 85),Z4472,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1997 101),Z5431,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2696,(R (R Z7175 u21 21) u85 85),Z2696,Z2696⟩⟩,⟨⟨Z656,Z3750,Z7838,Z656⟩,⟨(R u27 Z1397 27),Z4664,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),Z5782,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2854,Z7280,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z778 16),Z4100,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1540,Z5072,Z1540,Z1540⟩,⟨Z2429,(R (R Z6952 u44 44) u108 108),Z2429,Z2429⟩,⟨(R u121 Z2975 121),Z7392,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3280 64),(R (R Z7609 u21 21) u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1031 68),Z4316,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1817,Z5240,Z1817,Z1817⟩,⟨(R Z2641 u123 123),(R (R Z7095 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z480,Z3578,Z7737,Z480⟩,⟨(R Z1225 u8 8),Z4524,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u72 Z2057 72),Z5488,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2753,Z7209,Z2753,Z2753⟩⟩,⟨⟨Z680,Z3805,Z680,Z680⟩,⟨(R u91 Z1429 91),Z4704,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨Z2871,Z7318,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z872 65),Z4146,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1559 27),Z5093,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u64 (R u16 Z2455 16) 64),(R (R Z6975 u44 44) u108 108),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,⟨Z3105,(R (R Z7505 u44 44) u108 108),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3166,Z7540,(R u1 Z9 1)⟩,⟨Z921,Z4192,Z921,Z921⟩,⟨(R u64 Z1621 64),Z5133,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2553,Z7010,Z2553,Z2553⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3384,(R (R Z7645 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1135,Z4380,Z1135,Z1135⟩,⟨(R u37 Z1885 37),Z5299,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2662,(R (R Z7121 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z511,Z3645,(R (R Z7777 u44 44) u108 108),Z511⟩,⟨Z1321,Z4576,Z1321,Z1321⟩,⟨(R Z2140 u44 44),Z5656,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2794,Z7233,Z2794,Z2794⟩⟩,⟨⟨Z716,Z3858,Z716,Z716⟩,⟨Z1506,Z4919,Z1506,Z1506⟩,⟨(R Z2377 u102 102),Z6903,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z2907 u128 128),Z7343,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3206 u128 128),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u65 Z30 65)⟩,⟨(R u91 Z964 91),Z4240,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5156,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2580,(R (R Z7040 u21 21) u85 85),Z2580,Z2580⟩⟩,⟨⟨Z352,Z3469,(R (R Z7671 u44 44) u108 108),Z352⟩,⟨Z1158,Z4432,Z1158,Z1158⟩,⟨(R u37 Z1962 37),Z5381,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2682,(R (R Z7154 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u16 Z577 16),Z3715,(R (R Z7819 u44 44) u108 108),(R u16 Z577 16)⟩,⟨(R Z1358 u89 89),Z4628,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5754,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2827,Z7259,Z2827,Z2827⟩⟩,⟨⟨Z742,Z4052,Z742,Z742⟩,⟨Z1526,Z5037,Z1526,Z1526⟩,⟨Z2412,Z6922,Z2412,Z2412⟩,⟨(R u57 Z2947 57),Z7374,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3268 64),(R (R Z7591 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R Z1013 u4 4),Z4280,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨Z2598,Z7064,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z434 65),Z3550,(R (R Z7705 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1202,Z4488,Z1202,Z1202⟩,⟨Z2011,Z5443,Z2011,Z2011⟩,⟨Z2700,Z7179,Z2700,Z2700⟩⟩,⟨⟨Z668,Z3756,Z7849,Z668⟩,⟨(R u27 Z1401 27),Z4672,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z5796,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2858,Z7287,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z784 16),Z4114,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1544,Z5078,Z1544,Z1544⟩,⟨Z2433,Z6956,Z2433,Z2433⟩,⟨(R u121 Z2979 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3284 64),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u65 Z126 65)⟩,⟨(R u68 Z1035 68),Z4326,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1824,Z5251,Z1824,Z1824⟩,⟨(R Z2646 u123 123),(R (R Z7099 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z486,Z3593,(R (R Z7750 u44 44) u108 108),Z486⟩,⟨Z1232,Z4532,Z1232,Z1232⟩,⟨Z2086,Z5496,Z2086,Z2086⟩,⟨Z2762,(R (R Z7215 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z684 16),Z3813,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R (R Z1469 u21 21) u25 25),Z4714,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2348,Z5869,Z2348,Z2348⟩,⟨Z2875,(R (R Z7323 u21 21) u85 85),Z2875,Z2875⟩⟩,⟨⟨Z896,Z4154,Z896,Z896⟩,⟨(R u27 Z1570 27),Z5099,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6980,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨(R u57 Z3117 57),Z7510,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3174 64),(R (R Z7548 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z927,Z4208,Z927,Z927⟩,⟨Z1634,Z5138,Z1634,Z1634⟩,⟨Z2558,(R (R Z7016 u44 44) u108 108),Z2558,Z2558⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3390,Z7649,(R (R Z271 u8 8) u38 38)⟩,⟨Z1139,Z4396,Z1139,Z1139⟩,⟨(R u101 Z1896 101),Z5328,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2666,(R (R Z7130 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u27 Z531 27),Z3663,Z7782,(R u27 Z531 27)⟩,⟨(R Z1331 u25 25),Z4588,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2160,Z5691,Z2160,Z2160⟩,⟨(R Z2803 u102 102),Z7238,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z720 u80 80),Z3863,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1510,Z4930,Z1510,Z1510⟩,⟨Z2382,Z6907,Z2382,Z2382⟩,⟨(R Z2911 u128 128),Z7349,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,(R (R Z7575 u21 21) u85 85),(R u65 Z34 65)⟩,⟨(R u91 Z973 91),Z4248,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,Z5165,Z1712,Z1712⟩,⟨Z2584,(R (R Z7046 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3489,Z7679,(R u72 (R u68 Z385 68) 72)⟩,⟨(R Z1174 u21 21),Z4446,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1972 37),Z5403,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2687,Z7159,Z2687,Z2687⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3721,(R (R Z7824 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1381 91),Z4648,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z5772,Z2214,Z2214⟩,⟨Z2833,Z7269,Z2833,Z2833⟩⟩,⟨⟨Z766,Z4076,Z766,Z766⟩,⟨Z1530,Z5061,Z1530,Z1530⟩,⟨Z2416,Z6927,Z2416,Z2416⟩,⟨(R u57 Z2951 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3272 64),(R (R Z7595 u21 21) u85 85),(R u65 Z70 65)⟩,⟨Z1019,Z4296,Z1019,Z1019⟩,⟨Z1788,Z5191,Z1788,Z1788⟩,⟨(R Z2616 u59 59),Z7084,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u65 Z447 65),Z3566,(R (R Z7715 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1208,Z4500,Z1208,Z1208⟩,⟨(R (R Z2034 u8 8) u38 38),Z5462,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u37 Z2712 37),Z7183,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u16 Z672 16),Z3776,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1421 91),Z4682,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z5841,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2862,Z7308,Z2862,Z2862⟩⟩,⟨⟨(R u16 Z796 16),Z4124,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1548,Z5083,Z1548,Z1548⟩,⟨(R u64 Z2438 64),(R (R Z6961 u21 21) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z2998,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3322,(R (R Z7619 u21 21) u85 85),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1107,Z4342,Z1107,Z1107⟩,⟨(R u68 Z1848 68),Z5261,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2650,(R (R Z7103 u21 21) u85 85),Z2650,Z2650⟩⟩,⟨⟨Z496,Z3602,Z7755,Z496⟩,⟨(R u72 Z1237 72),Z4542,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u121 Z2102 121),Z5508,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2771,(R (R Z7219 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨Z688,Z3818,Z688,Z688⟩,⟨Z1483,Z4722,Z1483,Z1483⟩,⟨(R Z2354 u38 38),Z6884,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u64 Z2879 64),(R (R Z7327 u21 21) u85 85),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z905,Z4164,Z905,Z905⟩,⟨(R u91 Z1584 91),Z5111,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z6988,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3132 121),Z7516,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3192,Z7554,(R u65 Z22 65)⟩,⟨Z932,Z4220,Z932,Z932⟩,⟨(R (R Z1655 u80 80) u128 128),Z5146,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2568,(R (R Z7020 u44 44) u108 108),Z2568,Z2568⟩⟩,⟨⟨(R Z298 u102 102),Z3432,Z7656,(R Z298 u102 102)⟩,⟨(R Z1143 u85 85),Z4406,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1901 101),Z5358,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2674,Z7134,Z2674,Z2674⟩⟩,⟨⟨(R u91 Z548 91),Z3691,Z7791,(R u91 Z548 91)⟩,⟨Z1350,Z4600,Z1350,Z1350⟩,⟨(R Z2164 u108 108),Z5736,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2808,Z7245,Z2808,Z2808⟩⟩,⟨⟨Z724,Z3873,Z724,Z724⟩,⟨Z1514,Z4979,Z1514,Z1514⟩,⟨Z2392,Z6911,Z2392,Z2392⟩,⟨(R u121 Z2931 121),Z7357,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3251,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u1 Z42 1)⟩,⟨Z985,Z4258,Z985,Z985⟩,⟨(R Z1735 u38 38),Z5174,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2588,Z7051,Z2588,Z2588⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3510,Z7685,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1193,Z4460,Z1193,Z1193⟩,⟨(R u101 Z1986 101),Z5409,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2692,Z7167,Z2692,Z2692⟩⟩,⟨⟨Z642,Z3743,(R (R Z7830 u44 44) u108 108),Z642⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4658,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5776,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2840,(R (R Z7274 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z772 u80 80),Z4088,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1535,Z5066,Z1535,Z1535⟩,⟨Z2421,Z6948,Z2421,Z2421⟩,⟨(R u57 Z2955 57),Z7386,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3276 64),(R (R Z7601 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u68 Z1027 68),Z4306,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1812,Z5201,Z1812,Z1812⟩,⟨Z2626,Z7089,Z2626,Z2626⟩⟩,⟨⟨Z471,Z3572,Z7721,Z471⟩,⟨Z1216,Z4516,Z1216,Z1216⟩,⟨(R u72 Z2047 72),Z5472,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u101 Z2732 101),Z7204,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z676,Z3789,Z676,Z676⟩,⟨(R u91 Z1425 91),Z4690,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z5850,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u64 Z2867 64),(R (R Z7313 u44 44) u108 108),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4134,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1552,Z5089,Z1552,Z1552⟩,⟨(R u64 (R u16 Z2445 16) 64),(R (R Z6966 u21 21) u85 85),(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7499 u21 21) u85 85),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3341,(R (R Z7624 u21 21) u85 85),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1111,Z4354,Z1111,Z1111⟩,⟨Z1856,Z5278,Z1856,Z1856⟩,⟨Z2654,Z7109,Z2654,Z2654⟩⟩,⟨⟨Z500,Z3632,Z7760,Z500⟩,⟨Z1242,Z4550,Z1242,Z1242⟩,⟨Z2117,Z5568,Z2117,Z2117⟩,⟨(R Z2778 u38 38),(R (R Z7223 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z702,Z3830,Z702,Z702⟩,⟨(R (R Z1498 u85 85) u89 89),Z4730,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2361,Z6890,Z2361,Z2361⟩,⟨Z2891,Z7332,Z2891,Z2891⟩⟩,⟨⟨Z909,Z4174,Z909,Z909⟩,⟨(R u91 Z1591 91),Z5120,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),Z6996,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3142 121),(R (R Z7524 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3155,(R (R Z7532 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z916,Z4184,Z916,Z916⟩,⟨Z1603,Z5127,Z1603,Z1603⟩,⟨Z2544,Z7003,Z2544,Z2544⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3378,(R (R Z7636 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1132,Z4372,Z1132,Z1132⟩,⟨(R u37 Z1879 37),Z5295,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2659,Z7115,Z2659,Z2659⟩⟩,⟨⟨Z508,Z3641,(R (R Z7769 u44 44) u108 108),Z508⟩,⟨(R u72 Z1247 72),Z4568,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2135,Z5616,Z2135,Z2135⟩,⟨Z2788,Z7230,Z2788,Z2788⟩⟩,⟨⟨Z707,Z3840,Z707,Z707⟩,⟨Z1503,Z4914,Z1503,Z1503⟩,⟨Z2371,Z6898,Z2371,Z2371⟩,⟨Z2901,Z7339,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3203,(R (R Z7567 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),Z4232,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5153,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2577,Z7031,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z331 72),Z3443,(R (R Z7668 u44 44) u108 108),(R u72 Z331 72)⟩,⟨Z1154,Z4420,Z1154,Z1154⟩,⟨(R u37 Z1959 37),Z5377,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2679,Z7149,Z2679,Z2679⟩⟩,⟨⟨(R u91 Z558 91),Z3707,Z7809,(R u91 Z558 91)⟩,⟨(R Z1355 u89 89),Z4620,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2169 u108 108),Z5750,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2819,Z7253,Z2819,Z2819⟩⟩,⟨⟨(R u16 Z732 16),Z3882,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,Z4999,Z1519,Z1519⟩,⟨Z2407,(R (R Z6919 u21 21) u85 85),Z2407,Z2407⟩,⟨(R u121 Z2942 121),Z7367,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3265 64),(R (R Z7588 u21 21) u85 85),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1004,Z4272,Z1004,Z1004⟩,⟨(R Z1761 u102 102),Z5179,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2593,Z7058,Z2593,Z2593⟩⟩,⟨⟨(R u1 Z411 1),Z3540,Z7695,(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),Z4476,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1998 101),Z5432,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2697,Z7176,Z2697,Z2697⟩⟩,⟨⟨Z657,Z3752,Z7843,Z657⟩,⟨(R u27 Z1398 27),Z4666,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z5783,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2855,Z7281,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z780 16),Z4108,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1541,Z5073,Z1541,Z1541⟩,⟨Z2430,Z6953,Z2430,Z2430⟩,⟨(R u121 Z2976 121),Z7393,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3281 64),(R (R Z7610 u21 21) u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1032 68),Z4318,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R Z2642 u123 123),(R (R Z7096 u21 21) u85 85),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z481,Z3579,Z7744,Z481⟩,⟨(R Z1227 u8 8),Z4526,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2058 u102 102),Z5490,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2754,Z7210,Z2754,Z2754⟩⟩,⟨⟨Z681,Z3809,Z681,Z681⟩,⟨(R u91 Z1430 91),Z4708,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z5857,Z2341,Z2341⟩,⟨Z2872,(R (R Z7320 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4148,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1564 27),Z5095,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z6977,Z2463,Z2463⟩,⟨(R u57 Z3106 57),Z7506,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3167,Z7543,(R u1 Z10 1)⟩,⟨Z922,Z4196,Z922,Z922⟩,⟨(R u64 (R u16 Z1622 16) 64),Z5134,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨Z2554,Z7011,Z2554,Z2554⟩⟩,⟨⟨Z247,Z3385,Z7646,Z247⟩,⟨Z1136,Z4382,Z1136,Z1136⟩,⟨(R (R u37 Z1888 37) u38 38),Z5300,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2663,Z7122,Z2663,Z2663⟩⟩,⟨⟨Z512,Z3653,(R (R Z7778 u44 44) u108 108),Z512⟩,⟨Z1324,Z4578,Z1324,Z1324⟩,⟨Z2148,Z5671,Z2148,Z2148⟩,⟨Z2797,Z7234,Z2797,Z2797⟩⟩,⟨⟨Z717,Z3859,Z717,Z717⟩,⟨Z1507,Z4921,Z1507,Z1507⟩,⟨(R Z2379 u102 102),(R (R Z6904 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z2908,Z7344,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3207 u128 128),(R (R Z7572 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z4242,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5158,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2581,Z7041,Z2581,Z2581⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3470,Z7673,(R u72 (R u68 Z380 68) 72)⟩,⟨(R Z1169 u21 21),Z4436,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1969 37),Z5383,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2684,(R (R Z7155 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3716,(R (R Z7820 u44 44) u108 108),(R (R Z589 u4 4) u44 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4636,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5759,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2829,Z7262,Z2829,Z2829⟩⟩,⟨⟨Z761,Z4054,Z761,Z761⟩,⟨Z1527,Z5038,Z1527,Z1527⟩,⟨Z2413,Z6924,Z2413,Z2413⟩,⟨(R u57 Z2948 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3269 64),(R (R Z7592 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R Z1014 u4 4),Z4288,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1773,Z5187,Z1773,Z1773⟩,⟨Z2600,Z7065,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z437 65),Z3551,(R (R Z7712 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1203,Z4490,Z1203,Z1203⟩,⟨Z2028,Z5452,Z2028,Z2028⟩,⟨(R u37 Z2703 37),Z7180,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z669,Z3757,Z669,Z669⟩,⟨(R u27 Z1402 27),Z4676,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z5800,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2859,Z7288,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z787 16),Z4116,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1545,Z5079,Z1545,Z1545⟩,⟨Z2434,Z6957,Z2434,Z2434⟩,⟨(R u121 Z2980 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3285 64),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u65 Z127 65)⟩,⟨Z1037,Z4328,Z1037,Z1037⟩,⟨Z1830,Z5253,Z1830,Z1830⟩,⟨Z2647,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z488,Z3594,(R (R Z7751 u44 44) u108 108),Z488⟩,⟨Z1234,Z4536,Z1234,Z1234⟩,⟨(R u121 Z2093 121),Z5497,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2764,(R (R Z7216 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z685 16),Z3814,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1470 u25 25),Z4716,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2350 u38 38),Z5870,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u64 Z2876 64),(R (R Z7324 u21 21) u85 85),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,⟨(R u27 Z1571 27),Z5100,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6982,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨(R u57 Z3118 57),Z7512,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3175,(R (R Z7549 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z929,Z4210,Z929,Z929⟩,⟨Z1643,Z5141,Z1643,Z1643⟩,⟨Z2560,(R (R Z7017 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R Z272 u38 38),Z3413,Z7650,(R Z272 u38 38)⟩,⟨Z1140,Z4398,Z1140,Z1140⟩,⟨(R u101 Z1897 101),Z5337,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2667,Z7131,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z541 91),Z3670,Z7783,(R u91 Z541 91)⟩,⟨Z1344,Z4592,Z1344,Z1344⟩,⟨Z2161,Z5716,Z2161,Z2161⟩,⟨(R Z2804 u102 102),Z7239,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z721 u80 80),Z3864,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1511,Z4931,Z1511,Z1511⟩,⟨Z2386,Z6908,Z2386,Z2386⟩,⟨(R u57 Z2915 57),Z7351,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3214 64),(R (R Z7576 u21 21) u85 85),Z35⟩,⟨(R u91 Z977 91),Z4252,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1726,Z5171,Z1726,Z1726⟩,⟨Z2585,Z7047,Z2585,Z2585⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3495,Z7680,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1181,Z4448,Z1181,Z1181⟩,⟨(R u37 Z1973 37),Z5404,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2688,Z7160,Z2688,Z2688⟩⟩,⟨⟨Z618,Z3722,(R (R Z7825 u44 44) u108 108),Z618⟩,⟨(R u91 Z1387 91),Z4650,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5773,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2834,Z7270,Z2834,Z2834⟩⟩,⟨⟨Z768,Z4078,Z768,Z768⟩,⟨Z1531,Z5062,Z1531,Z1531⟩,⟨Z2417,Z6928,Z2417,Z2417⟩,⟨(R u57 Z2952 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3273 64),(R (R Z7597 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R u68 Z1021 68),Z4298,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1791,Z5192,Z1791,Z1791⟩,⟨(R Z2618 u59 59),Z7085,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u65 Z450 65),Z3568,(R (R Z7716 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1210,Z4504,Z1210,Z1210⟩,⟨(R (R Z2035 u8 8) u38 38),Z5463,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u37 Z2714 37),Z7184,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u16 Z673 16),Z3780,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1422 91),Z4684,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z5847,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2863,Z7309,Z2863,Z2863⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4126,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1549,Z5084,Z1549,Z1549⟩,⟨(R u16 Z2439 16),(R (R Z6962 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3052,(R (R Z7495 u21 21) u85 85),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3326,(R (R Z7620 u21 21) u85 85),(R u68 Z175 68)⟩,⟨Z1108,Z4344,Z1108,Z1108⟩,⟨Z1850,Z5264,Z1850,Z1850⟩,⟨Z2651,(R (R Z7104 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨Z497,Z3603,Z7756,Z497⟩,⟨(R u72 Z1239 72),Z4544,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u121 Z2106 121),Z5527,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2774 u38 38),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z689,Z3823,Z689,Z689⟩,⟨(R (R Z1494 u85 85) u89 89),Z4724,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2355 u38 38),Z6885,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z2886,(R (R Z7328 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨Z906,Z4166,Z906,Z906⟩,⟨(R u91 Z1585 91),Z5113,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),Z6989,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u121 Z3136 121),Z7519,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3193,Z7555,(R u65 Z23 65)⟩,⟨Z933,Z4222,Z933,Z933⟩,⟨(R (R Z1656 u80 80) u128 128),Z5148,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2570,Z7023,Z2570,Z2570⟩⟩,⟨⟨Z300,Z3433,(R (R Z7660 u44 44) u108 108),Z300⟩,⟨(R Z1144 u85 85),Z4408,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1902 101),Z5366,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2675,Z7135,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z550 91),Z3692,(R (R Z7797 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1351,Z4604,Z1351,Z1351⟩,⟨(R Z2165 u108 108),Z5737,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2810,Z7246,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z725 16),Z3875,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1515,Z4983,Z1515,Z1515⟩,⟨Z2401,Z6912,Z2401,Z2401⟩,⟨(R u121 Z2932 121),Z7358,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3258 u123 123) u128 128),(R (R Z7582 u21 21) u85 85),(R u1 Z43 1)⟩,⟨Z989,Z4260,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5175,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2589,Z7054,Z2589,Z2589⟩⟩,⟨⟨(R u72 Z395 72),Z3512,Z7688,(R u72 Z395 72)⟩,⟨Z1194,Z4464,Z1194,Z1194⟩,⟨(R u101 Z1987 101),Z5412,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2693,Z7168,Z2693,Z2693⟩⟩,⟨⟨Z643,Z3746,Z7833,Z643⟩,⟨Z1394,Z4659,Z1394,Z1394⟩,⟨(R Z2222 u123 123),Z5778,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2841,(R (R Z7275 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z773 u80 80),Z4094,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1537,Z5067,Z1537,Z1537⟩,⟨Z2424,Z6949,Z2424,Z2424⟩,⟨(R u57 Z2956 57),Z7388,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3277 64),(R (R Z7602 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1028,Z4308,Z1028,Z1028⟩,⟨Z1813,Z5205,Z1813,Z1813⟩,⟨Z2630,Z7090,Z2630,Z2630⟩⟩,⟨⟨Z472,Z3574,Z7728,Z472⟩,⟨Z1219,Z4518,Z1219,Z1219⟩,⟨Z2054,Z5474,Z2054,Z2054⟩,⟨(R u101 Z2734 101),Z7205,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z677,Z3791,Z677,Z677⟩,⟨(R u91 Z1426 91),Z4692,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z5851,Z2325,Z2325⟩,⟨(R u64 Z2868 64),Z7314,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4136,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1553,Z5090,Z1553,Z1553⟩,⟨(R u64 Z2449 64),(R (R Z6967 u21 21) u85 85),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),Z7502,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3372,(R (R Z7625 u21 21) u85 85),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1112,Z4356,Z1112,Z1112⟩,⟨(R u68 Z1857 68),Z5285,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2655,(R (R Z7111 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z501,Z3633,Z7761,Z501⟩,⟨(R u72 Z1243 72),Z4552,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2122,Z5587,Z2122,Z2122⟩,⟨(R Z2779 u38 38),(R (R Z7224 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z703,Z3833,Z703,Z703⟩,⟨(R (R Z1499 u85 85) u89 89),Z4732,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2362,Z6893,Z2362,Z2362⟩,⟨Z2892,Z7333,Z2892,Z2892⟩⟩,⟨⟨Z910,Z4176,Z910,Z910⟩,⟨(R u91 Z1592 91),Z5122,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z6997,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3143 121),Z7525,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3158,Z7537,(R u1 Z6 1)⟩,⟨Z918,Z4186,Z918,Z918⟩,⟨Z1606,Z5131,Z1606,Z1606⟩,⟨Z2547,Z7004,Z2547,Z2547⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3380,Z7640,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1133,Z4376,Z1133,Z1133⟩,⟨(R u37 Z1880 37),Z5296,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2660,Z7116,Z2660,Z2660⟩⟩,⟨⟨Z509,Z3642,Z7773,Z509⟩,⟨Z1249,Z4572,Z1249,Z1249⟩,⟨Z2136,Z5634,Z2136,Z2136⟩,⟨Z2790,(R (R Z7231 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z714,Z3841,Z714,Z714⟩,⟨Z1504,Z4915,Z1504,Z1504⟩,⟨Z2374,Z6899,Z2374,Z2374⟩,⟨Z2904,Z7340,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3204,(R (R Z7568 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z4236,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5154,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2578,Z7037,Z2578,Z2578⟩⟩,⟨⟨(R u72 Z334 72),Z3446,(R (R Z7669 u44 44) u108 108),(R u72 Z334 72)⟩,⟨Z1156,Z4424,Z1156,Z1156⟩,⟨(R u37 Z1960 37),Z5378,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2680,(R (R Z7152 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z560,Z3708,Z7812,Z560⟩,⟨(R Z1356 u89 89),Z4624,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2170,Z5751,Z2170,Z2170⟩,⟨Z2821,Z7255,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z733 16),Z3891,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1524,Z5020,Z1524,Z1524⟩,⟨Z2409,Z6920,Z2409,Z2409⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7370 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3266 64),(R (R Z7589 u21 21) u85 85),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1010 u4 4),Z4274,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1762,Z5180,Z1762,Z1762⟩,⟨Z2594,(R (R Z7061 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z415 1),Z3545,(R (R Z7698 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R Z1200 u85 85),Z4480,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z5436,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2698,Z7177,Z2698,Z2698⟩⟩,⟨⟨Z665,Z3754,Z7844,Z665⟩,⟨(R u27 Z1399 27),Z4668,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z5785,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2856,Z7283,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z781 16),Z4110,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1542,Z5074,Z1542,Z1542⟩,⟨Z2431,Z6954,Z2431,Z2431⟩,⟨(R u121 Z2977 121),Z7395,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3282 64),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1033,Z4320,Z1033,Z1033⟩,⟨Z1819,Z5242,Z1819,Z1819⟩,⟨(R Z2644 u123 123),(R (R Z7097 u21 21) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z483,Z3589,(R (R Z7748 u44 44) u108 108),Z483⟩,⟨(R u72 Z1230 72),Z4528,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u57 Z2067 57),Z5492,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2755,Z7212,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z682 16),Z3810,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1446,Z4710,Z1446,Z1446⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨(R u64 Z2873 64),(R (R Z7321 u21 21) u85 85),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z883,Z4150,Z883,Z883⟩,⟨(R u27 Z1565 27),Z5096,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6978,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u57 Z3110 57),Z7507,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3172 64),(R (R Z7546 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z924,Z4200,Z924,Z924⟩,⟨(R u64 (R u16 Z1625 16) 64),Z5135,(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨Z2555,Z7012,Z2555,Z2555⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3386,Z7647,(R (R Z269 u8 8) u38 38)⟩,⟨Z1137,Z4384,Z1137,Z1137⟩,⟨(R u101 Z1894 101),Z5304,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2664,Z7124,Z2664,Z2664⟩⟩,⟨⟨(R u27 Z518 27),Z3656,(R (R Z7779 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R Z1329 u25 25),Z4580,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2150,Z5688,Z2150,Z2150⟩,⟨(R Z2800 u102 102),Z7235,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z718 u80 80),Z3861,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1508,Z4924,Z1508,Z1508⟩,⟨(R Z2380 u102 102),Z6905,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z2909 u128 128),(R (R Z7346 u44 44) u108 108),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3208 u128 128),(R (R Z7573 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4244,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5159,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2582,Z7042,Z2582,Z2582⟩⟩,⟨⟨(R u72 Z382 72),Z3472,Z7674,(R u72 Z382 72)⟩,⟨(R Z1170 u21 21),Z4440,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1970 37),Z5388,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2685,(R (R Z7156 u44 44) u108 108),Z2685,Z2685⟩⟩,⟨⟨(R u68 Z593 68),Z3718,(R (R Z7821 u44 44) u108 108),(R u68 Z593 68)⟩,⟨(R u91 Z1379 91),Z4640,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z5760,Z2207,Z2207⟩,⟨Z2830,(R (R Z7265 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,⟨Z1528,Z5057,Z1528,Z1528⟩,⟨Z2414,(R (R Z6925 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u57 Z2949 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3270 64),(R (R Z7593 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1016,Z4290,Z1016,Z1016⟩,⟨Z1786,Z5189,Z1786,Z1786⟩,⟨Z2604,(R (R Z7082 u21 21) u85 85),Z2604,Z2604⟩⟩,⟨⟨(R u65 Z441 65),Z3563,(R (R Z7713 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1205,Z4492,Z1205,Z1205⟩,⟨(R Z2032 u38 38),Z5457,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u37 Z2706 37),(R (R Z7181 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z670,Z3763,Z670,Z670⟩,⟨(R u27 Z1403 27),Z4678,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z5805,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2860,Z7290,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z789 16),Z4120,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1546,Z5081,Z1546,Z1546⟩,⟨Z2435,(R (R Z6959 u21 21) u85 85),Z2435,Z2435⟩,⟨(R u121 Z2981 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z3288 64),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u65 Z129 65)⟩,⟨Z1095,Z4332,Z1095,Z1095⟩,⟨(R (R Z1843 u4 4) u44 44),Z5255,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2648,(R (R Z7101 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z489,Z3596,(R (R Z7752 u44 44) u108 108),Z489⟩,⟨(R u72 Z1235 72),Z4538,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u121 Z2096 121),Z5506,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2766,(R (R Z7217 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u16 Z686 16),Z3816,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1476,Z4718,Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z5871,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u64 Z2877 64),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z901,Z4160,Z901,Z901⟩,⟨(R u27 Z1572 27),Z5101,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z6985 u44 44) u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨(R u57 Z3123 57),Z7513,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3178,(R (R Z7550 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z930,Z4212,Z930,Z930⟩,⟨(R Z1653 u80 80),Z5144,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2561,(R (R Z7018 u44 44) u108 108),Z2561,Z2561⟩⟩,⟨⟨(R u72 Z285 72),Z3415,(R (R Z7653 u44 44) u108 108),(R u72 Z285 72)⟩,⟨Z1141,Z4400,Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z5341,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2670,Z7132,Z2670,Z2670⟩⟩,⟨⟨(R u91 Z544 91),Z3689,Z7787,(R u91 Z544 91)⟩,⟨Z1345,Z4596,Z1345,Z1345⟩,⟨Z2162,Z5734,Z2162,Z2162⟩,⟨(R Z2805 u102 102),Z7242,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z722,Z3866,Z722,Z722⟩,⟨Z1512,Z4932,Z1512,Z1512⟩,⟨Z2388,Z6909,Z2388,Z2388⟩,⟨(R u57 Z2916 57),(R (R Z7355 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3219 64),(R (R Z7578 u21 21) u85 85),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4254,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1733 u38 38),Z5172,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2586,Z7048,Z2586,Z2586⟩⟩,⟨⟨(R u72 Z389 72),Z3508,Z7682,(R u72 Z389 72)⟩,⟨Z1183,Z4452,Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z5405,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2690,Z7161,Z2690,Z2690⟩⟩,⟨⟨Z621,Z3724,(R (R Z7827 u44 44) u108 108),Z621⟩,⟨(R u91 Z1388 91),Z4652,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5774,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2837,(R (R Z7272 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z770,Z4080,Z770,Z770⟩,⟨Z1532,Z5064,Z1532,Z1532⟩,⟨Z2418,Z6929,Z2418,Z2418⟩,⟨(R u57 Z2953 57),Z7384,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3274 64),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z88⟩,⟨Z1022,Z4300,Z1022,Z1022⟩,⟨Z1801,Z5195,Z1801,Z1801⟩,⟨Z2621,Z7086,Z2621,Z2621⟩⟩,⟨⟨(R Z455 u89 89),Z3569,Z7718,(R Z455 u89 89)⟩,⟨Z1212,Z4508,Z1212,Z1212⟩,⟨(R (R Z2037 u8 8) u38 38),Z5467,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R Z2722 u21 21),(R (R Z7202 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u16 Z674 16),Z3784,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1423 91),Z4686,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z5848,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2865,Z7310,Z2865,Z2865⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4128,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1550,Z5085,Z1550,Z1550⟩,⟨(R u64 Z2443 64),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7496 u21 21) u85 85),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3337,(R (R Z7621 u21 21) u85 85),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1109,Z4346,Z1109,Z1109⟩,⟨(R u68 Z1851 68),Z5265,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2652,(R (R Z7105 u21 21) u85 85),Z2652,Z2652⟩⟩,⟨⟨Z498,Z3613,Z7757,Z498⟩,⟨Z1240,Z4546,Z1240,Z1240⟩,⟨(R u121 Z2109 121),Z5529,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2776 u38 38),(R (R Z7221 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z690,Z3824,Z690,Z690⟩,⟨(R (R Z1495 u85 85) u89 89),Z4726,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2356,Z6887,Z2356,Z2356⟩,⟨Z2888,(R (R Z7329 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z907,Z4168,Z907,Z907⟩,⟨(R u91 Z1586 91),Z5115,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R (R Z6994 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3137 121),Z7520,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3194,Z7558,(R u65 Z24 65)⟩,⟨Z934,Z4226,Z934,Z934⟩,⟨(R (R Z1657 u80 80) u128 128),Z5150,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2571,Z7027,Z2571,Z2571⟩⟩,⟨⟨(R Z322 u8 8),Z3437,Z7661,(R Z322 u8 8)⟩,⟨(R Z1145 u85 85),Z4410,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1903 101),Z5370,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2676,(R (R Z7138 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u91 Z554 91),Z3694,(R (R Z7798 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1352,Z4608,Z1352,Z1352⟩,⟨(R Z2166 u108 108),Z5747,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2811,(R (R Z7250 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z726 16),Z3879,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1516,Z4986,Z1516,Z1516⟩,⟨Z2403,Z6913,Z2403,Z2403⟩,⟨(R u121 Z2933 121),Z7359,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3259 u123 123) u128 128),(R (R Z7584 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z990,Z4264,Z990,Z990⟩,⟨Z1752,Z5176,Z1752,Z1752⟩,⟨Z2590,(R (R Z7055 u21 21) u85 85),Z2590,Z2590⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3515,(R (R Z7690 u44 44) u108 108),(R u72 (R u68 Z398 68) 72)⟩,⟨(R Z1195 u85 85),Z4468,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),Z5415,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2694,Z7170,Z2694,Z2694⟩⟩,⟨⟨Z645,Z3747,Z7835,Z645⟩,⟨(R u27 Z1395 27),Z4660,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z5779,Z2276,Z2276⟩,⟨Z2850,(R (R Z7276 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z774 u80 80),Z4096,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1538,Z5069,Z1538,Z1538⟩,⟨Z2427,Z6950,Z2427,Z2427⟩,⟨(R u121 Z2973 121),Z7389,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3278 64),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u1 Z103 1)⟩,⟨(R u68 Z1029 68),Z4312,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1814,Z5206,Z1814,Z1814⟩,⟨Z2632,Z7092,Z2632,Z2632⟩⟩,⟨⟨Z475,Z3575,Z7733,Z475⟩,⟨(R Z1222 u8 8),Z4520,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2055 72),Z5479,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u101 Z2738 101),Z7206,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z678,Z3792,Z678,Z678⟩,⟨(R u91 Z1427 91),Z4696,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z5852,Z2329,Z2329⟩,⟨Z2869,Z7315,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z859 65),Z4140,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z5091,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2450 16),(R (R Z6968 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7503,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3373,(R (R Z7627 u21 21) u85 85),(R u68 Z191 68)⟩,⟨Z1113,Z4360,Z1113,Z1113⟩,⟨(R u68 Z1860 68),Z5292,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2656,Z7112,Z2656,Z2656⟩⟩,⟨⟨Z504,Z3635,Z7763,Z504⟩,⟨(R u72 Z1244 72),Z4556,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2124,Z5591,Z2124,Z2124⟩,⟨Z2781,(R (R Z7225 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨Z704,Z3835,Z704,Z704⟩,⟨Z1500,Z4905,Z1500,Z1500⟩,⟨Z2365,(R (R Z6894 u44 44) u108 108),Z2365,Z2365⟩,⟨Z2895,(R (R Z7336 u44 44) u108 108),Z2895,Z2895⟩⟩,⟨⟨Z911,Z4178,Z911,Z911⟩,⟨(R u91 Z1596 91),Z5123,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z6998,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3144 121),Z7526,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38173 ok38173)
