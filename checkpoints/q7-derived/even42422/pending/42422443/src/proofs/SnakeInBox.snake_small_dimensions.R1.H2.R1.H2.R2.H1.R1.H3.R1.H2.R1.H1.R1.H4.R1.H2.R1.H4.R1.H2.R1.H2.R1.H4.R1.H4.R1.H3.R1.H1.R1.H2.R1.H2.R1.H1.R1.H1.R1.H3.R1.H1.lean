import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 810731499300421656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9372026963314640552008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 1044916484390387732) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745353871) (lf 3391829) (lf 11745353871) (lf 11745353871)) (node (lf 128655344124075) (lf 9371846795140289593372) (lf 128655344124075) (lf 128655344124075)) (node (lf 1098999269653364884) (lf 14899634270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574823) (lf 108862389141536) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759285257) (lf 1026927927893983260) (lf 31337759285257) (lf 31337759285257)) (node (lf 483379) (lf 9150666016837537234984) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 8560054936911655288840) (lf 14832853203) (lf 14832853203)) (node (lf 2056437) (lf 8191246174918057443370) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 900827140743299136) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559541) (lf 8486403092794760036404) (lf 4362559541) (lf 4362559541)) (node (lf 70925010313249) (lf 765690007347609614) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889492573) (lf 129757136912476) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 7822320290746845429784) (lf 6912532515) (lf 6912532515)) (node (lf 128107668906121) (lf 9150621013826612281444) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404901) (lf 8560009910810986151962) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (node (lf 34637904994319) (lf 9297969747952281223198) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076770979996205891734) (lf 135804584968272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507191861423) (lf 1071944679627030560) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 119309428007049) (lf 954870334661230632) (lf 119309428007049) (lf 119309428007049)) (node (lf 828761849185206420) (lf 1080966172666970156) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709890928797) (lf 9127854088) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131061) (lf 11811815472) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 1135017070347386952) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389042221) (lf 8265042167208377647162) (lf 8389042221) (lf 8389042221)) (node (lf 15369789603) (lf 891790796914212878) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 8117540278809540624454) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 6862945485923151052828) (lf 31338833158153) (lf 31338833158153)) (node (lf 14966972615) (lf 12013699092) (lf 14966972615) (lf 14966972615)) (node (lf 136904835670185) (lf 127553684439066) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010555477762724118670) (lf 1008898681950535720) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426865737) (lf 8781289765007005958152) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129856946257) (lf 8117360116132747804708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120407060603027) (lf 126456924258348) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564823) (lf 1026943867054456876) (lf 1564823) (lf 1564823)) (node (lf 123710025195735) (lf 8781695088973470040072) (lf 123710025195735) (lf 123710025195735)) (node (lf 991351) (lf 1062946276331094064) (lf 991351) (lf 991351))) (node (node (lf 10805829789) (lf 1117015865977405536) (lf 10805829789) (lf 10805829789)) (node (lf 12819325087) (lf 9150539929242110165056) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 8707556838504631844884) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590897) (lf 1062971565098647632) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9740205152083657170948) (lf 3375425) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 7084360458003596869660) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 12013830180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941613) (lf 8560280126788628873242) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 8412616109902717845544) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903762043033) (lf 8559982879317617229832) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926083956785) (lf 999889283538616356) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129505521685) (lf 1026927929504596020) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526441) (lf 9150449847353957941294) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 6272613639069771235342) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 13288603718) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 1144050657881211000) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 9150548940839411433544) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608413863) (lf 8707655917696434176020) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3408153) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 7379481339386699038744) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 9150548947436481200212) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 8707836061681529323540) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171593) (lf 3408215) (lf 1171593) (lf 1171593)) (node (lf 3288703019) (lf 9150666010240467468316) (lf 3288703019) (lf 3288703019)) (node (lf 103367511432038939215151126) (lf 16577790056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1648386740367253606) (lf 122056528871456) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 84628054252196339615170568) (lf 1144021518205829148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1532083) (lf 1008901980485435436) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 8117360100739585015816) (lf 16846151899) (lf 16846151899)) (node (lf 2056439) (lf 990885382684540970) (lf 2056439) (lf 2056439))) (node (node (lf 52228882915343) (lf 1026927930309902400) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959857197) (lf 8855446060660679245876) (lf 3959857197) (lf 3959857197)) (node (lf 70925010214945) (lf 7305703364793423233038) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180253) (lf 129757271130206) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 9150485864056349065240) (lf 11342766215) (lf 11342766215)) (node (lf 1044953874296258696) (lf 9372063014101892137072) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803303) (lf 738675006653104154) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155307) (lf 8265006123018195828766) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287348821) (lf 135805256335464) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773452495) (lf 8191345248612301635616) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7969822186296669536392) (lf 1035935127954047016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1098977826827436180) (lf 1008911876090232876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008927827197329564) (lf 972852292208951304) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 7852433461) (lf 127555160834096) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843072142) (lf 1035944475614822484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658900736126092673052) (lf 8265096210403906191418) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1876069) (lf 999877188910710798) (lf 1876069) (lf 1876069)) (node (lf 1148553160883421374) (lf 8781641079862801956934) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 8486258964412544385052) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14966972559) (lf 12013748250) (lf 14966972559) (lf 14966972559)) (node (lf 9150666052579047833768) (lf 891797393983979546) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715618958) (lf 8264925063722461151272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769369) (lf 81372987424776) (lf 66526963769369) (lf 66526963769369)) (node (lf 62129856913457) (lf 108862657576996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 981871590655615122) (lf 139651063988268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 1144037459110920236) (lf 2023575) (lf 2023575)) (node (lf 140202833862863) (lf 7305577264003856629774) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089207) (lf 8707836077074692112432) (lf 2089207) (lf 2089207))) (node (node (lf 10805813401) (lf 1080989267981631588) (lf 10805813401) (lf 10805813401)) (node (lf 17114325151) (lf 9150593972437638709312) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 8707583860102396117012) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889525313) (lf 8191345279398627213400) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13490135177) (lf 3211591) (lf 13490135177) (lf 13490135177)) (node (lf 8560118009301034123400) (lf 8855247889082935050268) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12544308438262711230546) (lf 98417699848234) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68726792429613) (lf 8707908122574102265882) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429659287) (lf 954870333587488792) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 9298059825442386935848) (lf 106114751783081) (lf 106114751783081)) (node (lf 136903762026649) (lf 6272631650169745866760) (lf 136903762026649) (lf 136903762026649)) (node (lf 132507192074417) (lf 7305703380186586021930) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805813403) (lf 1135014320561684532) (lf 10805813403) (lf 10805813403)) (node (lf 16711622825) (lf 8265105211006091182126) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 8191075022739054264334) (lf 53332690051105) (lf 53332690051105)) (node (lf 1121531562716496056) (lf 15570108496) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 6420169582758764707864) (lf 11476967587) (lf 11476967587)) (node (lf 1859779) (lf 9150593976835685220424) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 120956211920916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 9150395792063801491480) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57730333810761) (lf 9150593984532266614870) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 999880489727410196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879440521) (lf 3162463) (lf 11879440521) (lf 11879440521)) (node (lf 7315234859) (lf 810734797835304990) (lf 7315234859) (lf 7315234859)) (node (lf 119311441748167) (lf 2023552) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192090855) (lf 10738466848) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 119307817394327) (lf 1116999920575774750) (lf 119307817394327) (lf 119307817394327)) (node (lf 3825639461) (lf 900818886352863276) (lf 3825639461) (lf 3825639461)) (node (lf 9224371956933029675162) (lf 108860778528776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056403) (lf 8117540263416377835562) (lf 2056403) (lf 2056403))) (node (node (lf 88521357582479) (lf 1135014321366990912) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389091373) (lf 9150611980239078457396) (lf 8389091373) (lf 8389091373)) (node (lf 123709890961569) (lf 9530114062) (lf 123709890961569) (lf 123709890961569)) (node (lf 139105000128732) (lf 130857453863016) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11074084997) (lf 3375401) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 9150539907251877609496) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 16577003528) (lf 1925327) (lf 1925327)) (node (lf 136905372803301) (lf 8781415875692177211418) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 9371846796239801221150) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769431) (lf 6272532570977943535624) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372026984762366017710) (lf 6494019616045590200356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10404224882845128286226) (lf 1144021519011135528) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564857) (lf 1144019866924613676) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1071931485487497224) (lf 1826911) (lf 1826911)) (node (lf 16712114357) (lf 891809488611885104) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 9150620990736868098106) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280612) (lf 8707836058382994440206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841377) (lf 990910671452045392) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 837755296490553372) (lf 128104984289447) (lf 128104984289447)) (node (lf 1513271053890756680) (lf 1071955127940530202) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16846266603) (lf 972862187813601306) (lf 16846266603) (lf 16846266603))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 8264979106917989695528) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441764553) (lf 8707529810309797806088) (lf 119311441764553) (lf 119311441764553)) (node (lf 70926084186217) (lf 122056797306916) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1135043453861691436) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 6272586617472006963214) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926621122665) (lf 8781695110963702595632) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15100813469) (lf 1080990367493259366) (lf 15100813469) (lf 15100813469)) (node (lf 8657575985) (lf 9150666030031676768320) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 93468420816916) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 1071975467160813656) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1278084) (lf 3342663) (lf 1278084) (lf 1278084)) (node (lf 10994520702001000833058) (lf 7379562406379015110684) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 121510599237843) (lf 98418102501424) (lf 121510599237843) (lf 121510599237843)) (node (lf 139104127639781) (lf 738678305187987488) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429708439) (lf 1144021517937393688) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 8855446054063609479208) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903761928345) (lf 8117306057544056471560) (lf 136903761928345) (lf 136903761928345)) (node (lf 132507124957360) (lf 118758665027626) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14832345243) (lf 963877535123947578) (lf 14832345243) (lf 14832345243)) (node (lf 4228341787) (lf 7822284277342989189172) (lf 4228341787) (lf 4228341787)) (node (lf 70925010329681) (lf 6493992582353198022670) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980598971) (lf 120960775323736) (lf 16980598971) (lf 16980598971))) (node (node (lf 8338730055520019054755) (lf 8264843990133075312664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229558448218118) (lf 8855464086054305038408) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9076870067985174806694) (lf 130851816718356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 7379562404179991855128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532535098593321030) (lf 9298276029010826690656) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 1071938083765469204) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1450145) (lf 3293535) (lf 1450145) (lf 1450145)) (node (lf 7315234853) (lf 1008893184392396830) (lf 7315234853) (lf 7315234853)) (node (lf 122609976631495) (lf 1112519963132674118) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192058063) (lf 972865486348484640) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307280490633) (lf 878300894658461736) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973625493) (lf 1135006070465789996) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890977949) (lf 122054918258696) (lf 123709890977949) (lf 123709890977949)) (node (lf 2007157) (lf 999892584355315754) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 1026930679290298440) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389140533) (lf 8265006138411358617658) (lf 8389140533) (lf 8389140533)) (node (lf 123709958062240) (lf 127552879132686) (lf 123709958062240) (lf 123709958062240)) (node (lf 70927023825007) (lf 15972958318) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 9150593950447406153752) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491869890) (lf 12013649934) (lf 128657491869890) (lf 128657491869890)) (node (lf 136904835899561) (lf 10335420442) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3260783) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458746027) (lf 810740295393443880) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526426882073) (lf 7969633025762309292040) (lf 66526426882073) (lf 66526426882073)) (node (lf 9372022478413690945710) (lf 765702105196740644) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1270046982769172498) (lf 107215269134380) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1564851) (lf 1117002666804314156) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 8560280116893024223240) (lf 69825364418591) (lf 69825364418591)) (node (lf 16443547861) (lf 972874282441506864) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756950164884652056) (lf 1135024766928781398) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 8855337980866691924032) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 6272586620770541846548) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 1071975465952673872) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205143286557491204) (lf 3178813) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 1080949679992438812) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916691) (lf 98417028759584) (lf 14295916691) (lf 14295916691)) (node (lf 16040943787) (lf 1071941381092147226) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 8265006128515753967656) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930391) (lf 6493947543058389352456) (lf 136904298930391) (lf 136904298930391)) (node (lf 62129722499121) (lf 11006902308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946378261) (lf 878307492533633076) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 7379562416274619760686) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194654) (lf 7969687072256372719630) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 113643491687329514818043960) (lf 122059079008326) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123708011454617) (lf 1117024662070427760) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 9372062987713613070400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108203214755541699262988326) (lf 765693309103718420) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162371))) (node (node (node (lf 148437157003279) (lf 3244369) (lf 148437157003279) (lf 148437157003279)) (node (lf 1342104577880973346) (lf 8855301932278463594524) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 134704738771093) (lf 1466448) (lf 134704738771093) (lf 134704738771093)) (node (lf 138554573168874) (lf 96767761055776) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13745439023113) (lf 878307490923020316) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686377) (lf 8855464068462118993960) (lf 16174686377) (lf 16174686377)) (node (lf 9150562459341049888920) (lf 93467615510536) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 958515) (lf 129753781469226) (lf 958515) (lf 958515))) (node (node (lf 14832345237) (lf 1080971125435793466) (lf 14832345237) (lf 14832345237)) (node (lf 855786745484361882) (lf 9150449850652492824628) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 70925010313305) (lf 7969732108252646506510) (lf 70925010313305) (lf 70925010313305)) (node (lf 16846250171) (lf 130856380121176) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894308389) (lf 756688303235072024) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093634) (lf 9150620998433449492552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498697) (lf 8560181044298291658772) (lf 57731273498697) (lf 57731273498697)) (lf 3260687))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 864774695634173976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 9372062992111659581512) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 1062930883168305172) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892837519) (lf 3473749) (lf 13892837519) (lf 13892837519)) (node (lf 128655344099490) (lf 9298185919634883772444) (lf 128655344099490) (lf 128655344099490)) (node (lf 1098999269854716052) (lf 16577708126) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856897071) (lf 10738073632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945329673) (lf 1080971123422527516) (lf 48929945329673) (lf 48929945329673)) (node (lf 417827) (lf 837765192095219756) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 8707628889501600137224) (lf 16846135515) (lf 16846135515)) (node (lf 2007267) (lf 8560181056392919564330) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121435) (lf 954870336271843392) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362559533) (lf 8855337974269622157364) (lf 4362559533) (lf 4362559533)) (node (lf 70925010280529) (lf 7969759129850410778638) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658067565) (lf 130856648556636) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 873787397950718084) (lf 3293473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 7896107267041817853976) (lf 6912598055) (lf 6912598055)) (node (lf 127557845983430) (lf 9150666049822886068324) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835916005) (lf 6493992588950267789338) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 7084387480700872769566) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061472918) (lf 16576938064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140203773485287) (lf 87969520812064) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6789122479188201341064) (lf 963877533915988008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319140) (lf 1116994970222805036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218653) (lf 891787498379329544) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566565) (lf 118759067680816) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8388976669) (lf 8486403096093294919738) (lf 8388976669) (lf 8388976669)) (node (lf 15772475619) (lf 8560181040999756775438) (lf 15772475619) (lf 15772475619)) (node (lf 1148555360443678942) (lf 972886379753832518) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 98416223453204) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052579048063176) (lf 129752707727386) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 1080956277062205480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865689) (lf 639585922467348488) (lf 66526426865689) (lf 66526426865689)) (node (lf 62129856946225) (lf 8191147092427720228900) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120409073885339) (lf 131954482479148) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023615) (lf 1035951066443415596) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 1062924287440945160) (lf 140202833862875) (lf 140202833862875)) (node (lf 974951) (lf 1071953475720052784) (lf 974951) (lf 974951))) (node (node (lf 12953329823) (lf 1135030264486920288) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 8265105220901695832128) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 8781343814799604269076) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590881) (lf 122054381387856) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11342520455) (lf 3522881) (lf 11342520455) (lf 11342520455)) (node (lf 6789194545579406164104) (lf 8264952078723155656732) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1744981) (lf 16577232932) (lf 1744981) (lf 1744981)) (node (lf 68727060930661) (lf 8560289133987883630618) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838725143) (lf 878294296514854936) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678124) (lf 8486403086197690269736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709622493385) (lf 6051252706886319079432) (lf 123709622493385) (lf 123709622493385)) (node (lf 111225898279994892218925104) (lf 90168544067620) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6241394717) (lf 1035935128759353396) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 8265042160611307880494) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051161) (lf 87970459942926) (lf 53332690051161) (lf 53332690051161)) (node (lf 1121531563521933528) (lf 14496235600) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2885984291) (lf 1144052856904466556) (lf 2885984291) (lf 2885984291)) (node (lf 106115221553312) (lf 9371909869724328706120) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526599) (lf 108861583835156) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 8264925054926368129048) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 8855446078252865290324) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 8781641052375011262484) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1319055) (lf 3539287) (lf 1319055) (lf 1319055)) (node (lf 59926672416811) (lf 9372026939125384740892) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511405016791359471638) (lf 15839158380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1648379043718676526) (lf 127554087092256) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 88520954929301) (lf 878294296917508126) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 1080959575597105196) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 8191147077034557440008) (lf 14967070875) (lf 14967070875)) (node (lf 2023651) (lf 999892582073499690) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550765582) (lf 1035935129564659776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3959857181) (lf 9150593965840568942644) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212121) (lf 792711605111881742) (lf 123710025212121) (lf 123710025212121)) (node (lf 139104664527069) (lf 130856782774366) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 9371846792941266337816) (lf 15503532199) (lf 15503532199)) (node (lf 127557845983368) (lf 9372081028500401651824) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789404841) (lf 93468823470106) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221931) (lf 8855301933377975222302) (lf 131403519221931) (lf 131403519221931)) (node (lf 66526426882133) (lf 135805658988654) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773452463) (lf 8560280130087163756576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7969822190145161576584) (lf 1080971124227833896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466983) (lf 1080969471201902636) (lf 466983) (lf 466983)) (node (lf 1135030266232520860) (lf 999873890375827464) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980582645) (lf 129754184122416) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140077751713934) (lf 1080980471888609364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 8486511182484352008250) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 1044913185855504398) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 8560289158177139441734) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 8855193845887406506012) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714383) (lf 98416626106394) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052578913616040) (lf 8191246166121964421146) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959233624260750) (lf 7379508369780556333096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426767385) (lf 666607517010395144) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926084202577) (lf 11006509092) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 981886983952629915) (lf 878307492130979886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 1117019159478976556) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025097375) (lf 666610815545278478) (lf 123710025097375) (lf 123710025097375)) (node (lf 2023655) (lf 8191345257408394657840) (lf 2023655) (lf 2023655))) (node (node (lf 106113677893785) (lf 1117018065000661092) (lf 106113677893785) (lf 106113677893785)) (node (lf 9371810785588751483038) (lf 9298167925027583557696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099005867797004452) (lf 90169885884436) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889394241) (lf 990910673867997272) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13490266249) (lf 3227975) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 9371756723147742019612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12544200349672429731860) (lf 135801095192618) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7315693613) (lf 8781695098869074690074) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671546515) (lf 1035935126880305176) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930377) (lf 6493992579054663139336) (lf 136904298930377) (lf 136904298930377)) (node (lf 132507057856689) (lf 792726998274670634) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 121506840682651) (lf 1144021519816441908) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 8560009904213916385294) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114833147) (lf 15838576720) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 6641530511643681980440) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 122055723565076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 1026919682362613922) (lf 7084387477402337886232) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 48933703852041) (lf 9298194964217533874272) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 8781695095570539806740) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11879587983) (lf 3211615) (lf 11879587983) (lf 11879587983)) (node (lf 3288703013) (lf 837756396002181150) (lf 3288703013) (lf 3288703013)) (node (lf 122610110881991) (lf 108863664291910) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203907735787) (lf 891800692518862880) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280507017) (lf 1135014319085289502) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639445) (lf 1008905279020367916) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 9127460872) (lf 1810525) (lf 1810525)) (node (lf 1859795) (lf 972870986591043626) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 1144021520621748288) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091357) (lf 9371972909123995729972) (lf 8389091357) (lf 8389091357)) (node (lf 123709958095064) (lf 118756785979406) (lf 123709958095064) (lf 123709958095064)) (node (lf 139105000063196) (lf 15570305128) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 15503515783) (lf 8265105198911463276568) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 98415418146824) (lf 1794243) (lf 1794243)) (node (lf 132506789388489) (lf 96767358402586) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (node (lf 96218744414351) (lf 8855446048566051340318) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348761) (lf 78074452492296) (lf 53332287348761) (lf 53332287348761)) (node (lf 8855513644349823500462) (lf 93469494558756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1270031589472165906) (lf 107214061027372) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515687) (lf 1008916274136809516) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 74775381278728) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549861) (lf 8117459201921619902512) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293663) (lf 1008923977362178134) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 9150666026733141884986) (lf 4228341791) (lf 4228341791)) (node (lf 13134568226422340206628) (lf 8560280120191559106574) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70927023841345) (lf 999917870841004112) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 864776894657429532) (lf 101716705222821) (lf 101716705222821)) (node (lf 5839167571) (lf 1112519960179884058) (lf 5839167571) (lf 5839167571)) (node (lf 15906726059) (lf 990876586591518746) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 8855274917277769089064) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043093) (lf 8781316786604770230280) (lf 136903762043093) (lf 136903762043093)) (node (lf 62129722695729) (lf 127554355527716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18143888236565) (lf 1135014320159031342) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 1144050653250650156) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 84671925010446) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621024345) (lf 13288210502) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 123708011454621) (lf 1117019164512288870) (lf 123708011454621) (lf 123708011454621)) (node (lf 8657575969) (lf 9298239982621621616704) (lf 8657575969) (lf 8657575969)) (node (lf 61029942616135) (lf 765693305882492948) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926084087873) (lf 999920072146010204) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 1342097980676988962) (lf 7822284264148849655836) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 119311307530389) (lf 135801497845808) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104396091621) (lf 93469226123296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 14429642887) (lf 14429642887)) (node (lf 16174686383) (lf 9298167911833444024360) (lf 16174686383) (lf 16174686383)) (node (lf 9150593986187843240136) (lf 8191093033839028895752) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 132506990739632) (lf 120957688315946) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10805813397) (lf 1008913531397734458) (lf 10805813397) (lf 10805813397)) (node (lf 3959775259) (lf 7896071253637961613364) (lf 3959775259) (lf 3959775259)) (node (lf 53332689952801) (lf 90169483231246) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816747) (lf 122060286967896) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 8412417942723020161048) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 9150611991234194735176) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 9933160468) (lf 1908841) (lf 1908841)) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613892) (lf 7822284261949826400280) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107668906183) (lf 9372063005305799114848) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 87971265249306) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879587977) (lf 3318163) (lf 11879587977) (lf 11879587977)) (node (lf 1433647) (lf 1144001175226777630) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 135802974634054) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192058031) (lf 990879885126402080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119309428007061) (lf 878304193193394216) (lf 119309428007061) (lf 119309428007061)) (node (lf 134702591025317) (lf 864793387331960876) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733455517) (lf 127552476479496) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389599349) (lf 1044928580629102634) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 1035937878545055816) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362444829) (lf 9150449853951027707962) (lf 4362444829) (lf 4362444829)) (node (lf 123709823844512) (lf 129751902421006) (lf 123709823844512) (lf 123709823844512)) (node (lf 70927023726687) (lf 972886377069412422) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1006706695) (lf 3260715) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 9372026936926361485336) (lf 26940786663433) (lf 26940786663433)) (node (lf 761937) (lf 16577052686) (lf 761937) (lf 761937)) (node (lf 136905372803273) (lf 118757591285786) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384971407) (lf 837761893560320040) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332425) (lf 8190993954647226564616) (lf 53332287332425) (lf 53332287332425)) (node (lf 1974385) (lf 96768029491236) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 109964249595948) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 1144024264971190316) (lf 1466535) (lf 1466535)) (node (lf 1576329145255452758) (lf 8781650052977196253192) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16443547829) (lf 990888681219424304) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225564) (lf 1026943873429831776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 6493947549655459119124) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743073) (lf 118755846455376) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9740205152082650513412) (lf 3195197) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160357) (lf 1134992876326191132) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698602707) (lf 135800424103968) (lf 14698602707) (lf 14698602707)) (node (lf 15772442795) (lf 84670985928730) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 9371810772940340330536) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509721) (lf 84671522357256) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926084153425) (lf 891802891542118436) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 51129237069845) (lf 900827139937992756) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 7822284274044454305838) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 8559982882616152113166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 113643749955258445145505848) (lf 127556637229126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15101075617) (lf 1135039060579942512) (lf 15101075617) (lf 15101075617)) (node (lf 106115624272048) (lf 9372081002112122585152) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407277777123) (lf 96766955749396) (lf 131407277777123) (lf 131407277777123)) (lf 3195139))) (node (node (node (lf 1215997190170861574) (lf 3260753) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 129205167055019) (lf 9150449837458353291292) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269854716114) (lf 2023504) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138554371817700) (lf 792721500716531744) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 18143619768329) (lf 954870333855924252) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174817457) (lf 9150611973642008690728) (lf 16174817457) (lf 16174817457)) (node (lf 9150593986187843141784) (lf 7305676339897124077576) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 811091) (lf 130853293113386) (lf 811091) (lf 811091))) (node (node (lf 990879889489084564) (lf 1116999922454822970) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078634) (lf 9298023803242437673012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800609) (lf 8191093037137563779086) (lf 53332555800609) (lf 53332555800609)) (node (lf 16846119099) (lf 14496563288) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894341157) (lf 7379454317788934766616) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 9371981927318366765128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 8707754996888236507156) (lf 57731273498665) (lf 57731273498665)) (lf 3293455))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 900803493190008856) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 48933703852103) (lf 9372081006510169096264) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 1071938082557263892) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892968591) (lf 3490133) (lf 13892968591) (lf 13892968591)) (node (lf 1053944579064422562) (lf 8855473069064303984668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 15570722920) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 118757993938976) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48930482233353) (lf 1116999920441557020) (lf 48930482233353) (lf 48930482233353)) (node (lf 417811) (lf 864786790262095916) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 96766150443016) (lf 14832853147) (lf 14832853147)) (node (lf 2007251) (lf 891806193298227242) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 963877535526600768) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559517) (lf 9371846808334429126708) (lf 4362559517) (lf 4362559517)) (node (lf 53332287299617) (lf 8191120058735328051214) (lf 53332287299617) (lf 53332287299617)) (node (lf 8658067549) (lf 14764998748) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 8265042148516679974936) (lf 11342766243) (lf 11342766243)) (node (lf 118760746303624) (lf 9150666050922397696102) (lf 118760746303624) (lf 118760746303624)) (node (lf 128108608659657) (lf 90170288537626) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 61026049810447) (lf 7379535385880762466334) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 1062968266563715123) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 131407411994799) (lf 8117540257918819696672) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7969714099905612644488) (lf 1008913530189774888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098979476296319124) (lf 1135009369000722476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053717661) (lf 7969885227341442498568) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566549) (lf 120958090969136) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658630516849915559964) (lf 8855337977568157040698) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15504007331) (lf 891790800135438350) (lf 15504007331) (lf 15504007331)) (node (lf 1148555360443678910) (lf 8191345269503022563398) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 7379454319987958022172) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 135799618797588) (lf 13893165199) (lf 13893165199)) (node (lf 9150666052579048063144) (lf 130852219371546) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781442908838841073806) (lf 1116985074618040360) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769417) (lf 6272559592575707807752) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084202601) (lf 8707655926492527198244) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 120409073901723) (lf 136352529055788) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 1080987063388209196) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 5903624714399380570126) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 8117540266714912718896) (lf 974935) (lf 974935))) (node (node (lf 15100813471) (lf 1144037463741677664) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 8412724209487914467392) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 87970862596116) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590849) (lf 127551939608656) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 8560118009301034123428) (lf 8412526031313100505116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132995624981) (lf 135800692539428) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722662957) (lf 8707863086577828479002) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10268893331) (lf 107212584615960) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678120) (lf 8855337967672552390696) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136904298930389) (lf 87970057289736) (lf 136904298930389) (lf 136904298930389)) (node (lf 132507192107241) (lf 1071946879858491428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6241361941) (lf 1080971125033140276) (lf 6241361941) (lf 6241361941)) (node (lf 16711688377) (lf 9371846805035894243374) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 720654011073822734) (lf 53332690051153) (lf 53332690051153)) (node (lf 1121531563521933496) (lf 14764703824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6644080675) (lf 6198808653873847435288) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 8486511190180933402696) (lf 1630403) (lf 1630403)) (node (lf 127008828350631) (lf 9932767252) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)))) (node (node (node (node (lf 1161947396767268868) (lf 3162395) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125905424130181) (lf 7084360455804573614104) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227497) (lf 8707863083279293595668) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1450127) (lf 3227993) (lf 1450127) (lf 1450127)) (node (lf 3020251173) (lf 756691601769955358) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215052822) (lf 16577822828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1648386740367253550) (lf 129753110380576) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84122774184073) (lf 107212987269150) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466515) (lf 837768490630152236) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 8707655911099364409352) (lf 14698569883) (lf 14698569883)) (node (lf 2023635) (lf 1044928579018293290) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615255) (lf 1080971125838446656) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389091381) (lf 9298167918430513791028) (lf 8389091381) (lf 8389091381)) (node (lf 123710025212065) (lf 8707655914397899292686) (lf 123710025212065) (lf 123710025212065)) (node (lf 1139548161054703836) (lf 14899216478) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122437) (lf 3260709) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 7896161310237346398232) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 9372081032898448162936) (lf 1695939) (lf 1695939)) (node (lf 136904835915945) (lf 7305676349792728727578) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 8265042151815214858270) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106603545) (lf 5460875831733246869512) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773255855) (lf 990879887542419488) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7969822190145161560200) (lf 1116999921246863400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93696104730989123072213014) (lf 1116998268757737516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 1044909887320621064) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16712114405) (lf 130853695766576) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1117009268907638868) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 8855446063959214129210) (lf 4362592303) (lf 4362592303)) (node (lf 64328477483045) (lf 78073916162062) (lf 64328477483045) (lf 64328477483045)) (node (lf 70927023841401) (lf 999907977518104646) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 92919941079177) (lf 9150341751067296202780) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978770998018190) (lf 135800021450778) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040960235) (lf 8560181047596826542106) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 7084387486198430908456) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 8117233999950018412552) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 70926084202545) (lf 118758262374436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 981886983818403986) (lf 1008913530592428078) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 1117024657037197356) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 8191020979543525720078) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023639) (lf 8560280138883256778800) (lf 2023639) (lf 2023639))) (node (node (lf 123705863938201) (lf 1135032463510175844) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 738671708118220820) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089889) (lf 999917873122754648) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 7379454317793297612932) (lf 3260743) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 12013928496) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13429788193594314358828) (lf 1071941382300352538) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 8855392010868080934952) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622395033) (lf 90169080578056) (lf 123709622395033) (lf 123709622395033)) (node (lf 1085498367919587504) (lf 108863060230186) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10537361557) (lf 878307492936286266) (lf 10537361557) (lf 10537361557)) (node (lf 9150449853405299277976) (lf 8855274923874838855732) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329689) (lf 8781370833098833657870) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980599019) (lf 15972810832) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476983971) (lf 7084252369413516525592) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 9371954905720602493000) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 127553281785876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260681)))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 7379535382582227583000) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 9150666047623862812768) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 8781713109969049321492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1319049) (lf 3244383) (lf 1319049) (lf 1319049)) (node (lf 59926672416805) (lf 864777994169057310) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610110881943) (lf 135802974240838) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192090799) (lf 7969885240535582031904) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119307817394325) (lf 107213658357800) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557072917) (lf 1080962874132037676) (lf 3557072917) (lf 3557072917)) (node (lf 12839492374438441811996) (lf 118756383326216) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1728691) (lf 990885385100558378) (lf 1728691) (lf 1728691))) (node (node (lf 122608365609119) (lf 954873085252239432) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362510381) (lf 9372026952319524274228) (lf 4362510381) (lf 4362510381)) (node (lf 1013431976714764448) (lf 120955809267726) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104597410012) (lf 130857722298476) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 9150548914451132366872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 135798813491208) (lf 1925315) (lf 1925315)) (node (lf 132506789388457) (lf 792718202181648410) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384971431) (lf 9372026940224896368670) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882121) (lf 7305550239107557474312) (lf 66526426882121) (lf 66526426882121)) (node (lf 9372026984762365821102) (lf 7305676355290286866468) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1270046982769180699) (lf 107214463729708) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515671) (lf 1035937872303685676) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 8707836055084459556872) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549845) (lf 8191246178216592326704) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293657) (lf 1035945575126450262) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 8265042170506912530496) (lf 8523341855) (lf 8523341855)) (node (lf 13134604255219359170596) (lf 999877191192526862) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023808625) (lf 1044953867785797712) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 900805692213264412) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150867) (lf 12013797408) (lf 14430150867) (lf 14430150867)) (node (lf 16040943843) (lf 999883785980477466) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 9150422822457658785832) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441764505) (lf 6051225685288554807304) (lf 119311441764505) (lf 119311441764505)) (node (lf 70926084186193) (lf 129753378816036) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 2214830107) (lf 1144021519413788718) (lf 2214830107) (lf 2214830107)) (node (lf 8120639529) (lf 1144052852273938476) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 7305604285601620901902) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926621024313) (lf 118760544075846) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12953329817) (lf 1135033563021803622) (lf 12953329817) (lf 12953329817)) (node (lf 70922862469153) (lf 9372026958916594040896) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118798918) (lf 8560054943508725055508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 116061638510497148122693696) (lf 1071978765695696990) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 148436083138566) (lf 3178833) (lf 148436083138566) (lf 148436083138566)) (node (lf 1342104577880981547) (lf 8265006121918684200988) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 134705007239381) (lf 13289021510) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135039063399416036) (lf 7305676353091263610912) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460905) (lf 9371954888128416448552) (lf 12953460905) (lf 12953460905)) (node (lf 8265118743802991411352) (lf 8707601867903835865096) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 958563) (lf 122057199960106) (lf 958563) (lf 958563))) (node (node (lf 121506840682645) (lf 1026927929907249210) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911211163) (lf 8265006135112823734324) (lf 105015911211163) (lf 105015911211163)) (node (lf 70925010329633) (lf 7305649321597894688782) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816731) (lf 127557845188696) (lf 17114816731) (lf 17114816731))) (node (node (lf 29140078370853) (lf 8855139800492854706200) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 9371972920119112007752) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129454243941) (lf 891794095449096212) (lf 62129454243941) (lf 62129454243941)) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 8265006119719660945432) (lf 3154452519) (lf 3154452519)) (node (lf 119310502125705) (lf 9372081019704308629600) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 720660608143589402) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96767761825928) (lf 3342687) (lf 96767761825928) (lf 96767761825928)) (node (lf 26941189349391) (lf 8264925058224903012382) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061571270) (lf 118755242475600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203907735759) (lf 999887084515360800) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119307817394313) (lf 878307491728326696) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702591025301) (lf 900822184887795756) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103053766813) (lf 129751499767816) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121131109) (lf 1071950178393374762) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 1080973874818842696) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140525) (lf 9298023806540972556346) (lf 8389140525) (lf 8389140525)) (node (lf 6913040483) (lf 130851414065166) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 1044943972181082182) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 8264852999531353325596) (lf 26940786647049) (lf 26940786647049)) (node (lf 893009) (lf 98415820800014) (lf 893009) (lf 893009)) (node (lf 136905372803241) (lf 120956614574106) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403384938639) (lf 864783491727196200) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769429) (lf 8559928836122088685576) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856946281) (lf 7305703376888051138596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120407194837147) (lf 123158389325868) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 1008923970718318636) (lf 1466519) (lf 1466519)) (node (lf 1576312652513853470) (lf 999873892657643528) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 16443416757) (lf 999895880608383024) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225560) (lf 1035951072684589152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 84672327663636) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743041) (lf 999920069864292432) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 79791760605869319544422404) (lf 3326269) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 6862972507520915324956) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134419) (lf 990890335050367008) (lf 14430134419) (lf 14430134419)) (node (lf 16846250155) (lf 8191327230915257237530) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3277185) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 7822320299542938452008) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043081) (lf 7305604282303086018568) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926084153393) (lf 8191246171619522560036) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6241361947) (lf 954870335466537012) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 8265006131814288850990) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918370892693662) (lf 8781343811501069385742) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 136905641238745) (lf 129755660517446) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8265006124671624773784) (lf 1144046259834699888) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115624272032) (lf 9371900862525073948744) (lf 106115624272032) (lf 106115624272032)) (node (lf 128108608643271) (lf 792714903646765076) (lf 128108608643271) (lf 128108608643271)) (lf 3227907))) (node (node (node (lf 10671480967) (lf 3293521) (lf 10671480967) (lf 10671480967)) (node (lf 102266259726498) (lf 9371810766343270563868) (lf 102266259726498) (lf 102266259726498)) (node (lf 990910679573217428) (lf 14765416540) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 138554573168868) (lf 8117360113933724549152) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 18143619751945) (lf 963877533110681628) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564880040) (lf 8855473075661373751336) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9150593986187708924056) (lf 765686708812726280) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 111830139851395718072385586) (lf 11409555498) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9371810779537410097204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313297) (lf 93468018163726) (lf 70925010313297) (lf 70925010313297)) (node (lf 9372081034554964132026) (lf 122060555403356) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88253503491431971867082756) (lf 8855193843688383250456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 9150666034429723279432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 972858889278717972) (lf 66528037642343) (lf 66528037642343)) (lf 3326223))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 1080947480969183256) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729796874311) (lf 8265105231896812109908) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 81372451045396) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 927837191354310790) (lf 3359063) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26941055131685) (lf 9150620974244193681436) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 15570231400) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438291503) (lf 120957017227296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84628054252200188107210772) (lf 1135014318951071772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1482931) (lf 900815587817930796) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 792708306576998408) (lf 14967070931) (lf 14967070931)) (node (lf 2007219) (lf 972870983906623530) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 1008913531800387648) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140539) (lf 8486511179185817124916) (lf 8389140539) (lf 8389140539)) (node (lf 70925010280481) (lf 96766553096206) (lf 70925010280481) (lf 70925010280481)) (node (lf 8389501021) (lf 127558247841886) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 11745435815) (lf 8855337958876459368472) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325832) (lf 9298276037806919712880) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608659625) (lf 7305649328194964455450) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 97318524510375) (lf 7379562407478526738462) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777753) (lf 1062968267302076504) (lf 1777753) (lf 1777753)) (node (lf 140203773485231) (lf 8191327234213792120864) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7969822190145161576596) (lf 1026927928699289640) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002839869819446395028) (lf 900825483422728236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520916) (lf 8191246156226359771144) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 7852564565) (lf 122057602613296) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126495326236) (lf 9371846811632964010042) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 8634112179769926238370) (lf 972855590743834638) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1148555360443547838) (lf 8560280150977884684358) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134610055) (lf 3260721) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826477860678582308) (lf 8412471988117571960860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16040845519) (lf 990890334245060628) (lf 16040845519) (lf 16040845519)) (node (lf 9150634525732254580904) (lf 10335813658) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651726) (lf 1134999473395957800) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287234073) (lf 6493920521460625080328) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129856913489) (lf 8781442902787499622436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 837756402579759250) (lf 138551552344108) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 1135030259721961516) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 81373390077966) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 8560262124484747264048) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454623) (lf 1035953271707844708) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 8855446067257749012544) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 720657309608706068) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525345) (lf 130850474541136) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11342651529) (lf 3162439) (lf 11342651529) (lf 11342651529)) (node (lf 8560081976655523119240) (lf 8486313007608072929308) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 51133264076821) (lf 12013879338) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389501029) (lf 999883788262293530) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661736) (lf 9150485872852442087464) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 136903762026697) (lf 720650712538939400) (lf 136903762026697) (lf 136903762026697)) (node (lf 132507192107185) (lf 96768432144426) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88521223397525) (lf 1116999922052169780) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416524441) (lf 8265096203806836424750) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 7969714093854136991758) (lf 70925010329693) (lf 70925010329693)) (node (lf 1121531563521802424) (lf 14898937936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11208532131) (lf 702645107706527768) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 8855446071655795523656) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 118757188632596) (lf 131407143297191) (lf 131407143297191)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 7379508360984463310872) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 8855446079352376918102) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 8781650059574266019860) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805698697) (lf 3195229) (lf 10805698697) (lf 10805698697)) (node (lf 59926403964965) (lf 783713199668428830) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610110882003) (lf 16577839214) (lf 122610110882003) (lf 122610110882003)) (node (lf 13503584177088541540398) (lf 130852622024736) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 119307280507029) (lf 878307491057238046) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 864790088797028396) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 8781442887394336833544) (lf 16846119067) (lf 16846119067)) (node (lf 2056419) (lf 1071950177185169450) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326811) (lf 1116999922857476160) (lf 122606352326811) (lf 122606352326811)) (node (lf 3959791645) (lf 9371954894725486215220) (lf 3959791645) (lf 3959791645)) (node (lf 123710025179297) (lf 108861181181966) (lf 123710025179297) (lf 123710025179297)) (node (lf 139105000128748) (lf 129757942218856) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 8265096191712208519192) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 12013600776) (lf 1794255) (lf 1794255)) (node (lf 128108608430249) (lf 765696604417376282) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 8855337962174994251806) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287348809) (lf 6051171642093026263048) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372026984762366017742) (lf 999887086797176864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 32437673615379) (lf 1135014319756378152) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515699) (lf 1135012667535654956) (lf 1515699) (lf 1515699)) (node (lf 1135030266232471708) (lf 1062924286098538504) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16712114389) (lf 11812208688) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 9150593969139103825978) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418583777378) (lf 8191327224318187470862) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841393) (lf 1044943973791891526) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13356032135) (lf 3473717) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 810733698323677212) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192777) (lf 1112518860668239898) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726115) (lf 891797397205205018) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189365801) (lf 7379535391378320605224) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509781) (lf 8559955857719852957704) (lf 123709622509781) (lf 123709622509781)) (node (lf 62129856716849) (lf 120957285662756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981886983952621714) (lf 1080971124630487086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 1144046255204073516) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 8707529813608332689422) (lf 140202699612375) (lf 140202699612375)) (node (lf 2039929) (lf 8781650074967428808752) (lf 2039929) (lf 2039929))) (node (node (lf 12953329821) (lf 1144039662764933220) (lf 12953329821) (lf 12953329821)) (node (lf 4362477601) (lf 8855464081656258527296) (lf 4362477601) (lf 4362477601)) (node (lf 1099008067021611172) (lf 8707601874500905631764) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926621089857) (lf 1044953869396541528) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1286277) (lf 3293511) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 8412553052910864777244) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262711230484) (lf 16577331248) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104396091627) (lf 90170691190816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 12953460911) (lf 8855401018067335692328) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930329) (lf 738665111048454152) (lf 136904298930329) (lf 136904298930329)) (node (lf 132507124990128) (lf 11409162282) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 121506572230805) (lf 900827140340645946) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 9297996781644673400884) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 720654014295048206) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980599003) (lf 1048656) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235113123) (lf 7379400274593406222360) (lf 15235113123) (lf 15235113123)) (node (lf 1468220762355195910) (lf 8486529204579442917448) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293449)))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 8264979098121896673304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 9372026976508780085344) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 1062930884510711828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1450121) (lf 3277151) (lf 1450121) (lf 1450121)) (node (lf 7315267629) (lf 963857187447603230) (lf 7315267629) (lf 7315267629)) (node (lf 119311441649815) (lf 1112510067527876678) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203907735783) (lf 891800695740088352) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094446217) (lf 878297596123529256) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568007182266614972436) (lf 1116991671687872556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218715) (lf 120955406614536) (lf 139103322218715) (lf 139103322218715)) (node (lf 9224480056518695862450) (lf 8781650071668893925418) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362510365) (lf 7379562422871689527354) (lf 4362510365) (lf 4362510365)) (node (lf 123709958095008) (lf 122055320911886) (lf 123709958095008) (lf 123709958095008)) (node (lf 2089087) (lf 15838740588) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 8855446045267516456984) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 990890333439754248) (lf 1925339) (lf 1925339)) (node (lf 136904835899593) (lf 108861986488346) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015105904783) (lf 783718697226567720) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106505241) (lf 639585919246123016) (lf 48934106505241) (lf 48934106505241)) (node (lf 9372026984762097385646) (lf 765702101975515172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1270046982634954770) (lf 107214866432044) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 2023609) (lf 1080973869248479276) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 972852294893371400) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549813) (lf 8560181059691454447664) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625612834976808796184) (lf 1117010368419266646) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 8486403099391829803072) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418583777316) (lf 6051225691885624573972) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70927023808609) (lf 1062968266563715152) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740061028098481635332) (lf 3522871) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289445) (lf 1026906483658686492) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698586323) (lf 16577200160) (lf 14698586323) (lf 14698586323)) (node (lf 16846282987) (lf 1044919782925271066) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 7379562412976084877352) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509769) (lf 6272586614173472079880) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926084186161) (lf 130852890460196) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51129505521691) (lf 878304193998700596) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 8264979110216524578862) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 693632413309550606) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 113643749955258445950812216) (lf 120959567364166) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15100813465) (lf 1144040762276560998) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268019740704) (lf 9298276011418640646208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563847118798886) (lf 8707628896098669903892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 116061638501487749844697152))) (node (node (node (lf 148437156880390) (lf 3211601) (lf 148437156880390) (lf 148437156880390)) (node (lf 1342104577746755618) (lf 8412580074508629049372) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 121510599237781) (lf 16577511494) (lf 121510599237781) (lf 121510599237781)) (node (lf 131957302051044) (lf 765699902952259616) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 8486529186987256873000) (lf 132504104607913) (lf 132504104607913)) (node (lf 9150593986187843240088) (lf 8781388844198808289288) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 958547) (lf 127554758180906) (lf 958547) (lf 958547))) (node (node (lf 14832378013) (lf 1035935129162006586) (lf 14832378013) (lf 14832378013)) (node (lf 138001260044443) (lf 8412580087702768582708) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555800657) (lf 738668409583337486) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114816699) (lf 129756868477016) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528357437477) (lf 9150287705672744402968) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044231) (lf 8855473093253559795784) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500755045) (lf 8191246162823429537812) (lf 66527500755045) (lf 66527500755045)) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3244321) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 9371810764144247308312) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147913) (lf 8855473108646722584676) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 7969714100451206758426) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 61026184060971) (lf 7084360459103108497438) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061571222) (lf 122057803939920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203907735727) (lf 1044923081460154400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428072601) (lf 900827139132686376) (lf 119309428072601) (lf 119309428072601)) (node (lf 134702322458773) (lf 1008908577555300396) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218709) (lf 130851011411976) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131093) (lf 108863462883376) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 1117002671837872200) (lf 122608365592719) (lf 122608365592719)) (node (lf 3557138461) (lf 9371810782835944980538) (lf 3557138461) (lf 3557138461)) (node (lf 15504023779) (lf 9530507278) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 108860241739846) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128485) (lf 756690502258327580) (lf 57727649128485) (lf 57727649128485)) (node (lf 893021) (lf 135799216144398) (lf 893021) (lf 893021)) (node (lf 132506789159081) (lf 122056126218266) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980840616371656237074) (lf 3342703) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131404458745999) (lf 900812289283031080) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287332377) (lf 8707502788712033533960) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084202605) (lf 792723699739787300) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 102814874558611) (lf 125357412614188) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564839) (lf 1144031961552699436) (lf 1564839) (lf 1564839)) (node (lf 1576329145255452702) (lf 8707908112678497615880) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9298276040562678857908) (lf 1044931877553176624) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625756967207516209176) (lf 1080987068958376032) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 8265096213702441074752) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 693635711844433940) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 120954869743696) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205152083657170950) (lf 3350935) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128105521225897) (lf 6862999529118679597084) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698569875) (lf 11006271524) (lf 14698569875) (lf 14698569875)) (node (lf 9224444023324234498218) (lf 8707836064980064206874) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2080579607) (lf 3309953) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 7896107275837910876200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441666201) (lf 693629114774667272) (lf 119311441666201) (lf 119311441666201)) (node (lf 62129454063665) (lf 972867685371740196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214830101) (lf 1008913530995081268) (lf 2214830101) (lf 2214830101)) (node (lf 16711622837) (lf 8855301942174068244526) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 693632416530776078) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 136905641107641) (lf 130855172161606) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 106115624206496) (lf 8265105225299742343240) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407277777095) (lf 8560081965106489327636) (lf 131407277777095) (lf 131407277777095)) (lf 3318163))) (node (node (node (lf 11745222791) (lf 3342673) (lf 11745222791) (lf 11745222791)) (node (lf 128654538793122) (lf 8855337961075482624028) (lf 128654538793122) (lf 128654538793122)) (node (lf 1098997070630109332) (lf 16577691740) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1957999) (lf 8191147090228696973344) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233365) (lf 1008913529384468508) (lf 48930482233365) (lf 48930482233365)) (node (lf 434227) (lf 9150620980841263448104) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 8191120055436793167880) (lf 14967087323) (lf 14967087323)) (node (lf 2023669) (lf 891806190077001770) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454295) (lf 1144021520219095098) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126002723126591642) (lf 8265042163909842763828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555735073) (lf 7305676343195658960910) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072701) (lf 127558113624156) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608610) (lf 783709901133545496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 9298239987019668127816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 999880487445594132) (lf 62129454243913) (lf 62129454243913)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p32998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d34252449f8e9a127a251c74d0945448e45c88979176225a890c44308713a6e2818e9aa23f00c40f48022a23b10bc29448bd913622f288dc79b0d19446601b8214a22f0104021834aa22b009c08180588fe3217c3f851138cb24416155827ea1cf04142bd81be843700f488242138436004c1094e9b8a021c5a729d0d90d5d219606b817a902b20f440a4857865a219442b480f91ae203a410d0e710413876729815d02c63872729ce9b02aa394a888c01d01ad443e1b083d8a21b11cc23c8716a217192c324859f0be14426122805ea20f0f9c21c5105820a103402c4fe186123f82881c7750f4d440615b834aa1cb4394091437d86120f041be50ff820a016287ec30906f912863a684a0a1f743040db480d901a02f446a87fea1f30f3c17150f783d20a0a425c85f109543d622a8716a1e7162c23b8528a1e3091480c50ef8cb21ad2876c03302da029c06c50eb80320852874c0190421439e45d87ec90031fa4030c8d71001017e030800100bd43961a083d89007231c40150e387d2196c21c50e1836e437e40688d51035423e27f908ea1bb06fc86dc87f104b217c41250d98cae195438b50d3882a434a440c3cf03751f963f28880a1af028405d50d589fe409c2ad50d3848a016a81cc7032071434601a8070a19f1dc41bd50cd8872432e1f48716a193196421c50c79086216e46b885aa18b00d4861c1e90421430645d8820906b20d446a8840911f235c44750bf89fe156a85ec2bb2177196440250b98b1a05dc27f855b0a5214ac3ce90b78e6a1e3a85ac0a70b9d42ce32c8284a163029c857c50b029142b6424887ca1571d343a4855ea1531d343a48554a14f096403650a5839213f2409c8bb1025428e7b885851d0d42860f48214a13f0c3418580229fbf1bb41228ae4832306447ef4ea9a13e15dc2c28ea8a13f3f242bf8ea69093226c4244fbd9f7a427c2b585771fa5427e7de8fbf0ac63f0a7dec56d0b0615e47de509d802201c2130c261022e01b20c9c653087106460c88193069515761b3812a8ab315742178558a13710c421b85568d271a743498438a13303b424f48db8e920f0c46d47a78e921e9a84bc36904d1425618380c906ba0c92849c075212301643f9c7f311aa1f9a0d5c335066206aa847c58d0a5542361de83da8fd7231c3f5508b88c6149a458c8d711613fe63a38ff8a1130dac7fc50878e5e420631e9080a10b0ef41f05083866a0cc40d050818e8e0da43b2507f831204ca83ec1cf07bd41ee1a281a0a0f321ac46387f6a0ef01d483ac007026541ce1988264a0e318ac837c22b0bd941b61a08122a0d716e438b506981ae02dc6f6502b8e8e0da481550678e9215143d383410949419670d81891d11418e3a386390ec941863a3902aa0bf0d9c0338122a0bb11c438b505b844e0b0282cc74706d21cac31e8764a0af18f446250558e221e42829c3c70d6540be399902ea0a30d841de82f707b5413e31e86390ced41363a4876b0f45412e465904991b22202823c2fb07bd41161dd83dca06b0c1c1ac903484930d543a08248a0871cd43c848338e661e42194c3070651092612487591066230c4675041879206820d3c47701b1068e0d18341034d40fe1de83dca07b07d4769503b8e6619cc2e390398e1e1e32431c7370f211f8e3f18862a06f0c1c81ac737064940ce2cf85c6915b230c45650318e8e1cb481683330ec923163a3873106be1d92404c0b71b951f9646c88088dfb1f9446286fca05f19cc3c7484d909a2022816c59f0bd9213646c884c91b71ddc3d348518fca214419648ab91b622aa2f7c2310d3617ba815c72b0ec9202e66f837319f90c9e39d8326823b108408e806c8fc31f84405502986121d243bb8716a04f1dac3c74323860e0c8a193c307064d3fce08c806c910f236c44342c78ed61e92162c2c5067e0b1a430c653100b07a413f479581d204a23c9c8bb1009173e282814886430c1c19045c98f2a1c043c943d786121dc41bf437986120de21d6c3ad07ae0cb47f9886087c71d2c11685a50bd504b62e487030b9d0496096833502490f7e1f1833107bd40965e68c170f9e306a613cbd1184e1ecc614501f86ce09a2457c49307f51f7e3ef88ae891b1d1424643fd87ca0ff23b4c74706d21da2241c74d0d2610e422d854f0eea127c1a087a688fb11f438284829fc70d9c074812a81cb0d9c18680e51fc509ae11585ee84cf099c199826a9463407c5188a35095228e2811c0cd08fd40861b58768a03f28b451984ab145d28b625884bd14594076118859f0bd5406e3968762a033103c7fe501791aa20d280ac2ab0d65404e0c09011807e01d2807c0290486016a41ec7df107940363268438905f226c417500b8a0e1c5a804c64d0ced20de46b8836a00f00ec03b5005807e400e1518076a00301dc7f3cfe7106d3ffe28584389ffb00f402d4ffb853e09ca7fcc72b0ecd3fde1b183e090cf23544334ff59052235c3f44ff391b621427f8c03f00ed3f961e4876b1fc93fbe46a87f29fdb1f9c7f5c8d510193fa64078fe791ae1fd2415c8c71055122622984889fcb1d242a687a69fc71d2c115834a9fc30f0c3bb837c9fbf112c043420d840e083401143af875e06cc1eb46ab8e921aac7eec2310be13f6e7ed8c250c1a2bfa7edc5f50bf62c027ecc4df01d2127a128c25f04a20d2a7ebc04d0801) (ReplayFast.packedGroup 6 0x14a291fc09f0b9d48f6013919ea4770dbc08fc5050299044608f8111069545168a287e682cf059c0c790cea473077c00651878cfa19dc3b69186a46f078c00652358ffa21fa89fc0a1227d48ce3f8887ea4631fa43f3882910ce08042fa83f0a45f078c100522d8892155a915c2e100f2429e7f78840822f045c8535229830e01e22f0c5e10695489e22083fca44b3f9c46a52238a1606a2895c28b2255473e8e78438a443193435a51cd8a5a1db43c787330e6e473406c521f82a201c290ec1992161486e2178083219d48660198070a42f16a43bf867aa42b1dc487e52139fea0802896c40d2259484601180c70431483e284865d087127e611e89f8a41b00cc905c17900e143ce27f817921e548263fe91aea37f04148df52078a7a12141fd5205854601e2901c04507ca10744575201801609ca8ffc2a51fe147f63fa880f026547ee27f849323ee10e48fcc5a3080147de24991f10bd610028fac52b0a521cd43b68716a3e7106c46146a389fe124c2c584010d4615528f8c3e5083622ba024c0a100910f0e3bb83c30f4947be1e0814ca3db0a948009126a3d705c403851e9830e15a48de51e7807a009c20790d52292467a8f2c18100f2478e34588bd0ff54786013803b233e1f9c7f791b2a3bf060446f51dda37201e28dfc03b237d44fe01f8181001a44fa8edc057061e08dc10851d98b16149a8ebc12102260d2a866c4ff0b1614a4295847508e21e248c490cca3ab118438b51d386ba0c9215ec2bd057e0d2a880c2b3220106760ce819f0695474622e84a0a25b086c01e84872259473e0a6877906f5473627f8037003a02a410b831f018e4624296876d0f1d472e1048022a393027c0994049830a04ca023c04700920d2a441c8a7110522268248888a38f0f0c3bb837aa38b437c0dc51c38302450c099410f8236043c1a5488b90ae222a8d6c467235947067f38078a32b0f948ca51bf830e15bc8ded1af237706e48dcd0c10ff13fce0178ff2a36f04341a551b5809e0d2a8d9c18100e946c605080bca35f061c03a51ad81fe02f28d5c02f08ee046406951a9891e11828d3c2a500f146963268ffea34707bc2d351a18486406202cc105007601628cfc0fd00b10b0e11382c2a33b09fc141822723370efc16448c38886230a8ccc29d00ed465e00980708167078c14381fd01661f728cac64d2241464e2f083fea3231cc41af8766a31f0a9c13f518d831201e28c5c0d10e7a034a8c4c651230f193c38b518581a2034c39e8322a3071cec1945181842208542e28324a2ff05f42e7517d87e20a6c2e886b2a2f7121c1f7512783c6449a8bcce9b0e2e194421c51778de219da8bac49108c145ce2878377029928b632684430dca28b28b8d1290fe6015a88cc01d0429036e88c832481ab036c00880d4a2df140c28290fca2db194c13f516b8ce210e28b4c50d0e2d459e33a91078f161e2474d91070e2d45962df85b91d3614ac294878920b9458e0c48074a2c30d6c39e83248f570f0c3bb87aaa0d716fc83551538d76454a8afc59f0bd5457614e8ff0a2b70a9480348ad886219da196c8ad0659456632691578dce19da8aac6eb0b95454e2d48676a2a319343728676826f027c09b514f8dd6170433b514d877e43f2436c53d112e21b28a5c4630179452643387e6a28f02840ad813281df1dec1be40eb869603ac0778022a28b3fbc03a514390261fe403a5141814204ca89fc7f500e944f639c8480a277078c13951398bbe0fe27ffc4471ffd44de0228022a26b124c1fc5131814244c414d80770fea203c006911f2267077c1b78282a26309fc14081df06de1f744088136a25f43dc402829b06de01dc7f48136a25b1f9c43383eea2570a7480088d4a173111c85c51298076400a2ddc1eb0b75449e1528272a24b079c011511f814204da86ac5d307e121be34588bd10dd433e0538148a047110c516c5df0d65237e01d807491bb110c1fd45bb8b76176c2d348d9888a012c04348d78cb20a0246ac29d04e9233612e806c918f062483f800700e9230e2ef83fc917701141f2911e916b111c86a44838d3a120a130c02f04c122be22088ae914b1cf4811475b899228b22ecc7430bb117563a185d48baf1d0c2eb44898e8a12223abc7410ead1d663a0875a89171d043ac43178e8a122a17fc2ff062d227e18490ce8fb723343ed485f919a229242ec85f10b920fe42f883e902f217c40b47fd90be1ff2006c8d7001920a646b8828910b227c44248a79186229a439c8c310e5228e46c88a29137226c46f4891917623723eec8c70fb92236463888c90d7231c43547d991aa1f6242ac8d51169214e46a8890865b215419647db90a60cb2006c7db00191f763ee800c8fb31f6400650898e8e4222837c74b20dd41c63a59070a133117484c42c78e920b1a831c36920c517be3a585eea063188c818502d8e9640b2810c7472041406e3a3901aa03b1d2c80e426b8e9609aa200c3e508010fe61f283f89faf0f947eb47a38e921e8a1bfc30906fd1eae3a487aa8f4b1d243d2437b86120dea230c3e708c11d963a387648ec71d1c3b147a98e921ea2057c30d015d1d9e3a38766864b0c1c19245ed8e9617b27eec74b1fb917c63a585f08bd31d2c2f445eb8e9617aa1ffc3e507fd0fee1f283fa8b4f0fa42d341f1861607c27ecc74d1fb112763a6849c894b)) (q (ReplayFast.packedGroup 6 0x13fc22085548217075c05c92ad0e6e1e2c39a872b0e0a05dc932809909fe3dac7c485711bde035408581d5022a3cac24f8f7707a22f245df84ab1785075e3c588c903ad28468dc81ba941b007400980d693ef00dc888821893db07a410c48c982f237ba0ebc0b9255a1cdc3c58735119214a427f850503ae3a347c48e4321da0f4c2ba818514ea28f41dd92c09193035429481d79b920f4c27f85051c1a37042ba8155030a29d451e83bb034a0cd41ee40b9a55a1cdc3c587350a46075c05c88c913da03546f749ed81aa3a3452383d3255e025c1ef48c9812a02e21dac06b042502e629187350e6e075c06a85170ac24ab43c587330e561dfc38c8a0d03b616442c68a71072e026404580b8872f3ddc68e810188263daa07cd23308a102e607c8d2f1e823edc1e88103017103e607c8d351a1a0f4437080b908a221f444d87d7098629cc05a8b7081f303e408080b902063d2411dc6e108a104061e88f49020611443e789f7072e284207cc8790fd603e41e88f491b1a00ec88a40f990f21fac43a8fef10fa226c01380b9020203e40818ca5194e36c47a4803b0dc2016c3eb87d5048a122c46488df04760ed442840b9817227b2538ccd11c0638247068413011602646a78de100760f44370845110fa21d444d8fef10ce1f5489488df00ee14e470a829d07de375c6fd8a658cb2286e1f29120941b148c50649eb862a27aa506c0d5141a37bc7468a1b13d60f4c18a89ed07be0bd495c4a1b81fa3472506c0d5148d02e650680b91435291e746855d82be37ba0ebc523255a1cdc3c587350e661cac3bf87190a26075c52392b71a3a0f4c2ae91cd094e3dac9638a65209629c45308a7b14ee0c5418984150e424aec2db52c787be0bd417d864b0c163e3a825ca7114c229ec5398415069e1c84825846ea39b3ddc09292bd21da4b0453d8a73098229c22aed2ad0e561ccc3c587370a46145c3bf8735148e075c95b83d30e0e1bfc2768125257a1664212842b25820f94220855d21da29845218a7703f210e476a8037239943b60aa90ed1c854b16919805ea587012c22283faa273110c89c52c186c60f7295fc0e909414af61a0833102554ade0eb8e8c9fc700f48bd4fd789da04922aec62f0aba3f8c7eb4a4783ae3a345238a6582aa057c72190ed1bdd291e034806703ae03dc2b083d3037e207442d8a65148a291c5218a4d0c1e0f7c7c782fb0c95299695b8a6514ae07d495c52b7a56e4ae295dc8a311954ae61098ed4a56f07dc0fc83a8a0db0d8c83683dca56b05340a483c106f54ace0c08130a563007410b52af93da298405b8a72a55b1e2c7cb52ab8312237a954c4ef211145162a683c90f512c962509227093d2b9e1cd839f071e2daa528ca5115c6293c1c08a5295c729441c2838b161d185630a8ae70bfa2b8a586c03b228a016a552c18906e62a920d3c307061a069a528ca51161a0e5c58d4b19a5522cbc58c838116494aa69548b1b071a2c3a954c38707322c32953c413081a3d4a952cf55254710247b152a19b46062472650918076424403b529f990a1054617529d887a322a94cc02918c14a3694692991a25304615a82b9069530266cd8f891c86231e7f58fef118d2f86409887a97bf08fc18a820494730c546a34a3590562042519c06b04cd28a62dc8e9a944730246f780a11c851b4e0768022898f0c2c0f78e9a8973178c20044b38da61b7c7b544af8e961d2435c43ad875a12bc2598a25096228a2259c4b909662fa2257c3ad17be288c2648be0875b0eb42578a33098a28d2257c4cb098e30421d6c4af096a12dc51c421d85a608741d6529b8b562b8294cc40f1ea54a3620384151a212fce2088bf299eb3d9c0c48d9097e3025468c460b8c162fc25fcce33251a02846ed4a85848a08fc67a46198c0a2a1230ac6170c022fe22ffc5ff0c2a186457f52978e961d24357529580524a4e01d805a98133024721529188660cf4028909ea51f10f471c4c099bde3e246048d9aa51b3c9c5188d869a4b3494946840b081e34a2946cd251f36105c6914d25880e10542088d24a51702845184c0d814230260ac8a30980f0b8c8538ff0946346343adcfe920fd12fe518875b097e12cc2568c0c897f302425f8c108eb7130c3ad84b9180d2fce2038f548c172fcc94586190c162bea945cbf31602184c6114bf38c2a186c3078af897e34a2c5f98bf10c222ff25f9c60d0c2e2fca945cae515ce1824570528982fa155a943c04b115d4a1601f83f0a3cb0a8c8f2528386ea0ddc3d252818ee204ea924c14d2492052293fc79b0a7d49f60b585cea4f7121c93cc03f07dd49de3298282a4eb00f41f747ff81fa054c05080bd0ffe3fbc8ef5273801e47aa938c41d00da13841fd526f8422085431888c4a4db08c42f5476f8a16052a3b6c76d0ede10e2935c00f00320862934c29f04e9499e20f8045118549960bb85288e431c842455263876e43f20e9c1d307b949861e3869f058d497e39b877121fa0f5c19883bf10c20c8a92ec4bd0ead496e39b9094a4b302dc083413b82760df25f7cbef15ce2b8c2fb8ae097df4964308860517dd49665fc85fb17e5495e3268678a4ab1dac3d3525389fe111c21c52518dce112c359524f8ee20a0a926c4312497426c2aa83c90f4947be8f790cea4930f0444f524789fe48b2922c4370ced490e0b592418a0a) (ReplayFast.packedGroup 6 0x29ea85cd0bb1df1299689482a321b9230e1f78d9b00761a2479586bb1ed6230c85c912900ee46647ca829b1df219644028ed5047a00a453280f900b542e646183ef1b363dac85c8e4302d21aec7f7887508a2299492c48c387de366c7b590b91c8605a401d92c9118605f403a92590d123cac1499208a59342e472185051c19230e7b584151f1e10247ae84032172390c0b486890292005c46186eea4b3434476a50b98d123cac1f78d9b0d7649646f780a102b229cc7468f6b21721fd47f7880f10ea41fc7c492c908a2299421d8ed51f024b3e01a92cd82ee01c2964cf6b00a61a242018397081210547ae8f8f092644e437750b987de366c7b586891e5649646f78a731d1a44a495588df1f2a3e240be90b91c1929ce0ac8181079e03f45395259a41a41b2904c7fb10921a2479586bb047a0b9c1e88f96a1bb429c1704a73836e46e446f43ef8d123cac0458e8d14e605441f785610d763dac1e792091f0205e492c8def08a203f486e52bb81163a32943c4350d7149667b586890806102492c8f5c94e701c401a8a72826f0dbc09b43efa0da0fbc040817d01163a3453980350d123cac038815102f205c46f78e43079e03f405081b7103a203c098836f06e629c477c43ef81163a347b58a73006a014c3448f2b0d7648247c0807102a205e40b88def1c860f3c07e83ef037e2074860880f10f601242288f8908120e5c9438f5c87df3dac34485850ae63ddc7c49287248e3d74242803d08120fbc8a4923ca50f11240258087092647c4200869b0dd94a0e1f292869e930f447a4486f8ba60a7c4374a7381163a348368ed500521a24795823d0d763dac5398f5d007a102402d87e90fce1fac407886710f249d422884850ac216142b98f771f1243cc92392831bdd29ce539868924b31bbc6f086f2a0db48247c04a739daa100c8368f6b14ca49646cd4a658d123cac2b08029047a00ec586805b08761f9c7c08fef10ce44a48cc8f951df219645398f890a6a062493c8e431eba14145324a7389fe111c9298a7307ca3d7292cc08b24b23a32941c17d0332390c8a0c153228141b68368ed4a1630d74190506d880600a43448f2b047a1aec7b5845110f21fac02d803b1b36022c7468293047a114443e884914f5045e01881168d1302343444db1809636c2344d06d08063dac35d8d9b012e34741cb8415081200ec7c78f5d0dd23e547cb92bb08763e0404c8e8d0d121e6c964858b1f111a267ca91cd054a3be494187fb0ff222f444b86890ba242c429f92cb9f1244d62209134a1630f940c081871c8642c47c45283a50601d28e6d1cd00ed4b263cb879b1f124b1e24981d6a57741b47b58d1d082a3e3c7cb84091eba0f941cb8403191632342b0857d0b1215c47c08e8d1f1213fc45784410926013c1fc85570c52065408884faa50705f41f291af03023e2472188af0882124c28580170abe4a0c0a752b986ea09f295bc37304ed4abe01f90d4a55b0284030880f10b602ec09881b107494a2684e85cea0db3dac35d80991d1a41b422892598b123e5a858d273115d41b60468d9b10ea21e47f787eb012e347401d88df235e48f40be818120da3e246f790b11c85482621d8f6aa40f13bc810506d807648f48364bbb8f7e2eea875c00f21d547363fd88bd0d1946d600c83e307f9468601491a090df21bc1f8519f806242828c9c68b107f20fc45f517d808a0ff2890c59f0bd1444644e87fd00e9017602e8801017541b66f7818120d943b66f791e11c8541b60b68e42a097060409a501d912e14fa80cc03d081e40648a490d49e931e141d34e0d88763e02704c18123ba06ea0c6c0ab031a0522701c35b064137ee0b188809bc3012c4614dd7849a079c1084dc98b8a16f438b4db1888a21f443a88bd10a614fc29d817d090a021c200829b0ba21a3a6c6c1c5010d215e152909087670c041d988568bb316742ec4d35830e2c32697c44b0096178c1fe4ca783a24342652c6df08a12f0e2e285bd1d352f062e0915096e300fc7f7886722fa01da53dc3cf05cd29de93d803f241221c2436c40d007a121c43683ee94eb214c7f78569235e061c01c920694e7219c7f7803f24f201d4242928887e300f41f84a7183d209f2531c5c10cf928f6310901c93e3161420981050def4b14228446f89fe064a235c46f0dee11aa464c34d24b1122607184888b07013c8c944c5809a46d224fd05f068a407a085c3c9029d04060b892408137042c956878b013604047b58027016202640468a471d1a366c07e858907a600ec0df8821233d040604b8d1c8173234c245409b8136042c05c92ad0e6e1e2c39a87330e56100c7bb84fd09e603a404c809701623a34836812306ce3dac1e9858916ea0c5495c409b81724ab43c587350e661cac26285830806040468e809b1d1a4b1c1e9849e8b071314253810b016202e4956878b0b06026404b808d148e3a340928d1d1b3603fc8f089f102e2390a2c3c069039204922c1c5831ed5127e24f84c109762f22262c7350f1602e408580b10b0e13140ac8a472486390a2c3c7330f1602e408592ad0e6e41f44648f2b02ee00d41e88e8d0432161c0f48b2905123be2464c1771d1a3cac76a8587062a0a4c58944c58e6a1e2c05c810b255a1cdc86884c48aab0c541498a4e898b14a427f8ed51f120c542b68a62893f2efc2628bc083af))) (q (q (ReplayFast.packedGroup 6 0x4dd29d7cffb106a4e1a9d6c09f22fd43860c290e100914eae08280fd1bf94d8e07f9362a753430442347a9877a1ea29cdc47327354e9e14d86b09e8b16142bf8f44a74b123c38b53a38ef20dfa9d0c6cb144d4e7e2f38400a73b055499fc373267d4e6e05491a8a71f4e3c215539983d6169a9cbc37302691a8e1f286a2a72b0f3c9c35393853e4d729c8c155037d4e3e2498400a71b177c200538b806a42829c4c1790a594e1e14f828905c51a8e3519252a70b106c1fe5383915622829c0c37304e92336018842111994dfe1ea858903794df6370931ca6f70a2453d537984b209341a54ff388423fca564c2d705a22b2287cc29721f14dde21091d6821b01a427b40a5821a029407a5375830a4db29b9c5731d51178620f82610bc20ff29aec28926b94dc62c28450863300c412c8318a6df0074108536d82aa22029b5c19f057f0afc46c5347888a4d1a9b4d099004522ce14f868c90bb2174459536782e243422adc01702e201f42e740ab81ce02ac2e7449587aa15d40dd413b89fe43cc2c58449006a07a4868813b248e156c24a848f1fc202bc87b843504fa01fc011413b83d20204402827d0cba04ea9b2c1710a0a14b29b1c15f037d0c6618c8210901b03f40248153014220329b0c28902aa0dcc9348815267d1a3e3cd868ea6bf061429e535d879e0dcc17190e510814d6e053816d01a54d660b893578a0a052a999c50b26654d5614f868aa6a70eec1ec535182da44929a7c68b10aa21029a6c52b0a5e11d474d4dd78c9a375a9a5c58123970f4c0dd420f841e472a88cc01122314d2621b8678a68f1d2c3a6804b08013abe2b2857d1d5d4d163a58400a687332c66f80491a554d063758a62a67f061409a4f158afe162478a533d861a0c240a64fd38ae616247e9533b83d245328b4c50f22d14ce62c89164a29b0a0c8a6827ea66f10dc33d5335802a00841085333814e053a998c4310cf54a9e39d8322a54b1c0438785ca9baf177c6eb52a38cee172c948c7330cf1470e3ec87e697bf00ac5ef421d86a2087283cc15723852b9e152907895c72b9c5715271808a49c2895c03f225547de22091f68d471104351504b82ae412a92ed2a725491ffe20692a28c2b009c3ff45ff8bfe1852928c33b2521074e1ac81d29baf0ac492844a98e3e4972244c4a909111c860188dd68973110c25c434f869e1c828d4c50723514cbe0ad911ea65b11240cf83c7010d4cae32990f6a347196c8d145bb8caa16ea84cc74d2131418e3969062a65310c433c5327a31a4c967f48138a6471f643f3805a81b7036c10953218a0a286a98fc50502d614aa98ec3d505c54c6e1dc82c8a633194c33c531782fa053a98ac7dd0fed4c4e2b3927e915f0f944575053a0a61aba988c58d0a514c3e0168070a61b03f405d530b8826445285ac16f21694c2680b8276860b0c1418187d887e310241f851d989fe4762983c03104ba07a4982c5c10429475e8eb806ca607161407f81b8a603161465252ff888210e297ec0c500454bee3298676a273124c20d9138a5f3012c8f952f7807646ba97ac04b23e14bce21c90cb87ce432a024c153009148760b6921ca5e303f48d8c15323614bbe3978762a5db2dc43f352eb8cb21ba480a41678a16059a0a2c0fd13c903be0a280ee9feb3fd40fe52e9847a00ec01492e7a5c2016a3fec1870ad21ff2972c49309e94b8e0b89288a5c31f9c96fcfef233146f620390d48d6f061c8de46b18d6e10c43585125814e051a356c3e5009e449224ac4950aad1a9e35386ad08714b7615590ba891314d424440cd8e7a03348e9435586aa185c3ac52db88ee0c92969c35923831cdc1915123878e1ea2888c1571c11439680b8274a0f347048934e5d830e3972753c6e724ad36be1af83249acf0d7c3988322981330246b381851b5d30260c481811d4d291e1b181cb21c9288e11882c8921b401401f907921a91a3e34791230a751ff6888853c8d131ff444e43efa0da0fbc68e802d23d64b6c1f78d1d1ed641b404a8e8d25a6366c72181811446291c3448f2b0d760f3c0aa92d5053a3be432c890d24a63e2460485731036220296dc3ef1a3a41b404a8e8d25a6366c72181811446291c3448f2b0d76068c22384ff079e4b5414d829d1df2196486492d9804209fa96ac079214e0b8a511c3ef1a3a288c913c0891b35288e52386891e56288c14d829d1df2196440282931da9288e52383ef1a3a1a2451188411fde3fc47ae92670de5288e1f78d1d012a3a341f78d1d005a291c7b586891e561aec1e792d705120b9476a8ef9046e07a432c8211042a09fc39d86a10d3e0ae470681ad00e601c40a8817902e20c947218a23066a382427f81a10ac2156a523cf6b0d123e5437692d51c1a0fbc68e841f148e02547464a478d123cac1f78d1d0112366c15180450d76291c7f7885500f21a2c0c385d1244e3e22523c3ef1a3a00b40d686891e5602246cd82a3008a1aec420881b079e0b9411b806d00e203dc0bc8a46a5ab3dac7ca8f5d25a64b546cd52d7852643e296ac3ef1a3a0254746802d007e1a2479582a300ee1fd4407843b1f0201c40a8817902e237bc72180a1030204ca523ce8d07de347401686891e56291c1e781b7030247ac72152d387de4b460448d1ca593078c7fd52599fc21562461c1e304ed0fbe029868907de230c04e52098526) (ReplayFast.packedGroup 6 0x9e294cc84905c53f3603c8fe902612b8e0c7927c876708b42d285ec8173037c26583b3017129b63188764869b13bc8c842ff869a02dc17f4a5fa6521ad2528ca5115c629b452f838314c129b61ca838914d93f2e7e58fcd17921ef460d522f85262c627e6c7bb0fa62f627e5c7cf0f9a1ed45e64fbb9f9a3f2c2b28fba9f9b159c2b88fb09f933ef47e68fb30afa3f2289dc64f0b4d42b636790030a9348d422845438a92150c21c500f82e60272645c03b030241e4001909298cf16049e64c5d88ba03b40574c55825e31e23bec3b70ef9314621e81449873012c22283fc82eb05d408a847701a90516645812f028a02646364145828a0b340978c51012a022c617806f1872318401d829d233231267f3913a867708f4624406f86760cbc623806f0b8209a2628d27718ce02641448c6c8617095c2e0821280df0c2c18390d100de0862624c03b25cd192620d85df0c91311e1858307006a0842620d23523fd2ade32692529403104c0138103212127e620a900e906b3fec14f87d9906a0b822add0ad08a10ce601d9198825f04bc94e8145a4ee319a097cc5514020b3419c812f01120cbc1ec82cd067609b419c82c118720a241e7944c80fb0c241868147267a01f4219909e825f2804166809d188e0c2c186929d24ee0514620802300fe01f46308c4714024a7493b830b061a31040118039009630bc94c8c75065e0cec1668263047a016c3f487e71052319c1438ab7151a0c2c186929d24ee01c4620802300960cbc19d8a01059a311c1318c75157e109c1848abb00720ce419e81e3245e0a7c3ec85a9025e4544628855b02da27e2620c32f067628041668c4704c630bc6208c61050e319a620c915047a31820a2c03300de2804623833d065e048c19d82cd04c631546308c2f188208f40a280fd18fa2794a2081531891311e01a83070616084410c833b065e280416682690b824a7261bc153260505160b0814493f310ec19e832f024631746238c3701fa27e2a27c4092479513614e8b04a897429c87c4a0194024a72a24c02d226d4a7e09580d09403512c62a8a0118d9320618a828d16212a4e1b98a929403025c6178c810876100c04b9277065e0cf41838c67253e31f4375920d287631040918c61062a0a3407e8a009903025c61c8c2f0076320446f843b0fee31f43f5920d247a3102640c309061a05f40c0818718925124640527786160c2493b4c75985e102463a544b811a31b2158c2b10896193437386b2a26f0c2c18683e5226d51060b89440a893142c0a7544787a61e145bd544589da04aaa21c0a120f15106282933ca87f461c3c5867ca87b16fc8bc543b84ae17049a082130c961e2c6d75439882643faa1bcd150822346a9ebc41508263dd29b4c04b088a0f9421593d7236a4da2a1ac3fd1fb21002a19c81b037150c61b98eeea403480405e45a38b4617aa8a5c09f2295492e248924a86370c6c2e18212a85f10f47464a298b7e28a2890c4051a2909ae135912107c60852a16c43b1d0d50ae21d8d16a8530dcc88f53ff851a4ff23eec1e30fb9492e05693fe891f10c42c5848f249548b628581992459509e05691a8a8170614a05804890bb057c18a82990f062172a12c44908dd230e2c486cb08a120e63658d208a77225c29d47dd81420dcc3ee883911854ade14692b6a84700a41219018a7bf002c13c485da7be21743365421887e3d92a0fc43f1bd1507639b8328a8371ffc6895419901e45029afd35f0091505e21d8f529c1b10f4706535fa6be205e40b889ca327464c89d5415926a07e449f54118056057ca0845778b0a15dc743541396262b040fc8b40a8230c5405d517b9052207244ac56f090e06149af815511262254407886b22f604caa07c29127c1503640a8130a5470fa421a92a2a817203c449853ea30b039c8c250558e0a4152a04c51d0cf5501e2e5873b0e722832a02c57f1fa54476217911d216e14aaa01c363024d2ff62ff8bfd17ee18145725401807648f2911d22302994ffe2388460a57313fc9ec42a985524ae28bdc00722f54ff618a8b14a7f70bf4165c3330595493e927914ca7f306049cb42cb86620b2a9fbc72b0f214fd641481fca56f078c95b531189fe05d498852e58b1e4b929f9c41f07f522b637588aca4ff062493f53f1830e40429d3c5d1274d4fbe1de86b484eb3f9c13a53ed8e961d1c32450158cb240529f5c6870fa94fa67f8868325094f9e121922ea7cb3fe43b3872f0a594f8e3bf83a8a78b0c1c9e250ef855643ba9f0c37304ee002c09853df8f060f4c1d44c5381ce048a628cc5118a60d2a9eec8c5042d4f6e39d91d2a76301141ff51a38bba468a8cfc255233d424e01d90928a5f04540ba8477276214ba93dc7f710d649ea9ecc4930882155a975c4430bbe4baa82ec47520b94f5e02583faa7ab0974018841f1176031403650e586e643929e9c16b26ad14be2c884770a5d4f4608a859102ea14bc0ee92d301a94f3e1229018a79b0f540df53cb87d207ac01141bd8aea0f540de531d8dae4c729e4c7330b994f1e32e827ea78b0d641a553c38b1211429e0c76109f54efe081815b01794ef61b99268a7771d343a48558a70b11149c253b983d20a129dbc633084d09961138264a76b0ee41ed53b38e8e13da9d8d1c101a9435e0aa80fd062a435a99fc3d11d45437e0aa933f21be)) (q (ReplayFast.packedGroup 6 0x244034835d039504ae86886192161032e0f3821481230bec04840c58be2191a048c60921624834095873b0c1242c406480c50e621cdc065809103aa0bd43258ed30e16059c892808d028d1c2e33e8a570e16296c52c86631f1d1c2e0fb8a4b0cca3e3a30bd3331ed11826095831f06ba075404b81228647170432542258f0a1e0c7c0416782ce38840ae8eaa83b3346c7ad84091ed104ae1ae812b0645059e0b181551cc1032e11280cb0e6204ae84a90d081970d7417a81d505f6032c19281230e7601a430540cb94920bec17a82250be60c7c5438069084e032c90681d505ea0bec06480cd0be608941778a49063e2a1c3048617018a307c2e390390e1608241ae80690256137c0ec80910d5a059c4ba83bb26a215645418a6f0bfa18145264a6f94de3874544ceaf280a3a1a304c1d506ba01a4095831f018a032c183874b206608540f383b307c625d43044a878be6182c819860c95072a0c543860115aa0e3c5624a87969a0e3c5d94a8396960e3c5d84a4d95860e3c5694a4985f60d745248325206a1cec33e460d8c1a2ff42ff86030c362bf2524c0c90c33032c0384617949a185c52485fd1495185e30b8618949b29345448601150d051e1dd814694df304c1c98baa92eb1d241de93c48c1b2ff42ff8c250c0e2c020a3c147034107660ec94448397072c06481228c13110c35a843722ea43621fac5a90c121832114c97517dd08961ae83230e0642c46b392a70be6024411282f5184617b42f583e511ae07c411483f505f6182a4bac9750bf2184c3078afe92eb25d4301860715f525d657b861b184108961ae90b1018a032c9698d67254e02444ba82251fb6308a0a3d223028d295e5418a6f0722295a7edc22d291125d617a82fb0c1a18244ba893f07222732304c6110c1224aa306c92d13b218344e54c2385f6307e60f8fdb184651c46104091876e0d7404881d507b1059e1ae830707ca13141144091876e0d748cf83230dfe4f14380837b03da0a9c93190b1060e4b0404881670256445ca434091a78a07b40ea80c906ba0c1c0959117012208a40d48433219d52261198228a5830edc8cf90b1022a4b02a43c229086a09fa8cfc35d076e07541ec90d106ba425406487010e76048c8cf837aa90b1dc493146c1a5fa3cb43608f20a5fb1b643618f6c8453032c97e4225845208929dfc02708ce4efaa19c1530302231ca1954838cae10e2a40c87908a14f6624285d127614f0624988af27b206549e0531188ee4c42a3fd05324a951f6329932b03d219dc33c85c50b7a493c3b890cb0e2e143421c47638ec6406c3958674a8f719340b885050dce47ac84e86790026444c92453c18b06131408893c0a8f3061c902538591b61ac246bc2ab11ad41063b8925f0f1d08961128022a01b167c2e54f4d837e207444785149cbb1dcc3d14e1f844e0b226acc44b2019075e2c584ff092622bc9ec81d7009a4102604cc091c3e39746ac4ec18a46172269cc65305010816014805683ff081400281fe9a131dec8a64cf19a123b049c28cf09a1334247a6823d1a71342611f82431a114f86407883727c151de77b83731c8151d671283731d651c4e389870f0a214f9e01493e6a8e7386c1b98e72a8df1c04a3754718c022bea731c1870302398a60fd471183e2be42fb8afc983f18443028c1ea8e3185c2fe860915ed51be38785cc83e308b42d281f0a8c70cfc1988262a8a70a74624d199050e3122979c189161921be364886ea5b705b48684fbb8f1219bc3c592f29857231427e4b738bba44ea5b5c47523b1155e2ab85590a12515a59fc35b23812cf68c8835f25b52a6e311915e952f18948af453996fa2dcc29c8a9e8a6f0e841c88b6a8a6b14c47de8fba8a6714cc59e8a990a722d22299c535152e14cc54d45358a6a14dc59f4b6f87060e741ca8b6e984f2f4c6138c2b17a94c8e01e8409264550de86893d782ee02727fec029047a3ff29e8c23d270b091476951c5830a4712962c24525892f4e3cb8bd2a6e71ee4a295333a7ae50da964c47727a12036013880ca55b06b49b94eaf8afe3aba925c58d266547be14392c8a3a316f4a314a6d86ca29b2394c0a723dd0bfe39482fe8637096c18d40a58a1a492a020c041014944c6025938481db03b48e84c59825e31620adc15b226147ee22091faa423057c956405d804e017201bc037242147d621b91f4a8db1dcc21c546b81fa47a28f1d1290546478aa34c0a102b628c27f1c40d1fc50b8642082e0a8cf102c486533389fe49928e2c0490ae6054c07e91c48bc301142f0419b83360dd49995465805208f402d543d8b7250f2a31c1eb0bc644eaa30d16522a14a5611e9294a8bf3fec002821aa42700a49099292a58b1b7c20a8105258a4dc2a2ec295040120d63648834a8b71abc8299102a83350643fa50fba1f61fe251ec69b147951667198f270312361aa2bc69f078e1e92950d2a11f55515616283bf050530b66158c2717af30ac6164bd397ae309c6158bd297af1ed43de87af17ad30b63e48c2c98571f3c3dc8c2a97a71ed43d68bd298571f1461554538f5a1edc5e5545185d20d849da50dda1ba01da132c2ed04c947a60b091e8a293061c8495147881a00f47f1914922293fa60c491471fd24042a26c40514ed4cf622386f30d654c0e3679392a5ff42740a452e78a160f9497f529d9fce) (q (ReplayFast.packedGroup 6 0x17f4300892c89931cdc10b415b9ede056c00a83e509923cbc04b808d1ec23a446908d9f081224d46f991e11c8e47ac4744935a41a23a236cc6d907060e1c4a346d992720e444c845ef8bde24e41c489588bdf0e0c1c089348993056c74884c9059a056c1f28f610db20f7c1e789390bde0a4c14489811db23bf420484071a424c1c7c945ef859a056c21a8021002a0f9449c829305123b6477e880517f602740359307123a49bc7c985ef17ba263a5fdc3e501124edc8aa4bf58e960d0c1a3874905821ae25eec60513151b6621e8f968993132436c8bdc97c7005403846d9859a056c1ef83cf1319132636c8bdd09923e5a5eec15b1d2113260ad82cd025e1b3c26483df0dbe10d401083cf0cee19e449c873305260a24865877105063ae42e08f1a899310d421684c88677008400a930482b70cec04c8f2f07ca3d8404580951b3e348401f8bdd1dfa43440ad8173004e37ca5eed1990fea4344407815102d205cc72394291be5056e1f28f610116367c01f833b086a43440b4817702e6391c7c2815b1be50cee04c8f2f07ca3d847b780211db2022c04a8d9f1a4200fc204802928ca0cec3f38efd1fde3fc421e829b22da3e5a5dec1e3174f08f499148e988763e12264d297195512c64d389ad07ce0f9426484b111d24afc4d24b8588921424a414b65a55a3ec42b48fb2969f01149f94b4d8a0a465259dc0ad25692c8601f818700ea2bae8dc8880815b0c340568dc895630ccc192872095031b6c7974a3d97fe40b43574a2b8a0e3722469c5091b91234699987e59a261f8e20b8f628fc341748d447419f961d023accf2d0eaf2d4c6ce4741969a2d3c3db8b448df32c8455d82dd1635130e50d84268953420c82243af8ed61cac3c7439b8a4a410a17bc36105ee4212178c35905e24ed21aac9530f8a2542084c45302121f94236421d87720ba41f041b58ee2410485a8862820f2cec083931d170a2ef41ce839b180a496c540410798064c745c2821d11a61f8c5de8bed0fa20d4c0838aeb16760b5c26183af1561041e5f68bbd145606d4601931d170a087446887e106b62cec1a9839d0736130c6028a8115621cdc06f8107064908765de8bed0fa20d4c2548bdd264a28ac26481b50eae1c6c38e8c0517ea0874575835b0416470210ec3530eae1c745fa871b180a1d6437c873d060e1d041aa860518022fec3a58a3d0b3e2d9410e80e116762f8c22a8383174e1c5a992cbbd06a62fb43e884a9019a2f7298ed31d1779130e1ce93251809041e05880cf020e130c5ee4ba78ee22e9a992c38307362e9c9408a80a63b0e5459d4a6d8e5a29b27fbc4ff0a5524062628400808f011c04348f391e623d40fc890083ab07547fb52ef8c66108a960d08326a52ffe35782310d692e965dc8bff070e2e92946c3b30bda0fa401152878c9a1b9435744f589fa13d43ae93a48deb0f4414493ae8b6716cc37a85b6a4473ca414e8ef6a3fb061c9154b53853a0a8c77d4b5196a22d4a843c4f5210e13ea8ded1931ab1467e3729256983b1d343a583f89837164427f93c0979b306c60e87c517992d5619a833103512d465a88b2f0f5a2cb25a8c7b90f662d425a9cb5516621f145a951938a0210bca1e42b383da0acc8b6510fa8c6443a8bac65308960aec8b682810032008404380ef03254556329867b006a4344430932b03d24e2c15b9215043205b41ad90369b5f0a1c6d75125847a00a462850b78eda42da88bc33f066209a2867c57524fd42c65bf839517690b8e1e8829305c54256329867a83af075c93991f0a09302849df503985361e5c35a4c2d808a107c0364295852a08f4616454f88b6153c2885033a49e19e27edc16d24313f260c4932525553aae3ad92aa9d4b4aac0c480a123f931c66389292808303cc0204e7f901e04d273ec653265621842e083bf242a19ea730c7bf05c9388602785e707f936be14f919299270a6c8b64c718fe601da3ecc7d923dd314601d92930fe6400a616c6c314c923261b28764914f0ef4881484d87ba41141db814a81d70f1407540db86be1cc406d8d668ecf139c97744e98e5e0dac274876685ff0bfc42688c889df0dac27746d38e6236ba265c71d0996122a079c0f30da5213e0fd872705fe16d4453884e984b1cbc2728766821303842568108964b1154592479589c21e52611ce5d209a19e2610c28924d1307e3308c13828a31e25fed44919252fbe7f792aa97b71e6ca054bb397a630b45ed4bb18cc249dc0a28c71050e31a25d4c14519252e8601f91bc96971eb44c944ef89de1d9a580c3d105c52bfe6288c7895fb31446384afb9fe2429c98e45538c06272a078c553079203c43d3871109492bde2be85811d052b562a7910295a72ea41378b6692eb39fc4ba8e7c958b45542e64a8787720bc41f04a838e761732537c3bd0f4d297e3268a5e849b00c412641d9a51a076237dc8cf1196229c82485b50df611a252ec4330045093612680ca88b33174057845909e52966326867a94af10d433d4a4d885a4a1a525cacf07222afa524cba117d60e4459949758ad2159473d470b887a3d92114c5f30bda08a230cce870ae63d92048c09103aa0f7a304cea9255a15ac75245a58b4a3a1c0aa8e3c8b4b058c0ae8e1a8a6b05940ae8dbe839716941f1841b0be1059e1528a5c828f14d47e4412b809e110c9cf40918256) (ReplayFast.packedGroup 6 0x1eb449845f58be610d41f483e50bea17b4818833320c219ea302c92f0f6624c22fac5f3118a08744b185f50e5625044648395131517d610e89d507ea17cc21a85f5131629b433d45f5918a0e644b1455389b2151424e43f5838e056c3cf85f3043a071c1f483e513a241bc2f68333067e4edc1fa855307b6263210ec21d0c0a1c1c2fa815b038e1a0c3cfc6dd0db63c82341c15b0be6087434186050e0e1e7c33089c9131a4c7460987b48d0710d421692970d051ed64a192a30e6610d421683e521964ebca28947d0ee228f44ee894f278225e23cfc935277e2762383c5f3276e181c1b2898d0c022472302c21d0be610d430287470e0d181610e85530beb17dc2fa89d88aa70f340e3815b0aa61812303c369276d18162f983e713b230044e586dd180631b46378bfe8aa70f342f9866102b60f9c3a787cf0f7230044e489dd0e921dac9518c131b9109663b590ca843b087412c85f314ae40ac2a94603931e17dc4c44553a81e154a2fcd45120a2293217bc435085a0bdc1b08a870d71154e2fc8553133117e62fc895484b308742f981c70042005452b821504b2180c49385f7125a2314830891906ca0e5448e46038be617ec30289cb118a41844b0836503ea262416b8eba84b324fc2fd8914843b174410e85f30ec64e7c33981c707d2005400f83e50de209642e592a50e321cec39c86030c0a181c4b389ad084e01a40fa88ed01ae2022301c5d10be6056c1f2892f125a32ac48c89210f5a1f0c30187550ea624c4492903d077a1e9c2a2842700d2248c02988e3016e0422303c6050c0e267a12cc5c50ba208742f98763273e19cc57f81c702b60fa41f3825910c229343a490291b921e7c65581d30c0a0b3c4bd826f1dcd1e7e3cf9335038e0d641ed4259843a4cd42f987630ce6071c0ad869f04b20d649da4259995618144ef935113c1087633985d102b610d42169063278a4fcc10e85d10be6503c9d290510f6a188a10ec6b90be6056c1f2940f27d20764301825913be27843d987b1131e27040ed821ca74b4e9449d540f87ca01ac21353f3a78a418c33985d10be6071c0ad843500420f94133940f1d923c7ca14869f04fe4fcc776542987ca17442f98435085a1ae41328361012a01ac74093e907aa180c4c7540f838e17cc13393c520c619cc2e8815b086a10b4a0786b928a22d4403593e90f6b180c3da540f8be6099c21a80210d3e414413f940f080e01ac311540f8be6099c7908ecb1dde4fce14393a500d624ea9f4c99f13421eb44d153c58be63c6e0e386f08c27099c13483371b91074e1aa894a838f074c17c81d30c2619cc0e3815b0ec60bec36c8f1b22ae24e43e28946a2af0fa41f393c512fa26441ca87b912d2455c4f153c587d20f9c1d0839d0f5a25644b6899322af1cec8144f1b8f6a2512655ccab125d1ed64ef839d131d1d8e1f48021002a49bc39685ca8c27071c1f283e922ae17a40e987630f6a271c1f282f91252184c4cd8097084d1d8e010801505f20bcc046916d0ec6085477b8933051a3b4a3dac1c70f6a074a4aac5f7133d1ed61f28097084e076417c89990bf6247a0e9caff086a19dc21a815b038e455c33c92a30d060f9c2168dc9275e51f40e9468387ca0fa42f48c771912323c2e986c513a1074e0e392a303a60e3e0108015118a0ba6831821083a710d40ad81c722ae19e43b883e507d217a4219801f1e364f1460193f305d227844bf87cd0bfa27147c8838f071251dc341890912d6053c4aa83c503a50ba63da93e912f60ba49e08950a7e7274c3da89d6a7d31ed4340892d0c023e429e2c15b038e455c78d84350cf21dc41f283e90bd227644e889dd12f21ee44c693c105de253a9e0c26f0d0e3bea9dfc60512551d8e7c88ef7054a3662383c8c50ec61c1c9db83690ebe0fa41f393350b96461a9dbc43520c21d9439686748e0f0cbc3838764a2af0f940e38aff085a10d43739297276e455c9d78a3ca2af10d48ab53b78dce4c729d7c43507d210b4883876b1065239647289d4a74b25143018940a73f25144a0860512294d4e179827ea07b24ec48f899f12b6266c302903ca6a31ecc4c74cab923a1f1449648e593a61f144c54639884e0764311c981133e1f144d041c78dd6056c21a8433085a188c19b83430e8e1d2463d9297191e1b2c4ee89d90f361edc3dc8c83137e263485581c707b9188e57f86eb086a453c0ad83e907ce10b43118ecb012e19dc33c8d13013216fc835910726461dc46558eef051a4c9449e86370c7213bc49d891500aa2392311c15b15fe1bac21a914f07ce19dc33c906b0ee2188c4a1897907060e244c692d312c9188e21a86eb0cf20f9c33b906b0ed610b436593510d6a4a1c31182ef18054d4621a86eb0cf20f9c33b906b0ee232ac8a783e51dae3bec7af8097051a347c99284090c6e24ea992c43507ce19dc78d876b20d54c8e57b8f650b123a1a98ec4350cf14c1621984e909de149a600cc0113b627643e2898ca56b49746888d15080a344a820cc0313ba1ee44ec502192be1efc4b54f1b9292250c3da8944995710d401082829807300c3de87cf13c1301660287bd0f92278a602c9dd0f66276a601c9930f6a263a600cc0113221f044c74c018f9e1f244ef4bffa5461dac6e44bfb901e20dca0745d7802a006c810876900d90cb619685d697bb3fbc43393e8926b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c48b872b04c624ac3de82d5126231b412c426382b6071c040808f036a2474078825b004219cc48a80db072a246212dc917123a006c2168cab125a1f443dc87cf124a24c44958fe50dca021e0438234849f1d1c21a83e9085a1dc488393f6836b03c404081b5017108d63ac823516a60a9477342359afa0a7c6c3421d9e4a3bcc14e8d94836b056c0e38081011e06d41f4801b085a0f9410e8309238e227c3b883430782518c8658087012a1cac6018223131a252c4c986e520e21d64343898a843b06d40478b3f043a17bc4b6839512ad08762f78936836b020410e85c104b610d4010801500e219ec10c92810e6e06d4192421d8102096c127825d0b82071c0ad83e90042005400d842d07ca08745e0807100de08642f88737064a48340b9932310c60274384876b010e06742cb893d137a25344b993c11389088e1e883d31cf108762e08a56817310d433c863514ad023e0478361038e02e41ed41db886a413a05cc1c7067e0f7c1b080b90323073c86840b9812a098a047c081038e0fa4010801507ca02e40c8808f0dca19cc48a8927042a4b4c48c81fb1d760f6c19f85f105e1023e0ed89310322071c0ad84350042006c216892b0f76249404783b907760edc9108917010e0a14342875883b706440e3908c832302e404081c702b60cc41b2892d07be064449587cd03b5064637282c712621edc0ed40b98102071c0ad892f01721b940c8892d0f5a24c41de87a50eee246c8468359071a24620c8c08102b6071c05c84350c6219ea05cc92f12561f043d787c7125a24c449283650e0d02060ad80810172087411183cd06ca0d840c88265125d088e0ad8c010c0e24ac48e87c9125d087605c8081043a04240e38f29190a32240ad843507d20054216801f220e0f440c886cd1f221abc3b588632086088c48e895913060d9c83488e68447005400f836106c62464490906911c506464958361131902e608481c71e52056c05c82230ce606441e88938844702e452b822320c61d8a111c15b0212071c7948081044632ac1ad83d112b20e8449c422387a226420e9c7c50f96270205cc08106c20d94496815b017224bc3d6893106b204240e38f290042005452b891504223b4c952828728ae03c477b40b98ce6064448a4081843a04240e38f2902b602041e880b90ce6064448a8939128217e4a2890511f2224cc3438948832304246428c89085a0fa421a9107038e3ca4010801505260a247698ef704324cac07ac77110c502e60ad8109038e3ca41e880b9131a1b847b440b98212071c794815b086a10cc010842d003e4ed41ed86b307760edc7c88285029e1b34a3b8978810310d40408678811f071c1f04081843a04240e3815b0d76064478d808105ee02e41138269011e08d205cc3cd07ca3d6c79480b91b3200fc0788ef72446466485382e48173006c21681c3010d02060c88f1b0212071c79480810d3e02e474580f503a6254c168894683a7064478d80810d3e04240e38f2901723a2c07a815b0f9603c41118d992446074c8318a568447006c21683e5011e3634a0781d9132d03d608481c707ca252c07892231b32023ca0781d9130103c621a92d881733da464383e51eb6056c1ea858913221a0c4a589870446503c4c081d9080a0fb40338f75130a239c26784d90a8a03c44c1898f11b6243c3928357017225b2040c10903223c6c7b486bb043a071c7948c851912056c00d801f149a089c1348235011e0af474583d50b12264c4c889870f5a019c0358081131e175c26c80f4846b0a6c1f28f5b1e52366401f80770ff621241e882e4832304240e38f2902b624bc0c883d112390646137821d0212071c0ad8f1b03221a7c49887b103b7076c4924191990a322421a80210036245c11a81911b3209fc91142f1925210d4010801b085a0ee41de83bb076e245c4988a4d010e0a14343875684df04240e38f2902b63a2c1ea83df123909963e0892c843b174408481c71e52056c2f683d10d0504260e383e907ca17cc10e83f50bea042433982f104de0994308860f133641bc48f42f187d2008400a83e513a6272c4a285e920de1a6c496821512a207dc1678eba84cb0fd4084867315fe08742f981c7086a0fa40108015085a0f94137861104ca1d243b5910710c60864178861b8d2e17a2178ca3312510996339815b0ea21ee434185ed1252099452686f084cb0d84010801505e2086413245ed87d20f9430d85ec8ea30fa41f289d720de24c2341c3e907ca262c837891c84df19cc0ad83e907ca271c2f485ed0d2e0ccc19f89cf07b61ee44c441098bea0fd410e85f3038e056c1f483e50d0604242f485ed0d2e09bc3a88611139a1eb44e74751867e0ccc0ad89df13c21ecc3d8898f13820f860ed83e084df0fd41f285f307d2071c10e85f50d0604242f486970bda056c13789df13c21ecc30d898e84df10d401083e50be60fa40e3821d07ea17d434181090bd21a6c13f85ed0d2e056c30d81d316a20b3c773826f22ad186e19f833307b504262f9815b07ca274c47289d50eaa1d4c3a886110c361eb43e189c71336275c4de92ef077a13b421384e309ae23ac02989a9136a076c08483e1016e0d644b146838bea0fd410e85f3038e056c34189d311ca275449487ad0f860d844eb89bd0e0f076c842468387d20f942f483e907ca41bc34b892d125e) (ReplayFast.packedGroup 6 0x42600a810881bf037c17f424f87d20f9430d41d38102074c17d86f283a702040ad81d3049e092612486d10daa3da2124c2491f1d093e1f28097084e07644ce42498db63daa0edc3e51d923b2c2048cec838f10ec76740818102071c0e9c01507be04260e7807081b7022467c408f811233b2040c0db011e020411b893903b60cec084829305123aca084c015011e24e4040823703b60cec03880db05b2263437282cf1296074c4c5874315fe0424330815b086a00841418249131219ec0fb859d0b6649849278771049e317c76b88a113263f6c8f5839b131e1e646e58ecf13061c7423286fc84930fa41f386310ce616fc4c7899120522d2a0edc08f0102036c49c82d9131a08dc084815b086a008400a829305123b4c77b926f042a0a0c4c7867306de455a0e9c3e907ca1a6c7ee41cd81e218dc47381b500da0154688418ba86238e206dc0db14ae036c0e3808f0102062c4c482370042005410a893903ee3aea0c5c0db010208dc0e38021002a085475d92d3023b50540fa81f712c1036e0e38c6f18da0424794808f010208dc0ad843500420f9c2e0906b1d760474339877105063b9c1468939264a0f7c31b80db127504760e38c6d02123ca463783e720d60f9478f808f0102056c08e818b132206d431886211e42263c4728409080a1c6c10f8248836b26440ad83e707ca30044c690310f8e1ebc4c5898713260fb42a989848317071c040823702123ca406d840307ca3c7c21a8433002a006c79084091a0a01b41b181d5210a1df208ec1c702123ca42df815b07d20f9c08e89a1263a18c49f4893b20520e444b7411d838e042479484350c6619e2078c981036a18dc600408f810208dc08481c702b60f3404780f11e5204740c580db036a073460087c90c6e268206dcf2107ca3c7c20484051a0a036c79141cd836a300431b899c836b18cc31886228317023c52b411d838e088c0ad40f187a2056a06ec7cb0fa2277a05cc1d313be1f444e1408f8212071c0ad808f07a23ca2047c1c702b6023c05c83070e6e0374865876b0ee203c41c1897b0f7225fa078c9450f72252206ec3d118dd02e60e3815b04c602e206dc0150036047205cc081046e036c04781c702b610d41f4842d04460f446378ebb220e02e406e8ddb062a259c3e887b90f9e257c4b589650b1e1b9482640dd802a007c08a817301a102e679283e71e4615e405c80dd0e6a11ea06ec01507ce007c1f280d701b24afc0e689c1096212ac4d940b99e463c9423e80b91bb5023e0408237038e056c21a83e9002a0f9c216801f0e8e1cac0478ff92322422419780db220e11ec06b83d11e4a3c8c6ed8ebb0173119c18a895c811f020411b808f0676359a047c72b0e8e020411b81c70cc2056c00a801f0172036c04784eb09e2035c60990cb0ed60f448108ddb062a3aea047c081046e036c05c815b038e06d400a801b003e023c95480d700da0f447908d051bb63aec204831512b5036e01080150b82085a047c72b0e8e1984047815a81731cac3a3866102b61394047cc132196093c3b58087a042021c3df838112fd021e1c089728103071c330815b0102021c05c80f1011e1d1c39580dd01b6076c27284d309ce304c865824f0ed6408412c818b12490966316825a83b7036c0da8259124218f4320862d135626544d487d307da269c26c89a481b700846b385c103b6036a12cc1db04b1098e1e88c6c84b70e040da896f12ee0fb44b84259802a007c48c818b124a4aa447180d7016e0f446ed418b8fa61efc49592611261037605c808f01e23fe48c8832f06d2246412783811235023e05c8087086a023c06e92610ced037604780f10172021c0408109038e19840ad843307d210b41f2825b15fe1b947ee8259125a272c4a289d313c218fc2ce87bf133e27040c58fbb036a0fb44db80dd09b6133c47689ad109e259c4318771070625ea06ec15b0cc2042404080f1011e096c05c83e9010e0f943728fdd04b224b431f899f13a6071c0c581b507da26dc4a289cb07ce037440c885f0b660e5425081f312ce0cd48e0418b87ca1d3463b83ed136d03760ad866102120204078808f04b602e41f4808707ca1b947ee825913c21efc4e0892d0c7e267c1d8822713a62bfc0e3843307ce10b47dd859b0b2606d40d6853107da26dc250854701ba0d0448882c900e6062a12cc3e706a61ee449889cf1292275c31f871d0b3a268c2d788a311960e5412c848b12d623c425384c1114a26c212dc4350ced023e07880b9011e056c33990410172020433083e70e921dac609906a81e302e4043808f010204240e3815b086a0f9c48e81db127203c43a492610ed619dc2e0906b17623182078c98f0cc20fa41f383e51806264c4c687b70ce618fc8388987131226044c5871d0b3a16bc45088a31156232c078825911ce4afc4c283ed096a3d5212cc357099503c638e84a709160cac1ab85d911ce0fb426d89848173020405c80f0836b0f941e88f1e81e3021c0478081021219840ad83e907ca24744978cab0c0a1f243e586ab1256249449486e50c76515c31891452246247c3808927121614c42a284ef0e46167449188e30b5e0fb407184b71142221c2464087811e02040e3815b003610b40da891d122e03c412c892f0c0a1f243e5892b124a1b948a2808684b3056c0e38081011e06d448e80f104b6)) (q (ReplayFast.packedGroup 6 0xe644b241b5803606d41cc8918836b020431e82f90de5034600d80b7003e02040ad81b507d2148c06893c9044b26ec3e889ca81a303444dd87bf075e273a0dac01b036a27341cc8960836b0424040815b01a230041f781b5039b1e0c4ef41b582b6006c3e2896901e30e544a3401b816e0424040815b08660fa400d81b50b9a04b406887330e761ce42f980f1131e264460089591306149c26087ad07de18d4310834f1326262c467824710e610f420c41b5803602dc289801f02120fa41f28989036a07344c885230a4a261c4c18727044a247483890591316263c30184bd049225641a786fb03f624e2112c1091312042400f80b7039a264429289830e4e148c4c3801b0a2609244ac81f9049e263c25e86110449093e00d8109039a264400f80b70a46261c12480810e561e3c3b885ef12d90926084808102b61cdc6b3878f131e1dac3db8992839b020412d81b5803602dc00f81090102056c1f2898d036a264460086631eba3b5412c810902b626340408255049106d6291824f130d006e084801b131202040e68991036a096e33383ee842316742da41b58212006c4c489910e4607cc05b8513003e02040ad83e5131a30043e387af0cc6261c4c98f5d042214844c2898308a6096c2f981b50b6e464445484a7110a11a212dc0810492056a0e6c01b016e144c00f81090102056c2918525130e260c0e6898d049f1eec3e68993075e263a0e6c109131207cc0108015039a093c4c7902b27b9093e39381090102056c3db84bd13261dac127878f13161cdc2fb8959044b1bec1a741cd8212262439381f30102056c2f981cd131e1edc25e89930df61dac1a7878f0e6e25620e6c5f313121c9c0f98021002a4164314863b042e262c4c086d30b3a12ec05885b5110611aa00dc0b7003e0424040815b07d2006c29187330f1e261c2e3876b13261eec3db898d0c62263a00dc1090102056c1f4801500360f941128c0120c61cb4982891d039a171a112c1090102056c4c8878307dd02de0848081016e08942e4899084b324740fb893884ab18f43168641131a262c4c087c70f5e0fb44c3899304222612123c403021202041f383e50ba20fb4323898528de419a10fc021002a08620dac15b004200540da80f11302190410b41b5804200540da83ed042e18b44c540b7844a02da108c3e707ca154a05bc0810b9202da06ec08d1b3502de05b801f01ba07d60ad89df0f72278c040810918020fbc21a8021128e076c0fa835504fe0b4410882911dcd08461f2825704aa18e20fac43500420f1c34f945705da1ddc14182c283b7056c4ef87b913c604241f48021002a0f9c10a82110e7640a436c897c81bb056c4ef87b913c602040848c0107de03744e184350042251c069835504fe0b440e885970b36153448980e105f2025c49781d31cde076c0d8862309da23ba0e9c3e903ea07dc4b48a8313990386773828f1d75034e040869f05e61bba068c3e901a502de05b8081004200544a380d101c2273410c8215118a18f412b89db05b6199479540e183e6251c0ad83e9004200541f383e5071e418c818872d0be618c4497821113aa30144ed835105ae087c8c8874320521f4c123897d138620c418083ab09de136442888ef01c226e2068c08107d2359c06880d38e5a1732068c0b7139a251c040896903f619ac76a40b78102172200fc1090102056c47c81d304b2241400f87cb0f7e241c484872b0ed61e3200fc0b711ea096448288ff069a007c00a835f184a034c36940b791fe096448281d3010200541f3801f061e096c47080d104de241c395848111f602dca0f8dee84df074c112c081044a056a12dc259120a074c08488f90102056c0108015240e4aa427789070e5a1f2448183ef0c7a1e0410b88f31d9d09660e9810911f202040ad87c50b92241a0e9c10911f2056c219801f03a6096448287d10f7223fc48487491fca1dac57f814921963f8439b825a84b3042447c81d30102056c12c88ff0f7e0ebc4844259821223e40e9872b0e8e005400f851f2552034c12c859118aa432c369877104b723d41c088f684b3042447c81d32552238428f88fb003e0054069843307ce0f949f29191066a23d425080b711fa12b46f341d382b610cc00a83e7003e14ac483852d0f8a241427284e923221cbc068847e8213042412d83df04b2074c040843507d200841f2894304de09fc4a782f512560a141ac83dd067e0ef41db82c713ba25e42f893c113a10a164a1828512ca07d476a82911d6509be17783de84bf008400a87330991096e12d83df04b202040ad8435085a3154132929704be1cac865876b04dd097e1ef825902b6020413282c704b6172421a8021002a10b48898be31d82097c04691eb05de12a435a9255116a026c36a82911ddd097e49e87cd1289096e12c808102b6096c1ac8265058e0f7212dc2bd07be09640e9808102b610d4010826504be1b54882825b1dde0a3c765828584ae4cd212fc25902b6020413282bd07be074c010911304b63be412f8284858f10d421683b927dd097e010801504be08441468ed4850b02041ef815b04ca0964216843505de0a1215ec3df0102056c1b28265057a0abc1ee42bd86ca096421a842d050b40fc35a426f85de1ad2132c2650daa1afc7b642659ed61b2c7ca42638112332212dc947128a1f044a14259a08e) (ReplayFast.packedGroup 6 0x4bc740803d07ce10b474786eb08d6358c24691930b7216fc2048029090248346e281f300a619c43c4916b0e2e3a44194844d0d960c542288b1517061584146842522ca39cc3f08171003a493a246c6eb25f6122e23d8e72890300f443a88791fde1fac7f891ff00b60a6c739823705fa194c8b68d390cf2004c3b891eb24c511fe6b485711add11ee14691ec88d702341f344699ad6508c6b64435802a00f4204887510f22dc421987eb085e111c353876b00b608dc21a4465811a358a21aca6f05f910ce01e8fef10ce01dc9d383f0808f0674023442d885a50ba04dc0150b76494c32b905d23b2026c3c7442d87ce014c21686bb285a39bc0e58e8b0db63a420e5c035241a06d412b830b1782170421282150da6072a216c01507ce3a042048053025e50b49068c571cde371401a90d1011a47ac0a88d631c3602847558e89156e3a3c21684271d1609ac5d085d310d22fdc59a880f223e0bec1c18bb6885b1bac0da914f04ae1704a1f84250ca2193c88c87e087cb453c12b93410b8219441f243e787ce50ba20cc027223e3fb487843f587a24e1a1f3c3e71cf10fa61e882e687cf0f9c3708e9087cf3a04a1683e706d21fac43c840908a200541b487e9106e10241fa8e8f224a47bc6b18e73284a0fa21fac015156e0fa674485711d210f9e73c942d1d02102402983e71cde00d4868920d23d605446e28e1b07d23a3c9e78e8b1cfa51cc739911f102a09221f4c015006a47ac04e8bc1217a356421383df1d2251cc281822306fe2e5a1f3c027241a37121f2c86304250f8610a83230397072c32243db802a193422591bd22cd0f1e38285108777104c22843b7853e08f414387d88763224442343af94a245341bf43ab96ee2e443dc8b92845708ac313902c87231b6c9e1438f8e7243d2061cf231e4a119c6ed40bf8186000c05f416f802a05bc28280a724921ca485a8033239e14ac90d854b038a2d548c281a886b700541e18ab711b508ce1ad820b254d08b600a822d0466008a118c23115350e3617a910e86d70054881946d0f4d0da62048ffc86cf105465243658c1640b430643639a8208fc67b436196862d042fd8ac086b310ec7c1435785e23d9a1aac43f0e150d4e04a8e8286a310f4790434f85320a5c75d433b85263b2a195d47906130a8ca2542f788763bca178c43b1ef90bb60448d8685d310ec79242db88763dc216cc43b1ead0b1e74585731f0d0b0e21e8d1c857b10ec7bf428585f641f2137c74d276509961db837a84bf1b3c3608f2a84b7096c151829f1b01096e6c582a51dd5096619a834504d1095616283bf2655056e280815a849f10dc926424985124ef2123c40f10dd08961ce853682131ef4084421f86d61e520e5c22d0395085e2c592b8842300cc9ad41f58e5623220edc4431c4102ce41580b283a70a343ee41cd8d4647ea0dac6eb2875056e388848e823b4fb488541098d762f5a078c16123590386013930c81a71684a0340d1808a4f5205cc02921ad02de0a990e0810f058c9a5408185262f7a010c1891c35007e31d8766803736f40aa8dc4802b00540a88be2802b04240ad8021002a007c05b801b010e034406980810172148c078876b01c22704124902f043103860ad8109003e02dc00d808701a2034c04080b90a4603c43b587490a4a17cc0f9851306a61f443e789bf134e2bfc38f90cb205e097c112863f132e130437d848a817307cc05c8521266a30042f983e907ca18d431f90710c46239407088a3119604744b3839913bd04763e289af12d213041a740e181c21f144d789cd0b3a1c7c2da40e19396277c391821081030344084808102b60fa407085c70e6630041f781cd0102056c06880e107d2171c399801b010e1f140fa40e181a6087c04340d381a602040ad80d10212007c05b801b048e30041f78087041607d43e289cb0cd22512069c08102b60344084801f016e006c1238c0107de021c3c181da81a3021c05b801f0102008400a80d301a2038410b81790da503861f4872d0c62171a068c01b016e007c040815b01a2148c1d781b50fa61ef44e240d1810e034405b843303a5034e05b8433046e034c08e80e103a71cc43698b3d27110386068808681a7021c82b80d1804200541748218810f021c6b38087003602dc00f81090102056c21a802101a21f143dc82471802278c1f7894701a60d5413f82d101c205c48e382f912fa24bc0e99474848f091c0ad40d1810e006c05b801f0102056c06882478a461cdc81380f081a3056c0408109180207341f74087821202040ad80d1010e091c600824f04b6277a127c08701a216a4123801f016e056c00d80b90a421cfc1f483e70f8a1ee44b489e320520e044be42498fa61f444ec424782b6006c043801f016e148c29280d1048e1f444b3824903f62512124c0f107a60e04737897b24863f82123c95f072a24f2078c0f1138a1ee44e040f18fa21efc4f04087803602dc00f808102b603c4291872b010e0ebc08e9081124a1efc498411d81020ebc00f80b70a46006c0ad8435085a04740da902b0c5a1abc13241b593ba1efc4df411d92561f4c492408781e2007c05b852301a216a400d808102b6021c08e8c60810f1cac3a390cb075e1dc404340f1836a25a4078801a836b034400d808102b606d412d87c912ca07e43338ed4836b006c0ad87c9036a))) (q (q (ReplayFast.packedGroup 6 0x46a438b8349068606849dd466ba41a372c76b8d731db202246768409007a1a9a0b7c16f0cd51c766cc86d58112346a0b7c0c102de025c35586d1811a32ca355d20d081200f436a808d1a8e48f43f588791186367a0b7c6d1018205bc355471b8b121c1e2b98f8c8d571aac38382ed1a091c1e36787071a4202246cf470b8056074a383c70b0e0e20dc45b80891b2e08d488d470b9a3233e414f91ef107e446a383d1ef19f202246be46ab9b3a022468f416f881200f436c816f0b1215cc79786ab1e3105be204803d0db205bc79786fda8ca1b3c07c416f881200f436c88c30bf621dc40786871e4e3b9c0b7939d1c651b6679686d91f3217ee2fd94648db316242b98fd48da3030409790f30da21bec19486fd012e1bec87986d90892330c65e8cc1196232b436586eb27fd1bf637d858b025e0f7c36c8449058a08d46cf82230b122d7237dc78b16d51b662c584ff215210e40adc15b23111b4606086d10b161b540468d7d1b3e366414685890d961bac5a246d5811a3672368c03d081243cc34380c08d571b3c1db46878d0e3cbc6ed8f2d0d4f48f4349d23311851a1e34985891dfa1a1c1db8f988d2751943f5887908a208ec343c0291e5e1b3c11e946505263c7470c87e903c60c549fa466b8d0e0304335868308123b5c7598ed91da2230c3cd887d117a3aec36788b28cd719ac343c08d1ae519ae2c584ff0cd605c47fb8685a13a4922335c3df0cd6388c6b88eb11e5e11242c483d306e610e49d18b988cd719ac341c08f1ae519ae2048e250cd6162411d88771dae3acc338c837049119ae75c93031dc919a6367935c8ccf40447f8817d0536053c00e90b28b9b1734706466585821ac2264d01303021322331c40526e1190601f94528c73102431c43098612401231fc3cf272118ee0468cbe8b9b10ec2e680970c7518e62c2821b0c72114231dc5cd018218ec7bf812f011a3a9c8ac87330dce193430185b91d9e345c6ca8029081218f47be92f72292061c3fa87f70ff203f4407886b112e37a4942853f1fb617443cb8e3d0d624e741558ef28c7b111c277860c8c7703040468f831a2e3654204863b11863e1231dc03d10ea21e47f787eb202648f471e8fdb1bd118e65ee87e68c6f354c44a8d968c67404c0c087f9218237ea318c54d1ef918b6014912c8c534c2442c46278112351a2fac23d13e1176e2ed913a8b9b17d42e646238ae62c822fdd233047517d606085fb0be9188615d827e8c370f7c3708a788c2346e404345fb887617ea306c447252e402c21c460b8dc237ca303cd9f0c0b0f7c3708b2a8bf702243018d951e4a17ec2fc46038b123e122fdc02d243d17e65908f7d0a9a38f4809818115d517d621d8d171e4a3b3c1b487ef109208f41498a7b0dc23e122f7c0891b3117b60f6931a8b9b1734060843b1f063c9476786cf011236542f4d005054617663fd884925ad0ea614983150f0a0ea22ebc3df05262c9a2e9c0891b291736060843b1e4a3b3c7c18d170d9e0da42e3c23d0fde16de42492088b6b056470d45b38e961d1c3234015802a2e122d7c01522d5168600a90b681e700540794553802a35622a6c0152349152e00a94248a8700542a14547802a2ada2a2c0152879083e00a820e8a6f00548bc446f802a11ba28fc015219113c600a909e89df00543b644e7802a494a272c015239d00de00a803689a7005490741cd802a0732267c0151ffd064e00a8192899700543494483802a120a106c015041910e600a84388047005401144c9a7c21fd225eceaf1d5912de1469126896b0ecc35c44ab9b8a3a24050846b8eb6458a1f3c29d02710306060809707cd03060608e7884e31b2c797413986e606248c687f5101e20dc138813881833a04a16846b013a0304255942f007e0274016864d096a434490691eb02a2371470d8275014244bc73944b5802a2adc7448e6f052647ac1ef8e911c36068c1e8818915290306a1784ab08d600b40608e73053a457414487f5106e47ac9c08e1a818300b43298071241a47ac060930710c24cac8bb83bf0b8a12c655882c88183194c0a8920d1cde12d470d803f080a3a3c6e28e85200a0a8c050802b062a1fd4518800d00c23a240ef80c109fe162c25844b58ca6386c0a8803f1d1e371480282a3215a028401583150fea1584518800d00c23a240ef80c109fe12c6927908a895b0a2443b8875106e3fbc7fd8009200512ae2358d628633141c83540eb8e124532020c01510c207a418c82b5182203ac0204275853a0a241b9827522b909c6005827089530f1483d82c889433424141448fa28604d2246d40d04ed122e3bd837e87cf0f9c672446b87ce02246724469802a00d4430932b03d24554042807f0326008c3bd846588be3722216c65320650f6e00a864d1ab21b942258ab707b6464c2ed867528fe4a1a1f3c43d285a1194746801500a6109c21681f307ce3a04204846900e611ac7539159156e1e2c2e5947b0b42386c0d1911307ae3a245528e7288d73a2ca118e8e88d30f9c9068053084e10b40f98e81081211a475391590f16172c19485a10b3e444c1588d6119023512234c42d07ce3a04046846888cb50b4746801507ce48346e2846b156e1194744947b1c3612060ac8ea488d700541f38c570dd610b4740803d025e11ac7478d63091a464c24093290326122a240c01518ae) (ReplayFast.packedGroup 6 0x3caa393c5471f2d1c8e2a38f768e3b151c76a44c982aa132224ac43d0035098e1318d4681f3376c71991c51e4d006e060812f01f2483400d8def1daa00fc24a8f8927e21fd43fb880f0fd60124a278e431a3a1b460b8930e8c0f057c5904495991a00ac27f84e7088e162c28f86550cae3be482e81e3020244fc721401b8a8e125400d86071f0e4fc43fa87f9101e4304368809728f6333c0248ce08c0f006c30393f10fea1fe440790c10da2025ca3d8cc90092336a368c1870ae601cc341802d01391a0e36c921f0375182e3058dda8c0f1b942a386059a32025c7938293079e3c9c3028f8c8037151c204802900363e1c8a480fd1bd9006e01484090c0e15cc0c393f1229234d43fc8fef01fa08f4860889710ea14fc6ed84511be651ec00d87bd0375181e37284090a8e00fc6f591e101fa513c71f90930fce05f421988db26b1125601f8ed11b96061c9f887f70ff21fac8608ed9289e33b404b8ebb02be125207cc68301f205bc39180c10e3a04bc31c86e51b0e0a4c1e7860681f3030490680f901ba151c0468d4728f61abe6cb91c51aa503e601e840901821a0c90680f91b363cac6f794650fce219c93a848528ca1fb486080fd0d563e242b985fb1f2d1aae2c5924702fa4dfc7cb40f9807a1024060812f0da2366435587e710ce0fc42e885470c9a112c2a98f870a0a15cc07c86bb0d5e1e5c720940b1bd91b462a386391b2e361c2b985fb1b3d1a0e097866b9da63b546b98c6307b518e632686e507b6112c94b408f887a023a2f4c299062a057c52741af8da23412047c5cd0182023c1d28f95035e3b542f480970c7234722f4ced50bd23caa31cc0290c723dda0d7ced5035e34742f485ef812e3caa0d7c03f081200a49068def23c248f407e87e90fce1fac849806117ba21e40be8451035e390c2f791491f1117be0b884ff0b1604048a58148874b173404780c10cd60e942f78683012e48340928d1b1a2a109466486eb080a03fc41c8a268d0700fc3938683005a1ca42c28405215a09c48f584510e5e38ca394c5e91e451a0e68286831a291c9e75d8ecd0d071b3c80292350cc517be06080530812175c90681250bde00a431c8053084a1a0a31cc40900b248cc31c4683807e379c7ba923d01fa1bac3f38bdd144d17be9068409007e17ba1d2c0c10d060e9404b8d1e874b3b5c7bc8f2d1a3e1614a26802d1f1613fc14983cf241637c407f831502be4d8c40e881b00c2216c7f79411074a404c808809f06de4c5c7224683807e03042048ed700523de408290932122060414d920d0d0639148b6871f802647aa353c5850b123f42335c08f007e030433586a70e4e1ca404b871f1a351cbe91a90128e3f04bc04b80730dd630c423d8cf90ca64bec33c85b90f12441c82e871f08991ca606087270b8e00b498791eb02a21b642f48f2f1c6616248098181142117a636785e88e4f347c04b802d1e5a01c48f581511c8a3e6480981810b122baa353cced1dae025c0168ebb05460f3c98791eb02a2389470485891db119ae047803f018204bc204866b0052175c35387270ca64834204803f0e5248f407e87e70fd64524849909110ce2f7443c817d053649e44618451050212147c6856106b61562394cdf31bda162446186cb0dd621f443a867911363fbc433877f1fe24a141e993ea8e4f48340148409007e1c9c6f98dd11882230a393d23d01fa1fac42b887911863bf2353d20d005237c46478f910d06478407e86eb25f639148a481711f16162c8b24683805237c477d91e1247a03f40f18e450fd2424c0068171275919ae204803f1dae483476c86a71b95175e02985c780e602720b7d2d11b35023e0478ed5018248346cd80891a3a102401e808d1f2a37bc795825f0b8e48f2047c0c102de19ac2eb808e8c4f0f3c9b140f9881203e435545d781821a0c3938585080a483439480970112189c1ef86d91b0e03fc14985d700d2280a394c12519663324212854b01fe166451247279b26022468a4683a41a194c0608053081200f401481250d061614082821b0fd621e422886bb0cf21e2c1948425140a28945078523073e27ba341c0c11ef6364c2c485fb011a3c8a047d20d1dae35cc0478ecd080a00f42f7466b82de1a0c33547258ae6437a36cc3cf07a63cba341c6830db21c8e046809719651b6634180c10db21c6e016808923d63674334cd87046a35f43348d528db3347c6908cf91a0a1b2c0f186f48d0f4d8471d4683807a102406086870d0602346cc468780a64834092803d0812030434186eb084a02346a38d9d1b3e364c07f93a08d074834343466b8cd61a0a349c4ff089210e2335c16f081200f4060920d1dae17be7668ed91b961a4c985416f818205bc2f7866a8d5700f42048369247a377a2f7c0c10d561b6439280c10d561b64329812f0e3617bc0448723089a30ec33d8a2903251c6e355920d0182347c68c8cb31a4233243cd808d0446502c68283df19b6057c149817114a51b66906854b0b161bec6a383291b3e32cc1e983150b12025c1ef8b748d574834060812f081200f439386ab0db21ca438d86fc8e5300f42048f2f118621e43f5923d1bb51c9e906854b0e3e351c231923d01fa0c540af87e900c202fa392c5890ae636d40448d3c8e470224987844d0a3a064a38fc58b0df6152c32991d902021e24927801d03de)) (q (ReplayFast.packedGroup 6 0x37a40508c7f18fa194c3da8ecf21a20544234912f1b291ed6792852f1bd2009c5d3836903be1f9c8b68fef05363fc40458d948f6308f41b483151fe91ebe3fa879f805648da3cccd1d07de3b547ca8f891df24a54223865925d91e5e6e5836919911e568b68281002601c40e892588f1f07a4216446b807e11aa196c09719990c468ae81e326290c0e1f7842715c90a869748ed4847715c411d41e1a24a07820f2c5710bf507860149295047a484c3f487e7161a0c0c0f281e110523fbc43381ff1fe249d41f8831105421d14071832c8d4f21242b9887d194918de0c0837302aa04d22fcd1af0ae63fbc43a8ca48a5f48342fc41aba6224b240d5852e8bf30fac35385f9080e087404a83eb03b117e62fc863708761e360468d948f030a340f192308efb00f44fc87e910524f9a31bce0d0bf210ec6ca8f2518fe31f43be86a707d618dc76790d102da02242348e3d084e345c7798373048a0a2458e8abf222e0de231bc3eb0bf2365404580c10efa1b7c11f9209108a1fac8d086368efb17e435383eb043a022c6d9477783d220142508085087103ae234865303d203aa3abc6df0eb117e62fc8e0c8b6f16dc43e45f98eae10ec01983eb0bf201c404c816d018238f43b6d0131fde21d43b3c3911f091d8e15588d71fc21ac23adc24316191d6611f92088bf319840a28757087601cc01983eb18fe3c944868f830eb23b3c868815102e605b4060809d1c7a17e402082751e291d6679286df006608fc0388fdb02e650b471e9209214e404a3abc43b0d4e3dfa3aac4271a3a04b494d47518c9a1b9c5b884471c7d1d0e80780708e7f05cc90c472f88763652394c3ed0f211c9e2048d1687db111c1f645098a1210e2353c03307d617cc10e817300e1198e89283b71af90d3601e802701fa0d34a27415b806a056c046920d23d6072c21e80c11b36347420490ec880b203c09841cb8dd6072a0adc5c7018203140ad825f887a366a0d7c4091965056e0d7860b02b6101421e8f951eee097c331415b887a34740ad803d108a1faca27920d1bdd06be43f8825035e182c9068405087a17367bb85cd1bdd101601a91eb241a10120d7c1af0c1710f479541af90fa21240d74405827610f41f2cd1d1bde390c8e28f88835f10f40adc3cf1df23e5412f9386818b0304868809d241a41f436c815b084a04941f280c50b0a10142288a1901fe182a062c3e5084a17048aa90d120fa00d48f5920d1e461cbc3538729202e1a4c420864f035e08dc06246a79c763de41248ef087cb10942e086d922aa434483e8151241a00d443e88490d4e0f940d78693046e193c06246a790fe209443e88490b0a06fc08280ff19a6331c3938cc4835f1b6479181af0b121a9c78987278d9e4e1a0d7c7271de1031610980cb232203120adc09d0b82455401a91eb241a0304097815b07ca1ca439780f9035d1cbe2b9872f08a21ce636786e11f311cbe2048cdb19f24d8468f47299f161ca407c8d0a8e531b3c337cef50c074e4c71f43e58b821b648aa90d120fa054401a91eb241a21f443c887f10921fac412866f046e0f942b981bf0376061439486030e4f0a245948a7b0a461aec53143e58db20f947c586cb0d9e3cba337c87f104a21e43f5887d1092170436c915521a241f40a8803523d6483410a8213019607ac36985f10c8a1aec1f28573037e06ec0c287290cde180e66c86031b7519be35d920d04261b4c01a91eb0e4e4e541448e5d0cde2d4473647299b7203f466b4727a1a219ec28e852308722ca456c8085059f0b3c5ae43e590f21fac43e884907ca00f4a278dea87cb34ec67f93871a15056e224815a843b023c1f2821c8c0700f4a2744c9852213222e6c5850c4d0f9621d83e4892b3fc48ae829b21710f961f28f7e87db142432b843887cb2f04706434d900246c210ec08f092a10ec7bf8e0d01820f943018097260e09742e0824d006a43ac88c93cb0be23e0c10982c51b2a1734792821d1de600fc80290ad0ff6100c20288bd0c8e01b47b89355069a13841f68b6887cb0f9404e4495811e125421d843d1efe3e0c0608637011a3e042e091551e4a3f4c367840908a23bcc391c87d0e3b21249ca4495892a023a335c163079e439a24ac495057918de0448d16892b030424a85890afe3e1224ac495011250aa24ac0c11c1a0f9424a862d88761732302ce450d9e38ca2e6cf830d9e3c9224ac5c122aa00f4204845110ee21e441b87eb289e10ec7c18ef31e4a37a490e82491c79086e1a48343034242aa0b7c3151711056e2c584ff215210e437d815a811f173404780dd887a037424a80c102de18b431b944d1f0e3e2437286050dca51342028029020a086c84987e702fa06042198e3f02e20d6c9ab4637807e3dcc2b9818727e21fdc3fc87eb218219ac68a80971e4622040af86368cd7513c31bd20d1bcd18b6766944d1da105be06e8495018204bc335812f0e3a05bc6cc8f870c5a1b520b7c12f0e3a04bc391862d02de10140978639196600b48f586368e47320c6cb83db1f111c767bb8d930c723dd206ec43d01ba139c32c85470e3a1c8c77c8d1d0c8217ba391c0c1092a037438e84e70cb2151c2048029007e3ddc77c81050436078c84987e9001a05f40c0809f1c8605c485740dd887a125438e80c10e46151c06e47238e46151c0b784050b0a151c01e87270bf6) (q (ReplayFast.packedGroup 6 0x340a0c1d0130fea203c0c081ad07d6023c04b90d102a2072c0b380a123c204c41b78373265634020b3c3eb035a023c04b81cb0a5e37b2062c0bb02ce3cac176816701d606b41f5808f017609d43cc80c51e51059e05d80eb0a5e404c3fa880f030245046ed40eb87d6030407592cf04e903ae1f580c101d6059c04c80bb0116361a0b3c159014211ac0b3809901763cac13a81770176194c0388f270026493c847416784ea05dc04a80bb030602640b38d0d0f6a3b120b3c37302b20284235803f00e608843da8ec3211e151c1eb82c502ce3b1a110cceb1a160a348f685471a1d060e04c8ee681d714bc05d83eb018202646ed40bb887a02ea06dc5f3059a099c676823f0ea902ee06d805307d60a8406082750a5e1b5405d92c501d6390c6f783e51eee055420c87c7096204ec77c40eb80a60fac2f98427048a09d4150812f01820b3429790d102a2027407581830442479c77d84191c8908866f882471ba1060e38d8553062217142de85010a063a6c1a3861281771b5406d82a1017608840c18e428443036c36a80bb04ea00f402982a107d603042978def07ca03f4a2787e70fda219c86092750b9a1214355418387d603040bf8a731b3505fe2978dee817709d402982a1025e0fac06082cd0a5e43440a8809d00e603ac3cc80c51c8200f41e787af0142009c07e834d289e1fa43f387ed00c200344338305218202ec93a83f10c7e06dc18987450442060c0bf888b09111ebe70993031ba91e6604e90d1025e030431c85530e36109c28085030a321b641ef8dc9176a162465446d581b600f41f582a1018214bc04786d51b7a513c3f588790722391a36ac05307d6023c2f98427018214bc12282cd00a617cc1338053059a0f3c0aa8ad7148a291c4fd8abf01fa0a4c6e543118db20f7c56b4263a1b6189a06dc0db04c6390c66d80890622354c4868e44862309d41f582a10182151c6a9803f0bf238fa131c26301b6390c13a803505420c4404486630f32356c6ae86d504ba17043678d51042a357c0ef86f48f330fac15080c10cc61ebc1e787988f5f00fc85685891c8d1e661668e6b1cfa0b1471883df053a0a24582466397823902188c3eb19c22f040ad426381b6336c72182a107d6023c060827504c602246a94263807e24342fc8e3f0a8e391206dc3eb054209d4188826301b6198c25892d101821e5c2f9812f01d602242138cf91a320dcc144869327462c7238dc64d2812154a258cd9b04ea0a84166852f013a1c6c0f4932b0f1e194c43084a1077e453425881928e370fac06087970dbe0b346be8d9726ba151c11a466384ea0a84188826301b604bc331871b01d64b4238dcd9b0dab39f46cc466384ea0a84188826301b6198c968812f01121c6c31c86d48e370fac060815b1a824c0c680466384ea0a84188826301b6366c13a83eb05420304166809d0e362f046cc40db87d6030404780db0cc61e5c3cc808906051e66044854b1a311e5e2b987bb0091198e06d83eb011e03046cd86df0ca635cc015823f05260c5490488431052484489981fc81b70fac04780c10f2e036c1f5808f0182022436f866319d91e5e6be86df1ae6198e11f87c884c70c4413144b18d421c0425842638a5e098a188c2a107d6030480981810fea203c8a083eb0542030480987f921821fd4407818104ea14bc188808f26da18dc2c486631c2e39f46f646638a5e3742188c03f0a5e24342fc8df11bd6151c6f742a1887a0a8472182a104ea0254331831119b600f412280272032016c72287eb0a8e21e47238e3f0ae20d9a331c27502ee434415086630f2e01c40128013085a3904712808b0dca08f46a98c511c891e5e045866304ea05dc86882a11aa638ac9748e248cc70a8404a8cda85430a8413a8177012a198c86883038dbe17cc16683eb04ce2a14181466384ea025415085f307d6109c0bb82cd21a2099c1888663048a056452246638622028413a817721a202540458cb30cc633e401f915d0f5e33b2188c275012a05dc868852f199200f43cb808b1a8e4b843e58dd0854309d40bb90d101160c443e68095054209b468e8d9b1daa009c89287d90f311bf632c84e68543347477c82a11b350c4604587cd04ea05dc04a831100e2194c009827f053610b435d86631ae632cc6cc823d007a0da437287ef1b3a367c42488bd0d1a398437e466384ea05dc03880130ca60a0c1b7827f05363fc43fa880f02b2447a188c7cd014202541888d7d0fba35ca188c3110f9a028404a803f0cc645743fa88370f3e092476b46639d663bec67c86cf0cc50c463e68275012a0c446be8d73014202543eec02b177a32ca188c54706223acc8ae8fef1da221d411d8ed8862300fc050802b062200ac77a87d919f11f3613a817721a2022c2978d47012a14bc3e687dd0f9633446e791251c291f2e32987ca8fbb19643e547d9847a4bca3e5c27502ee02542978071002609fc14d87cb1fe11f3604a852f1ba245743e5c7f70fd61e5a3e4c287005629ec18a83732422210a3e3d0130302506220cc37308311eee5f08ca48f630a2401381e30f611ed6013803d03a51db6223851f0cb2128213ac43b0a5e37a471e83eb04ea030410e87b51a2e1db42e947b5807a513c3f588790ecd09d604a843b1a2e10f421d8f81013210ec71e8f250f6a3bcc04582751b291ed601e8e3d0a5e) (ReplayFast.packedGroup 6 0x5c428286850a55036e06e83eb03c2022c04785f30dbe036c13384271fbd03760c180bb013605c498780bb013614141f582210116154c06e843d060509968a38cb28443026c0f0854d018a32cc6b9803d1b3e07946cb41e1818a097a0eecd7b1a9a36143d88cba829732e46c187b11af1031605d809b02e24c3c039809d07d602ec04d8073018a088418981e11e5e0cb479380ed82e214142c6908f2496063c076878902960d6c132855909aa0772196c22103c215c419684510d963cb2196c03f00e621d47f7823500ed08860f0809b018a153479380bb013605c486883eb0442025404780c103c200fc5408305a35e15cc2a4422180e60274062809b017615340f08171007e141479782210db60c141b14221813603142a681e1065a3c9c05d81710a0a51042978d051e52376c63791471e461644294852b22ca1cd4238822086c711441a6c5711e4d0cb605d809b0a0a031432684390a9a078401f944102e201c484e80130b9e45b40be81c50d4201d497d87f710d649e47948f2718de121c8b28f2284431e249248717003a176a0f0c0bb013605c498782210176026c0b880c521a20fac0f085f30dbe24341338427065a1bc4572432d8be609141b14313862202720f0c0bb013605c4868866100e60fac1d283110e7200fc189915d0ff61fdc42487eb03c219041fa8ed686273bec759912519f10c460b8850503264274571844c844302ec04d8171261e031404d80bb007e01cc110809c860b21d47f78075047705f497f422182e202542a690d1213a173c0be80750fee3fbc3f5887503c208ec11042b58ae21142110cd1928ca3b420f0cd2128ca3b620e5c7fb053a4a62062c0bb013605c498780bb013605c486880c5087a0c0c79540c5818a060e05d936701350316297843d1bde3cac68e80c51f2a449476a40c587d6023c04d80bb030603147c491471eed060e01380bb013605c428283eb011e1644294847508e2510476a83ef191a08f41b490d9161a1f9c21c817d086605240a582930d5240a400e81e10b52169a076cae30b1a063c3b780ed238e1562062cae309ce16340c780ed213502ee05d8097017610ec2e981cb018a10ec0c1822084eb07a4430932b027e0dd410ec0230087010c164418387d602ec06282751c1a025406081cb08761534792803f0305019601a90d10be607a485d932b056a04fc0a180230326019403186a106ca43141af91808177031421e8275087614bc1f581cb017602640608f810f1a50ac6f491e7004e03f47c191490c6102ee0e580c5087a051413a843b017614bc1f58e0d21a205a4060809d1a2e3c9463f8de9007a48f436f824508d21fbc779884926f5072e062827501760fac10e816921a1031621d83eb080e087404a872681770fac0628409080e02ec10e40c5839610ec062878c8397031421d8d9501120fac04d80c50876071c0e58d950116030421e8f811e4a345c8d094230fd63e0c43c854d280a32920e5c0c507d60874045872e82ff15cc65240c58a5e0fac06280c1043a10ec0e58221012e3b3c0bf8f8323ce345a110cf25121a3e0a0e5c3eb018a087421e80c108763e0404d852f0396153404b8f7d285637a407e80272291072e01f809b1f023c942a681838bf23df20bfce0b28460cb2062c0990189059e1bb8666818b02ec04d816905d203147068071002645b414d8ff10fee1fac94a81c6818b10ec76792e91de502ee04a942a813710f406280bb013602346a9409b8306031429783eb0396030404d8167060a36f20b3c0c51c860fac0e580c10176060c01e80c50a5e36f4013944f01fa1f9c8a48750813705fc1f581cb018202ec0c18053018a09d40b3802701fa424414d809b02b639a4735886110ae38aa04dc3eb039603040c1803d04ea031405d817f02ce513c3f3886724f2121401380fd212605f4848829b0fda43048a481450cc6313c7348e6504ae1ba427382fd0136426c1e68e5f0ac24d8a0b3c52f02ce37020bfc3eb039603040c180c50a5e023c0bf8221060b479c72242219b6e508c6e1417f818a390c0e583eb011e17cc06080bb0306031413a852f02fe1b9c2a3864d22b23a9c2d48221004e03f421a91490722399a110cdb71b720a343be41cb813202ea0c1c0bb012e031466d417f8dce444c1d98762817702ec71980c5887a0312075c09725ba132467c40c582fe025c07580c50306072c110817f0c7600f4a2782478fd621e41c88f968443404c8f08fef10ea0e446a141cb830605fc06280eb0a5e072c0468d4e839714bc8098fef10ea0e4470b4183830605fc04b80c501d609d40e58221011a025c0e582470543479c6ce4247812e072c6594221812e09d404685470d5e32ca0e5c1530142404c8f0846b0fee3fbc435887517420e4468f85471a79060e0bf852f030602346a34183818a17cc0bf809707d6109c07581ad04ea14bc80987f71fde21ac43a8ba1250a0e442e88df100e61b9c2a38ea70ec6068c1eb8dd9154a38420bfc0bb1e5603ac05d817f04ea0554062852f1bb60284176901308d61fdc793886b0a8e2e84796417f81d6031405d8f2b0a5e02ec6ed82751a0a479c07c85471e59031613a80eb018a02340bf8d9b02fe06b41f5808f012e02340e58d9882ff06b41f5808f012e43440a8901303021fd4407818302fe02848f081311a7e0dbc1b9815b11ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c8d790131ca912260328041012e026401f801b22b23a9c399872908d737946898e8328d63d9a032c06500363c8220cd00f21a10ea67d98b6516410da600d8edf1ce238a42bd86328677061c6fd422d86d23dba032c22d00ca010419d92fb24ae4a94419433b80363bbc3208eca845b006c7b4801b045a3d9216acff10026324a116c065059a006c1f5822d084e076413382b506762afa116c6bb00ca010401f864d00360fac0168f6f1d9608fc22f8eef00e2054404a8e8315ee0f54142829307522c8459490dd1bca3d9c20c829b02da111c25a876c80cb006c1168f6900363d948688151008201cc16683eb00ca122421381d9013a2cdc0b4846b05ba1e3c16a8abf160e445c82d4489812a193433b85bd0b8a495c86881510082006c63c8e830c7a11c62198f6680cb43440208073059a006c032809d02d21e3c2384065a4ae19341f58489217643dc15c92151fb60192244c2cd00360d8a116c01b1ed2006c7b290d102a2010403982cd00360fac244822d084e076404e846b07a23dba116c48915fe1aec8688151008200fc00d83eb012a3a0c63d8f6f07aa16040e58eef217608b414d80651c1238e20e5c1cb23311226868804100e60b34326801b091202740b482891dde42ec0f486a1094210e2244caff0082006c1f580951d0631ec7b783d50b0211c485d822d053601948888e3888e30b341b140418cc20102235ca55039e2c9a22fc29d050e437221ac06b00ce421a203d2a5080d10ce2b48b208833150c2cb410d8eea1d246e485c50a0e115c22d87a70b2e0cc43b2810d09e5101e38985110e0a172a053c0a9014e1442202c76b0f210ec6053802286d31b741e887850af21d4c1b483b10fad0ea611f816506d20f4486383a887eb1acc82982c086230c44881432da1fe2084873404180820cb21e3c4ef078e1e421dac3b51652111c2cb43f18ad2437a020c04100363daa1b4c6dd07d10106020808d00360da404483eb06250da6326844b00360fac04590d10112109c0ec8369050a2c9c1f2c6d9267e39ea1dacb2f164e40ec277886307690e9600d8ed31e7e34b47868e011d3e395c11e802b007a078c07e80a1238608121b4c67724ae171427787908627109c0ec8312815f117c057431384ce2afc15ac3691a25010618983a51b360ad41d2801b187a362c61f803300e20bb40b9809d052601046bb43a580363dac00d917506c50da69e88f3f04863afa1b1ceef05123c821adc553002a28aa15ac2b50627023419642b5856a0c4c196c01b1b210c4e00d8f21060645d47b543039d960a1c77742b5856a006c1818d9086230cfc8169052860742f400d808b06063c241448f3a8607006c79090d102a2014c1f581d9007a006c6f28e831ede48f407e87ed2182319a176cd8b0512360215ac01b1b22006c0448d12854311340c9426582fa060485a8e4284bf07445d6423b8fd643c2116c0310081088600892b083c3194428441af8c9e4e620b3c22d2519056e36d82b481d715cc06ec5b708a1031632686e705564bec8b68ea70e660ecc0f780bb8556235c31e938481370284235408f8a1e059a00dc3eb0a5e02ec00d808f006a023404c91eb012e030404d8403081207640d78cdb036a056c0758d1c811f006c04682210a5e02ec00d80dd087a0fac06280c1011e101c04b85f3084e026c0f08cb30542351a110c52f0176006c06e843d07d60314060808f080e025c2f9842701360784046947b04bd0786282809703c208843fb823b202108863f5886b255e37c4a008d1e83c300fc0ee809728f634741f78ed51bde3be42ae802714fe4684121878083bb01c4009911281bb02ec1f5817702e2023c203809a818b026400dc0bb0a5e0fac0628409080e006c7948d051bb60254060808f02be03740448d87087a3cac86893071e5e1b640b88235029716247048e3281bb006c06283eb080e3ca42048d05012a023c5e0860a8037031420380bb0a5e0fac00d814b012a030404780dd21a205c404481dc81bb10f405d80c5080e0fac0a58095011e030400d852f00e643440a8817103c208d406e87f50ff6203c42482210d9e181431b8efa844302540608221079e4e547158e090b123bf2110cefb26ba39120f0c07302de3e447c78ded1c824014995818101421fd41b7840483bb36743348d9902df07a4016825d042a43142e1832515620cc416493c721fa29c20a5c01b018a101c20480bb07d6346c0a592cf02b5052e06284090036347c36783eb080e33b40478d210296022c0d7414b854640143fd884905c5006e062840701760fac00d80950182023c044814b0a8e2f048688d991f0e0544311414b8a5e02ec062840700360fac04a80c1011e10f46cd8def0aba12543fa83cf101e052c72180490c6e3e2437e8ef882970fbc0b8861b1f2d0376809915d1c55006e0628407081202ec1f591211862346c63a80dd0cc22f0400d81770b225182076c32902dd037606284090585031606280db05da037406d80bb013605c429783eb21a203b404580c1011e376c68291e71e5903b606280db1b0d037606d80c50176026c28280dd0aa6361a06ec60b01b702ec04d8171261e02ec04d817121a20374062809b07d6036c076808f0be6099c37883eb0be6109c36f8ae5047e4f4467640ed817614bc1f5808b062203b40c185911a8e0774132814a8307) (ReplayFast.packedGroup 6 0x11c4330823b2736304c32684470dca4a5c0d5423b80ba11c439f8fdb00ba12d408a801b013a45d47b3801b1d063bbc1f88e38822b006c790805d08e204540b6930e822b017404a80410036193470e8115088e10e428381d30a12006c0e18e39007e006c0c0818b091d070e00d8e82822b045400d805d012a387425a801b0112068c6c8859500360da41d482931ece158c0108a98822b006c02e8471008204640e1939b18f2193422384390dca4a5c1f6842120d6045433a85410e52410c3ae84f883a71b943268447252e49dc0d541c38112006c6c8805d08e2010404480950346006c25a8e1d03863b8472a8e9d052606042ae41c38036025401090110fea223c40781c30866386c9cb8e768387046404a86e525f610b48cf80190efe3fcc1198a0d08c614542b48e8283570fb48359150822b1b9432683ed20d613d433a405d80360fac0e1805d0a0a15342a98d8b187e30f46bb86d1022a06aa0d3c3290e7a1e2c296405d8386006c326805d15fa3afc6c58e350c721a4c044808b09623cf473d87e9101e0c4a02ec01b1d960e7c32681c305aa139c00d83eb034e06ac2a985030b9a0dfc11e805d1f66327c72a8f0b081a18e41b9826708522b3a02ec3eb00360b540e1839f0c9a139c0d381ab0116173411e85530a060dfc280849d00ba05e4019823b0c72099c214817503a62b7c2438e5084770c34183833d065e4a7a0d5c01b196e36a46d3803d1fc6103443887f128c9069e1cf864d05aa139c00d83eb035602742a9850306fe17340d3823d193e3954785863906e6099c2bc41a780360b541cf81ab013a154c28183eb06fe173411e805d02f200cc0d3863904ce38e40e9c63907d6074c1b98a4102aa3a7c207840a83a718e41f58e771e1a05542078427148901761f5801b05aa0e7c04e85cd047a0a4c02e8c4d18960f6c13385f280bb0fac00d82d5073e02742e6803d047a017401481d31b8e310c622939d07b6204411d83a480bb38bc6348c6b1ba639dc1ed80a102b20c5407e81d900b917362a9850306fe30d46198cdf19fa0f6c1b98267056a15e60ec840b884e2b3a0d5c39f03860b5400d808b196e360401e80291aae06ac0e98d4a873f19340e182d509ce006c90691751b520e7c65b8d651aae36b46a580fd07aa02da1cfc1c30036022c6c842d58386006c32684e7012a02246b28d771aae068c6d48185052615720e1c01b07d6193403981c309ce3cf41cf86d11a0e102c79c914705a9102e6398afd022b05c404e859128c204521cfc01b038619342738f3d1d7e00fc0398e3522c61fd43fb880f0fd621ac1cf8d07096200a47f186e51e72176c775939d03a639ec0d58ddc873f025473d831380920b569068ddc8387006c0e182d50a9a1b441898d2b1dc23ecc014823d081a05c4586817d25110c4e0b8801b00e2427401285cf02fa40443fb886b1a263f8c76f823d0ffe2c3216ac0730af2027432681c30af2139c00d8177062634ac7708fb3005208f4206929325d21f9c7858fef05aa01c2189c1c30af20c4c00d839f060617321cfc03f00360e7c8b187f710d6102c261c28707cd102e7838fe319f90e7e00d8e38862719340e1817709ce169c372840a838701cc00d83eb0626070c368809d022b05c415a82670a0a19342c8811524ca11d426181d906522b2c522839f0be5070e18980730bf202740b886e50a0a006c2c8852b0d0a16440b8944125f642748b2927d0e8e1d246328ca303860a4c3a045f98da20c4a2e9c5750c0d0e8e04f923a862715e4039809d07d615e42e9801b056a099c326817703b2109c522831300e2004c18183a3249e2ba2189c3eb00360c4a2f9c1d9084e2afa2bcc64d09ce15e2264c02d099201c22e6c5cd1c51176e9eb85a68ba701cc2a385790dca027401f8073003606ac0bb85a71a263b2c7778de5005202ca2e6c3e71d6d169e0388013085915e600d80950af20a4c7388ee11c523b8c0aa8575164115e604a80730036169c01085788b4f01cc74e8e55030215e60d1855d87ca14be1ef8a94899341f41f28a948043061c010440b80363d8c71c840b1ece00fc26444779d063d9c71c8eef1ede15d486f440b88163da20bac40d081e3ed208ac4270b2205d408a84771855144674191af1ecd0ea61d48e98816708f48cc92e101661fda238c01b08e23d9226ac3ed0c1911c626a801b08e23c842978579003615742888f671fd238e2288c0410dca193400d844707da4a5c21c850718f241ac97d85108af301045e085428abb01042978bc1007e1b9400d854d0a8611ac0b4855d1dde4bec2df832902ca15522aec02b007e006c8cc92e10fee344c11e80b38166015a2a4d19722d911c626a852f012a11c2288c6411ddd11c600d8471007e38e4a218e8288e3006c04a854d02ca3c842388e8289eb1e44821870309e9135600d84d50a9214442978d910036150c0158d131c723c8401e80a1047a15743f4805701fa022c741455d805619343cf800d1dde077c31045498036364402086e50c9a006c2258553252e14342878c7920d619da2a1c01b1d9514be00d8de48a23006c284c0891b2113565e08040899349ec8b14041808212d600d8f648963006c79f91a11a0d0196014875a8083019404c804089130624247404189120194020803f00363a0c90c8fdb02a238e40c0848f06de235c0c54495807e)) (q (ReplayFast.packedGroup 6 0x15a41ed440f812e3c84326854d1ece058c14983cf030e15a40dd88231036212442982e705be14fc35d903886a705fc1a94391903a206c4078fef20ed0cee20e88dc82ff0aac04b9267012a05fc3978b4d0a8e354c6cb8d991ac635cc6c382930ae6061411f86df14f64ea49b6417f8556193450d809724ce02540bf8b4d0a8e140c0d1833b07223ca47208f871cc605542b983db918e206c9b643918a8e00b45a68097008a0e44201841111ba12141ed84250302103c76883cf052601c483e8a94881f15cc207889d104a4dd2212ce3f0852103c429884087b73c9ca2c8e331e4615cc207935f02aa224c6ed880f02f247248d543918a8e00b45a683db084a06041c8887710ea203c7f791b3000e487c09943918dbe0e443838450884b38fc353842887b7151c5a680971e4e38cc0aa842507223cba19dce6f1d1639e4744823f0dbe0a4c010922b05360a74739914d1a722a340f6907321f905fe1559267057a0254155942d012e011419d85a502fe480c1ed840d88220b6a1edc40d10ee21f443a880f10923fbc174842903020f6c09944298dbe1d64712440d88763dc49808f2482ff10340bf82f1084b21fc4128875030e15cc46381bb079e38ca19dc095055650b404b80450a9a0cec206c40311ba1214178840f1132212417486df08761d64767433b8a9a0254a16809702fe21fc412840d1d9e3b4419d8eba881b025c04a82ab285a15340bf887510a621f4424802d008a103420e88dd090a1094207c1870ae614f20bfc43b1efa05fc792440d8a9a4ab4206887d10fe2124412840f084b1d5c793440f830e1a0a206c43b194a3c921edc007236500be01783b085570aac1ed43f196aa4112155c0411b1e01047648095055619840a281ab005a025c060804100e2467c20691eb0a460b541ef86d903460fc4554440d8556025433081450356103c8cf86e525f616fc016807102a2025c02080c10efe3c7c2128fa50afe0a4c1e7840d0302392c7ed8df706520c541ef8b0e884b061c2b9840c83571b943268447252e10e428381aa881f010404a80c1012e193478f8eed053a0a1c2078f590a8e133c7b08f571c6e0f542c49110881f061c03c87fb10924df47b0440d85260f3c440881d1036216c7f783a7060e01e2205c1871102206c7f788c700f20a74716433b8afe0cea1f8c181030e392a16ac5890ae63eb2155c3db0082363c0208ec9008202541558f1f005a030416a8293079e10ec7d3854723d6398c0d1852e85ab010478f802d00e2054406086df047e0a4c53d884108763d5c2a391eb05aa3d621b4c43b192d0aae1b486e70556235c8b683b3202a1ac422388da86d301041b48f5287b701047a94369812a030404b80410c9a0ea41b48ed31d7a35d475a86df053a0f3c96a935d030e389c2678edc86d301046c78041012e0ea404a80c10c9a0da479b8f03053a0f3c1ed8fa70a8e3eac0c392d50dc23eba1edc3cf0afe444472684cf1f56061c8ee8dfa87b30ccc1ec4369812a010404b83a901823bb416c85471e3e0da47ac40dd882203721d4c3a91d7a0a2475a43a9851a0a4c77443a5853a061c96a439f847e10442db937086d31b7c11f829d23f90cf65f98f5a865b363c1968f1e834b36440c58eef1e423dbc7b28e39053a0692197c04105b10cb67768e3707ce3d62189c43b1e650c3671d83731de10c1e14d836f1a710bb636f8a8085ab231c71b423ba05a1ac20d2c28902ba3d2487288588177069c53440818142020451a907e813713bc431405d8a0a154a020c64d003601743738aff012e02348ac8ea70e66026c96e8bc1013216f4020863d241a51ec05d8cb71b5235946a58dad1aae03f41e980b68137017457f808d012e006c1f5864d013601040628099241a139ca3d80bb1aee32dc6c08d4b0f6a355a05dc01b07d600fc0d2823b0fea1fdc40787eb26860b540ec923c81370174046801b1b2200fc02e8ea70dce45643998aff0c9a16e431e809700360fac05d82ed1d063d942888f67030e058c23587f51fb6203c04d8e39031604d2176c09900b902ee00d805d1d4e1b9c8ac873315fe19342dc863d012e0fac04c920d28f602ec0d287f500c2203c11d934305aa150c05c8e3885ab37fc6df939d1ba508ee70d8ce71cee3a746e3837301423f220e1c8cd1fe6474a0d2d0110042006c24a8e9c81b315d48e5409b8dce0aac3b188d71fc243bc52f809b115902ee46b80bb0556026ea42822b05f9017600d864d00ba43445e0803502a201048f5817709ce045404d8c4d1c6a395470d8e5b01ca15d45908d568137017408a90d1178201040bb803507be006c1f2920d0c9a139c8f580d90135045601a8c4700de018c27840d98e9a0d2419b83430dfe1c243a48c5b1942069419290fd030a14e454a83891545026e02e90d1178201040bb803507be006c1f2920d0c9a139c8f5815101aa026c07280d91ac903962a98bc30e3503666d481a305da061454a409b8036036479e809b1bb9036600d847681ab00d48f5864d100a07a43c7914d0d421c44380870f0a6d017600d8f2105aa01742388115096a010400d83eb0c9a08ec26780d51c3a3b2c00d81c3079e3d8c689941b007a00a419640d58c9a111c21c85070dca4a5c1f68033011605cc928906b0cea1ca439b87350e56109406a80d90c86192ca3180e485ab006c790805d0082) (ReplayFast.packedGroup 6 0xa47908d911dde02cc6f24039a32a00540bf843322ea022c28582b500ba00cc01c816d00f901760148f671e423d947418eef06c637940b18569079e078c18a80fd037e45ec0fe4015802a01041288ec8802b05fc12880411a22005402e86e50cc2051431c82510a8e05fc02080c50556176c1d4832c85570104128801500ba0314372850502e23c7c149920d1ec2069c6f186e127f9056e84e927c818b151c04c947b018248347ac8de3238a38da02ec25100823b24128817f008234440208251002a151c02e802902fe03141558243082a056c36f8f5900820a4c2078f6082b7105479a8d8925261fac43c815b1e5d0aae1338f37052608f42f9405d82fe010400a8251018a099c02e855322ea122c1558243082a0cbc2138eed06e62b3a197c01500ba09440208e368557154c00a805d22ea122c0bf804104a203141338f031c9a3cdc1b9823d0af103162a38661028a0264046947b1d4e031406081a3241a0aac6938cdd196a062419742ab80520fd41218f590556105469a42ab9a9247146aa4251802a151c8ca81d30c9a05fc00a9195264219840a284c50556140c128854707b633cc66a8ceb19d232bc1f3c28907cd0f6e8ca864d002a4c840bf8661028a1314155850304a2151c75d8ed128ea38947598d7325560a2491242ab84a219840a28015098a1934990854702fe45d41558cf319aa33ac67487250116338a155c2511da646543268015264245d4245817f0cc2051426282670a8e3aec9e884151d660a24238425187b646543268015264205fc3308145098a094415585030a8e0a4c6598d1919b60f9c67c43db802a05fc1288661028a131468242ab8c9a4c848ba8661028a131468282ab19b633e4392808b19c909461ed8251082a090c8ca864d002a4c840bf8661028a131428180290a8e130c36f82930a124a4c97487e71c562fbc77a45099b2e103c6cf44c3882a090c0148d8728b22c32128c64d0cc2051400a84c507b605fc8ca93210a0609446cc8e411e52130c77b4503894213e600984f1a59a02721edc64d002a4c848ba8661028a13141ed841504a2390479484f11ded0f6e8ca864d002a4c848ba848b02fe19840a284c504ce151c1ed824309f20a4c238c08b07be0bb4281835328e611c4748450387be38fc7c68ef504460dcc56644f99dce38cc14684f586e62aea238c22315990f6e3308145002a13142a38f8708e23e4c794829307a21b841ed44f18e4a022c74544c5a32a110c2a3864d0dce3a9c94b91070bc6516a25cc77b06f50d4e1e7857306a5005600a81c6892b100c457933288d703f401d91e887eb3eac72691c51bf10cbe66e8cfb051a0f5c549421187a21b841a94015802a0cba0fdd1950886193451686e507e907968ca81d38886193437285df28b506568ca8443078e4cda088c04b1872135c200401582fe0054a15403982da084200ac433232a110c0bf864d03ca005426283ed0a0e125401c81d30eda0274133801300e207440e0847708d6016c249847d266610ac56e8abf0526030a02dc5570f2900e621981e5098a0fb40bf84f50dca099c2358039266610ac02d8ae90ce61e4439b8ae1157e07ec565405ba32a122c525403982fe10cc00a864d08862fd426283ed0cc20514249812b0a0600e43c890430e5613dc27c809c807310cc0f28015098a125427a86bb0dca05fc8ca846b0a06124c095848b0c9a110c5fa8507005219840a2809d0cf616a489e819502224b9427b84030e9e29b46b3872d09e2172c25c803900b61fbc3f587df10f2187c228857d1efd140e2c7809c89f304440cac1950f42156227ad1950c9a13141f68476884b109456c44f1a45e3cba262c1e5232a110c26286e5078e101c99b44c5802a07942199195088619342628a2d07eb177c24e822f003210b41fa44c583ca13148ca44b582fe027224ac01508660c760bf811b80661d0a023cea90aca182200ac17f086646540f2804b093a099c8ba8015096a022c9b5817b07be0de423885a5148629041c18a3e802b12540bf8433232a0794025849d04ce4d1c2218661028a022c1ef84b526d6005428384c90bce178c34d80470e2e236418e8551258610ac08d875f06d91326025938f187112d6219808b02fe46540f2804b093a099c25a4495a32a07943268495232a012c24e84c5880e491224ec4430bbe4a1c20087750a9d125600a8476890f05a404e41e5890e1b948ca850b086605fc24e84c51fb6125421d84151b2a3c947be8f8500760792262c2670a1611c425a8169147e10ec1498f24893b05fc21984870dca099c8ca850b011612d2108d347009614342858443093a45a469784b908563f642688210896b165c1ef847115122b64258c6d904463a4224ec50d0a1e142c0538033231629740f89434892b3dfc0b28dec890f19348ca850f08ef19dc4199348816700ec0594471a7a2090c794446b887633c2219c4430c9a1b9c8ca934909de20cc33b4429a2d24652212caf30f662bd2207c3d107b715c41a9c55b05cd0aae2a38d1884a3151c7c3404da3e6013426282510ec219220bfc08902fd08b636f841126e105fe04a82ab045a2d342a381a302fe025c1a98f211ece3b2c71c8293030a1322116c35302fe0aac9338443012e3c847b48ecb1b223d9411f840f1c72499c7b4823f05260f6c7b39203045a3d8a1edc1570302))) (q (q (ReplayFast.packedGroup 6 0xc489b80a680df3c8c2b58f2680bb005402e806f014f029c5a6801523a2110c32681b1220e029c326867b002a2d340d891d10b8a074a02ec05d014d06c61a181b083a73a6c8ca41b1888619341a38709268e4a5c25790fd0dce4cac16041ab8356365c74481811c7d06ae0108d63030a354a0a1c443008a0e2c20e81db23ad038e25f814301c506962bb8f7a8287050c36e86e11f69050e79c86db1e8d05065e38b4505ae2bc2095c50711a500e69918038822f0b7459440e3981e2f1c6058b89156628dc07181b105fd03160e98f6e815f02bc2b3857d1e7902be7a585711e75029e00a91d1088619348689195014e0114a248095071602bc2a6850707da05ec6e487170cf60c7c39a809b00ce27da057c015014e025404b90d1232a00d48e884430c9a02bc0bd907d0b2e0f9428781410286171423b88bb0cf6026c39b87350e56019c03584fd22fa051c34d834d074203141448363022e104477b411788763c42062c0c315a63b9a057c01501120254a248045232a4344221864d1fb60f140d180af018a495c1d482850b2e045c035841d018e051c10781aa822f110c022838b22fa076c08b869b079646dc20340c5888601141c5919509de11946e4820907ea116c03488dc815f19341e3867a814f465400a90d10c9a198406285c5014e02640b98c13070a02bc2838432815f03140958673002a19348ca90d1014e05a41e281730392329c0e781a5085607943268015232a0f14112913d09ee0fcc24b80af02d9089622d845709ed0696062812b0ce60054326919521a2029c0b483c502e6073c0d281e58da605b20d2c1db018a04ac33980150c9a465486880a702d20f1487b81c902e6022c65381cf01321714221816d064a082c19a8331015e0b0488186b907ee0eb427d814707260e1c7978fcf048a34da09ec69f05a104ae00a864d232a43440538169018a17143308c1323a2110c26a83c70cf104561818bb8814f005406285c5232a43448e8864d0256045404e804b268e10a40bd83c5014e19cc14283db02d9029e00a934706b6012c8ca803523a2110c3268679055613bc6e480a7044a116c3568a5d041e4b0c0f28a0c825703142218ea709de20ca062d195002a00d486884430c9a19ec8ac867709de026c82182850f22218c88b812b0e3249ac4f68219113e0e640f3901f13ee04f40b48ca701160f1c0628493085611c499981a488e3041c1a683ab08e21edc5dd43ab964e2c441c08b1c869b42c41d0413d8c9a19dc142801522b207cc02086610cfe02740bd813d099e23642cb869b069a0e84239847107560e545e2434d869a00e43e887b716622df41c48b9e807300e47b7434d893a11c41a683d10db225d224ecb2d16460e0458b4473874211cc24e859d0bee16c49c185d4893b2eac1c48b8688e72ebc1c48b8a88e33cbc1448efc88cb110c022838b006244dc0118465232902be10780af232910ce1f68dc8880f110c022838b006201b446e820701e64de21fac0310152035c22b85ae87cb110c022838b226e10a21c2c443066e0d1c1c2838b064a09a400790c2878b122c3bd933a818f031c1e243db818e083a1e2c01126dd0ea602284430d2e45f4200841d090504ae84b8769025613740ed409b8136084a1d0cb1f16260e04594425f84be2f1c1c08b8881bf2dd45548bbf01be2872168cbb505a22d8a15fcc5d00450aae22182ab057d074e0e98f92870f2b4456c838715e50e66221869715aa10021c9cbcd26e630643d98bc887171d349a2438588864d1c5fa434d96f20e245cd432f97a2183c5e7432d869a3cba18ec04b18721004268842a818b03141fd4303872a0e0c5b642ab87920f1435a425189c610aa112cdc9071e11cc21583fa83a3073c0e88fcb17cd07ee7e59025182a1ee45e341e5821e10aa0b6c16d163208945bd83891739074e20a8d2082132f4c5d98c2702121f045ec41ab8356074c5c683951795074e1d0839d16e906ae5898b4707322ca20bfcb7f16660e845f5416d879a2dbc58c40c589ee10aa02dc20f206e19f201cd4050979005600a80411ea6465401c854703a600540bf803900ba1934990919500b6140c24580c502da38e40ac8de482db054490c40c5856a099c04e817703162902059c3731b02374c7528f0a80b700540bf803900ba0ad4133864d264246548ba848b00b63afc75b8e29060613d202dd1950c9a00e49909175091600540bf805d056a099c02d8abb01660e141c58393157a2ae49698ac680b70c0c02d40b3947e05dc1f283df1579017657f84c4807300e402e91950166127402581fa8167465428581e480bb00548ca844300721b943269297145a0a6c6eb915925d62bfc0d585bf0b7245a47658e391b223bbc7b3828d027100e60bf80151a26005401c8eca80b70a347754039802a10cc059803902fe0ad4133919508861934062805d0942027400c801300e207040e881cf02da0fb423b805b092610ac1fe869b1a7243f41988321032a1f8c30b4195957e2b5c1ca8aca82db4654203819480bb031400a843301660172062c433063a02ce00a8433232a00e48ba848b02fe0ad4133808b07ca0f7c0c58acc8073307c00a8039232a10cc25a81690a1a143c0bf82b50886193418e805d00e2003c009916d053602cc2018c1d07fa178c34d871725224bea059c0291b2201f601d8c7080bb) (ReplayFast.packedGroup 6 0x40ac01c878b0f1247ac29281e50e3605dc28e852307ae068c78f809d0872132c03580670d3213f49cc817f01263eb46d28f05154a393a049c0a903b60a240e84039802a018c8ac8661008201745d4801f00da3c7c7b08093008201743308ba9003e005432680630cee3d848ac8f1f041200d4036902b012a01ac01c80ad01c6032c04d40e387a22f145948bc90512183c78140cb827a2cca049c209006a40ac88b80ad24aa109c0ec80e301360a2404940a980d602a404d40ada65603d44f640a980ce01ac63b817f0e2e10d422a84fc81372fa45da87b9020d024e782812b1dfd01b600a80630cc2010402e8ba9003e4344036844b0e36026a036c041002a01743308ba9003e018c0548213118a00d4065911921d64f2c056816721a24e2c049864d013a01b48f5851d0a46068c78f84cb08721a8409481b103a23e7c16a8e9683a30f4459687b7166106c61b092a1153104a6079828903b501b600a80630cc2010402e8ba9003e02a410990d124b643ac01a806d08061dfc46280cb22324f2c0568093041200e404d86a11e3e03cc1da8ac105a62c22079cac9059e2b62056c095084e02b2071c1d9084e2ccc59c87d1164d02b61148f5a8153018c8044093a2b2018e330804100ba2ea400f80150c9a16f42e2867309aa1984020805d1752007c3398015006a07cc04981b1015a02a48158207041608ac0e881d321a2018c0358067041a04a407991eb0a4614941d681a309f63e6c74a8fa305aa038a0e9c207205600d4201817f21a2018c033820d01e613ec2918596822b236c1df86b081ab041c08a81fa8153017433080411752007c3398093002a00d42e2864d0152074411d81d30686434406a85231e3e08947cf8e9705aa089a112c2250282076c1e8824b85122caa0e9c04100ba19845d4801f002a171433980930c9a00d405481d1036208ec056925503a508ee3c8859700721dac0fd82279f3e3ebc79786df0281074e90691eb15621e3c816866483a302540564195866608ea056c05d0cc201045d4801f0ce606c404980150c9a065488b8259040e08ac92a86b1044e09a41608051066e4cac1068771015a45320cac05d0cc201045d4801f0ce606c4049809d0c9a005402e866100822ea400f80350ce6024c0548195036319342258553062228f20cac42703b219cc0ca88db0ed649541e4932b10660cfc9e983651f563c0c6d18aa51c99065621381d921a2329c0838f6103a204567e587bf177102a646290612062430c199833124aa074a049c097008201743308ba9003e19cc00a81d9084e024c08a902b045604a4054852321a102a6330804100ba2ea400f8673002a07642138093022a40ac11581290f120ac41258207006a06541a08343055e01446e486b1041a02a482f83c901e602b422c83ad18123e8c5568aa70fa62aba094c59700722ed45f28be717d217f43e78fae8127005402e92dd0cc201045d4801f0c9a0454103820b0362024c2c987890a46145c0ca834316760eba049c1b1002a0454125805d0456094c33080411752007c8158093084e19cc0ca834106860abc02884a30d6208343b58dc9015204a41d68f54832b0174115867324aa06520d8c05d022a08ac00a866100822ea400f86730b8a06c42c88405032906c6330804100ba2ea400f81152056005421385c50b7a06c43a4876b10663a6c82e90a50a5106c602e822b008219845d4801f0ce6065617586b0822b010402e801503b23d6c21392dd0cc22ea400f867305fa0abc156902d06ca231444f83ab032a04543008ba307122e02095c57d0ae23e9200fca59003e0054223805d008219342a38439036204aa11dc3651eb5083e0608e92824315f47cd410da7964752072c33f077a0ee411d401f80ba00540208ea701ca00c4086809523d6495c0f28f1f0556010402e8ea7021a005407280951e3e495c0f290d120fa04842b0801f07a2076c144820e83b739d416a8efe8243010402e8ea7021a00540728095006247ac326867b1e3e495c0f285c50b7a434483e81510112076c2cc8519099604845a882891cea35fc2058f00824313ac09041dba4ae007c0ed42ab9f3e3eb47828e4f0e4a3a5a112c6dd0dc23e72107cb2f0f862cb20f2c64d2656218415c86a122de10e200fc64d0cf617142de92570e8e3a6c293801f0241076e1c987491d36132a086c0e51d4e017402080951ec20f7c0728015012a00e4326867b0b8a495c10480891d4e017402081db0726132c086842302fe2fac5da87c517d1076e01888c520c61d9439090c306620b0478f81db0d3a0daa0edc1e503b610920f2cb4916521ecc5a341db95920b3a0e9ca3d0d62112c160417f867a3d4a079c45d01e504862e28031118a418c80d8765024243a403640e582fe3a9c02e81d9084e017400a804121a205dc83e809d0aa6039428c87470e92079464d417f8c9a19ec753805d002a010421381d902fe3d84868820903a6073c04e80390aa6229c0ed41d3802a082492b804100ba3d840bf81d9084e07943a488db09961dd46e4845b08ae074a104cca70b2d079608381db26e62eea0edcbed17d61eb45f441d389e6051c52441b186d232520bfc05d002a076421385c51d4e231483190d1218a06c40458597007205fa0d8c765066202740b48379014d03ce07984a4814f2314464816c80bb00545e0801500ba)) (q (ReplayFast.packedGroup 6 0x42404180a701760424088858902521b2c0bf80b501b219bc05d80b51e4d04a608880bb014e042436c83df016a162400a8f4f0dc205fc0948171241a29e40af8e0e825303641258f16821302d417840d98ca604f42d340bb816a029c06c920d01763a746ff83d302be0424282817121a242742e781a71dc202345aa8315109a2982084ce9d02be025c69580fd1caa04a40db8e9d03020422094c81b1fde477c084c08d1b5102ee088858901b2483404b80b5002a3e2c68c8deb0d9603f41e9815f037e2074860806110f6230c20984151ee63e1c0848ed101720c5471f850502e202ea088c0b5014e3a2206cc0b506ad020e0b88505261e427404e85cf032e020c0c984e4816b036408880b5014e00547b68f210f361b341ea812e81b304a408880b5012e48346898de502be0362094c111016a029c2cb80151eca04a40b180971a26036606c808d1b2103660c392f723720362094c5751e423db436683d50f3604a2088c0b5014e3a0a084c0352682095c185811106be40da05ac0a7002a02d416686e102ce0f54084879b025f0f7c6118bd4821302d40b386e1059a15c4053812f002a0654095817f0b320f7c37083d50112006c2b88f5f1a3e11140c8810910fe20949ba81831c89042600d8f5f013611140d486e108a20d9c2018f912586177426c84910a6e1e2c08441a9a68e32620cac0b502ce0f5437082cd0ae2029c00a817f0b2e0f7c6ce81871556068c0c1d20d02e237c40af8a7882cf02d437082cd014e005406081670f36060c222819107be088c5ea41919cba1e8c3ba84388307059c3cd80b50dc20b3405380151ac60a8c1ef822317aa448c5af4167814e0054747413d8a4619e205ac191027a15c4053801503061e6c05a8e79032a059c1ef86d917aa1eac8a28aab26b2061471941959cf200546c3818707be1b640bf8aab228a065205ac08d0169039e96188b9090a14ea05ac015014e15c409e81830f3606446118c170b3202d41e9819502fa4b8c0d540b5a41a025c3cd8571025e03046b18c5719ca37140598e1b02e2029484e90d1151650fc2e7811f16aa0f0419381a9172a039c05a8a3a832b2ad41f88bd4832304f42b880a7002a1b2c0c1ce8f1e5a025c68f920d1be203f40468d9d007605060af86b6827b029c00a85970282059c09e417f87be1b645e341678ae202340b38f2c827b15c409e81678f36308c60b4141802a1b2c1ac413d9b3a3e0c7478f2d030e025c68f861111bd048636585710f3636c2079c01b05b1037e00d8f1e814f022c06f80a71ecd035606a91ee814f048409e86cd0f36037c3308c131b22029c1518ecb01e61a3209ec0df01323c82090c0df002a3db206fc099002a19840a280a701be02547c58f271b2e1b2c7688d19052608f453240df8cc205140538015027a1b2c3cd8141012a037c09085711ae632cc1e88293047a04a420785910826364a090c0950ae21b2c3cd82a30242059a0bac2a3007647320b3c6cb19da0f4401d8129215a16442098ecc81bf02646c38099028202540bb813d0f361b2c2b880151a0a02cc71980df213a051e0e2927c828304f43308145014e050439782a30d9604840e3414181320ba209ec661028a029c04c80150256367400a8f2d1dae1b8404a81770ae219840a28c8f1a3e00ec11e85fb08be10542098efb1f223de499c92fa825700541ac4129982e1ea45e34121a23603ce45f884b05c5037e60b904d263d035641f868c81674aac057c68924fd029e05390d102ee23a47b740a7814e43440b4878f07ae026400a82c502ee41540e081c902e6073c0a88095194e41340f981290e8e1cac36991870b82406c831913d094e02bc06f86f901aa202c1e880b316561b7472b40d5824203540a040df81e60a2406a8eee815f06b405780df04be0e843de8395171d04a67e581fb02521f443df8c28825307ec7e58bd50f6e2f4206dc12101b504462e083e081b73da43628f6c81ab15f42b88f7c814f298c96781910222005401a90d1194e025404c8c230cf209ac0b481d90cfa194c328837f0b8a109c05380d51e5e3d840b68ba501b608cc2ff8fc482431b8417686cb1ea1045e12a8e1e822300548688ca70132308c33c81cf02d205cc0e0867d0ca64e8c2e282c5014e0424797816d04660c9419b91890222051c2488efd05121be429983731ccd04461c3814101e6045a083c4b9087103d6217945a81cb49dc234406b8e2a01aa031c41b00c5038e20481748197194c0c140ad8e9a0e3a054c4370941026e222811081271964310406d8b7a06ba035c70d0fc1019e20d8c1a80c74a0c0eb401f803e4cf202ec01f22ed010636686f4802b00545e0801e80734974688401f8cc2010402e8ba9003e005401c81f521a2073c83e8285012e456417a842701ca06541ee4039802a00d403180390a8e1984020805d1752007c22381e121a2218c10c81e7003a084c2a691592086019c044808b203e2192033c039088e1984020805d1752007c0f085472086005401a806321a2218c10c801d04261534035809500ce2192035c015006a018c01c85470cc2010402e8ba9003e111c0f0886313da1534326915907ae410c10c83b303ce084c815867703b2109c88b901f013a0b0465386b909fa120c1d68f7b069a04847d04039802a018c8ac864d0cee00d48688661008201745d4801f00da) (q (ReplayFast.packedGroup 6 0x18c21c8d150b0a10f468e920d047633e4152806519da00d4868830b268247ac9d18737064a148c66d837305962d5a032c09919ca006c688823b19f2078c0328171213a0532032ccdb030201661468ae6809b060461b400f801e0054026843d04bd0136007801508762bfc046843d1b363e040268f8f082a01646f780991d1a091ca00405982f202648688e8d1daa0994032404d802a02346cd803b25d6177c9068ef91bde009c04c8e8d01fa0504721804d02e23ddc1cb90d100b2424c76a87e902fa48fc3cf4141a3c2471420192cb072d04f6147813c822b05540c091b317f61fd2007c08d001d03b67128dcb1cde471476840399c56374473991c51de9003e21d800f04b208cc00d8f5f087a3d7490680991bc6030408a840303b200e40da86eb1ec23b242c486cb016a162c37d80ec822b026406080fd004e006c84891e110ae4524849829b1c6e05f40b88114801f10ec57f827b087a003c90681b91b3a37c401d8099004e3a3c16880fd212610547c8806302823e2a0dcd20d013209dc0b8821b21a206e46cd8d471ac6427407e85cf16aa314c15741b982e2434410d82ab05ae03f416c87f70ff21fac8609401082a0b740c3857302be06e216ecf891f0e1bac05a8f8c85b300ec46f807725ee456c0be829b022a3e2216bcdeb25ee061c2b98df30ff21e6c80e42ab807605c47468e6f213a173c748817d016a237c37587f71d161fac4fc4277813248340d081ab04ee351c6a98d63238a365a13bc03b11be1fd43fb87f900c2203c3f590c1112e09dc868815105b20aac07e940105ae06e42018415036a0b1a16cc4ab1c3509de13b82d91da238948e28dca85b30aac07e803b05b205062b9814085b302e471f42d79c8601247c442ab9bd636f48678df284ef00ec70d8dc502b212aa007c43d1b2a3e0c7c0803b01323a1c16b8fdb1bd2009c07e800f1efa18640a0400f9f064b9c3298ef3054a456c42b87fb0ff2100c20a88bd218244d44578f7f0ba2003c13b868b00e205f422782aa85af02647438e3d23be1fe444b82d71efa433c7c242d7807602647438e3d23be3fbc43a87f70fd61fd441b82d71d9e43440bd844103c231fc9cd8dc905b23dfc20a876685b3106c375830b04ae0c8c398918685af27e47bf86eb23e2006471e842d256e3bca10dc1710a0a029422084930b164b9c93990a923f247d20d0c441092613fc10d8217059e018c21c9083079224040d083450b4509ee21d843d05ae483413d8d9b1b26351c04c8413020604946b18585055e00d486891eb1aa647146cb8441047607846be837f06e6285c50a8523268210aa157c0991ac6351c6b982af0a0a05c46b98d47034e059a157c0991ac6354c8e280a11b2e504411d88071afa20f495b427ba41a02641578f791eee3a146f381e704f63b3401a91eb1c76478420181b5266509ee01382d902e2427408f85cf06de05f446f90930fea100c99988370dd609ec15281e304f109ee8f5800f04f602d47bd42d99c76477c3fa806101710abe90682d9004a009c1698dc521a2079c2c291eb02a236f40c082ae85b3104c90682d903ce424c848817d03020b7415292e31c890b760be92e31c8606ac11d8e2a85b3104c7468dc51d1e2804081885721260a6c739823b22da1c7c0d542d79b2a3e0c7c08f7108260b5c6f480271402040c42b829b1de6194c8b6801300e202640a88e87237e47847be92e71c790b5e04c8fdb0b4a3a1c2bb8e3d020a0b560c091bb23bd0b4e01480271b950aae0a881b8833f111410b82cf03c2067c3d241858ae606140aa82aa85a305f40c382171f150b3e2c592c685833bb410b8ef4840f1d3410342bf8a0a148c92442b1a2da007493e42af872206e2156c44109a5041e1bd8779020d0aae08281b9103a207c40787eb055604ca13bc44104ed0aae0039438809b44e4026414d854a142c857814d02fa0dbc94e91a684f7110428588af03263bc208ac071213a004c857916d1de9042e8688d72809b110c026841b1839013637485df088647cc0268017055e045482986b1086e042a13bd1f10926142c00b855f0786053a0cdc6eb04ae0c8c369830a805f11045a7849b083e45f402285e1005e066c0f8427582c615a413b421d8d860c22063d0d1006221840f48275022e09540bd80c7043909de0c38aeb28f109ae45d837518b909a60c480a124fe205c09941db9f1615ac7bc416b8b2205ac92080a5263e459423a878903b502be057918c84c71bcc00a86f084bf006c7ae42598036363a129c3fb236a0afa125c28906e62c0a11dc44108dd08ce00d8f5684571b3c36f8f90844f362c0c48e34844b1114282843911b24d6414d836f04f609e4773420d808a0cea105cf2908223c8a103c74b07fd07ee00d831283cb07947cb41f58d9e1b7c7ca92671f1d079e07e81051bcd050e9bc814283cb10f47b741dba3461c5a07ac4430bbe196407a4075804201d20e9c15503a5075e12e8c2c83a70e449b641d1a0da3834a1041c59ce63acc2fa8ef0836302249338d9c835f110c9c641a98cb20aec81140f581ea147a0cbc3330591065611f85ab28b9038e6928d2d01c63e720c1c7f32229059e0af89ea827b20dc0f1879f074609da097c0ff275634a2094c18126d904462c282630459042696b93a90c4d03667b984131a3102ee21d8fa8816b02d47b380bb014e) (ReplayFast.packedGroup 6 0x2c34706842b0b2205f45788217048d018e08f80a7001e0b340318ed5006a13c40754063823e029c6cd83ef001e018c0e68f8903ca03d41118f9480c7003c053811f1c1a08f40148d9b191a0514220806309fe0e5c28f8c511f29047e00780a702b607340a08035217a012c2228f8f082a06a422890d1048e38340bc81710276047a0d4c00f02b6029c7c78245082a050485e8f95039a07a4025844510fa21e412f87df0fd61324045805f0ba23a3407e861d1bde16a401b90d082b7050401a804b03d2008c0ad80eb032f48348f58c5c82b7012c22292c3080218bc312938a8283003c166814104ce4f4405383ef1f1e3b5436f8293158503ee215825109da135c57689fd15de03ec07e8453062e2224236414180e6029c007808b1d1a0fbc76a81a9079e08f41498f950d9e2b0c1c68b2a822f022c97a8e8d13e23dda075ce0d014f051400782cd002a03ac08d80a701df00d4076c1e910c2045c12a81972301029e07780ed0476003c166865300ba4a9408d80150282020c37880a704ee07fc7cc4141801e0b3427c914c81db03bc00782cd0236005413880ec81df003c16680ef21a2121c73e40ef801e0b3408d80ef002a08ec329827705a60b34027815b0806104c10381ff1b3a3e2c6f88f790902050472241ff847a005439c8265002a1ce46a38d971b3e0c5414983d10f3615c41738843108e20a444881ff242e1f5213bc7391ae63b4476b8ed904471e6c0ba415b8e72056c11e822318a23e2c7cc8293081d088e149850882b735cc7688ed71db200ec2b890ac81df003c00a81c7047a09dc21d8d9504ca3e0a076c2d3038e08f421d8d9518a23e0a075c00f028a0b349a384450326022c07280eb047606e4906850514520b4c07693d1268e28a4159801522be30e4215804b088a100424b84dd0a0208ec7ec800f059a099c11585a90a0a03bc054829b2202077c263873b06da0f34172884310520a4c10040eb828a4d1c072815b044603ac138c415057903ae00a800f04564d1c07293d1011610ec7be8e8701d63b3a111c4450ca6005426482ad25ce0f8c8a6415b81160054007815b080630e42e8873904e203bc111829b1082215421d868b1f05088e00780150e720b34077829b05ca088c13d415b82b6022c00a800f04ee10ec7be8f830c3211440908f8484f70f3c7484277802a0b34316415b888a064c9a38653001e0ab4973808b02b6141c02a906b229a03bc35d867b003a004c14d904310c601c40bd80d701ee09c413b841305b509de166805f0fde1fac424887905ca114411181a484e3003c11e81c684cb0a4c532425f9f1204840f241a987de06a46cd42479f1215c40f24233872e4bd46cd42259b3a4bd47bc421b8886196428f81e9264202a2067c47f019e16246da41cd8dc20792027c6530032013c141919b22d9019622084ff0872193c0f081770b1a093c8548064837311149a3865300ba19ec8d1910681df111446c819301de34e208fc42b04a5041e0b890d10a0a42740a49249023e0f041bd81070e021c3c9988ac52651069e1b981811cfe1fd48d98009000e12320d0d3df026106168b682f3085905ae22384990bbe394a0a3c1472485056e97a801500961124249840107c60784329914c81f32184179878e81bf05dc847924b088e1682067c57308fd032e067847c80ab078497d83190325003e02a800f1a0901560078055002a182a032c49923e90156007843b1e4a01940458e7900363c7c02a843d1e56067c906808301f102ce222804b0d26086c24982cf039a04ec20087730bca197a02ac00f08763c940328055011639e46378f23020a10f479580e5241a020c7738ddb024a38cc1b991c51e4e1a4c9d183df0db2284a02ac00f01be003c75d80651e5a10ec792843d1e5602cc138819f1e4e3cb40458e790ae60154794841508a20484797405595fe31bc0cf8f271cf215cc2228f2d2262106c2ee92c3092214dc380878b0eba3cbc3d18121016a1e6c11183df118618ac56d839300aa136c50f40b380ca1114014800f08763c9479180b31e4e022c73c81851c66141421c8599019502ce0078f2308260194796843b1e4a022c73c858504e208ec77381e308a221dc41b80b303320892059d2b71c65019e0a886d9037d0196007843b1e4a037c03294371d75019621e8f2b1b0e00ec7968c6f15fe019c037815b0d8e3ca4059806482b72bfc637843d1e56019c0378d8700763cb40328f270052361c01d80b31e5210541218305161a39e40be945902ee056a059cf2b1e4e31bc57f8f2f065a02cc719814182d6020a037c441219a05dc0a64067887a3cac6c3803b1e5a3c8c2098067047601bc9068ddb26161fac138948080cf361c01d8f2d00cb11ec773406380ce018a007c08d001e05040078065196610ec68b81a11a32483466481a7006a47ac0dc8cda834f347c04c8ce5030e33b402c8ced1992346c68f843d1a3a026467286c719f2194c0dc8cdb0a0a05c48f5831502be069c009935314d106e668f809919ca15cca0581b58f3634820d0c00f196610ec68b8d1f0132339400d8d1100ca346c3638aff029a3454999842b087a3474906823b1992049467c80ff054a289c1798a08829b086c0d04065801e01940a0c015058501960078065087a347437580b51a4101960078cb30876345c68f809919ca006c688844109fe))))) (q (q (q (ReplayFast.packedGroup 6 0x272033c2891605011e01c80471a39017e0f182871069011e00a8039028a003c68f86cf00c6019c67c829f008e00d404591eb00be3392023c0151a3e003c0338cf9053e011c68c86cf19da06d406a4067808e346400a8445268e003c166808b032606e490682b319ca1414280854522be332466d8d1b1872100c3cb4063807250aa023c00f002a347c367808b19ca10ec68b823b19f20a7c02390d102e2017e9ae8cda808f005468f800f0876345c11d8cf9053e022c6728ced23de0a1c690901710824df201cc063001e019c01c80471df2366c14e83390ff621240e681e505122c02023c00f059a434404e817702d2011c21d8d951de63df41f38e3c808f003c1668015046a0b1422081e106fe10ec779824b1c7900e6031800f00723be402381cd048e01b47ca80a710f21fac0458e8d01664be47c78415048a017c07e8def241a3832059c00f07de0b340f28e8d07aa091c0e68f770b32041451b8bc7257a0752053c36708a23e3c2018de080db3e240f28247039a097c14f879b08a2446c20180e6808f00e4025800f01163a3402388790fd601b47c78495048a4b1402f8f7701fa37bc8798e0c80db011c43c888d001e019c01c806d1f2a07340458e8d07de012c9a38073028a16ec2ef92f9035e045c1198f77090a126411b8585020a13343a786450b861c5c3ce816a808f003c01c806d1f2a07340458e8d0096011c7c792c50876056c7bb404780e64be4119804680db00e40458e8d00c63be400786cf0e46003c367867f0072022c7468067028a10ec7c080b3072e011e9b88f768073019c031800f002a434404580eb0072011c747806d1f160d6404dc171029101b600a808b1d1e003c0368f91258a0502036c01501163a3c868815100e6089420980f526e216140904047828a018c0338039001e03ac868808b002a012c2229347006a047c023936901b221f445e93550ba201b4200809b063a124421d80fb0a6e17143c580a681f721f442493951d0d036614f804b088a00d421d80d902f205c4129840308a20b1c12280fb0ae6180a07dc0fb1c3503667bf8f7d1d0e15cc1b34047823e00e4007829f01d6012c2228035008e21dc43e8837117a4d542e89131080242640d24047801e0a7c04590d1009600d421d80472262106c2e892c326aa121445b883703523df430c868f1f09011e007804702e20674228841301b21a1c742419d8266104c2b593711d1104ce7b985731d09011e02383bb1ee1047e01c800f053e03ac8688151011600540258445006a047c26484950ba20f8c9aa8023116e22fc45e809f101e212c43e843b08a215840ce8493033e48b47bf8e871c7a091409981b305c9067621590a3032e4b0a08fc039001e0a7c07590d102a2022c0258445006a4bd408f887710fa21fc41b88bd104a4d542e88401033a06a60cb81a58046077c1448272833b067421d8e871ee23e1408293cc833b4c8c0d2411fa5ea003c075808b21a20b3421d811f08a2104c7b88e850d2605e40b881e7079e0f7c9d18125061a284a08fd2f5088a0784045801500964d1c01a856121461a4c327824f093612640cb85370d5a0c6c0ce834b265a42fa01cc00f01d643440458e73023e0bdc90681710071047e00a8151001e06a477b92c5023e3bc20d4d2f51de2104c9b88585020a048643f8825079e06fa07dc28921ca0b82033c063001e051403380fb1df23b546cd829d050e08f401d81cd21b903ee00782cd002a08d407d8d73007601dc3fb87eb02423b4c869811b05a5048607d8d73002a3b5c00786cf23c6174401d82cd046a01dc7f7887504ee0484766841b2269048600a8ed70d9e104c9b881c700ca39ba07dc00f01f60b3400a82351b3a3bec01d8c4881f7003c11e86cf076e09946be406780c6003c1f582cd0096019c9e8826702420fbc77c8ed5025a3e3c14381e30dbe1054045883515f22b947468f950b5a10ac4f880fb15e2091c2bf815b8d463e02090c00f002a08ac090815b1d663b4c76b8ed1011639bc2b9872306cd056e007801504564f440ad8f911df63e2c20a828701160d4c747415b801e005411593d1076e3bdc77a808b1ce615cc2db83668243003c00a822b27a2022c0908e6f13e23b340cf81c68243022c00a822b27a2048474789f102833de40cf83588243022c00a822b076e071408fc19f05ed019e031800f028a019c77c8ed5047a07341db8f9525f23ddc4f892ba80cf003c00a8067023e44c42e8808b01d604847598ed71cde4d5445f884b2729048620d92c3092244c42ee8015011611149a381210a6e1e2c23a819126ca050477d8f8b1d1e05263928e4482830b341ef83b71dea39cc77e80391c560f3c3cd815502f229f2090c01506b20edc17b411f80ce005400780eb023e3acc76b8ecd1da2104c2b5845110fa21249ca808b1cdd047e007806701d6005411e81410826047c00a80eb0282104c1db8ef50ad611440908efc82833bc41db8f78823f076c37b80f5820a022c7474067802a01cc00782cd01164bd407581c501ea3b347378413020a10ec2c293711d9e21fc27f8825241a3b640338dcb26fe0f540be81bf213a05240a98e2481eb08f41db822513e23a3a075c0150e71029e99b852680c7047c053800f059a018ca1b8e0c80c7047c0538d9b001e018c7c78245082a1b7c1f782cd1daa099c0148ae5013a) (ReplayFast.packedGroup 6 0x6b4007803100e648348f580b3022e0424901841d034601b4160935d1c7d045e00d800f1e3e480c5fc41099dda4d7471b40fb802201cc01780150536218411a404d809a0af4075806700e600bc00a810910ea3fbc08b80fb1fb608d403c81811c6612b4715411780ce042407d811682131b1c084840d08a1045e03980eb005e005411a8067021221d47f780770002001c43f882510ee018408b812101e23bc42568f228243376c2568dd0822f3dc479286271bd104260d6857f214503ee017801101d6019c0d6800f00e60054063404d81d6019c00780110062013479482a30d9e48348f580b31c824d7477b404da41a1b1c0758067001e00440188073005e00548f580b3046a03042c2841108a221fc0948825030201343138dbc81833bc4791935d1c7502ce0078011006201cc017801501d9019e21d80eb005e0044868800f012a030403980151cf23a1c151817902e2371470d8c0d1d12110411d81e1058a39cca39837f00cd004601780150166004407587391e5902ce00886cf0d96003c04b8f2e802302cc00880e7825600ba059c117021202cc00880eb01ce006c0d6802f002a3d7c7c582d10ae603ea08bc01100ab03ac02a410981ce03ac00880b300aa06b401780151f16076c0c380fb83a6020c72240b38022006c0178015001e02cc9018f5e8167039c075801100aa00bc03980b3047600bc00a8f791dae08d42c2920d021237c2059c01b005e00547af4055805e0054796401180aa004407580e7001e0ba40799203083a01b41784055802203ac07381ad00e600bc02a80fb054602cc1e7829325aa020c0d540b3801e006c901858b21e6378c1e7829325ae0c540af92d51086060442d80b31c6d03ee00d8073005e19840a280151e3e31bc0378f270ae6003c017802d035a01c4041920d02a238cc6ed82691e5d015600880eb01ce006c039802f0cc2051400a800f18c63b2475d806f083a01b47684011802203ac073805505d203cc21d8f7d00da51e42018fef10ea4dc47b840558022071c07582e900aa03cc0078045088203ec20f83fd0ba236bc17b40fb88763dfc02f8ef280ab004416d80e701d600440e382e901e6003c0228441071600bc33081450b0a064c156850701f6107c5a7805520d60ff42a0862b212a218c149941281f703ac07381ad005e11040c9865325ce003c016801501ea02a48da806901a6098c97d401181d6039c03980fb022e04840088133826600bc0d680830356068c1ef86d90b322aa2099c1ad0b0a04ca008c00f008a107c017823b08822d3c1fe81f1005a0042090c12102823ca47c382a30bb251e20a0c121022e047c0a08451005e06b40398083035604a20a0c4030822082c0368f72825321d443f8fef104a48140268f228243045c039802f002a08ec1628235035a098c1ef86d916bd047e0d6802f0b0a04cc7918f750476017c778411780363d5478f858505460f3c149810925aa378c0c08fdb1c6d03ee07580e7003600bc0078ec91d9a3aec07d9371080601b4768823b08823acc8be93950ba2210442a935481f7039c2c2887f104a48343138dca81cf034401780151d1e039c068800f012e1b3c73c40e781a250b407380d101d63a2401780151d1e39e4151800f005a01c4041920d02a2386c9458dc481d7025c00740e781a250b407380eb01a211040078045083e0ff42e8802f047600bc00a800f1d1e39bc73980971b5e39e207ac65300e24b9c0bd40eb81d60344a1640eb81ce0344017823b005e00540078e8f1cde3a2c739809700be39e2073c0c101a3025400740b3a7c602ca017c43d001e039c04a8e8d00363d740fa802f01a2480c20e80891f1207946cd806d07aa3e5421d8f8104363be414483a481a310f40079227087a003c07380951d1a3ddc017801b1eba07d407a822d1f1e03ac068926710463be438e8f9481eb21fc41280eb887a003c07380951d1a3ddc2c2802f0252189c72192db1bdd00be21e80e7001e0254746801b1eba07d41f78ed5005e3ddc901841d01123e240f282471b3601b47ca9267041a3e3c096823f07aa003c1668095052608440bf83df09b20cba017c43d001e489c21e800f01ce025474685851daa006c7ae81f5008a32340a280eb1f1e107c9338f95054601b47c4844107fa17448f2868b1c8622e401790c10c4e37ba075c43d01ce003c04a8e8d00363d740fa839e81cf10f42f7800e81a300b40eb825d2716431406893da8167141405940d980363d6a01cc02d23d64834220804509fe07a4156816f0072438c200926d0bd609f419f90fc809b003c016920d23d6376c0268e32816705c429540a7947235ca049c50515c60a82036c573001e51e40c382a30ff61fe445e88970d164f6429e405f847e017a031c2370441007e32c82bb003e0ecc049400f887a003a023c23d07d100e601a81e90023065c011400f80360044688801100363d7400d8011002a3d7c01c8011001e1b3c00d8c77008e3b2401a806d011647ac07280c11c6e4e4c77640478d9e006c16683b71dda194c9068de31ec2011c7ac879b02ea363c04580c1238a020c71b4047847a1a4c1328d8e807303cc008c0391a3a011c01c814500c60044036c00f059a50da008ccb300da3464676800f002a347c36782a31a4215c40578cdb23d605c414983d10022173c0be92d480db003c00a82cd00ca)) (q (ReplayFast.packedGroup 6 0x604086406582aa069a027c1b300be019c03e823b035e025420192b50132013c02e82a322521fec45e867f15fe019400d82250361013e0bb90d10132025433f80c9185e030c0598065054603340dc86cd0ada1e6c06a80f300e2194c027909d002645b414180af077e04441648a230a0a06340a38b250b0508ee04a8397035e00bc0bb809900ba08d614a8233a1a20302116d001096d01f6906807c8457078c02080cc80fb01f40d742278536152410b407d805e05dc04c805d21a2449404d807d019d0896366911a801f003c113412f801e04ba111c00f06c5088600782b48437003c4054217801e096a0c5c00f0315084e0078bfc8423003c29a420b801e33d2104c00f1899081e0078e5083ff003c75041fb801e38020fac00f18b507c600786e283d7003c7e041db801e3eda0ebc00f1e8507560078f3883a7003c63941cd801e3ec20e3c00f1f7d07160078fc28387003c74e41b9801e34aa0dac00f1ed506ce0078f648363003c7b341af801e36420d5c00f1bc906a60078f62834b003c63d419f801e374a0cec00f1bfd065e0078e048323003c6654183801e381a0bfc00f1b8d05d60078ddc82df003c6fe416b801e3db20adc00f1f71052e0078d308293003c7e34145801e395a0a0c00f1d4504de0078e988267003c64e412b801e38e2094c00f1b7d049e0078e2e8243003c72c411f801e38a208bc00f1ca9044e0078e5a8223003c66f410d801e3922085c00f1c6904260078e9e81f7003c78340f3801e33f2075c00f1dd5039e0078f0a81c7003c73b40dd801e3c3a06cc00f1be903460078eda819f003c76f40cd801e34ca065c00f19cd03260078d288187003c68340c1801e3b2a05dc00f1dc502ce0078cee814f003c738409b801e373203ec03b030644a2033c00f1eca017c906800f012a02640338f3f1c0236ac7da8d2d225200ec3fb87eb0c2e4452033c17721a2003c6c8800f012a1f94033406d801e344a033c00f012a026415a817700da019c017807d18a244940138dcc80fb003c33f8aff1bba3ce40328103004e3cf4849807d02fa089c14d82b104b5019e0078095056a099c215806680db003c07190d1001e01b465b8da11b56508c6bb406d801e0ad40368f3f1a5a4494769406d801e01b4038802520323144798406d801e341c4868d2280cf003c33f86ed15ca1af43648f4080bf003c741405d801e3c8202ac00f1ed101360078eee805f003c04a8d128037003c7b740119ea6003e00d8055009a00440178015001e06c47af4055801e02cc02f8055001e0174901808900220254067802d241a47ac03680111a8e354c5ed8d9e80bf0154007805d240602240088d9680bb003c044801104b101560078089002202ec3978011001e025c04a8d630266003c02680110036363c20f8045012a358c367802f002a110411d83fd1afa08d42e8934f272901360268011005e005400780891b39013600780890136003c044804d00ce1b3c06880111ac6366402a8d7d2726017c6a981710215015600780110036363c901802f059a194c02e920d0106015405381a3035635cc8c18293152102ee008800f012e361a026c04d001e02ce044809b80221cba048c283026e008a026c067002201b404890d1009a05e46cc8d930222351a048c06d001e0224033801b0d9e0b340088d991ae6364c6c7823f023e0372036c00f012a00440448d6280cf03ac0088d87009b022400740118022483402680e680ab003c022841d040e00bc0188661028a00548f58253086201742e285bd156217ac9d884910e2e1e2413193288023019c017801121a2015400d82cd00da013400a800f1ebe480c7c580e7013602cc77d406d809a003c0088031005e005404a801b00da170412e90d10426024490680c903ae02ea048c04d002200bc00a8f5f001e097401785c1042600c40eb835d018501b602a8067005e0b3402680151ef23e4407d822d0b0a21d443f8fef104a01e40c08e451fb6189c6f84067805e0054026800f012a3a3a02ac055009b00bc00a807301d6003c008804d260e0b1412e85c100ce00c4330814500da030415180cb084216cc868824d042a446410990eb03d62334089925b01224cdc33d8651019a191c2f89203041250145848ac916b903363ae84e909c20432065c00f0022013412e802f0b82019c0d6803121a2084c065806d01e50306036800f0022013412e802f0b8203ac0338031002a434410990eb01822334797811324b61624048933103f6480c938820903220e4a065c1d706ba0324061d25b024e4cc40748b4e818300448688011005e01342e0800f04ba084c065806701d63d1400a8073260e0b1400d81ad006203ec78f81d70192030c2cd8b6680db01b4008802f009a1704007825d084216cc00a807301d64c1c1628067035a00c4330814521a247ac83e824d042643ac0e193770e021bec1bf87a303460f2a036c02f002a01cc075800f0022013498382c504ba1704033803100da0a8c36790d1241a47ac10986d320fa1b645b0802f001e4c1c00d80310182042420f81d716b203342608b5a80db004400780eb00ce00c486891eb02a23cbc36c80fb0295013608b804d01d6019c0078f2901b21b3c901841d00da3e1a08bc04d0d8e045c21d80eb00ce006c0078f571e4a480c20e806d1ef9045e00890d102a203ac07d80670036) (ReplayFast.packedGroup 6 0x6a4016800d0076017c1aa8aff034a111c27f858b0206147c0958115009900360d5800f027a00b41aa81b1004e00ec2c8817701320174096801b008e04ac05092ab1f921fd40a9836f001a01340ef86590505011e00d805d15fe069408184430022011c19c808f0099011e02e87fb1092011a0a9c7fb10920a740b34047a1a203041a78046827b00b401d81b100be4bdc23587f50366203c024812b027a06c402e8153003504f60b881dd21a2013409e80c082cf0a5c580415381fa061c97b91b90379023e047911c805b00b403641038206040432b865520b900b60168097012a017c00881b506aa01740d581b5003600fc36b83d502ce013432c84e70ba606c2040c3cf0f0e0e9a022c5c907be071c59740318142054c959402d806201b4221800124ce06a40da81ab00aa030420e9203041a16ac0168095005606c4242805f012e017402281b30ffa29d40048827032901168f5812b008a02020a1c14720c901160af85b48063097c036824d088601141c583eb042600c404a800f041a125c0a181c100be06d402681b300ba0a2c8f5823a8383196415c826b2771003e0d48001800205ac00a800f036902be9d1848b0871003e057800f01bf037c1aa412d8dae0792057c355025a02bc0e081c90076003c039817703620174095820b00364aac2b687f70ff221b43f58897002214f422185df090a0fe42019465046504b60e484a7025a164c7de85c9038e017414b8b46838f1e0c3c381c6825b07040e4803b0362017400d82970dae0f440e5804d0cb24c849068011228e06aa057c355094e070402980af0856003c0bb81c921a204b20e4c099001d04b6096826704422b8402a85ab01810706017800e81870254061400f801e017a081c505087103c6399900c801f03c400a800e81ff060487d91de801f0004007816a8157105c884406983022a52007c1d1241a06ac0da806901fe003c0d9857b02c2119c081406980d2003c16685c680d301a40da406585120192034c0690806003c0e084ff088e139c28f80ab0da213fc223851f002201340c5912a8157499c8be8055009a1a4435284b305160a745854069801e01a493380ab09fe111c28f804d05160044026801b053a2bea055d267039101a600781c109ce13fc223851f00aa0134259828b053a0f3c87c8843106e23540c5815f01fe129c0b880ab0d2a2cdc03489f4839306c453b8010838300b407f81b10ade47aca19812a82cf0a2c0e54103879e1e1c7a6400f801e0172078c00102d5003e0e8920d012e074425381250356003c03681ab047e04aa007c4a7025e05c4868816701810006007800100bd03561e781a68167085c03c4001820602cc036802d000203540d94001838206ac059805d0af6189c40e881b00c23fbc801800101e107060ce81c1079e0a8c2bd81631c120722021c27f229a515402183b080cf40140339204828f06040a341c1816601720abc43f1d19040e02980b300e6003c04e40f1800e03c2059c25f03820414059920d1fb606cc2bd8103025502ce0ab80b3006a097c0e0810500a6003c039867f094e049402d8039015e10ac0f3847d1442119c0d5405b84ae1bac2e0830b26824284875911900b640d49fd41e7894e01cc01c81b28167097c0e0810500a6003c25380b30a2615ec081812b1fb6049423e81ab08ce166c51740b380e6129c05981b2839f508c08641c1801e017a0abc1b504be09440828157038215ec08181c99fb604aa0e0c157033b48340d94157887e097c1288073094e06cc059803521a247ac0a881ab03ce04aa081c15705a901ee7f5907500f5003e04c8073012a00bc0fb90d1006a329c0b481cf0392070420c803b04b6095412780730cfe03b4162821700ee1fd40308837033a158c5848b5d14162a741c181030312003c6108db8833b0674824811683ef00bc04c809500e6046c0fb42659da247bc07341f783ee017212fc09700d909763668c0684b706b403984a7009d0966430804c84a301cc253825084ab01cc25381ad04a907de0d581f70181093e39f8259005e01cc25381ad009e093c095818f831e142c0b492fe849f44a43fa8061049d096604c805c84ab09340274253887e3caa128c43f009d093e82481aa849b10fc0da406b8e2201aa0f6c1ed231d08662dc8b72842b08548b08218826b19c43fa407b9fde3fac03d8307026907de08181f6849702cc0d4418d879e0a4c16f416782e208940b340b3809e06340594247a6360ee41ec423f82a6079a0fbc029007608f48b841e7820a47840f38614816702cc906812f035a04940fb80c0844b0ca439b873d26c907de0b881ab044a057c701918313ce27940fb89f281674834059423b8256019402640b3825e06ac03680b3025618540a981e789760b52097c1e7025e0642112c0ff02cd02ae0b881ad01fe057c4f48b050156500a0d3c1ad03022a3c9608b04831b025c01680d580ba01c40b88179025606ac07f80d4828f061c08b40d5879e06040aa80d4807300e405790d102e205e4059c1ab02564784036403980aa06a404b805d079e1b24151867f016643440a8817102f2051c07f812926ba38240cf856f007206720a3c17902e2054402283cf0546025c01a867f01aa061c0c0811700721104162812704a60a242c389fe81ab43ec90240b3a8ce0042057c8d10c2d01f61498c0680cf))) (q (q (ReplayFast.packedGroup 6 0x6401d81c3028601d43fc889726260502001c0691fb6000a034c05d000201a403e843f0136029c00c820701f6019409b40a780d201f421f809b00e6003416280a900ba0a8c073814303460a24547409b80ba000c0548001012a026c00c820701f6032409a9128813702540398bf1083244a47f3826480fb10fc054805d0546000c0068513000201cc03e801903b6081c90c811b02e6031c09b80cf079e060414981a725aa12a435d8a950bda10b203ec069015201741518003001a144c03981eb022e486408d8173018e050c0d181c300fa0f3c1498a95048e069a034c05d0152000c13a807300be025408d400380ba000c007805f00d219840548275003206c203ec0a90002029c067827500323b42034c00304a602a4000843f02ae076c13a801903d5000e21f81b5000600ec017400381520174151800d00e601f404d800301de01a2001c05d0136194c03e8211012a02ec09582930152400c3fd88490fea20a41518c0d146204f40c8800b000608f40fe838102cd02ee08281b0813701f402e80a920061fd4151809b017601a204dc05d0152400c3fa8837001a01cc0dc406980d2047a03ec05d0152400c3fa883702d2434404d80bb00fa3aca05dc837015212dc026409b82d2434402e800d00e6194c038801322da51541648333064206ac0b28555018101f60b080a880d3026c08294691da1010e21f8018804703f48ed80e0803306d408280bd0152008c02686530086014c01d80190a163f6c97381930bae01a40f7916d053601dc3fb87eb10d601f40ec80d3282e48f486a81fa80fb16e44564069820a017c08280190ca64b9c034931925f6142c289941710660ddc141801d029e05f4081801a80d3194c0f68fdb0a261bac06982fb00d219cc03e879106ee0bcc140407d80a61cac21382f904520152034d095230602ec03480d901a201f47b040bb9da607ec7c9807d862a511a034d1e72846026a00cc03b00a60414329800d0a2601cc2d2805102f64e6c08d81ed030a007400c81ef23ee01a4140836f00fa19e437580bb091e0604069c0a7041e508c08440bb82ba047a03ec65300e6014c08d81ed006649dc90a877124be0d0c38b84790e661cac06b92fb01ee0be437581d9084e08a40848c8b028901a601d829b00ee1fe4860810500be04ac00d8181010d010e08280a900460134329800d0a2601cc09f805102f600cc0c1809700d245b4021919d28aa493c380870f059242542e5822f1fe501a608281832406025c298806909620504053820f1cf20a8c149825c80d3025c1ef8019003a144c039805102f6046401985a50ca6003436c807d01a610841308ff3254e18d406b867907361dc4140829b0952062479780bb02260a4c03441898b023824095407d812e1b6408c80330ca6425497d86bb04c6108413091c101ae0e6c3b88281053606242c08e09023e03d403e810a83133cbc7b0807d0175060e28985a5019604440c08391010e0332028c071261e004c028413f820a02a4011804d1fb6060c06580a702fe025c0b28e79052612c409f4183809a194c9738fdb0152008c0c481910136036404b817505460a4c1e78c070d9a060a0c4c02300da030404b80a9009a0624149805c8313025c0b186d9027f025c02e83150ca64b9ca0b812f8546301c80286bb0fea19e442d93e281eb04bc0864023820a0034289807300463f6c02681e9031201460c2809c80470414006851300e60134868817b006a194c402932b03d2062407680f5054e0bac09f918100460cd40284189812e031a05ec105017a02a402e805f054a01cc006826d058a0a241e783df160905868f780c0817b00340b5809700da0a941368105007601dc3fa880f017a3f6c02f812b0316412a05ec10500be06ac152803b00ee1fdc3f587f5106e069404b8161247a03f40138057046e066c05e8463284e062205ec83700c202fc05e815300160e2413c419b8076510c095418988062bfc25b80c10336076422088af03c206220cac5a90efe4252082c73f0356026402e802f020a009c3fa880f049a063c09580a1032a4cba0dcc05d006a43440768169044601340c59268832b0dbc0ca80c12656062a0cac837007602a48f7804d0ca648e414141899b9243aa0c3c001001a056a0aec1cf0289019e033820e825f04449018116820b02a4894805c815300340b5403d812a052a01bc1af011a06cc0d4808b049a0174044805f006e00f40b1812f079e15ec0df881d00da06ac0b5804d0446009c233815c807b04bc09283cf0af602a409783cf02c615ec0df881f0fd600f4055c1a501c900f601e806c815311140c980a90a1616541ef8a1c815305ec8cb80a8809706c40269361025500de044816b00be01b41e7866b020a2074411881f105220dc42487eb015600dc0c38fdb0446194c0254187820a19ac40f87eb103a20dc0c3804d28be00420c3c6531fb6012e3bb803d8182004411e803d040900de9a38037052603040728222806f012c0c38055009a47bc7fd80c103be43442e08036830f4d1c222865301ca3f6c0c980a903be03040b3c029047a08048a982e682bb0a7c0a9c061106e480209ec15d0911045607991df024d040e308901081bf00540da408f837204440c49326801b0054006404787be1b6454a400d801a06d4016d20d06a9003600a81b5005a037c006402d8002) (ReplayFast.packedGroup 6 0x6ac406812a8003000c0d98019005e00640548013001a003c000806d00be480c10e80108033003400080a90d860a8c89487fb109243e402f800d0152000414a8177046500360068013802606c2006c02100ce003404c8097001e43cc0d5806d004a017a006c0310002003400e80c1001e019c87981ab012e01b401c801b0f0600ec3f3802b007e03f402b87c703f204ac0b8815f003100ee0338fef0132017c46f91df02fa4b8c09540398532000200ec0c1003a00c604c805e803b003c03390f3015200040d5801d00350096033803523d604ac0ac80a101fa477c07f87f500c2203c070838100610036010801100ce003c006807315fe02640a6402186a2000200ec6bf10b9004e009802d0001004e00181b3003a004c000800d0152017c360832b00b9007612f81ab0026000402f92f70fea203c024812b02e2434406082250bd1004e0008013005e4a3c24081aa8027003404c805d02d605a40008235005d000601c81b500ce00340f9800100e6007401080410ca649dc038909d261e004c04e827f053651541648347004a056c0eb803d0b22011c01d823d22e6490c049905d02920a4c10c80db21b900963298071002609fc039800d28aa0b241a38a2305364c3c04e8025213a49dc001824b0b22011c8b9931f248649f40c7809320ba05f489d821900f219cc11087f7016a1fac06680c52525011e2c8865300e2004c93b8075249e4d32020c041003a003402381d7007a03749068293007600a411e81e3032e0c540fe92df104d011e0208021003a01cc1138047018603ac01d822c808f010404a8293008e08f48948a650fea1b3441b91ef1df9011e11580f28083011c00e800d03fe39e407181e300820502023c01d035a020c00e8021001a011c02d81210216078c0208112808f06040d6800d000201cc0aa805b00ca01a402c809f02b646ac04e402180a205c40bc817702a200740068001008e016c0328121040e04a40858059009e1904010805301e9019602d800d030201a402c80a1032d016e039800d058a037410b80eb024e0a4c06a404780a205c40bc8177003a0034039805b032e05d409482a305260f3c0c081a70952011a02dc1f302f2016c93b865300a205c40bb8151003a00340008073062a01ac09082070412042c14983cf00ca04bc0a1806f021901ae18a802b03e605e402d805102e205dc00e80730302019403583df09622a7a035c1d30002075493b800d00e612a40d1916d00de077c89f8f1e80cb0a4c1e78a9125822c3a02dd183283a4252028c17102f205dc0a8801d001a000403981ff18b205fc0fa81371cf2386c18a82a30526028451881c300de083c01f870b01c6194c258812e803b026402f800d02d648340d5800300e607cc125800d003a01943fa8061106e12dc028401d800601cc0f9824b012e05c418a801d009f016c3fa8061106e12dc027405b822a0a9425b90071076044410d8813006100760b8920d001a01cc0c2801d03de016c84a931923062b1414287010df605b41be814715422a441ce8a9e80cb01c484e801300ca45b414d82f300f245fc2164065800601cc0f9824b012e041c08a82a500b247fc8039229030203d202dd20d15fe026404b878b0f12147429185250326016c38b8349066e048c137405b80d61184248844c80a3057c18a8aff241a026404b81f300e242740098051020e089415491730ca645b40f682f325f61e9417582ef263229a43998a6b14c21a041e98a67192203c41188a970b3e1c5c052811c80a30144027c0f30172049a01cc0c1036a0034001800100e600d4868815100ca061c0e6804f007248348f5805b02de081c73e80a100d203ea032c06500cf000c0d94065a1a2054401a807302ee47ac0328053013a03e4095800d02d6017c0c091df0fea203c41b804d06e60a940d04065806a47ac90690d102ee00340398077012e03b403281ff1cf2038c70d824907ce20f40e187fb24064574033406580ee00d48f5812b006a48340068073012e03b403d817500ca067a03dc035241a0034039809701da47ac868815101420134034c18100e6003416283730262204c3fc807b03ae0f3c14e806880f701cc0594077806a47ac90690d102ee0544039809d0196064408880a1030203e4006814b022203cc10d82a51f9901d6387865b229901a614481a6808708f40c6401994b6507452740038006026400c805f008601a404b80028087000402181a880d306ac036846b03610066126803300060004330809700e23f6c0a8806900f600ec03e807701f6049c00c818101ce0e44247856903760e0c03a407d800204dc70d80e300320dcc0a1848e80ef00ec05482a500ee1fd440793f9025501ee05480010196032408880f30436060400c82a5011e001c247407582561984054800100ea04dc0718019054a04e40e14075807606042478373009901a60018fdb030a07a406080030066025c7ed807102a206140ef806900ea060c095802900761984166800100e606041c8807b091e41e4043882706de0c041b880a31a720bcc17792fb0b5208041018241048608e41c08a951656068c0f88019118204cc3ed4075800600cc04b8fdb00e205440348661000201d400c81a880eb050c03a8fef00f6237c08840759036021c0e2881b0ad206ec1c1806d0076122409540698cc202a400081370196)) (q (ReplayFast.packedGroup 5 0x37c148801708960054000801b07be1e0c2d08b2e8013001c06090bd002d001e00f80070356067400380170a2600241268089001d0026149800900be058c026818b03c6002c0da86290101002e026812b00be00540b58021272500260038fdb0355001e02f8001002e118c003808900d9001e18a815f00560a4c11e80fd000e02fc0fe879300121fb402b400180be00640368001001a06ac01380fd002201740128023018208f418a800703fa0024005805710025042003c0fd105a20bc3c987ef2822001c1024023804a006403680fd036201741e780b70256057c0138035005201340168661003a47ac0d98569037e207440f8061106e1fac13980090016077c011402d8032017403680fd03620f3c05b812b005200940af81b5025a10fc0d9810126ca15843bf82bf037e027c40e882311620184424866d01c20b9c2d4830f00c500a601a81a5002e03948f581d0804b01740d28017052e088c14981b501ca0302006c02d00be00040088fdb00ba02c400c801701be06d40b5804b241a003a000c01f001a004402e8001004a005c224850b00ba0a5c11181930369000600881ab00be006403680fd00ba00041e783df1405007e008805c801b007c00b4001802e00940cc850b25fe0094006800102e20d52006c00d002e004402e801fa43a0092008c08d002d003600b80130032049400b800d09264a0c7eb922d0049003602a806d048a0b340d58027002e00440ec8427279e05ac06f801f009a0a2c24f8abe800300a400b8449036a00640f080df02d60b340d28aff004a05c4285921d0002064c21c8a47001a509c97a804d0446193c07484df043e41ac14f8b0520be3f743234029879e017a012c02500be04ac166801900da005c0178029006206d412692fd052e06cc0bc81ab01fa00cc060813b024a1bbc5034033879e08f405c82e71092201a018c0170a9605ec058800e805f0b3402f83cf0446062c00b8449015e0f7c58d402582560084012402981be0a5c00a805f079e0b3437e8044804b017c1e7801900da4344060823d05260b9c4218061017248640d5402180361b5c36680df02d5007606f816b036a0a6c14f82588003000401b40198112005e00081ae801f003c009c08d00b9003e00081ab00da005401b80ab018208f402f82cd00522bfc0d286531fb60f3c2d2812b0526003c42182e700861aec14d867905024854a4294631579003e329882910b6003c8b6828103be0dbc1008195074d003e414880f056600cc32982b700fe0214087809103be07bc10081fd0b520c3c84a8a0d09de4432006c50b0332112400a855f0786053c00b932d03c21e92001c06d0362) (q (ReplayFast.packedGroup 2 0x39400e804d00420b3401293952726210c09588371fb63fec0d5800501fa054a001c05f000e030400b808d00ba0f3c01a800108c62bfc906807123d602240d581510a42146c095800300da03f401392f108921a4c017880321c619740f4881f042a06dc056817d213500260048017011a017c02e83cf009a) (ReplayFast.packedGroup 1 0x5c04580170026001c06080090006017c000846303660064036816302d6069400b824d0cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32998 : (runProg 6 (evenMask 217) (s32998,get4 s32998 0) p32998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h86 h94 h98 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s32998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R Z4953 u86 86),Z906,Z906⟩,⟨Z1817,Z5785,Z1817,Z1817⟩,⟨Z2654,(R Z7268 u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u72 Z334 72),Z3708,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1092 u69 69) u86 86),Z5156,(R (R Z1092 u69 69) u86 86),(R (R Z1092 u69 69) u86 86)⟩,⟨(R Z2168 u98 98),(R (R Z6550 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2811,(R (R Z7444 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z579,Z4168,Z579,Z579⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5412,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),Z6814,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2931 121),Z7600,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4516,Z726,Z726⟩,⟨(R u30 Z1501 30),Z5612,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2451,(R Z7099 u104 104),Z2451,Z2451⟩,⟨Z3172,(R (R Z7756 u34 34) u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z951 27),Z5012,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1864,Z5854,Z1864,Z1864⟩,⟨Z2674,Z7303,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z411 1),Z3775,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1156,Z5245,Z1156,Z1156⟩,⟨Z2220,(R Z6612 u104 104),Z2220,Z2220⟩,⟨Z2842,(R Z7466 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z611,Z4280,Z611,Z611⟩,⟨(R Z1354 u94 94),(R Z5450 u86 86),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2368,(R (R (R Z6847 u34 34) u98 98) u128 128),Z2368,Z2368⟩,⟨(R u57 Z2950 57),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4584,Z771,Z771⟩,⟨(R u30 Z1518 30),Z5665,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 Z2523 121),(R Z7137 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,Z7776,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5076,Z1003,Z1003⟩,⟨(R u101 Z1995 101),(R (R Z6194 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2693,(R (R Z7358 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z484,Z3828,Z484,Z484⟩,⟨Z1195,(R Z5320 u86 86),Z1195,Z1195⟩,⟨Z2237,Z6746,Z2237,Z2237⟩,⟨Z2862,Z7506,Z2862,Z2862⟩⟩,⟨⟨Z651,(R Z4352 u86 86),Z651,Z651⟩,⟨(R u91 Z1388 91),(R Z5488 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2409,Z6879,Z2409,Z2409⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7664 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4664,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1591 91),Z5722,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,Z7185,Z2580,Z2580⟩,⟨Z3275,(R Z7809 u104 104),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3614,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1035,Z5116,Z1035,Z1035⟩,⟨Z2112,(R (R Z6362 u34 34) u98 98),Z2112,Z2112⟩,⟨Z2753,Z7384,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z4052,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1224 u8 8),Z5376,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2259,Z6775,Z2259,Z2259⟩,⟨Z2879,(R Z7541 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z684,Z4448,Z684,Z684⟩,⟨(R u91 Z1425 91),Z5539,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,Z7069,Z2435,Z2435⟩,⟨Z3098,(R (R (R Z7740 u34 34) u98 98) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z833 1),Z4728,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1657 u128 128),Z5765,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2630,Z7235,Z2630,Z2630⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z918,Z4969,Z918,Z918⟩,⟨Z1825,Z5793,Z1825,Z1825⟩,⟨Z2658,Z7275,Z2658,Z2658⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3718,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u30 Z1097 30),Z5187,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2193,(R (R Z6556 u34 34) u98 98),Z2193,Z2193⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7448 u34 34) u98 98),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z589,Z4188,Z589,Z589⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5424 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6823,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2935 121),(R Z7606 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z739,Z4532,Z739,Z739⟩,⟨(R u30 Z1505 30),Z5634,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2455,Z7109,Z2455,Z2455⟩,⟨Z3192,(R (R Z7760 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z5018,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1869 u104 104),Z5870,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2678,(R Z7312 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z441 65),Z3782,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1176,Z5261,Z1176,Z1176⟩,⟨Z2224,(R Z6700 u128 128),Z2224,Z2224⟩,⟨Z2849,Z7474,Z2849,Z2849⟩⟩,⟨⟨Z615,Z4296,Z615,Z615⟩,⟨(R Z1358 u94 94),(R Z5457 u86 86),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2377 u102 102),(R Z6856 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2956 57),(R (R Z7648 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z775,Z4604,Z775,Z775⟩,⟨(R u30 Z1526 30),Z5673,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2541,(R Z7147 u104 104),Z2541,Z2541⟩,⟨(R Z3262 u128 128),Z7785,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1014,Z5083,Z1014,Z1014⟩,⟨(R u101 Z1999 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2698,(R Z7362 u104 104),Z2698,Z2698⟩⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,⟨Z1199,Z5333,Z1199,Z1199⟩,⟨Z2242,(R (R Z6754 u34 34) u98 98),Z2242,Z2242⟩,⟨Z2866,(R (R Z7522 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R Z666 u69 69),(R Z4368 u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),(R Z5493 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2416,Z7044,Z2416,Z2416⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7670,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4680,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1598 91),Z5735,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),Z7199,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3279,Z7818,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3644,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1040,Z5123,Z1040,Z1040⟩,⟨(R Z2138 u34 34),(R Z6418 u104 104),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2771,Z7392,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z548 91),Z4088,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,Z5380,Z1232,Z1232⟩,⟨Z2265,Z6793,Z2265,Z2265⟩,⟨Z2892,Z7569,Z2892,Z2892⟩⟩,⟨⟨(R u70 Z699 70),Z4464,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1429 91),Z5559,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,Z7077,Z2439,Z2439⟩,⟨(R Z3103 u128 128),(R (R (R Z7744 u34 34) u98 98) u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z862 65),Z4907,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5771,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,(R (R Z7251 u34 34) u98 98),Z2641,Z2641⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u86 86),Z4988,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1835,Z5820,Z1835,Z1835⟩,⟨Z2662,(R Z7286 u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z385 72),Z3750,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u30 Z1104 30),(R Z5209 u86 86),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2198,(R (R (R Z6568 u34 34) u98 98) u128 128),Z2198,Z2198⟩,⟨Z2833,(R (R (R Z7452 u34 34) u98 98) u128 128),Z2833,Z2833⟩⟩,⟨⟨Z598,Z4244,Z598,Z598⟩,⟨(R u30 Z1318 30),(R Z5433 u86 86),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2325,(R (R Z6839 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 Z2940 121),Z7612,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z755,Z4548,Z755,Z755⟩,⟨(R u30 Z1509 30),Z5640,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2474,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2474,Z2474⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7764 u34 34) u98 98),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z5026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z5992 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2684,Z7330,Z2684,Z2684⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z2229,Z6735,Z2229,Z2229⟩,⟨Z2854,Z7489,Z2854,Z2854⟩⟩,⟨⟨(R Z639 u5 5),Z4312,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),(R Z5463 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z6861 u104 104),Z2382,Z2382⟩,⟨(R u121 Z2976 121),(R Z7652 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨(R u27 Z1560 27),Z5699,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2563,Z7155,Z2563,Z2563⟩,⟨Z3267,(R Z7797 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨Z1022,(R Z5090 u86 86),Z1022,Z1022⟩,⟨(R (R Z2036 u8 8) u39 39),Z6286,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u101 Z2734 101),(R Z7370 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z506,Z3863,Z506,Z506⟩,⟨Z1203,Z5356,Z1203,Z1203⟩,⟨Z2251,Z6761,Z2251,Z2251⟩,⟨Z2870,(R (R Z7526 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z5506 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,Z7055,Z2421,Z2421⟩,⟨Z3063,Z7683,Z3063,Z3063⟩⟩,⟨⟨(R u72 Z818 72),Z4696,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u30 Z1621 30),Z5747,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2594,(R (R Z7217 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3283,(R Z7832 u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),Z3651,(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102)⟩,⟨(R Z1063 u5 5),Z5138,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2144,(R Z6462 u104 104),Z2144,Z2144⟩,⟨Z2784,(R Z7403 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1236,Z5399,Z1236,Z1236⟩,⟨Z2269,Z6800,Z2269,Z2269⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7590 u34 34) u98 98),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u70 Z706 70),Z4484,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u30 Z1450 30),Z5599,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2443,Z7083,Z2443,Z2443⟩,⟨(R u121 Z3138 121),(R (R Z7748 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z878,Z4914,Z878,Z878⟩,⟨(R (R Z1788 u33 33) u39 39),Z5775,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2646,(R (R Z7255 u34 34) u98 98),Z2646,Z2646⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z934 u86 86),Z5002,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1839 u34 34),Z5850,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2666,(R Z7292 u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z3755,(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨(R u30 Z1113 30),(R Z5215 u86 86),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2207,Z6596,Z2207,Z2207⟩,⟨Z2838,(R Z7461 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z606,Z4264,Z606,Z606⟩,⟨Z1347,(R Z5441 u86 86),Z1347,Z1347⟩,⟨Z2359,(R (R Z6843 u34 34) u98 98),Z2359,Z2359⟩,⟨Z2946,(R Z7626 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨(R u30 Z1513 30),Z5656,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7133 u34 34) u98 98),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3213,(R (R (R Z7768 u34 34) u98 98) u128 128),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z992,Z5039,Z992,Z992⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6130 u34 34) u98 98),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2688,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2688,Z2688⟩⟩,⟨⟨Z478,Z3822,Z478,Z478⟩,⟨Z1189,(R Z5314 u86 86),Z1189,Z1189⟩,⟨Z2233,Z6741,Z2233,Z2233⟩,⟨Z2858,(R Z7500 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4328 u86 86),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1383 91),(R Z5470 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,⟨(R u121 Z2980 121),(R Z7660 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4644,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z5713,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,Z7175,Z2568,Z2568⟩,⟨Z3271,(R Z7801 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3598,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1029,(R Z5098 u86 86),Z1029,Z1029⟩,⟨(R u121 Z2100 121),(R Z6318 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2742 101),(R Z7375 u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨Z1214,Z5366,Z1214,Z1214⟩,⟨Z2255,Z6767,Z2255,Z2255⟩,⟨Z2875,(R (R (R Z7530 u34 34) u98 98) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u30 Z677 30),Z4428,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1421 91),Z5532,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2431,Z7061,Z2431,Z2431⟩,⟨Z3076,(R (R Z7736 u34 34) u98 98),Z3076,Z3076⟩⟩,⟨⟨Z822,Z4712,Z822,Z822⟩,⟨(R Z1653 u94 94),Z5751,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2618,(R Z7226 u128 128),Z2618,Z2618⟩,Z3317⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3691,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5144,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2159,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2159,Z2159⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7424 u34 34) u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z567,Z4148,Z567,Z567⟩,⟨(R u72 Z1246 72),Z5404,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2273,(R (R Z6808 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u57 Z2918 57),(R (R Z7594 u34 34) u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u70 Z715 70),Z4500,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1494 u94 94),Z5605,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2447,Z7088,Z2447,Z2447⟩,⟨(R u121 Z3149 121),(R (R Z7752 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z898,(R Z4937 u86 86),Z898,Z898⟩,⟨Z1812,Z5780,Z1812,Z1812⟩,⟨Z2650,Z7261,Z2650,Z2650⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R Z4955 u86 86),Z908,Z908⟩,⟨Z1818,Z5787,Z1818,Z1818⟩,⟨Z2655,(R Z7269 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u72 Z335 72),Z3712,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1093 u69 69) u86 86),Z5181,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z2169 u98 98),(R (R Z6552 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2813,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2813,Z2813⟩⟩,⟨⟨Z580,Z4176,Z580,Z580⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5419 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),Z6815,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2932 121),Z7601,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z727,Z4520,Z727,Z727⟩,⟨(R u30 Z1502 30),Z5613,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2452,Z7100,Z2452,Z2452⟩,⟨(R u30 Z3173 30),(R (R Z7757 u34 34) u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3473,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z954 27),Z5013,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5857,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2675,Z7308,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z417 1),Z3776,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,Z5247,Z1158,Z1158⟩,⟨Z2221,(R (R Z6628 u104 104) u128 128),Z2221,Z2221⟩,⟨Z2843,(R (R Z7467 u104 104) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z612,Z4284,Z612,Z612⟩,⟨(R Z1355 u94 94),(R Z5451 u86 86),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2371,(R Z6848 u104 104),Z2371,Z2371⟩,⟨(R u57 Z2951 57),(R (R Z7645 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z772,Z4588,Z772,Z772⟩,⟨(R u30 Z1520 30),Z5667,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 Z2525 121),Z7141,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3258 u128 128),(R Z7781 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z5077,Z1005,Z1005⟩,⟨(R u101 Z1996 101),(R Z6202 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2694,(R (R Z7359 u34 34) u98 98),Z2694,Z2694⟩⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,⟨Z1196,(R Z5323 u86 86),Z1196,Z1196⟩,⟨Z2239,(R Z6747 u128 128),Z2239,Z2239⟩,⟨Z2863,Z7507,Z2863,Z2863⟩⟩,⟨⟨Z654,(R Z4356 u86 86),Z654,Z654⟩,⟨(R u91 Z1389 91),(R Z5489 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,(R Z6882 u128 128),Z2411,Z2411⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7665 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z811 72),Z4668,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),Z5725,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2582,Z7186,Z2582,Z2582⟩,⟨Z3276,(R (R Z7811 u104 104) u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3619,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1036,Z5120,Z1036,Z1036⟩,⟨Z2117,(R (R Z6364 u34 34) u98 98),Z2117,Z2117⟩,⟨Z2764,Z7388,Z2764,Z2764⟩⟩,⟨⟨(R u27 Z531 27),Z4060,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1225 u8 8),Z5377,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2260,Z6779,Z2260,Z2260⟩,⟨Z2885,(R (R Z7545 u104 104) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u30 Z687 30),Z4452,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1426 91),Z5544,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2436,(R (R Z7072 u34 34) u98 98),Z2436,Z2436⟩,⟨(R Z3099 u128 128),(R (R (R Z7741 u34 34) u98 98) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z836 1),Z4732,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5767,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,(R (R Z7248 u34 34) u98 98),Z2632,Z2632⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z4972,Z924,Z924⟩,⟨Z1826,Z5798,Z1826,Z1826⟩,⟨Z2659,Z7281,Z2659,Z2659⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z3724,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1099,Z5189,Z1099,Z1099⟩,⟨Z2194,(R (R Z6558 u34 34) u98 98),Z2194,Z2194⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z7449 u34 34) u98 98),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z592,Z4192,Z592,Z592⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5427 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6824,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2936 121),(R Z7607 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z749,Z4536,Z749,Z749⟩,⟨(R u30 Z1506 30),Z5635,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2462,(R Z7110 u104 104),Z2462,Z2462⟩,⟨Z3201,(R (R Z7761 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z5020,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5871,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2680,(R (R Z7322 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z443 65),Z3784,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1178,Z5264,Z1178,Z1178⟩,⟨Z2226,(R Z6712 u128 128),Z2226,Z2226⟩,⟨Z2850,Z7475,Z2850,Z2850⟩⟩,⟨⟨Z616,Z4300,Z616,Z616⟩,⟨(R u27 Z1364 27),(R Z5460 u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2379 u102 102),(R Z6858 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2973 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z776,Z4608,Z776,Z776⟩,⟨(R u27 Z1554 27),Z5688,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,(R Z7148 u104 104),Z2554,Z2554⟩,⟨Z3263,Z7787,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,Z5084,Z1016,Z1016⟩,⟨(R u101 Z2000 101),(R Z6262 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2699,Z7365,Z2699,Z2699⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨Z1200,Z5342,Z1200,Z1200⟩,⟨Z2243,(R Z6756 u104 104),Z2243,Z2243⟩,⟨Z2867,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z668 u69 69),Z4380,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),(R Z5500 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2417,(R Z7045 u104 104),Z2417,Z2417⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7673,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z815,Z4684,Z815,Z815⟩,⟨Z1603,Z5736,Z1603,Z1603⟩,⟨(R Z2591 u98 98),(R (R Z7205 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3280,(R Z7822 u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3645,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1041,Z5126,Z1041,Z1041⟩,⟨(R Z2139 u34 34),(R Z6420 u104 104),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u38 Z2772 38),Z7393,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u91 Z550 91),Z4104,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1233 72),Z5381,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2266,Z6794,Z2266,Z2266⟩,⟨Z2898,(R Z7570 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z701,Z4468,Z701,Z701⟩,⟨(R u91 Z1430 91),Z5587,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2440,Z7078,Z2440,Z2440⟩,⟨(R u121 Z3132 121),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4908,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨Z2642,(R (R Z7252 u34 34) u98 98),Z2642,Z2642⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u86 86),Z4991,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1836,Z5845,Z1836,Z1836⟩,⟨Z2663,Z7288,Z2663,Z2663⟩⟩,⟨⟨(R u72 Z387 72),Z3752,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u30 Z1106 30),(R Z5210 u86 86),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2201,(R Z6570 u104 104),Z2201,Z2201⟩,⟨Z2834,(R Z7453 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z600,Z4248,Z600,Z600⟩,⟨(R u30 Z1319 30),(R Z5436 u86 86),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2329,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2329,Z2329⟩,⟨(R u121 Z2942 121),(R Z7617 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨(R u30 Z1510 30),Z5642,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7130 u34 34) u98 98),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7765 u34 34) u98 98) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z982 91),Z5029,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R Z5998 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2685,(R (R Z7333 u34 34) u98 98),Z2685,Z2685⟩⟩,⟨⟨Z462,Z3817,Z462,Z462⟩,⟨Z1186,Z5294,Z1186,Z1186⟩,⟨Z2230,(R (R Z6738 u34 34) u98 98),Z2230,Z2230⟩,⟨Z2855,(R (R Z7491 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4316 u86 86),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1380 91),(R Z5466 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,(R (R Z6862 u104 104) u128 128),Z2388,Z2388⟩,⟨(R u121 Z2977 121),Z7654,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z787,Z4624,Z787,Z787⟩,⟨(R u27 Z1565 27),Z5702,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u34 34),Z7159,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3268,(R Z7798 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1026,(R Z5091 u86 86),Z1026,Z1026⟩,⟨(R u57 Z2067 57),Z6288,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2736 101),(R Z7371 u104 104),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z507,Z3864,Z507,Z507⟩,⟨Z1206,Z5359,Z1206,Z1206⟩,⟨Z2252,Z6762,Z2252,Z2252⟩,⟨Z2872,(R (R Z7527 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z672,Z4416,Z672,Z672⟩,⟨(R u27 Z1401 27),(R Z5507 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R Z7058 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3069,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3069,Z3069⟩⟩,⟨⟨Z819,Z4700,Z819,Z819⟩,⟨(R u30 Z1622 30),Z5748,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2600,(R Z7219 u104 104),Z2600,Z2600⟩,⟨Z3284,(R Z7836 u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z300,Z3656,Z300,Z300⟩,⟨(R (R Z1065 u5 5) u53 53),Z5139,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2147,(R Z6464 u104 104),Z2147,Z2147⟩,⟨Z2790,(R (R Z7413 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1237 72),Z5401,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2270,Z6801,Z2270,Z2270⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7591 u34 34) u98 98),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u70 Z708 70),Z4488,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u30 Z1455 30),Z5600,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2444,(R (R Z7085 u34 34) u98 98),Z2444,Z2444⟩,⟨(R u121 Z3142 121),(R (R Z7749 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z883,Z4915,Z883,Z883⟩,⟨Z1800,Z5776,Z1800,Z1800⟩,⟨Z2647,(R (R (R Z7256 u34 34) u98 98) u128 128),Z2647,Z2647⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z935 u86 86),Z5003,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1852,Z5851,Z1852,Z1852⟩,⟨Z2667,(R (R Z7297 u34 34) u98 98),Z2667,Z2667⟩⟩,⟨⟨(R u72 Z396 72),Z3756,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1148,(R Z5221 u86 86),Z1148,Z1148⟩,⟨Z2214,(R Z6600 u128 128),Z2214,Z2214⟩,⟨Z2839,(R Z7462 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z607,Z4268,Z607,Z607⟩,⟨Z1348,(R Z5443 u86 86),Z1348,Z1348⟩,⟨Z2362,(R (R Z6844 u34 34) u98 98),Z2362,Z2362⟩,⟨(R u57 Z2947 57),(R Z7629 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z766,Z4572,Z766,Z766⟩,⟨(R u30 Z1514 30),Z5660,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2487 u104 104) u128 128),(R (R Z7134 u34 34) u98 98),(R (R Z2487 u104 104) u128 128),(R (R Z2487 u104 104) u128 128)⟩,⟨Z3219,(R Z7769 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z5053,Z995,Z995⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z6132 u34 34) u98 98),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2690,(R (R Z7355 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,⟨Z1190,(R Z5315 u86 86),Z1190,Z1190⟩,⟨Z2234,Z6743,Z2234,Z2234⟩,⟨Z2859,(R (R Z7502 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z647,(R Z4332 u86 86),Z647,Z647⟩,⟨(R u91 Z1384 91),(R Z5472 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6876,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z2981 121),(R Z7661 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4652,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z5714,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2571,Z7176,Z2571,Z2571⟩,⟨Z3272,(R (R Z7802 u104 104) u128 128),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3599,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1030,(R Z5100 u86 86),Z1030,Z1030⟩,⟨(R u121 Z2102 121),(R Z6320 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2745 101),(R (R Z7376 u104 104) u128 128),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z511,Z3881,Z511,Z511⟩,⟨Z1216,Z5372,Z1216,Z1216⟩,⟨Z2256,(R (R Z6769 u34 34) u98 98),Z2256,Z2256⟩,⟨Z2876,(R Z7531 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z678,Z4432,Z678,Z678⟩,⟨(R u91 Z1422 91),Z5533,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,Z7064,Z2432,Z2432⟩,⟨Z3077,(R (R Z7737 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨(R u72 Z823 72),Z4716,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5752,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2621,(R (R Z7228 u34 34) u98 98),Z2621,Z2621⟩,Z3319⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3692,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1083,Z5145,Z1083,Z1083⟩,⟨(R Z2164 u98 98),(R (R (R Z6540 u34 34) u98 98) u104 104),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7426 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z570,Z4156,Z570,Z570⟩,⟨(R u72 Z1247 72),Z5405,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2274,Z6809,Z2274,Z2274⟩,⟨(R u57 Z2926 57),(R (R Z7595 u34 34) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4504,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1495 u94 94),Z5606,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2448,Z7090,Z2448,Z2448⟩,⟨(R u121 Z3150 121),(R (R (R Z7753 u34 34) u98 98) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z901,Z4942,Z901,Z901⟩,⟨Z1813,Z5782,Z1813,Z1813⟩,⟨Z2651,Z7262,Z2651,Z2651⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z4956 u86 86),Z909,Z909⟩,⟨Z1823,Z5788,Z1823,Z1823⟩,⟨Z2656,(R Z7270 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z336 72),Z3713,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1094 u69 69),Z5183,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2170,(R (R Z6554 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2815,(R (R Z7446 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z583,Z4180,Z583,Z583⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5420 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),(R (R Z6819 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2933 121),(R Z7604 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,Z4524,Z728,Z728⟩,⟨(R u30 Z1503 30),Z5616,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2453,Z7102,Z2453,Z2453⟩,⟨(R u30 Z3174 30),(R (R (R Z7758 u34 34) u98 98) u128 128),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨Z35,Z3475,Z35,Z35⟩,⟨(R u91 Z964 91),Z5014,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5863,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2676,(R (R Z7310 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z434 65),Z3778,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1164,Z5248,Z1164,Z1164⟩,⟨Z2222,Z6641,Z2222,Z2222⟩,⟨Z2845,Z7468,Z2845,Z2845⟩⟩,⟨⟨Z613,Z4288,Z613,Z613⟩,⟨(R Z1356 u94 94),(R Z5452 u86 86),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2374,Z6849,Z2374,Z2374⟩,⟨(R u57 Z2952 57),(R (R Z7646 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4592,Z773,Z773⟩,⟨(R u30 Z1521 30),Z5668,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2529 121),(R Z7144 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3259 u128 128),Z7782,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,Z5078,Z1008,Z1008⟩,⟨(R u101 Z1997 101),(R Z6204 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2695,(R (R Z7360 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,⟨Z1197,(R Z5324 u86 86),Z1197,Z1197⟩,⟨Z2240,Z6751,Z2240,Z2240⟩,⟨Z2864,Z7509,Z2864,Z2864⟩⟩,⟨⟨Z660,(R Z4360 u86 86),Z660,Z660⟩,⟨(R u91 Z1390 91),(R Z5490 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,Z7038,Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7667,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u72 Z812 72),Z4672,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1596 91),Z5732,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R (R Z7192 u34 34) u98 98),Z2585,Z2585⟩,⟨Z3277,(R (R Z7814 u104 104) u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3620,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1037,Z5121,Z1037,Z1037⟩,⟨Z2124,(R Z6372 u104 104),Z2124,Z2124⟩,⟨Z2766,Z7389,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z541 91),(R Z4064 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1226 u8 8),Z5378,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2261,(R (R Z6783 u34 34) u98 98),Z2261,Z2261⟩,⟨Z2886,(R Z7566 u128 128),Z2886,Z2886⟩⟩,⟨⟨(R u30 Z690 30),Z4456,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1427 91),Z5550,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,(R Z7074 u104 104),Z2437,Z2437⟩,⟨(R Z3100 u128 128),(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z840 1),Z4905,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5769,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2636,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2636,Z2636⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3441,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z925,Z4980,Z925,Z925⟩,⟨Z1827,Z5799,Z1827,Z1827⟩,⟨Z2660,Z7284,Z2660,Z2660⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3727,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u30 Z1100 30),(R Z5193 u86 86),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2195,(R (R Z6560 u34 34) u98 98),Z2195,Z2195⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7450 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z593,(R Z4196 u86 86),Z593,Z593⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5431 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z6826,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2937 121),(R Z7608 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z751,Z4540,Z751,Z751⟩,⟨(R u30 Z1507 30),Z5636,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2465,Z7115,Z2465,Z2465⟩,⟨(R Z3205 u128 128),(R (R (R Z7762 u34 34) u98 98) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3493,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z977 91),Z5021,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z5872,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2682,Z7323,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z450 65),Z3789,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1181,Z5270,Z1181,Z1181⟩,⟨Z2227,Z6731,Z2227,Z2227⟩,⟨Z2852,(R Z7478 u128 128),Z2852,Z2852⟩⟩,⟨⟨Z617,Z4304,Z617,Z617⟩,⟨(R u27 Z1377 27),(R Z5461 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),(R Z6859 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2974 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4612,Z777,Z777⟩,⟨(R u27 Z1558 27),Z5689,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2556,(R (R Z7151 u104 104) u128 128),Z2556,Z2556⟩,⟨Z3265,(R Z7790 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1018,Z5085,Z1018,Z1018⟩,⟨(R Z2009 u104 104),(R Z6264 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u101 Z2729 101),Z7366,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨Z1201,Z5352,Z1201,Z1201⟩,⟨Z2248,Z6758,Z2248,Z2248⟩,⟨Z2868,(R (R Z7524 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R Z669 u69 69),Z4396,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5503 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,Z7048,Z2418,Z2418⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7674,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z816,Z4688,Z816,Z816⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨(R Z2592 u98 98),(R Z7207 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3281,(R Z7826 u128 128),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z191,Z3647,Z191,Z191⟩,⟨Z1042,Z5127,Z1042,Z1042⟩,⟨(R Z2141 u34 34),(R (R Z6454 u34 34) u98 98),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R Z2775 u53 53),(R Z7397 u128 128),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5386,Z1234,Z1234⟩,⟨Z2267,(R (R Z6796 u34 34) u98 98),Z2267,Z2267⟩,⟨(R Z2908 u104 104),(R (R Z7588 u34 34) u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u70 Z702 70),Z4472,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1446,Z5594,Z1446,Z1446⟩,⟨Z2441,Z7080,Z2441,Z2441⟩,⟨(R u121 Z3136 121),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4910,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1773,Z5773,Z1773,Z1773⟩,⟨Z2644,(R (R Z7253 u34 34) u98 98),Z2644,Z2644⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u86 86),Z4992,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1837,Z5847,Z1837,Z1837⟩,⟨Z2664,Z7290,Z2664,Z2664⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z3753,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1108,(R Z5211 u86 86),Z1108,Z1108⟩,⟨Z2203,(R Z6572 u104 104),Z2203,Z2203⟩,⟨Z2836,Z7454,Z2836,Z2836⟩⟩,⟨⟨Z604,(R Z4256 u86 86),Z604,Z604⟩,⟨(R u30 Z1324 30),(R Z5439 u86 86),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2352 u45 45),(R (R Z6841 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z2944 121),(R Z7622 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z760,Z4556,Z760,Z760⟩,⟨(R u30 Z1511 30),Z5649,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2483 u104 104),(R (R Z7131 u34 34) u98 98),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7766 u34 34) u98 98),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z985,Z5033,Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z6000 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2686,(R Z7335 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z471,Z3818,Z471,Z471⟩,⟨Z1187,Z5309,Z1187,Z1187⟩,⟨Z2231,Z6739,Z2231,Z2231⟩,⟨Z2856,Z7492,Z2856,Z2856⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4320 u86 86),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1381 91),(R Z5468 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,Z6866,Z2389,Z2389⟩,⟨(R u121 Z2978 121),Z7655,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z796,Z4632,Z796,Z796⟩,⟨(R u27 Z1572 27),Z5710,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2565 u34 34),(R Z7166 u128 128),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3269,(R Z7799 u104 104),Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z161,Z3577,Z161,Z161⟩,⟨Z1027,(R Z5092 u86 86),Z1027,Z1027⟩,⟨(R u121 Z2093 121),(R (R Z6310 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2738 101),(R Z7372 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨Z1210,Z5360,Z1210,Z1210⟩,⟨Z2253,Z6765,Z2253,Z2253⟩,⟨Z2873,(R (R Z7528 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u30 Z674 30),Z4420,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1403 27),(R Z5508 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,Z7059,Z2429,Z2429⟩,⟨Z3070,(R (R Z7734 u34 34) u98 98),Z3070,Z3070⟩⟩,⟨⟨(R u72 Z820 72),Z4704,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1626,Z5749,Z1626,Z1626⟩,⟨Z2615,Z7223,Z2615,Z2615⟩,⟨Z3288,(R Z7848 u128 128),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3689,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5141,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2155,(R (R Z6534 u34 34) u98 98),Z2155,Z2155⟩,⟨(R Z2800 u102 102),Z7414,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,⟨(R u72 Z1244 72),Z5402,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2271,Z6803,Z2271,Z2271⟩,⟨(R u57 Z2916 57),(R (R Z7592 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z710,Z4492,Z710,Z710⟩,⟨Z1487,Z5601,Z1487,Z1487⟩,⟨Z2445,Z7086,Z2445,Z2445⟩,⟨(R u121 Z3143 121),(R (R Z7750 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z894,Z4917,Z894,Z894⟩,⟨Z1801,Z5778,Z1801,Z1801⟩,⟨Z2648,(R Z7257 u104 104),Z2648,Z2648⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z5005,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1853,Z5852,Z1853,Z1853⟩,⟨Z2670,(R Z7299 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3757,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1151,Z5228,Z1151,Z1151⟩,⟨Z2217,(R Z6603 u104 104),Z2217,Z2217⟩,⟨Z2840,(R Z7463 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z609,Z4272,Z609,Z609⟩,⟨Z1349,(R Z5444 u86 86),Z1349,Z1349⟩,⟨Z2365,(R (R Z6845 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u57 Z2948 57),(R Z7632 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4576,Z768,Z768⟩,⟨(R u30 Z1515 30),Z5661,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2490 57),(R (R Z7135 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,(R Z7772 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,Z5066,Z1001,Z1001⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6138 u104 104),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2691,(R (R Z7356 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,⟨Z1193,(R Z5316 u86 86),Z1193,Z1193⟩,⟨Z2235,Z6744,Z2235,Z2235⟩,⟨Z2860,Z7503,Z2860,Z2860⟩⟩,⟨⟨Z648,(R Z4344 u86 86),Z648,Z648⟩,⟨(R u91 Z1385 91),(R Z5481 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6877 u128 128),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z2982 121),(R Z7662 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4656,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z5716,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,(R (R Z7178 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3273,(R Z7803 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z165,Z3604,Z165,Z165⟩,⟨Z1031,Z5103,Z1031,Z1031⟩,⟨(R u121 Z2106 121),Z6326,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2746 101),Z7378,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z512,Z3890,Z512,Z512⟩,⟨Z1219,Z5373,Z1219,Z1219⟩,⟨Z2257,Z6770,Z2257,Z2257⟩,⟨Z2877,Z7534,Z2877,Z2877⟩⟩,⟨⟨(R u30 Z681 30),Z4436,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1423 91),Z5535,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,Z7066,Z2433,Z2433⟩,⟨Z3092,(R (R Z7738 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z826,Z4720,Z826,Z826⟩,⟨(R (R Z1655 u94 94) u128 128),Z5760,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2623,(R Z7230 u104 104),Z2623,Z2623⟩,Z3321⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3694,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1089 u69 69) u86 86),Z5147,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R Z2165 u98 98),(R (R Z6546 u34 34) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7428,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z576,Z4160,Z576,Z576⟩,⟨(R Z1249 u86 86),Z5408,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2275,(R Z6810 u104 104),Z2275,Z2275⟩,⟨(R u57 Z2929 57),(R (R (R Z7596 u34 34) u98 98) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨(R Z1496 u94 94),Z5607,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2449,(R (R Z7097 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3155,(R (R Z7754 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z904,Z4948,Z904,Z904⟩,⟨Z1814,Z5783,Z1814,Z1814⟩,⟨Z2652,(R Z7265 u104 104),Z2652,Z2652⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,(R Z4962 u86 86),Z913,Z913⟩,⟨Z1824,Z5789,Z1824,Z1824⟩,⟨Z2657,(R (R Z7271 u104 104) u128 128),Z2657,Z2657⟩⟩,⟨⟨(R Z352 u69 69),Z3716,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1096,Z5184,Z1096,Z1096⟩,⟨Z2175,(R (R Z6555 u34 34) u98 98),Z2175,Z2175⟩,⟨Z2824,(R (R Z7447 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z588,Z4184,Z588,Z588⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5421 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6821 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2934 121),(R Z7605 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,Z4528,Z733,Z733⟩,⟨(R u30 Z1504 30),Z5633,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2454,(R (R Z7108 u34 34) u98 98),Z2454,Z2454⟩,⟨(R u30 Z3178 30),(R (R Z7759 u34 34) u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z5017,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5869,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2677,Z7311,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z437 65),Z3780,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1175,Z5258,Z1175,Z1175⟩,⟨Z2223,Z6643,Z2223,Z2223⟩,⟨Z2847,Z7469,Z2847,Z2847⟩⟩,⟨⟨Z614,Z4292,Z614,Z614⟩,⟨Z1357,(R Z5454 u86 86),Z1357,Z1357⟩,⟨(R Z2376 u102 102),Z6851,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2954 57),(R (R Z7647 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨(R u30 Z1524 30),Z5671,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2537,(R Z7145 u104 104),Z2537,Z2537⟩,⟨(R Z3260 u128 128),Z7783,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3548,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1011,Z5082,Z1011,Z1011⟩,⟨(R u101 Z1998 101),Z6210,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2697,(R (R (R Z7361 u34 34) u98 98) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨Z1198,(R Z5325 u86 86),Z1198,Z1198⟩,⟨Z2241,Z6752,Z2241,Z2241⟩,⟨Z2865,Z7510,Z2865,Z2865⟩⟩,⟨⟨(R Z665 u69 69),(R Z4364 u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),(R Z5492 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,(R (R Z7043 u34 34) u98 98),Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7669,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z813,Z4676,Z813,Z813⟩,⟨(R u91 Z1597 91),Z5734,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2588 u98 98),(R Z7194 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3278,(R (R Z7817 u104 104) u128 128),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3642,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1038,Z5122,Z1038,Z1038⟩,⟨Z2130,(R (R Z6410 u34 34) u98 98),Z2130,Z2130⟩,⟨(R u38 Z2770 38),(R Z7391 u128 128),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1227 u8 8),Z5379,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2263,(R Z6785 u104 104),Z2263,Z2263⟩,⟨Z2889,(R (R Z7568 u34 34) u98 98),Z2889,Z2889⟩⟩,⟨⟨Z698,Z4460,Z698,Z698⟩,⟨(R u91 Z1428 91),Z5552,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,Z7075,Z2438,Z2438⟩,⟨(R Z3101 u128 128),(R (R (R Z7743 u34 34) u98 98) u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4906 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5770,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,(R (R Z7250 u34 34) u98 98),Z2639,Z2639⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z4981,Z929,Z929⟩,⟨Z1828,Z5819,Z1828,Z1828⟩,⟨Z2661,Z7285,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z384 72),Z3743,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1102,(R Z5208 u86 86),Z1102,Z1102⟩,⟨Z2197,(R (R Z6564 u34 34) u98 98),Z2197,Z2197⟩,⟨(R Z2831 u39 39),(R (R Z7451 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z595,Z4212,Z595,Z595⟩,⟨Z1307,(R Z5432 u86 86),Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6827,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2939 121),(R Z7610 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z754,Z4544,Z754,Z754⟩,⟨(R u30 Z1508 30),Z5637,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2468,(R (R Z7128 u34 34) u98 98),Z2468,Z2468⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7763 u34 34) u98 98),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z979 91),Z5022,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z5990 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2683,(R Z7324 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1183,Z5273,Z1183,Z1183⟩,⟨Z2228,Z6734,Z2228,Z2228⟩,⟨Z2853,(R Z7482 u128 128),Z2853,Z2853⟩⟩,⟨⟨Z630,Z4308,Z630,Z630⟩,⟨(R u91 Z1378 91),(R Z5462 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u102 102),(R Z6860 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2975 121),(R (R (R Z7651 u34 34) u98 98) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z781,Z4616,Z781,Z781⟩,⟨(R u27 Z1559 27),Z5690,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2562 u34 34),Z7153,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3266,(R Z7793 u128 128),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,(R Z5089 u86 86),Z1019,Z1019⟩,⟨Z2028,Z6284,Z2028,Z2028⟩,⟨(R u101 Z2732 101),(R Z7369 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z504,Z3862,Z504,Z504⟩,⟨Z1202,Z5353,Z1202,Z1202⟩,⟨Z2250,Z6760,Z2250,Z2250⟩,⟨Z2869,(R (R Z7525 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R Z670 u69 69),Z4408,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5505 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,Z7050,Z2420,Z2420⟩,⟨Z3052,Z7680,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z817 72),Z4692,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u30 Z1620 30),Z5739,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2593 u98 98),Z7212,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3282,(R Z7829 u128 128),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z3649,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1044,Z5132,Z1044,Z1044⟩,⟨(R Z2143 u34 34),(R (R Z6456 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2781,(R (R Z7401 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z555 91),Z4116,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1235 72),Z5393,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2268,(R Z6798 u104 104),Z2268,Z2268⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7589 u34 34) u98 98) u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z704,Z4476,Z704,Z704⟩,⟨Z1447,Z5596,Z1447,Z1447⟩,⟨Z2442,(R Z7081 u128 128),Z2442,Z2442⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7747 u34 34) u98 98) u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4911,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5774,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2645,(R (R Z7254 u34 34) u98 98),Z2645,Z2645⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4995,Z933,Z933⟩,⟨Z1838,Z5849,Z1838,Z1838⟩,⟨Z2665,(R Z7291 u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3754,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R u30 Z1110 30),(R Z5214 u86 86),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2205,Z6580,Z2205,Z2205⟩,⟨Z2837,(R Z7460 u128 128),Z2837,Z2837⟩⟩,⟨⟨Z605,Z4260,Z605,Z605⟩,⟨Z1331,(R Z5440 u86 86),Z1331,Z1331⟩,⟨Z2358,(R (R Z6842 u34 34) u98 98),Z2358,Z2358⟩,⟨(R u121 Z2945 121),Z7625,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨(R u30 Z1512 30),Z5653,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7132 u34 34) u98 98),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3211,(R (R (R Z7767 u34 34) u98 98) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5038,Z989,Z989⟩,⟨(R u101 Z1901 101),Z6006,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2687,(R (R Z7353 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨Z1188,(R Z5313 u86 86),Z1188,Z1188⟩,⟨Z2232,(R Z6740 u104 104),Z2232,Z2232⟩,⟨Z2857,(R Z7493 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4324 u86 86),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1382 91),(R Z5469 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,(R Z6868 u128 128),Z2392,Z2392⟩,⟨(R u121 Z2979 121),Z7656,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4640,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),Z5712,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2567 u34 34),Z7174,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3270,(R Z7800 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3579,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1028,(R Z5096 u86 86),Z1028,Z1028⟩,⟨(R u121 Z2096 121),(R (R Z6312 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2740 101),(R Z7373 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨Z1212,Z5363,Z1212,Z1212⟩,⟨Z2254,Z6766,Z2254,Z2254⟩,⟨Z2874,(R (R Z7529 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨Z675,Z4424,Z675,Z675⟩,⟨(R u27 Z1404 27),Z5525,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,(R Z7060 u104 104),Z2430,Z2430⟩,⟨Z3075,(R (R Z7735 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u72 Z821 72),Z4708,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1631,Z5750,Z1631,Z1631⟩,⟨Z2616,Z7224,Z2616,Z2616⟩,Z3290⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3690,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5142,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2156,(R (R Z6536 u34 34) u98 98),Z2156,Z2156⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7415 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨Z1245,Z5403,Z1245,Z1245⟩,⟨Z2272,Z6804,Z2272,Z2272⟩,⟨(R u57 Z2917 57),(R (R Z7593 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u70 Z712 70),Z4496,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1493,Z5602,Z1493,Z1493⟩,⟨Z2446,(R Z7087 u104 104),Z2446,Z2446⟩,⟨(R u121 Z3144 121),(R (R Z7751 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z896,Z4918,Z896,Z896⟩,⟨Z1811,Z5779,Z1811,Z1811⟩,⟨Z2649,Z7260,Z2649,Z2649⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3471,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z5011,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨Z2673,Z7300,Z2673,Z2673⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨Z1152,Z5236,Z1152,Z1152⟩,⟨Z2219,(R Z6610 u104 104),Z2219,Z2219⟩,⟨Z2841,(R Z7464 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z610,Z4276,Z610,Z610⟩,⟨Z1353,(R Z5447 u86 86),Z1353,Z1353⟩,⟨Z2367,(R (R Z6846 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u57 Z2949 57),(R (R Z7643 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,Z4580,Z770,Z770⟩,⟨(R u30 Z1517 30),Z5662,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z7136 u34 34) u98 98) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,(R (R Z7775 u104 104) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1002,(R Z5073 u86 86),Z1002,Z1002⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z6140 u104 104),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2692,(R (R Z7357 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨Z482,Z3825,Z482,Z482⟩,⟨Z1194,(R Z5317 u86 86),Z1194,Z1194⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨Z2861,(R Z7504 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z650,(R Z4348 u86 86),Z650,Z650⟩,⟨(R u91 Z1387 91),(R Z5487 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6878,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z2998,(R Z7663 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z803 u8 8),Z4660,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z5718,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2578,(R Z7180 u104 104),Z2578,Z2578⟩,⟨Z3274,(R (R Z7807 u104 104) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3613,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1033,Z5115,Z1033,Z1033⟩,⟨(R u121 Z2109 121),(R (R Z6361 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2748,Z7380,Z2748,Z2748⟩⟩,⟨⟨(R u27 Z518 27),Z3891,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),Z5374,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2258,(R Z6771 u104 104),Z2258,Z2258⟩,⟨Z2878,(R Z7539 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u30 Z683 30),Z4444,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1424 91),Z5538,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,(R Z7067 u128 128),Z2434,Z2434⟩,⟨Z3094,(R (R Z7739 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z830,Z4724,Z830,Z830⟩,⟨(R (R Z1656 u94 94) u128 128),Z5761,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2626,Z7234,Z2626,Z2626⟩,Z3326⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3696,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1091 u69 69) u86 86),Z5153,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R Z2167 u98 98),(R (R Z6548 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2806,Z7429,Z2806,Z2806⟩⟩,⟨⟨Z578,Z4164,Z578,Z578⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5409,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),Z6813,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2930 121),(R Z7597 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z725,Z4512,Z725,Z725⟩,⟨(R Z1498 u94 94),Z5610,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2450,Z7098,Z2450,Z2450⟩,⟨Z3158,(R (R Z7755 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z905,(R Z4952 u86 86),Z905,Z905⟩,⟨Z1815,Z5784,Z1815,Z1815⟩,⟨Z2653,(R Z7267 u104 104),Z2653,Z2653⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32998 ok32998)
