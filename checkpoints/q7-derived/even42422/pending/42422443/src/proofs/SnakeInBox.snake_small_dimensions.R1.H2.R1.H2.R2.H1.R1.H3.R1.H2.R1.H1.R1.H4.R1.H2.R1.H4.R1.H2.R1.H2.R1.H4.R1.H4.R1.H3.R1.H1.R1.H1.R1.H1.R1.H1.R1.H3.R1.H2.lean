import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153061709118423230) (lf 129754989428796) (lf 57349)) (node (lf 53328528777241) (lf 109962706092076) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 7674476113383164837896) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 7231970431693979353102) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 900812294652502148) (lf 3293455) (lf 8707800048277673082928) (lf 900812294652502148)) (node (lf 3959791651) (lf 8412616101106624823320) (lf 3959791651) (lf 3959791651)) (node (lf 126458200129735) (lf 8781496930589865377800) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789388489) (lf 120956211920916) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671562903) (lf 3227975) (lf 140750642741316) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 7084360466799689891884) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271053890756686) (lf 6936669403027247153164) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856716849) (lf 129752707727386) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129237020685) (lf 3441009) (lf 130856648556636) (lf 51129237020685)) (node (lf 67624059232283) (lf 9371846814931498893376) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103322218709) (lf 8560226075896518934540) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298276040562678857908) (lf 7231916398394055458848) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 89070240841860) (lf 70926889525345) (lf 129755660517446) (lf 89070240841860)) (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268019740704) (lf 8781289765007005958152) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029808365639) (lf 8117459183229922230286) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10604372102) (lf 3490079) (lf 7305793462074738245692) (lf 10604372102)) (node (lf 59926672416781) (lf 7084360458003596869660) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 9445624753240890982408) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 8191201126827155750932) (lf 893035) (lf 893035))) (node (node (lf 10330428896601853558792) (lf 3391829) (lf 8117504250012521594950) (lf 10330428896601853558792)) (node (lf 1080969475564880040) (lf 8412616112101741101100) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 64327672045637) (lf 8117288045344570212364) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107185) (lf 107762474844186) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914654638221) (lf 3187075) (lf 8781695135152958406748) (lf 103914654638221)) (node (lf 68723570860085) (lf 9298276011418640646208) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 9445732841830971326476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615675) (lf 9445615759235775758368) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1543577607) (lf 141304224751841) (lf 122060555403356) (lf 1543577607)) (node (lf 11342766243) (lf 138551887888456) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695649) (lf 8117261021547782684680) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3326251) (lf 120958896275516) (lf 1220629)) (node (lf 34637904994319) (lf 9298185919634883772444) (lf 34637904994319) (lf 34637904994319)) (node (lf 745539) (lf 8707854069482969071624) (lf 745539) (lf 745539)) (node (lf 13429788193594314358828) (lf 8707800032884510294036) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 50031738740763) (lf 3211615) (lf 8560289158177139441734) (lf 50031738740763)) (node (lf 466983) (lf 8486529189186280128556) (lf 466983) (lf 466983)) (node (lf 122609976631495) (lf 6936768482219049484300) (lf 122609976631495) (lf 122609976631495)) (node (lf 8892402629997261095088) (lf 8117504225823265783834) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52228882915343) (lf 116558433779736) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 8486529211176512684116) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 7674539167076483022862) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 120957017227296) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1122313) (lf 3547567) (lf 7674728336952530599984) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 136354877866086) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11953868501719538221060) (lf 127552476479496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731139051561) (lf 84672327663636) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190661) (lf 3277117) (lf 8117459212916736180292) (lf 99516071190661)) (node (lf 855780697969049742) (lf 8855337967672552390696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376005711) (lf 8707502790911056789516) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 6936696432321592819738) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236557) (lf 3539303) (lf 8707854109065387671632) (lf 18143888236557)) (node (lf 3825541145) (lf 8855274923874838855732) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (node (lf 8389566565) (lf 9445723842328297963546) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014032031887) (lf 138548935098396) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 9298276029010826690656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345375905) (lf 108861181181966) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872510601273245884) (lf 9445777888822361391136) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 155655) (lf 70927023841401) (lf 1605700) (lf 155655)) (node (lf 10625756950164884652056) (lf 125355869110316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356260913) (lf 8707493781512778776584) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108474425541) (lf 8560136005003482988558) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 147337511141389) (lf 3326229) (lf 127555160834096) (lf 147337511141389)) (node (lf 1342130966160048162) (lf 8264852999531353325596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1646665) (lf 8117450172732132589576) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 130851816718356) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429642899) (lf 3162443) (lf 8781641078763290329156) (lf 14429642899)) (node (lf 106114751783085) (lf 9297969755648862617644) (lf 106114751783085) (lf 106114751783085)) (node (lf 16175079633) (lf 84671790792716) (lf 16175079633) (lf 16175079633)) (node (lf 70926084186193) (lf 7674638252865355120666) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88521223397517) (lf 3424627) (lf 130856782774366) (lf 88521223397517)) (node (lf 138001394393243) (lf 9371900858127027437632) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 120955675049996) (lf 139103053717661) (lf 139103053717661)) (node (lf 1693419988130267192) (lf 7305757417884556427296) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 4630585349) (lf 70926621089857) (lf 120960238452816) (lf 4630585349)) (node (lf 8265006124671624773784) (lf 109964048269376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744829) (lf 6936642379230459625480) (lf 141300197744829) (lf 141300197744829)) (node (lf 13208364209916567142438) (lf 8781541969884674048014) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 1204243) (lf 3293473) (lf 8560172059089269456956) (lf 1204243)) (node (lf 130304007577741) (lf 7379562406379015110684) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 8560226073697495678984) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 9445615752638705991700) (lf 1941613) (lf 1941613))) (node (node (lf 88520954929289) (lf 3408215) (lf 8781587036667273412678) (lf 88520954929289)) (node (lf 1387172460931514421) (lf 9371846803936382615596) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 121510330785941) (lf 96766418878476) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363537) (lf 8707745992987516633114) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6936696433977169445004) (lf 3359103) (lf 9445804943405474496604) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 8855446071655795523656) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 9445804899425009385484) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 8191246169420499304480) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2617368583) (lf 9482770506747171700928) (lf 140752253354076) (lf 2617368583)) (node (lf 11745419427) (lf 138552693194836) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545760) (lf 7305631303900850290696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498665) (lf 8560280120191559106574) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46731190542357) (lf 3309873) (lf 130854501072956) (lf 46731190542357)) (node (lf 4228243471) (lf 7379472335485979164702) (lf 4228243471) (lf 4228243471)) (node (lf 1712325) (lf 8707908112678497615880) (lf 1712325) (lf 1712325)) (node (lf 1135039063399366828) (lf 122055723565076) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10404369013426366930962) (lf 3490145) (lf 9445777909713082318918) (lf 10404369013426366930962)) (node (lf 1515687) (lf 9371972904725949218860) (lf 1515687) (lf 1515687)) (node (lf 122060220809366) (lf 96766418878476) (lf 122060220809366) (lf 122060220809366)) (node (lf 811091) (lf 8781587012478017601562) (lf 811091) (lf 811091))) (node (node (lf 86441664369572064459407374) (lf 92369446043676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 9150666041026793046100) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555735073) (lf 8781343811501069385742) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719085) (lf 130852622024736) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 8560172052492199690288) (lf 9740205152082650513412)) (node (lf 128104447402121) (lf 139654083887216) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495621) (lf 7231916385199915925512) (lf 13490495621) (lf 13490495621)) (node (lf 66527500509225) (lf 7231844334202947633172) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6641530511650192507012) (lf 3440961) (lf 9445624786226239815748) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 9150593959243499175976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731143) (lf 81373255860236) (lf 7449731143) (lf 7449731143)) (node (lf 139654084812974) (lf 87971265249306) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 33537051025429) (lf 3178861) (lf 8707863116264642429008) (lf 33537051025429)) (node (lf 12416622761) (lf 9298023803242437673012) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 9445615748240659480588) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564533) (lf 8707908122574102265882) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 123155906297886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 9150621013826612281444) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397716005126304) (lf 122055320911886) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 14093889002893577404478) (lf 107763951239216) (lf 14093889002893577404478) (lf 14093889002893577404478))))) (node (node (node (node (lf 548883) (lf 70927023808625) (lf 129755526299716) (lf 548883)) (node (lf 88521357631641) (lf 139649520484396) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221944865) (lf 6493893499862860808200) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008067021611234) (lf 107761669537806) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1171471) (lf 3522841) (lf 8191345257408394657840) (lf 1171471)) (node (lf 4094042157) (lf 6641602571436743295004) (lf 4094042157) (lf 4094042157)) (node (lf 57729796874311) (lf 8781532959386884407304) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579048063176) (lf 7674638249566820237332) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7895918115861830975622) (lf 3293515) (lf 9445732872617296904260) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 8855274919476792344620) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 8707556834106585333772) (lf 6107603027) (lf 6107603027)) (node (lf 70926084153393) (lf 7231970438291049119770) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 103914386186389) (lf 3252619) (lf 140753058660456) (lf 103914386186389)) (node (lf 137451705688218) (lf 9371954901322555981888) (lf 137451705688218) (lf 137451705688218)) (node (lf 69825498701915) (lf 130851279847436) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153058410180968632) (lf 8707709967489032486944) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 9463472261) (lf 116061638510497148122693696) (lf 130855843250256) (lf 9463472261)) (node (lf 1335331) (lf 138551351017536) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 8707529810309797806088) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 8191291195521168441358) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5570256915) (lf 3424553) (lf 108864268189756) (lf 5570256915)) (node (lf 1062952877965025420) (lf 8855337961075482624028) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1044949476249747652) (lf 120955406614536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792478821) (lf 8191246162823429537812) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 101715631349897) (lf 3539287) (lf 127556637229126) (lf 101715631349897)) (node (lf 134702859493557) (lf 9298113870836938735660) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269653364932) (lf 114358605185036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 108861986488346) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8117414155484147122316) (lf 3178881) (lf 9445804952201567518828) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 9150620998433449492552) (lf 68723839311901) (lf 68723839311901)) (node (lf 123160269340830) (lf 7674512145478718750734) (lf 123160269340830) (lf 123160269340830)) (node (lf 2072701) (lf 9445624766435030515744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 9482761497348356702400) (lf 140752387571806) (lf 10134560903)) (node (lf 15503515783) (lf 126458870415456) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 9445453616455050592264) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 8707908115977032499214) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371454885892) (lf 3359031) (lf 8707854098070271393852) (lf 83418980840616371454885892)) (node (lf 91277957943850287122137102) (lf 8855211861385427648542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810629) (lf 5682236762817187397644) (lf 1810629) (lf 1810629)) (node (lf 62129856897071) (lf 140747421515796) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102815008776339) (lf 3424613) (lf 120960238452816) (lf 102815008776339)) (node (lf 1368215) (lf 9298276000423524368428) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 8117414146134136815628) (lf 6241869907) (lf 6241869907)) (node (lf 2007251) (lf 127553684439066) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326811) (lf 102265050841116) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472877) (lf 9372081013107238862932) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212113) (lf 7674566188674247294990) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653501) (lf 8707854082677108604960) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 92919001325701) (lf 3244301) (lf 8117459201921619902512) (lf 92919001325701)) (node (lf 128105521160329) (lf 6346382606463792283672) (lf 128105521160329) (lf 128105521160329)) (node (lf 56630687899719) (lf 8707655911099364409352) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 8117288049742616723476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230220957683957892) (lf 3178821) (lf 8560226106682844512324) (lf 7822230220957683957892)) (node (lf 62125695688749) (lf 8855464068462118993960) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731087) (lf 7674512144379207122956) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946281) (lf 96767358402586) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51131384569883) (lf 3309933) (lf 8781695128555888640080) (lf 51131384569883)) (node (lf 12953526425) (lf 9298239976024551850036) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 8191246158425383026700) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114389) (lf 114359947362336) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9150666050922397696102) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 140747018862606) (lf 7181475939) (lf 7181475939)) (node (lf 141304358985951) (lf 120958090969136) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 1622086) (lf 1204357)) (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 8117206978352254140424) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008067021611204) (lf 8781532962685419290638) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1216014783430770703) (lf 3277083) (lf 8781650074967428808752) (lf 1216014783430770703)) (node (lf 7315365933) (lf 8855211860285916020764) (lf 7315365933) (lf 7315365933)) (node (lf 44535120437257) (lf 8191246156226359771144) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579047833768) (lf 7231970434992514236436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 31337759285257) (lf 3244369) (lf 8781713136357328388164) (lf 31337759285257)) (node (lf 864788446912544936) (lf 8855301941074556616748) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 7231844329804901122060) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991730552880) (lf 8191201130125690634266) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 121508719730843) (lf 3449251) (lf 8560289170271767347292) (lf 121508719730843)) (node (lf 35738222026781) (lf 9371972915721065496640) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 8707854071681992327180) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 107762877497376) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 141304358969585) (lf 1900648) (lf 13221666949)) (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 7231817306008113594376) (lf 141300197728433) (lf 141300197728433)) (node (lf 1071984270166999206) (lf 9445669792535699652622) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10403111059) (lf 3162411) (lf 8707755018878469062716) (lf 10403111059)) (node (lf 3288719375) (lf 8412724189696705167388) (lf 3288719375) (lf 3288719375)) (node (lf 1044949476249731208) (lf 130851011411976) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429788193594314408036) (lf 9445624759837960749076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 828750302635278472) (lf 3277149) (lf 8191345269503022563398) (lf 828750302635278472)) (node (lf 1098981675520925844) (lf 8855446056262632734764) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 127552744914956) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 8707755000186771390490) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 52229017165851) (lf 1144037459110920259) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 9372062992111659581512) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (node (lf 70926889361469) (lf 8560226086891635212320) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 140753327095916) (lf 11208351879)) (node (lf 57727649128457) (lf 139653010145376) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 114358336749576) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 6936669407425293664276) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108257235091) (lf 3522871) (lf 8781713131959281877052) (lf 117108257235091)) (node (lf 131404458762415) (lf 8265006128515753967656) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810573) (lf 7305550241306580729868) (lf 1810573) (lf 1810573)) (node (lf 110620845065368920025317422) (lf 8707863083279293595668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 102265051635858) (lf 3408231) (lf 130855843250256) (lf 102265051635858)) (node (lf 3825639465) (lf 9371810776238875213870) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 8781496932788888633356) (lf 8255168603) (lf 8255168603)) (node (lf 137455329886418) (lf 8191345245313766752282) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 122606352326799) (lf 123155772080156) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905906333) (lf 9371981940512506298464) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025113761) (lf 8781370833098833657870) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513900345131228) (lf 8781650066171335786528) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 900803497552822404) (lf 3162383) (lf 114361021104176) (lf 900803497552822404)) (node (lf 1044936279962468488) (lf 9371720692151699734552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821732469624815622) (lf 8117414143935113560072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 107762072190996) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838675991) (lf 3293509) (lf 122058944790596) (lf 5838675991)) (node (lf 35737416605737) (lf 9298275998224501112872) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 8559955859918876213260) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202601) (lf 114359544709146) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 33537319477261) (lf 3260783) (lf 9445804936808404729936) (lf 33537319477261)) (node (lf 16711622809) (lf 9298239979323086733370) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 9445624755439914237964) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549813) (lf 127554087092256) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 95669054717996) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 9372081032898448162936) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 107764756545596) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 155653) (lf 1153061708313116862) (lf 130854501072956) (lf 155653)) (node (lf 53330676293661) (lf 116559775957036) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 76974940848136) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777378) (lf 7305757407988951777294) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1155085) (lf 3326223) (lf 8781587024572645507120) (lf 1155085)) (node (lf 7181017123) (lf 8265096191712208519192) (lf 7181017123) (lf 7181017123)) (node (lf 117661167575174) (lf 7305793433487435923464) (lf 117661167575174) (lf 117661167575174)) (node (lf 132506789388457) (lf 122055723565076) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268893319) (lf 3293511) (lf 8191345268403510935620) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 7822230229749414133804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271053890756680) (lf 7231817308207136849932) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084186217) (lf 130852219371546) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 51131384569877) (lf 3482023) (lf 140752253354076) (lf 51131384569877)) (node (lf 67624193450011) (lf 8855392024062220468288) (lf 67624193450011) (lf 67624193450011)) (node (lf 15101304989) (lf 8707800028486463782924) (lf 15101304989) (lf 15101304989)) (node (lf 1693423836756607080) (lf 96767761055776) (lf 1693423836756607080) (lf 1693423836756607080)))) (node (node (node (lf 1089541) (lf 70926889525313) (lf 130855172161606) (lf 1089541)) (node (lf 123708011454617) (lf 109963645616186) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228420168508112928) (lf 9445372551661757775880) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029808136231) (lf 8191246159524894654478) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11678113926) (lf 3178785) (lf 107764756545596) (lf 11678113926)) (node (lf 59927477723149) (lf 9297969746852769595420) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514274869385) (lf 114358336749576) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960547) (lf 107762072190996) (lf 7449960547) (lf 7449960547))) (node (node (lf 10330428900450345582600) (lf 3473749) (lf 8191291226307494019142) (lf 10330428900450345582600)) (node (lf 1080969475564863656) (lf 8855337969871575646252) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132995510293) (lf 8707583855704349605900) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363561) (lf 8117450182627737239578) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 121508719763613) (lf 3219847) (lf 9445777921807710224476) (lf 121508719763613)) (node (lf 33539064438813) (lf 9372062987713613070400) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 8707908114877520871436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833435) (lf 7674737335355692335136) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2617319431) (lf 141304224751809) (lf 127558113624156) (lf 2617319431)) (node (lf 11745435815) (lf 123159530176596) (lf 11745435815) (lf 11745435815)) (node (lf 141300197630113) (lf 8707556831907562078216) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243941) (lf 130851414065166) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46730922074131) (lf 3457327) (lf 122058407919676) (lf 46730922074131)) (node (lf 61026184060943) (lf 9372026939125384740892) (lf 61026184060943) (lf 61026184060943)) (node (lf 876611) (lf 8781641045777941495816) (lf 876611) (lf 876611)) (node (lf 139104396091621) (lf 8781587009179482718228) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10404224882845128286226) (lf 3277151) (lf 8707863110767084290118) (lf 10404224882845128286226)) (node (lf 466967) (lf 8855464070661142249516) (lf 466967) (lf 466967)) (node (lf 122609976631447) (lf 7231916387398939181068) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818464107209818288) (lf 8191291202118238208026) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 52228882882575) (lf 123155503644696) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399665325) (lf 8855464092651374805076) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 84671925010446) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 122056528871456) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 107763951239216) (lf 40134926082057)) (node (lf 10920940896786848227336) (lf 138553901154406) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 11953940559313576148996) (lf 129751499767816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 8117261028144852451348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108257235077) (lf 3309885) (lf 8191246189211708604484) (lf 117108257235077)) (node (lf 1071961176731410598) (lf 9150485872852442087464) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449747535) (lf 8781289767206029213708) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 7231844337501482516506) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537319477275) (lf 3178857) (lf 8781641085360360095824) (lf 33537319477275)) (node (lf 8120639529) (lf 9297996781644673400884) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 8117450174931155845132) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389566549) (lf 8560289133987883630618) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218076303) (lf 94568603549726) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 9372063005305799114848) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564942032) (lf 114358739402766) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 8781713116566119088160) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286727) (lf 70927023841393) (lf 120959433146436) (lf 286727)) (node (lf 10625756967207516225564) (lf 131952938975276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356162593) (lf 9445363544462503018504) (lf 35738356162593) (lf 35738356162593)) (node (lf 134706081112293) (lf 8707709957593427836942) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1206988891270258692) (lf 3375385) (lf 129754184122416) (lf 1206988891270258692)) (node (lf 1342130966965370924) (lf 9371657643955939688476) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535120453701) (lf 8191237149027105013768) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803241) (lf 140747421515796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546503) (lf 3195211) (lf 9445723865418042146884) (lf 10671546503)) (node (lf 132503030849709) (lf 9371756731943835041836) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 8117261023746805940236) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186161) (lf 96767358402586) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 103914654638235) (lf 3473779) (lf 140752387571806) (lf 103914654638235)) (node (lf 104466222637210) (lf 8855446067257749012544) (lf 104466222637210) (lf 104466222637210)) (node (lf 16980353181) (lf 122055186694156) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 103364830920736) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409392645) (lf 70926620958785) (lf 122059750096976) (lf 1409392645)) (node (lf 1008911880453079196) (lf 123158187999296) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 7674512142180183867400) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 9445624756539425865742) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1543675923) (lf 3326241) (lf 8781532987974186729532) (lf 1543675923)) (node (lf 103365905588364) (lf 9298023790048298139676) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912455598217) (lf 8707800026287440527368) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722712165) (lf 7674737328758622568468) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 88520954912905) (lf 3424599) (lf 9445669823322025230406) (lf 88520954912905)) (node (lf 11363716799950966136852) (lf 8412670155297269645356) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 117112149942421) (lf 103363488743436) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363505) (lf 8781532969282489057306) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8117288054694580748428) (lf 3383707) (lf 8707908159957497610334) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 8486529204579442917448) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 81373390077966) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980598971) (lf 8560181050895361425440) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764852231) (lf 9482770506747171569856) (lf 127558247841886) (lf 4764852231)) (node (lf 15503515811) (lf 123159664394326) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 87970057289736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642343) (lf 8707854072781503954958) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801155093) (lf 3326257) (lf 140750105870396) (lf 46732801155093)) (node (lf 7449468943) (lf 7822194193255813709854) (lf 7449468943) (lf 7449468943)) (node (lf 1810641) (lf 8781695088973470040072) (lf 1810641) (lf 1810641)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 87421711769747) (lf 3514795) (lf 8781713137456840015942) (lf 87421711769747)) (node (lf 1515671) (lf 9150666019036560490540) (lf 1515671) (lf 1515671)) (node (lf 118211594469526) (lf 8707655913298387664908) (lf 118211594469526) (lf 118211594469526)) (node (lf 1666398940121808978) (lf 9445669799132769419290) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 88521357615255) (lf 94568469331996) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 9298239993616737894484) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313249) (lf 87970459942926) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719069) (lf 140748226822176) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740205152083657170950) (lf 3326217) (lf 8707746005082144538672) (lf 9740205152083657170950)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (node (lf 15369674949) (lf 96766150443016) (lf 15369674949) (lf 15369674949)) (node (lf 108807456308923179341512744) (lf 7305631310497920057364) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7822122132367603810436) (lf 3473729) (lf 114362363281476) (lf 7822122132367603810436)) (node (lf 1071961176664227982) (lf 9298167911833444024360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302181903) (lf 6936642381429482881036) (lf 5302181903) (lf 5302181903)) (node (lf 1144046262788341934) (lf 8117288053041151606810) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 51129237069845) (lf 3195245) (lf 8781650092559614853200) (lf 51129237069845)) (node (lf 12416622745) (lf 8412616116499787612212) (lf 12416622745) (lf 12416622745)) (node (lf 51133398294557) (lf 7674737324360576057356) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852433461) (lf 8781695098869074690074) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 136350046027806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 9150666049822886068324) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564843680) (lf 127552879132686) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093889002893577273406) (lf 108863462883376) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 548899) (lf 70927023808609) (lf 130855037943876) (lf 548899)) (node (lf 106113677910173) (lf 123156980039726) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 7231763262812585050120) (lf 70922862567473) (lf 70922862567473)) (node (lf 1062977070778040516) (lf 8117450176030667472910) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1215997190170861574) (lf 3162395) (lf 8707854091473201627184) (lf 1215997190170861574)) (node (lf 3288702989) (lf 6862963500321660567580) (lf 3288702989) (lf 3288702989)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063144) (lf 96766955749396) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1253401) (lf 3342667) (lf 8707908145663846449220) (lf 1253401)) (node (lf 106114751766697) (lf 9297996777246626889772) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 87970325725196) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 7305757414586021543962) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572230805) (lf 3375481) (lf 130857722298476) (lf 121506572230805)) (node (lf 1548349) (lf 8855464081656258527296) (lf 1548349) (lf 1548349)) (node (lf 53332690034719) (lf 140746884644876) (lf 53332690034719) (lf 53332690034719)) (node (lf 140754200461496) (lf 8781496943784004911136) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 10000343173) (lf 141304359002361) (lf 140751448047696) (lf 10000343173)) (node (lf 319523) (lf 139650862661696) (lf 319523) (lf 319523)) (node (lf 106115557171361) (lf 5903651732698609958920) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 8560226076996030562318) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3457321) (lf 8117459208518689669180) (lf 10134659219)) (node (lf 129754989961356) (lf 8412670146501176623132) (lf 129754989961356) (lf 129754989961356)) (node (lf 936859236700815496) (lf 122054918258696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930661) (lf 8560181044298291658772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 720660063086346376) (lf 3178845) (lf 129755660517446) (lf 720660063086346376)) (node (lf 134702859460757) (lf 9371900847131911159852) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 1146892) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347153) (lf 8117459189826991996954) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8117414157133615890572) (lf 3309953) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33538661785629) (lf 9150666034429723279432) (lf 33538661785629) (lf 33538661785629)) (node (lf 139653010940062) (lf 81373390077966) (lf 139653010940062) (lf 139653010940062)) (node (lf 68727732019293) (lf 114359947362336) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 129757942218856) (lf 11208302727)) (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 103363220307976) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 9445795893325266255886) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371656237060) (lf 3408183) (lf 8781641074365243818044) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 9150359766565317345310) (lf 97318524477583) (lf 97318524477583)) (node (lf 1941701) (lf 5903597691702104670220) (lf 1941701) (lf 1941701)) (node (lf 69826572574767) (lf 8707854076080038838292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 837756402579759250) (lf 3457381) (lf 122059750096976) (lf 837756402579759250)) (node (lf 104465954029718) (lf 9372062976718496792620) (lf 104465954029718) (lf 104465954029718)) (node (lf 8255152219) (lf 8191201122429109239820) (lf 8255152219) (lf 8255152219)) (node (lf 2056419) (lf 129752707727386) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 105563585773596) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 8855464099248444571744) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 87970459942926) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 8781641058972081029152) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110512261111941) (lf 3260685) (lf 8191246178216592326704) (lf 110512261111941)) (node (lf 828759099802173576) (lf 7822122132363240767512) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768226848834) (lf 7231970428395444469768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108608659625) (lf 9445453623052120358932) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957885309060) (lf 3195205) (lf 8781587035567761784900) (lf 7822230220957885309060)) (node (lf 35737416622121) (lf 9150611973642008690728) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 81373255860236) (lf 1712209) (lf 1712209)) (node (lf 70926084202605) (lf 103364428267546) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18143888187405) (lf 3342701) (lf 9445777915210640457808) (lf 18143888187405)) (node (lf 16711688377) (lf 8855301948771138011194) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 8560181039900245147660) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114357) (lf 1310752) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 9298276037806919712880) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 7231916388498450808846) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887647) (lf 122057602613296) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204359) (lf 70927023611969) (lf 120959567364166) (lf 1204359)) (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241712) (lf 8190993954647226564616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 9445615749340171108366) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3293467) (lf 8707908134668730171440) (lf 9961593105864873598982)) (node (lf 7315234829) (lf 9297933718055750565916) (lf 7315234829) (lf 7315234829)) (node (lf 57729259970569) (lf 8560181037701221892104) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052578913616040) (lf 7305757411287486660628) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 31338296188937) (lf 3293521) (lf 9445795923012080205892) (lf 31338296188937)) (node (lf 8855301943827497320616) (lf 9150449846254446313516) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 117661972979858) (lf 7305631306099873546252) (lf 117661972979858) (lf 117661972979858)) (node (lf 132507192107241) (lf 8781496940485470027802) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521223348365) (lf 3473785) (lf 8707863122861712195676) (lf 88521223348365)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451415) (lf 8781641047976964751372) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849851) (lf 8117450185926272122912) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 882786900221427845) (lf 141304358969537) (lf 1933420) (lf 882786900221427845)) (node (lf 3154452519) (lf 126457259802696) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 7305604282303086018568) (lf 141300197728417) (lf 141300197728417)) (node (lf 1044962122311188646) (lf 120955809267726) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14161207443) (lf 3195179) (lf 8781541995173441486908) (lf 14161207443)) (node (lf 7449485359) (lf 8855446047466539712540) (lf 7449485359) (lf 7449485359)) (node (lf 647235) (lf 140746616209416) (lf 647235) (lf 647235)) (node (lf 13429734148749317144620) (lf 114359142055956) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 828750302635262088) (lf 3293533) (lf 8707854103567829532742) (lf 828750302635262088)) (node (lf 134152768102548) (lf 9150593961442522431532) (lf 134152768102548) (lf 134152768102548)) (node (lf 52232641470535) (lf 129751768203276) (lf 52232641470535) (lf 52232641470535)) (node (lf 132506789224625) (lf 8781541976481743814682) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18144022421519) (lf 85772107743256) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 8412724220483030745172) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 6493947546356924235790) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727329366109) (lf 8707800039481580060704) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 140753461313646) (lf 13355835527)) (node (lf 10920940896786848227366) (lf 131956697071716) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 55531042054213) (lf 1114120) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227497) (lf 7231817312605183361044) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516339626131) (lf 3359035) (lf 9445804925813288452156) (lf 99516339626131)) (node (lf 131403519221903) (lf 8855301938875533361192) (lf 131403519221903) (lf 131403519221903)) (node (lf 1941645) (lf 7674485122781442850828) (lf 1941645) (lf 1941645)) (node (lf 110621361578709332567638062) (lf 8781713109969049321492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102265185853586) (lf 3424615) (lf 140751448047696) (lf 102265185853586)) (node (lf 3825639449) (lf 8412616113201252728878) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 9445579719443640451084) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 8560280126788628873242) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 125354795368476) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 9150666047623862812768) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490593) (lf 96766553096206) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 9445732852826087604256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 900812293645844612) (lf 3211535) (lf 8117504237917893689392) (lf 900812293645844612)) (node (lf 1044936280432255112) (lf 7822284261949826400280) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 98531217821735768159698950) (lf 8191201120230085984264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 108861583835156) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080563219) (lf 3342661) (lf 127556503011396) (lf 2080563219)) (node (lf 62126769446957) (lf 9372080988917983051816) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771784) (lf 8781316788803793485836) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913489) (lf 1261594) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 51129505521677) (lf 3285391) (lf 122060555403356) (lf 51129505521677)) (node (lf 1531963) (lf 8412616123096857378880) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 114358605185036) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547861) (lf 129753110380576) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793625) (lf 98967589650476) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 5460866824533992112136) (lf 12819325103) (lf 12819325103)) (node (lf 57731139264581) (lf 8560081961807954444302) (lf 57731139264581) (lf 57731139264581)) (node (lf 140203773386943) (lf 1540156) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286725) (lf 1148555359906676926) (lf 108864805060676) (lf 286725)) (node (lf 53330676293657) (lf 117659287601196) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 8117197971152999383048) (lf 17114325151) (lf 17114325151)) (node (lf 13134604255219359170628) (lf 103363622961166) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 147336437276676) (lf 3227925) (lf 120958090969136) (lf 147336437276676)) (node (lf 7181131821) (lf 6346391615862070296604) (lf 7181131821) (lf 7181131821)) (node (lf 126457260597382) (lf 7674728314962298044424) (lf 126457260597382) (lf 126457260597382)) (node (lf 136904835899593) (lf 127553281785876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429659287) (lf 3342663) (lf 8560280149878373056580) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 8264952087519248678956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101206729) (lf 7305604284502109274124) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 7231916395095520575514) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51131384569869) (lf 3359091) (lf 127558247841886) (lf 51131384569869)) (node (lf 11585104751533025091610) (lf 9150539929242110165056) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218653) (lf 8781587004781436207116) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710125199416) (lf 8560081971703559094304) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 872488965) (lf 70926889394241) (lf 140750776959046) (lf 872488965)) (node (lf 864779649745649816) (lf 123157785346106) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691421873) (lf 5903624711100845686792) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208364209916567371814) (lf 8560181040999756775438) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 11678236815) (lf 3211553) (lf 8117450201319434911804) (lf 11678236815)) (node (lf 103915728511117) (lf 7084387479601361141788) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 8117504215927661133832) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255299691) (lf 8117450179329202356244) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520954929301) (lf 3490133) (lf 8560226107782356140102) (lf 88520954929301)) (node (lf 1482805) (lf 9150485875051465343020) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 8781370831999322030092) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 8191237158922709663770) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 103914386137229) (lf 3416479) (lf 8781713149551467921500) (lf 103914386137229)) (node (lf 68723570860077) (lf 8412670170690432434248) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 8781695091172493295628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 108862389141536) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 129757136912476) (lf 4764803079)) (node (lf 11342766215) (lf 125358553464916) (lf 11342766215) (lf 11342766215)) (node (lf 7121298999747529801888) (lf 8781343808202534502408) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500755045) (lf 140747018862606) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190509587) (lf 3178801) (lf 127555966140476) (lf 46731190509587)) (node (lf 3154436111) (lf 9372080982320913285148) (lf 3154436111) (lf 3154436111)) (node (lf 876635) (lf 9445723832432693313544) (lf 876635) (lf 876635)) (node (lf 15906676909) (lf 9445669795834234535956) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 8781650087062056714310) (lf 10404368998033204142098)) (node (lf 1396149973103722518) (lf 9150611975841031946284) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122609976533143) (lf 7305703363693911605260) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464106941382832) (lf 8560226083593100328986) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86441664369572614550798358) (lf 131951596797976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 9150611997831264501844) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 8117261024846317568014) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768189) (lf 127554087092256) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 8117450194722365145136) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 136355548954736) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 130851011411976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 87970862596116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136316053) (lf 3350935) (lf 8560181070686570725444) (lf 117110136316053)) (node (lf 1071953480082833550) (lf 8412670153098246389800) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465167) (lf 5682263784414951669772) (lf 5436465167) (lf 5436465167)) (node (lf 139654084813030) (lf 7305631313796454940698) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 51129505521691) (lf 3228009) (lf 9445723872015111913552) (lf 51129505521691)) (node (lf 8120639513) (lf 8412580087702768582708) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 8560172032700990390284) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566517) (lf 8781650062872800903194) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218043535) (lf 98966650126366) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 9372081019704308629600) (lf 4362592315) (lf 4362592315)) (node (lf 1013431976714698912) (lf 1163278) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023726687) (lf 9445795903220870905888) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 548871) (lf 70927023841377) (lf 122058944790596) (lf 548871)) (node (lf 10625756967207516225560) (lf 136350985551916) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862583857) (lf 5682236760618164142088) (lf 70922862583857) (lf 70922862583857)) (node (lf 134705812644037) (lf 7305793436785970806798) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11611119757) (lf 3408153) (lf 130853695766576) (lf 11611119757)) (node (lf 1342130966965354530) (lf 7379454319987958022172) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 57729259987013) (lf 8560172030501967134728) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 7231916391796985692180) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429708439) (lf 3244363) (lf 8560289157077627813956) (lf 14429708439)) (node (lf 106114751783081) (lf 7084387488397454164012) (lf 106114751783081) (lf 106114751783081)) (node (lf 131956429430984) (lf 8191048000041778364428) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722499121) (lf 8191147086930162090010) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121506840682651) (lf 3506547) (lf 129757942218856) (lf 121506840682651)) (node (lf 137451705696443) (lf 9150593972437638709312) (lf 137451705696443) (lf 137451705696443)) (node (lf 1135030266232471708) (lf 127552744914956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141303956185273) (lf 8117414157129253093408) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630618117) (lf 70926084087873) (lf 127557308317776) (lf 4630618117)) (node (lf 1008911880453079192) (lf 131954281152576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 81372987424776) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 114358739402766) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812111379) (lf 3375401) (lf 9445615774628938547260) (lf 1812111379)) (node (lf 129754989985965) (lf 7822320292945868685340) (lf 129754989985965) (lf 129754989985965)) (node (lf 128106595131529) (lf 8781587002582412951560) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 108861583835156) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 101715631349909) (lf 3473751) (lf 120959567364166) (lf 101715631349909)) (node (lf 1387172460663054356) (lf 8855392013067104190508) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 121510330671253) (lf 107761535320076) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 9445615755937240875034) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8781713156148537688168) (lf 8117414157133615939732)) (node (lf 35738221912093) (lf 8855464086054305038408) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 6936642382528994508814) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 8707755003485306273824) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764917767) (lf 9482770506746634698944) (lf 129757271130206) (lf 4764917767)) (node (lf 11745419399) (lf 131955757547606) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 8117288043145546956808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454243913) (lf 8781641049076476379150) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 8191345264005464424508) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 8412490003615593103390) (lf 61026049777679) (lf 61026049777679)) (node (lf 1941713) (lf 8781713103371979554824) (lf 1941713) (lf 1941713)) (node (lf 69826572574827) (lf 129752305074196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102815008792731) (lf 3539297) (lf 9445795924111591833670) (lf 102815008792731)) (node (lf 1564839) (lf 9298239971626505338924) (lf 1564839) (lf 1564839)) (node (lf 122060220711062) (lf 7305757406889440149516) (lf 122060220711062) (lf 122060220711062)) (node (lf 2056437) (lf 120956614574106) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615247) (lf 95667980976156) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138605) (lf 9372026969911710318676) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010214945) (lf 6936696425724523053070) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719037) (lf 8191345248612301635616) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205152083657170948) (lf 3178765) (lf 8781532981377116962864) (lf 9740205152083657170948)) (node (lf 128105521225897) (lf 139654620758136) (lf 128105521225897) (lf 128105521225897)) (node (lf 1026937276696404100) (lf 8117360100739585015816) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132506789404901) (lf 7674566191972782178324) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7822230220957885309074) (lf 3522881) (lf 8117504248913009967172) (lf 7822230220957885309074)) (node (lf 1450033) (lf 9371954888128416448552) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 7231790286609372577804) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630382) (lf 8707583863400931000346) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 33537051025421) (lf 3244397) (lf 9445732879214366670928) (lf 33537051025421)) (node (lf 16711622837) (lf 9150593965840568942644) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 108861046964236) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980582645) (lf 107762877497376) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 94569274638376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 9372026978707803340900) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214430625952) (lf 129751902421006) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 14093889002892771967038) (lf 114361021104176) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023808577) (lf 140750642741316) (lf 9518817198302440767492)) (node (lf 123705863954589) (lf 131953073193006) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 7674485120582419595272) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099005867797004484) (lf 8560172033800502018062) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1216014782356905990) (lf 3195163) (lf 8781641067768174051376) (lf 1216014782356905990)) (node (lf 7315267629) (lf 7084324429206577840156) (lf 7315267629) (lf 7315267629)) (node (lf 57729259986953) (lf 108860778528776) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 8707655917696434176020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 18143619768329) (lf 3178833) (lf 8781695121958818873412) (lf 18143619768329)) (node (lf 132503030833321) (lf 8265006130714777223212) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 6493974566855176880140) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 103364428267546) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 103914386186381) (lf 3408249) (lf 140753327095916) (lf 103914386186381)) (node (lf 35738222026805) (lf 9150611986836148224064) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 8191345237617185357836) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905574121656) (lf 7305793446681575456800) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221568645) (lf 141304359002337) (lf 1802332) (lf 13221568645)) (node (lf 811043) (lf 116561655005256) (lf 811043) (lf 811043)) (node (lf 141300197728441) (lf 84671522357256) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143526599) (lf 8707800029585975410702) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 3506473) (lf 8191246184813662093372) (lf 10403094675)) (node (lf 1062952877965025420) (lf 8265105201110486532124) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8560226109437932765320) (lf 127552476479496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722662957) (lf 8707754996888236507156) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 828750302635278484) (lf 3195229) (lf 130855172161606) (lf 828750302635278484)) (node (lf 103366442524820) (lf 8412679162496524402732) (lf 103366442524820) (lf 103366442524820)) (node (lf 1098999269653364884) (lf 120955675049996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 8191246166121964421146) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 9298239987019668127816) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621446814) (lf 8117234003248553295886) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889492573) (lf 8117504229121800667168) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355786375) (lf 3195139) (lf 130857453863016) (lf 13355786375)) (node (lf 26940786663433) (lf 136354475212896) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 107761266884616) (lf 680003) (lf 680003)) (node (lf 57731273269289) (lf 5903651739295679725588) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86321931657363) (lf 3424567) (lf 8781695117560772362300) (lf 86321931657363)) (node (lf 131403519221927) (lf 9297933719155262193694) (lf 131403519221927) (lf 131403519221927)) (node (lf 1613965) (lf 78074720927756) (lf 1613965) (lf 1613965)) (node (lf 61030076833839) (lf 9445723839029763080212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86871888846994) (lf 3539301) (lf 127557308317776) (lf 86871888846994)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 8560136003903971360780) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 130852219371546) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326807) (lf 109961632350236) (lf 122606352326807) (lf 122606352326807)) (node (lf 103915996946589) (lf 9298185957018279116896) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212065) (lf 8117288046444081840142) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664395965) (lf 9445723845626832846880) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110512261243017) (lf 3293453) (lf 8560181059691454447664) (lf 110512261243017)) (node (lf 1044936280432255142) (lf 7822131139562495524888) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 98530627489893313900199942) (lf 7305757404690416893960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 96766955749396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 3227973) (lf 9445669822222513602628) (lf 1237015)) (node (lf 62125695688745) (lf 9150620980841263448104) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412361) (lf 8117234002149041668108) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 107762474844186) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537319477269) (lf 3162479) (lf 8781713142954398154832) (lf 33537319477269)) (node (lf 12416524441) (lf 9150593969139103825978) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 8707754992490189996044) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549861) (lf 120957017227296) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 131952670539816) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 9372063014101892137072) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 7674638246268285353998) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887615) (lf 129754184122416) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335431) (lf 70926889590897) (lf 122059079008326) (lf 1335431)) (node (lf 106113677893785) (lf 131953475846196) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 8559928836122088685576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731273482311) (lf 7674737325460087685134) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 96217938911367) (lf 3326235) (lf 8781695110963702595632) (lf 96217938911367)) (node (lf 33538393350157) (lf 7379481341585722294300) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874249) (lf 8707754990291166740488) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 103364025614356) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330320810210796666888) (lf 3342673) (lf 9445804930211334963268) (lf 10330320810210796666888)) (node (lf 1080961229026328744) (lf 9298023798844391161900) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1744981) (lf 7674566187574735667212) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 7305793443383040573466) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914654638229) (lf 3506553) (lf 8781650099156684619868) (lf 103914654638229)) (node (lf 33539064504365) (lf 9298239982621621616704) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451359) (lf 9445723834631716569100) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615723) (lf 8560172043696106668064) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1105927) (lf 141304358904033) (lf 1949806) (lf 1105927)) (node (lf 6912548903) (lf 131954818023496) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 7674539163777948139528) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071984270166769830) (lf 122055320911886) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14161240211) (lf 3260715) (lf 9445624781828193304636) (lf 14161240211)) (node (lf 26941189316623) (lf 9371954881531346681884) (lf 26941189316623) (lf 26941189316623)) (node (lf 745551) (lf 8191345235418162102280) (lf 745551) (lf 745551)) (node (lf 13429788193594314407980) (lf 8117504222524730900500) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1269787) (lf 3342685) (lf 8781641079862801956934) (lf 1269787)) (node (lf 134153036538004) (lf 9298167914032467279916) (lf 134153036538004) (lf 134153036538004)) (node (lf 1540282755446358038) (lf 130851279847436) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 141303419117745) (lf 9445624763136495632410) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 34636831121423) (lf 94568200896536) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714816837451367415836) (lf 9298167936022699835476) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329693) (lf 6936669404126758780942) (lf 70925010329693) (lf 70925010329693)) (node (lf 68726792364093) (lf 8781587015776552484896) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 103365904662576) (lf 13355901063)) (node (lf 10920940892388331929608) (lf 138553766936676) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 55531042021381) (lf 120955406614536) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738633) (lf 7305604288900155785236) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136283283) (lf 3522875) (lf 7674737355146901635140) (lf 117110136283283)) (node (lf 131403384938639) (lf 8412616109902717845544) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298741900) (lf 78074720927756) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 140203907735783) (lf 9445795896623801139220) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286173) (lf 3457383) (lf 8191345275000580702288) (lf 1286173)) (node (lf 8120639541) (lf 9298239972726016966702) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 7305793435686459179020) (lf 6107586587) (lf 6107586587)) (node (lf 8121131093) (lf 8707854079378573721626) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 131951865233436) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 9298240000213807661152) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709890896033) (lf 103363622961166) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513899808129212) (lf 8707908125872637149216) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7379454317793297612932) (lf 3244303) (lf 8191291214212866113584) (lf 7379454317793297612932)) (node (lf 3154485283) (lf 8855301930079440338968) (lf 3154485283) (lf 3154485283)) (node (lf 127008023060679) (lf 8560136001704948105224) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 114359142055956) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838725143) (lf 3162439) (lf 129755526299716) (lf 5838725143)) (node (lf 62126769446953) (lf 8855220876281263800364) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513262256791076936) (lf 5903651734897633214476) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084202577) (lf 120956614574106) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 51131384602653) (lf 3309935) (lf 127558113624156) (lf 51131384602653)) (node (lf 34638710399003) (lf 8855337980866691924032) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492372788973043740) (lf 8117504218126684389388) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547829) (lf 130852622024736) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293663) (lf 102266124582956) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 5903588682303826657288) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 8707655914397899292686) (lf 59930162520133) (lf 59930162520133)) (node (lf 1153061709118554334) (lf 120958896275516) (lf 1153061709118554334) (lf 1153061709118554334)))))) (node (node (node (node (node (lf 548869) (lf 2105473) (lf 114362363281476) (lf 548869)) (node (lf 10625612834976808796184) (lf 123156845821996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 8190984947447971807240) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 8117414147233648443406) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 147337511018500) (lf 3277077) (lf 122057602613296) (lf 147337511018500)) (node (lf 1342104577880981538) (lf 7895918118056491204636) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 126458200121478) (lf 107761266884616) (lf 126458200121478) (lf 126458200121478)) (node (lf 136904835899561) (lf 129752305074196) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546515) (lf 3490121) (lf 8707854102468317904964) (lf 10671546515)) (node (lf 97318524526761) (lf 8412526040109193527340) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948553) (lf 7674539165976971395084) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695729) (lf 7305703371390492999706) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88521223397525) (lf 3391859) (lf 129757271130206) (lf 88521223397525)) (node (lf 105016045559963) (lf 9298113881832055013440) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 9445669791436188024844) (lf 14832803997) (lf 14832803997)) (node (lf 1693423836756607032) (lf 8781442900588476366880) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 1409359877) (lf 70926621089889) (lf 1704016) (lf 1409359877)) (node (lf 1008894837821505688) (lf 138550948364346) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691421857) (lf 81372987424776) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208337187768711561254) (lf 8707754993589701623822) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 95668115988614) (lf 3277089) (lf 8191237177614407335996) (lf 95668115988614)) (node (lf 130304812916909) (lf 9297996768450533867548) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 8191291192222633558024) (lf 114912455614601) (lf 114912455614601)) (node (lf 909419) (lf 8707745989688981749780) (lf 909419) (lf 909419))) (node (node (lf 84122774184073) (lf 3359063) (lf 8707800060372300988486) (lf 84122774184073)) (node (lf 1387141674337476628) (lf 9298059827641410191404) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 12544308438262509879316) (lf 9445453618654073847820) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074417) (lf 8560172040397571784730) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121508719730837) (lf 3539325) (lf 9445795936206219739228) (lf 121508719730837)) (node (lf 35738221977645) (lf 8855392028460266979400) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 8781713105571002810380) (lf 140202833862871) (lf 140202833862871)) (node (lf 8255266875) (lf 8117459193125526880288) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1543626759) (lf 9482770506747171700960) (lf 130856648556636) (lf 1543626759)) (node (lf 15503532199) (lf 131955623329876) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 87970057289736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273498697) (lf 8191345238716696985614) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004497941) (lf 3211569) (lf 129754989428796) (lf 29139004497941)) (node (lf 7449468967) (lf 7084324430306089467934) (lf 7449468967) (lf 7449468967)) (node (lf 1486246157188972610) (lf 8781650052977196253192) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16980484269) (lf 120956211920916) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404369013426501156891) (lf 3342687) (lf 8707908146763358076998) (lf 10404369013426501156891)) (node (lf 1564857) (lf 9298185928430976794668) (lf 1564857) (lf 1564857)) (node (lf 122060220809414) (lf 7674638245168773726220) (lf 122060220809414) (lf 122060220809414)) (node (lf 9445818463007429755056) (lf 8707800036183045177370) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 86441664369572614550765582) (lf 136349643374616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399599773) (lf 9298185950421209350228) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313297) (lf 8559982882616152113166) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067049149) (lf 129753110380576) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 8191237171017337569328) (lf 9740205143286557491204)) (node (lf 128104984289447) (lf 138554572243056) (lf 128104984289447) (lf 128104984289447)) (node (lf 14295834821) (lf 140746616209416) (lf 14295834821) (lf 14295834821)) (node (lf 62129453998121) (lf 6936696429023057936404) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516339626117) (lf 3408193) (lf 8781541999571487998020) (lf 99516339626117)) (node (lf 1071961176731410574) (lf 8855446054063609479208) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989319) (lf 5903624713299868942348) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235950) (lf 7674566195271317061658) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 15944730714125) (lf 3309929) (lf 8560289163674697580624) (lf 15944730714125)) (node (lf 12953526453) (lf 8855301945472603127860) (lf 12953526453) (lf 12953526453)) (node (lf 53332555816989) (lf 8781532961585907662860) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852564565) (lf 9445732849527552720922) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592719) (lf 109961766567966) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 8855473108646722584676) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 120955809267726) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14093889002893577404510) (lf 9445804910420125663264) (lf 14093889002893577404510) (lf 14093889002893577404510))))) (node (node (node (node (lf 286739) (lf 70927023841345) (lf 127556503011396) (lf 286739)) (node (lf 10625756967207516209176) (lf 138550008840236) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010417) (lf 78074452492296) (lf 35738222010417) (lf 35738222010417)) (node (lf 9003074085041039229124) (lf 7674728318260832927758) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 94568470126724) (lf 3490073) (lf 140749300564016) (lf 94568470126724)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 8707745983091911983112) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 7305703368091958116372) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3260747) (lf 8781650085962545086532) (lf 14429642887)) (node (lf 132503030849705) (lf 8264979109117012951084) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 8559982881516640485388) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 8781442897289941483546) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 86322065875085) (lf 3539315) (lf 130857453863016) (lf 86322065875085)) (node (lf 1126004373065261210) (lf 9298167925027583557696) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (node (lf 140754200461544) (lf 8191201133424225517600) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 4630683653) (lf 116061638510497148659695712) (lf 129756331606096) (lf 4630683653)) (node (lf 1008911880453062808) (lf 136352327729216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 8117233999950018412552) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 8117504219226196017166) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812127763) (lf 3408169) (lf 7674737350748855124028) (lf 1812127763)) (node (lf 129754184654988) (lf 8265042150715703230492) (lf 129754184654988) (lf 129754184654988)) (node (lf 128107132035209) (lf 9445669789237164769288) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722712109) (lf 8117459186528457113620) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 101715094446217) (lf 3490135) (lf 122059079008326) (lf 101715094446217)) (node (lf 103916265447573) (lf 9150539918246993887276) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 108861046964236) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 7674737332057157451802) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8117414157133615939724) (lf 3506559) (lf 9445804950002544263272) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 9150611991234194735176) (lf 68723839311917) (lf 68723839311917)) (node (lf 139653010940118) (lf 7305577264003856629774) (lf 139653010940118) (lf 139653010940118)) (node (lf 139654890217658) (lf 8781541979780278698016) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 9597689991) (lf 9482770504547611443392) (lf 130856782774366) (lf 9597689991)) (node (lf 15503581351) (lf 125359358771296) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 8707583853505326350344) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454243881) (lf 9445723835731228196878) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 8560280145480326545468) (lf 83418980732527781374738436)) (node (lf 61027123585039) (lf 8486276979910565527582) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712269) (lf 5460875833932270125068) (lf 1712269) (lf 1712269)) (node (lf 62129856929839) (lf 130851816718356) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102814874558611) (lf 3391845) (lf 9445804931310846591046) (lf 102814874558611)) (node (lf 1564823) (lf 9372026947921477763116) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 103363488743436) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 122056126218266) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282395) (lf 98966515908636) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 9372062998708729348180) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450695200) (lf 7305631307199385174030) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 8560280130087163756576) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 92919001325703) (lf 3195149) (lf 108863462883376) (lf 92919001325703)) (node (lf 128104984289417) (lf 139654889193596) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 8560081958509419560968) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 87970862596116) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230218758660702340) (lf 3547567) (lf 8191291225207982391364) (lf 7822230218758660702340)) (node (lf 26941189365801) (lf 8486529186987256873000) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989263) (lf 7305577262904345001996) (lf 6375989263) (lf 6375989263)) (node (lf 1974385) (lf 9445453626350655242266) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069837) (lf 3260781) (lf 8707908152260916215888) (lf 51129237069837)) (node (lf 12953526441) (lf 9298185932829023305780) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114405) (lf 108862389141536) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 109962437656616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 9372063007504822370404) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 130851414065166) (lf 6913040483) (lf 6913040483)) (node (lf 14093884496544365527102) (lf 1441840) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1106053) (lf 70927023743073) (lf 114362497499206) (lf 1106053)) (node (lf 106113677910169) (lf 102266661453876) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953509409) (lf 78074452492296) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099008066820260036) (lf 8707745986390446866446) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1216014783430647814) (lf 3244315) (lf 8707863098672456384560) (lf 1216014783430647814)) (node (lf 4094009357) (lf 7822194192156302082076) (lf 4094009357) (lf 4094009357)) (node (lf 57729796874309) (lf 8117459179931387346952) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150634525732254580904) (lf 8781442893991406600212) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 18143619751945) (lf 3211601) (lf 9445777908613570691140) (lf 18143619751945)) (node (lf 132504104607917) (lf 8412580083304722071596) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 6936696424625011425292) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991999184944) (lf 8117414153830718210074) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 121506572230797) (lf 3424633) (lf 140753461313646) (lf 121506572230797)) (node (lf 35738222026797) (lf 9298185939426093072448) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 8560280119092047478796) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754200363192) (lf 7674728328156437577760) (lf 140754200363192) (lf 140754200363192)))) (node (node (node (lf 10000375941) (lf 141304359002305) (lf 1818718) (lf 10000375941)) (node (lf 15167963299) (lf 123158724870216) (lf 15167963299) (lf 15167963299)) (node (lf 106115557105825) (lf 6936669400828223897608) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 8781587005880947834894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3522857) (lf 8560181066288524214332) (lf 14161191059)) (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 129751499767816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 8781541973183208931348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828746454143238280) (lf 3244381) (lf 140750776959046) (lf 828746454143238280)) (node (lf 134153036562613) (lf 8412724198492798189612) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269653250196) (lf 122055186694156) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419314385) (lf 8560181047596826542106) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 18144022454287) (lf 1008911876090257472) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 9372026963314640552008) (lf 68723570810909) (lf 68723570810909)) (node (lf 139652943757470) (lf 8559955861018387841038) (lf 139652943757470) (lf 139652943757470)) (node (lf 70926889492541) (lf 8191291205416773091360) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 130857722298476) (lf 10134610055)) (node (lf 31339370061833) (lf 138553498501216) (lf 31339370061833) (lf 31339370061833)) (node (lf 811075) (lf 108860778528776) (lf 811075) (lf 811075)) (node (lf 66528037642341) (lf 84672327663636) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516071190675) (lf 3473719) (lf 9445777904215524180028) (lf 99516071190675)) (node (lf 105015240155279) (lf 9371720695450234617886) (lf 105015240155279) (lf 105015240155279)) (node (lf 1941725) (lf 7231763265011608305676) (lf 1941725) (lf 1941725)) (node (lf 110621361578709332567834702) (lf 8560289130689348747284) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 102265185861787) (lf 3359079) (lf 129756331606096) (lf 102265185861787)) (node (lf 4362543157) (lf 9298023799943902789678) (lf 4362543157) (lf 4362543157)) (node (lf 6376087635) (lf 8707709956493916209164) (lf 6376087635) (lf 6376087635)) (node (lf 1859795) (lf 140747824168986) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 116558702215196) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 9371972933313251541088) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 8707583856803861233678) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104127525053) (lf 8560289137286418513952) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 756688309476966532) (lf 3326221) (lf 8707755012281399296048) (lf 756688309476966532)) (node (lf 1044931881915957384) (lf 8855211858086892765208) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 98531217785703672605851654) (lf 103363220307976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 103364025614356) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080579607) (lf 3260741) (lf 120959433146436) (lf 2080579607)) (node (lf 62126769446959) (lf 9150666016837537234984) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 8191020978444014092300) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 108861986488346) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129505521685) (lf 3211631) (lf 9445795929609149972560) (lf 51129505521685)) (node (lf 16711622825) (lf 8855464078357723643962) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 8781541968785162420236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549845) (lf 122056528871456) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 136350717116456) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 9372081028500401651824) (lf 12953575583) (lf 12953575583)) (node (lf 126459139874978) (lf 96766553096206) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304358756543) (lf 130853695766576) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1335443) (lf 70926889590849) (lf 127556637229126) (lf 1335443)) (node (lf 123705863938201) (lf 136351522422836) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288176160) (lf 8707502788712033533960) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 61029942616135) (lf 108861181181966) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95668115988614) (lf 3440927) (lf 8781713125362212110384) (lf 95668115988614)) (node (lf 59927477755949) (lf 6862999529118679597084) (lf 59927477755949) (lf 59927477755949)) (node (lf 12101532530700077023240) (lf 8781541966586139164680) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8255283307) (lf 8117414150532183326740) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330428900450345598996) (lf 3375445) (lf 114362497499206) (lf 10330428900450345598996)) (node (lf 1080969475564880044) (lf 9371810775139363586092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51132995625029) (lf 87970325725196) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107217) (lf 7674728324857902694426) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506840682645) (lf 3539321) (lf 9445732885811436437596) (lf 121506840682645)) (node (lf 33539064504349) (lf 9372026958916594040896) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 8781650055176219508748) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615707) (lf 8781532972581023940640) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1006706695) (lf 141304224751857) (lf 2097280) (lf 1006706695)) (node (lf 6912598055) (lf 136352864600136) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695665) (lf 84671522357256) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071983720075411622) (lf 127552879132686) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 945840594210685075) (lf 3309867) (lf 114361826410556) (lf 945840594210685075)) (node (lf 61026184060967) (lf 8855464061865049227292) (lf 61026184060967) (lf 61026184060967)) (node (lf 876623) (lf 8560280116893024223240) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 8191291198819703324692) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 50031738724379) (lf 3162463) (lf 9445723866517553774662) (lf 50031738724379)) (node (lf 516153) (lf 9371954890327439704108) (lf 516153) (lf 516153)) (node (lf 1540278906820018198) (lf 140746884644876) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9445818464107210014928) (lf 114359544709146) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 52229017165839) (lf 98966247473176) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899516968988) (lf 9371954912317672259668) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051105) (lf 7305604285601620901902) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658288700) (lf 9445669802431304302624) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7305793455477668479024) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 131956831289446) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953940565910847266882) (lf 122054918258696) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66527500738601) (lf 7674539170375017906196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 86321931657349) (lf 3178813) (lf 108864805060676) (lf 86321931657349)) (node (lf 131404458745999) (lf 8486403086197690269736) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 8117206980551277395980) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 87971265249306) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236565) (lf 3506535) (lf 8560280156475442823248) (lf 18143888236565)) (node (lf 4362543145) (lf 7084387492795500675124) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 7674728317161321299980) (lf 8255135771) (lf 8255135771)) (node (lf 8121131061) (lf 8781641055673546145818) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076311) (lf 136349911810076) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 9372026976508780085344) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474209) (lf 107761669537806) (lf 141302345474209) (lf 141302345474209)) (node (lf 9335178535360133824700) (lf 8781695102167609573408) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 900812294652502150) (lf 3260687) (lf 8560226095687728234544) (lf 900812294652502150)) (node (lf 7181033517) (lf 9371810764144247308312) (lf 7181033517) (lf 7181033517)) (node (lf 127008023044231) (lf 8707709954294892953608) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803301) (lf 1212436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268893331) (lf 3211591) (lf 130855037943876) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 6862999537914772619308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513271052884099144) (lf 84671790792716) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084202545) (lf 122056126218266) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 33537050976269) (lf 3342703) (lf 129757136912476) (lf 33537050976269)) (node (lf 4094124059) (lf 9150485886046581620800) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441811996) (lf 8191291194421656813580) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443416757) (lf 140748226822176) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 76974940848136) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 8781442890692871716878) (lf 59930430971973) (lf 59930430971973)) (node (lf 1153061709118554302) (lf 127555966140476) (lf 1153061709118554302) (lf 1153061709118554302)))))))
set_option maxRecDepth 524288 in
private def p40083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x358296dd2d909ca16e498584d525b638443f985b303b243dc986c5c91f314c2e27184e519ba36242dc85c91a3e36440ec92ff8fe616ca96bd2d909ca4bfc96b92e8a61300d403e53018f8a1f343ac52ef80aa128c24252e99c76134470852d78b7213d496c92d725fe020c27b84f300b64c043f985af260a4c1c26e917d22fe4ba424286ed09460adc16d8cb125de4212983c4d120114ba602d847d25d14c1639193038c5e1b92980c4e325b24bfc96d84d123014bfe27285c91bca016c05081d91ee54a5e4b48971134225144498875252d4bf60ec80a0a5c74bc404352d9a5ae4b8c96c52fb8f7a0a8c0c292f98d7a4bde8e08088a5eb4af449d52f3885e11041a952f1a3821af2977c2a124394bb696280a6a5d710d41a952e981461b7c51e52e389a2138497192e7a2f617247e152e389c213546c592e725c64ba402d92df230a13dc05180a1056e0b6c16e9087230e4b14150921d196600d4251813100f14ba627084e51c794b9e26f92e589c244ba971c4e125c3138c8c4521d804a096490e52df8c5e128424252d7a5be4b5c26984f709ea4b6c38e8a3ca5bf135c26990f70b8e440296bc4d309c24b5c87c52dd928a232296bc4d709a6137c27285b925ae4b6c38e87f30b661b9423e8e0d21c207642e48f94a5b7138c87f52d989c243e296bc4d709a6138c27285b90b6216bc3f991091c3217240ec8f9ea5ab07642d852d3923a24f427e84bd0af14a2e016928aa5a3122c89b52cfa306456c2dd918aa59b46fc24252cb84e204bc03e52c9805605cc04252c780f601e41ba8134a58b074c0eb8352a58708f48d952c18b92140a95fc02b0116470435d52bd928a25c295dc1090a9149a61ff9268a5730f0c19b52b780ce21e643c89a110c94ad61a5834703e1244e48984c6a56723cc48b52b1805a4abe04384fd255b21dc472891ca5570ff41c552a9810e21c40348869932221a2953c6bd254b21ec951c9a312d5239e14d908a8657239c19552a186f247c294fc9ab13514a761bb8790a537156c0e08144a53302b40a25297810a000c0a2529590f623ce4d188f2a52748fc2315291828a4a3e8e3886ca5174a2c042528d8a2a152a945c461251321dc47288fa934f24044c8887c91db23b447789a6a50f032c19548db9356236a942c40105c14a0e0b78e5a986705bc619527f87ea49fa303c6070eb107b60f6832aa5030ddc930527f84860c34170527d8d0e1e4293dc7150e161bfc8ba527986ee1db43458790a4ef100c37351df84b60d148ef88aca4eb1de419d5239868a48e444f52738306342a938c7a90ff93b8e4d2892090bf05ac771412190be0482468c3450f1223444d589929167260c45949979332265a42fc85f1339266e4598983133539660b08e5883db233c4ca41e983d20d3c0f6526f82d633f2936c9a311491b0e3ba86c30c1e1d4c3ec526b9cb205bc74f486190c223b2496c92d12bb260c4ae49858ee60db43c8488d934a2232431c863130a1d2a473c8e7119f269446752698f5a2002196d1e10659499e43188d1068922c647489991161255e4d58956a4cb047c1a291df1115479e8f380dea4c7093c36f863ca4c31db43c84e5582f639523bec77d0675497e16a8352a4bb04441a9488f82de0584738485f90be223a92dcc5924b3122c62a52578f5a1d62694cff5053634a292ac9571356222a929c957135622b2493c29b0d421af2173c9ab124d0b96172834d05cd49461ba8887820a04da3f0c97b110d1f763f0874d0fb9493e082924d8a2a1522925c76f245949263a986108c331ddc3ef4613849617d431c444f8e9a1d5429a413b8c261d3c30c413382760d2c099444b889e0d1c225524786ee1dc43ca524597222f7c4148be297e72e6c5f9880f17e9490e05a8154a4832c5440a8b3e92cf10fc216835290b723e4335885b12cd48fe4b6923d932223d291dc3730f2d48e64cc88d4a46f0ddc3cb522fa45e0d3c401523586de0dd411645378a920d3c40045338a661d4429b52338e9a1d5429848c39306230a918c105027148be2a487550ff909ee123863c84ef09dc1a4827aa45b0ddc3ca522b86f21e5a914c3790f29489e12792258be618e2911c76f0f1d488608685ad080a487e2a4875510014876043921b8602486643789a3118d485e05080a300f601e4086840106ea46fa8fac49523e94856383920ea427268445c521188a217fc0148462a41f17fc35d520d822e3b42905c54f241306143de9207811248162bd920390e648064bd8938a3ff012c2758094a3fb216c45f51fb88c6216642c88f49177268c45d51f98586025a8fbc0972387470c45d51f5808a01a28f9c6a705760a228f8c76d0f2547be137807aa3db01ec03c91eb86ea09d28f4c53d23cf1d2c49489a5130d216642c8871010d23f64d088fca3cb1bdc35d51e38d421aea8f0c345119a477e4d588d0a3bb123c89b51db856e1bbc18e51d9803a475e3178484a3ab17fc8c851d38096025a8e8c02d010d473e25f8288a39b21b48e5c9a110f147260948352a38f268444951c5912a470e4d1887aa38325c44a288749293252c4a440df8a1e14f206ac0d501be00828dfc24706a546f61ff87ad071d46d63b386b5236946ee127863ea373190c3238bb2a36f091c31c51b58c8617bc301441b820a1522133c26d04ce0d4a1abc357072a106a8d9c5ef0c49) (ReplayFast.packedGroup 6 0x449c6b5933b19254d264b89311128a341443a8088a68f0ac45055341897e452c6bb92fb22794cfe99c934109da4cfc1588a0b141e1ca43ee5341a28635c499d8c98a67f4cfc64f533583b2028402b8059003602942ec84cb0b66100c99781b102b64cce3d6838ca65f04b41a9532d86fa4cb4267911e9dcb3cd425f8ee5224d4cb625f932d21723534150933b25d21af463a800512d2013c4d080a311720adc144532d914e327499681791ad94cb625f8fad1a364c7c9748fa7005a13447ca514f809e028a8a0c0891a5d42d67d181631e5d3e2679792431d553cf628e857c9e6b0a7c8104ee59dca1af2789c37f07753b9699a896a9cd7078c9214ca19942078c9978ee502da346a650c15d1942346c9978175248633ba650c15d02f205b40bf8ee5248639aa64ecd6d114e12fc0448875128a25c49994c4992f62382453c29f053a35d2314c8e510ed0df69a28629036a138425e837d03b2073485a932d1e6a25a44d08893114e45046b848a7897a0dfc0a3817109b244e21bec629036a4d2427084bf06fa42d485c8f8903c61af4789896f12f624e445388a9897a058494b48a79a9a229c0b288a8914f229c454c4d92165229e25e85c90af50df69728629036a4d2425f81e3189232847d2841106fa058c79c8f3d0d7a17344b589a3114a231c48b820d060a018c281437d882212fc1be8f391e7a1af42e6896f04161fbe4bd88a686fb12fc25e837d0703453c35e437d8822138427184bd229a173410588a51152268c4a28895119226cc0a3814506060c14418837d070202bc11d82570fde4d3c46a4c49a69218a40da81e3189210449a0816319394d0625f8f3918761af4027896b0146268c15b933d918e0c0a64ec411097e4c4435e8c9d009e028c15b9353060622e44d088c4a65f05e40b18d04a62312f48a7d31112d131269a48629265e312498e8969009e268445c9353014545060b69296994318a40f191410fe6453c9a08ca102c605f47994ca188224d2425f93470d7a44ec99e8ca1118e4d5e4d18934a68f10444b7897b11c224e41dd8ca106fe3cca9a0c629036a12f4997931d1f4e25a40b89310a29f13648a7533d86060c1415b8259228e4cc639186e891ab23541a2514fa6924cf28a0c4e3226918a627286291c3d42f61298076994312f49af462989c64d249a084e1097e18a485a90bd217242ec99886bd269a25bc859897b127232847c48eb58bb616ca650c4bd0b9215ec0ae816502ee3c4c9218e9a8c53138c9a4934109c23ad499c86291932327c6508f3b8bb64bfa531c0570a9518a675a84e32692138425f86291e76450c8a2932d267625a44b58d711342268c45c88c7014a0adc181830104b20a2c8a0839906fe1c8c79a818913b918a627184e126924d049a384f305da12fc8a7914d0fba1af44b580a514ce268c15b87470dbe1b84463864114c629bc1818301047a18a41f487ed12b64d3e4cc89ac9e77138c9a48eb50bb64d3c05080a500b2015c15b92ff097e12f48a592f30d7a08b4115896912d625b4089815d033606244d089a313223adc79d8893118e22140568027019a0c0c1ca8148a69f138c97f933ea68f136499f9347269a450c99d8d70a68f453499d8d78a67f452c99d8d769d6b139427193492682138425f84bd26723ad49a38c9d269e1af49ad8c969d6b4b947d2841126924d0425f84bd26ae3ad435e896f12f624e499f935f227d4cfe9a4935d267e4bfa75ad13b0b923ad29afc5c926854cfe2089349097e16e475a86bd12d6268c45288c7122e0c142818063267e083a75ad3491d6a44ea9aec4e3097e12f48a5913d0d7a4d6e2e4817d26b325bc900857aa6af138c9a4934126ab44dc9a587f320454d4e25f82b726a30dfc14553359346231c99a534f9932327c650934d8fe64d2a7d4c4e109c612fc7d88fa91f5e4c7c3f98fa72697174c2d9534985220a5485c53479b9e4ce4624534189ca4d0470f534589ca387a9a1c17d0af54d0625f91330d7a25ac4d188c7014a0adc181841321614cfe896817d1f494cf68998d6d26770094974532ba6564ce602780a0a66f05e40444eb5a1724cdc0ae817103063ce49218eb4a66f139471384bd0af624ec4a288c9266b0c0c15b80a4a6671af489945858b0a28c2998d0bd0fe642ea996c4bf22864cb485a532f897e3eb47c4932d853e1af2995c86f12d612fc35e8c9d1aea4ca60128086a64f4b7448d52e9897e4b8a567c4f5097616e42c692cf0a3a4a2a564cac908fa2b3a96cc5ff20ad4b5e31787270dcd216e42d8462a59f4b5c96792e909a24b64991c5cd23054b6697484d1259e139471d92d925d21344967931900b64bf47e052e9a59e4c6427084e52646173497490f8a64b068c11752e9a5d2016c70852e99f324bf49745323a5ae4402967d31925ae139427985c70b9215847228fcb259e4c8602d92fca6334b5c26f93190b8e44da98cc4df2632437a98dc82506054c5e0128068a5af4b6496b931b262d4c7e7d692fb1a354c6e26f84e309ca4c642e4931aa63b07640f18ee4a63744d42dc87f30b66387c0ec8fa4a633134426f912ca5b7058496d5317a5ae137c86f52dba59202b4948489992f6226291cc1d903a237120e3c72b0dd103ee0a3814901f648e40e352d7a5ae4b6a98ac089262721b4988c9a1261f224c985c37f028d4b6e96d84d109b2)) (q (ReplayFast.packedGroup 6 0x12ec4548d1d1b0a357c9a6913f036a078c3918d071b02058c24685ff241e25a44b689a11322224c47a81450006118a454c4d109d2137c17693190fe64d3489f85af036a078c3918539053e137c25f84bd09763ee47cb8f1f21e210440bc9337115221d443b886d0d76251447289a1119224144498305028a1924330800908f13ee614f84bf097a00b4043887510da25144d089711126483c7dc8f4502f24c2a89fc7f3227d4c6614f84bd1f7a10440bc933710ea21b44a289a11192224c18182b7014a06d40f1930b1e914c463f987291e764da437281d5049e4bca987c02d0bfe47ea976c4bb08c215bc52952e582024b1a94bca2d0a1628a2949d357122d45064b589a3122d44fe426884706e611140f385b2a24721349ae86e89f5f0adc181437d86fa42c27d6c1d1248501b625f84bb241e17fc4b4896d1342264445c88f505120014231406b80da00040354d1b822608b21bec37d226511760f181ae86fb0df422e8d1a9f57483c2ff92929f531ca489b4fa790e61fbc1074f89897e00b490791c101153aae2d7810d0a9538a64c888849c3b02b40a44dbf91262684478445d89961172495c999125536be12182e294c716c4050851514c511761be845d2266346e3de912c88bb136422e4acf809e00c403d48bf923a22ae47288aa88bb0df422e8acf1b5e139427184e1117e346c9a08dbf227e373c25f936e9b9f076479d4dbf8f6e1ee489d4dafa24e1ef489048bf86fa117456788a7097a139445f841102f24cdc43a886d10de25144d089a31192224c4528303056e346c97280a5036a078c45e85c926163cca68dce270f7a3882567cd750f7a35ba45fc4bf263e3e9a45ec4110415161e850837f117a22640a3445d88ba229c1be84d10b0e4db497291271ad6448c86e87b709de44ac70e85df0f6e44ac01687b1097e021c43a894512e2232445f920f224a1c8c56786e90dce1fd43188ca10696015c9764ca1a5e60d4c3c68850959f12fc15b830307360a2a2c3c4d108ba229c1be84bf0b0e449c6b590dd0f6e00b48958ca11c3a13c4043912910ea21b479d8945134206d40e8897111263cbc907816d215e44947558723159d328626890dd005a17542c7809103b24ce405080a51926016402b82b7010e4bcc43a886d10e208ac4a289a1132205744648893110a07cc3d884bd06060c04207839b08120eac12a80fb1e5e06342c68f8902aa147405480d08b0f175445382ed09ca138c2c38e272296076405285b30dc24d1a2c3c4e309ca1344453837d097e12f43db858719b238a47158e0d1e7600b40da81d1010e36fc436816d252e268490788931c4a42bc3918daf159f067c4ee458789c60df43db81d926a91176453837d097e134422e84e509e213bc8938d6b1f46437489491230f6e4cdc208912b10ea1fcc4a289711192483c1818587224911769b89017159e229c17684bd09c611747138fad1aea452c20880891f5621b40da81e313424c3c79c4acf9942373c0bc8cd888bb0df43db84d1114e1ec422e89dd159e346c6e74acf85da10444e9844b108a27645678d6c88bb0df43db84e309a2229c25f845d1b9e33647068e291c56104404487f310ea25144b888c9241e0c0c7128587856e4cc222ec5830b0e0df43db84e309a2229c1768d1b0822408c7d581b503ce078c0f281a926921174051801b002e01647d480ef0226081c45289a310de45027d4c35306ce3ea222ec4bf0d760bb415b83030562231c4ff8a071416280c4d1844b26321c8c22e886f241e022c6b94faba69a112c7d4c2b113fd346e2718fa91a363ebc98e81b501124c4443a8fab128a22fc9a9537388960ac454a5371a5ca447a9b6c921225213b4891492189c613848a2488d911a24827d5c4bf1f2a3ec490787f326623eaa79ac6e113f30ac458c437da1623cd41be84cf13f10df61be911ea6c71fec2d94c9d8e9e1d4c3ef49f986fa32749b189f926d94dbe8a192fb227144fe25f8d79229a4bec89f49f985da0ac45058a0f13f21ca426587dc93f30bb417282b913f14db625f8e2719b24ba497d802d1c421344706536ba5fe06d404982b726d12c46158838b16214da639487f30dd14d9e39482b115314d963b687dea6c712fc8938d6b25d24bec016912109a243729b0c0b502b14d7e3d5838ca6b70ae41815351831205529a7d0a11dca1af299fc5bd0af54cb625e896912e226844a2889310ea0514001808aa14312fc9a84ee5a42625a264ed0b1265a32741be8ee5099e42840e68f2f02e2136489050a182ba13640509121003605c40aa8f2e9dcb0df464e8f35265a3b940da81cd099e4282857c4bd2531428625f84bd224e0e047974ee586fa327499684cf09b24ce479a84bf097a449c7728c9322421af4203896912da25bc4d0899112f6224c44289390af616e4115822d033606240898eab1e5e02b40138149072a033264ed32d06fa327485c8d4d215e0a8499d92e918ea008c016802b009e428474d84ab265704ac03c4c9da65a0df44538c9d269e4cac0e6933f1a0a3ce499d92e902fe30ec011802d1cba013c095807909563c7299fc17102da132c6b7532ba65a0df44538c9d269e05749af82ed26564cfc05289a30bba0adc463935b04554d3e6b5934f02da4ce40e68f2ea6bf229c0ec932b2672268c463934f0bb20294115935d856e4d6e2038302a69f) (q (ReplayFast.packedGroup 6 0x101c2c2888511bf373c8bb488583920df426f933b1b9e361a2c2c4df0f6222143de8d8322ee00942ed87f3011221344378723134616148b7488589be35f48b280250bb61fcc044884d10de1c8c4d1915f0b0b219c46f440f8826139c26f840f194e4d34657440f8812103c209840709ce137c6e88d7f22d245b499d80250bbe02243d8839b10da21bc43889a1134626444498867110a16147a1818d0b1a0554114851d015202d408980cf1d7d161626f84e7008a07cc27584bd01f6052412a80ad00ca161475f4dd1808a1024207841303e613ac27384df097a12ec2ea934d22ee361c99d802501121ec41cd887710da21bc26888e51342268c87a88fb1126219c247846100d2147412a858d01f606347a5498789be25be27490308b0b044c0cf822883930df40e4858491c34d6435e48df84b247d22c2c4df217d0fae4c3874a83930df427384df039240aa1dfc37f06b312f446f41c986fa072426f9156865b12fc15b8303118e22ec14541c9839216141be84eb09be12fc25e829f1ba2104479e81b5065a38bc3de817d0d7a25ac4b789a312f622944708939077e0eec2be83250a3a0d641f58db10196081a1f5c037031e02d4078435989d6137c718432d9e7a137c0f1832d02c605f47a0432d9e7a078c0da8411053e137c25f84bd26264c6435e896b12de268c4bd88a5118e238449c83bb1f7a15f420883bf0ed60eec26f8303060a081c15b80cb229e0cb47898c3c865b0d641f5823b022a0cb2469c8d306894c66208829f05da12f43d887b70f7a45947a08fbd028e224c4d088c511464c648af8723227e16e4105531986060c1415b8259229e3292989c411053e13a426f84bf097a458c7a487bd0d7a25a44b5896f1342268c4bd8893114a238449c9331028a0efc2be803701520c9428e80ef0226081a79ec29f09d213ac26f84bf097a4c4c79e8e2f1c6e1ef435e896f12f624e42bd85b90b964bfc71c531382ba058c0ba817d26173d049218ebc9e7b104414f84bf26163cf435e896b12de268c4bd88c711c20c0c1dd82b706f6029c00d815aa617104414f84e909be12fc25e930b08220a7c25f91631e921ef435e896f12f62384789530b9e7a1af44b7897b11c224e41dd8fbd0af6172c89185b925fd448e1bf8f4a9f7b0dfc7a04f3d8f7a3b1626f91509ba30a7c2c2837d09d6137c25f84bd1f6a37443de86bd12d225bc4d0897b1126238449c8ec5036a078c773817126153b161be84df09d637442c28fb51e7a3b141dd837b06fe3b9c7dcc15b1f2f006c0504f3d82ba05c40c18ee7248639b2762c37d09be13a47de84131f7e1fcc2c28fb5097a15ec4d7c5b90b6507262c2837d09ce137c25f81c9114345746bf92fb22d107262c2837d09d6137c25f81c919b638bc97d8e3483930df426f85851d8a104498e837d09be16147629123082212fc25e829f039206d40f181af11421ef435e896912d625bc4b889a1134625ec4a28893114a238449c88751e7a3ee2450cd7d1e3e3d020e4c37d09be13a42c284eb1d8a3e5c14f91230822139c17680a505be0ac498981c908961f7458e87b70f7a45920e4c8070fe603d454a8845153103d60d781b3027a02d42db815b071a1d543cc854b01ea0d2c2228ac7163e0fcc3f381c9135e252c450531389be13a47628f9725fe4c4a891c17902fa35f27cbc4bf22c64bec6c24ec5897e3eec7da92fb1a3938c61bf8dc0917b02f405c854a91533b149218f4a8b0b0df445484d90b7213ac26f82ed1c62174c22588bd19b638d46e88e3902f210444e987b70b0922f62dc8e310ba6137c8918411117a360c14e8179263e4cda45ec4df0b7238c42e9912308220bb425f829f1f2e06d40f193190f6e1af44b58971134625144528875266e22f49a4c1631a0d3e5e2258f9702ba05e40b181752683341c9218cf09f2f0ac42c18a949c6313ac27384df1afe45a47188fb7054205e42088f97263f21d4437894513462324452830304160adc0da80a491530df445484d9263d237e1dd8147238e237a998c4e909be3d248578ec2a63f13ac26f84bf26624c7c66d8e351ba238e415087b725e24cda998c4e709be12fc6bf916d22d20a843db92f11f2d4c7e26f912308224c4c98ecd83053a4cdc43a894511920c0c15b80a5036a078c78f8f46a627104426f84bf053e4c4c0da81e326321edc35e896f12e225ec4a288e110ea4cdc68381631e254c666c38f1f1e954c4e14f841105da13a426f84bf014a16cc15b93130f6e1af44b589a326794c4e2258f3522f1448e25f8fbb1f7e347414f87b70d7a25c44a28875011205740b6817f1dce39ac73648a986fa13a427584e709be22a48b48e3522ea3eec9a681b503c63d1c78f84d91b053c7e0b184bd053a4c4c99b48a989b212fc14f88a90d7a25c44a2887506fa13ac26f8f971e3e336c99b8dd09f2f139c26f8d7f266e3eda78fc37d053e12fc45486bd12e2251443a8f1f12d2268444984df097a4d340da81e31f2e4cdc683816326153ee625e93371a0e058c8578145077e081c67880a9064a044c0764f979a3a3b9c0b6932c9e3f13a426f8fbd266e3612454c4d9115123d6273915291530df43d8829f09d213ac27384df09a222a47188cdb1c6e374470787f302f202247c488751c66251439188c9224522a63d884e709be454c268829f09d2137c17684bf097a) (ReplayFast.packedGroup 6 0x4ce405280a1044e08ac1fa805900ae0dc42ec85b1265e221a036c1c9017a0df444285d1099e0a7c27384e92312132c1768e53009e4ce405181b503ae0734158806d0fba084c37083810f6e111c10a8a9a870312fc8cf8da11ece1ef445c421385622c4454c8b4d04260e6c58c406d809e028c15b9339039a06d425f85e10e5214341c084c9091212bc57d806d1d571ef435e4e5389ce13a48c484cb1ca632cc2738d8b053e12fc99d92fb0f6e467a729c729053e393e1769346967b009412c808724320c1257dc971128a21d4996808b005a3c92223c29f05da104c3db8b1d16aa2cf4223881306e62d42442c1c9099e221257ccaf915d6204c57d4e318a463b3a442c1c9017a0bb444282b11baa0a445054dd58bb207644644885817a076405282b726720df42748dd5110a369c8d88ccd053a104c012808724320c0a442cdd5039202f426581d926720df4274829f110a364499d8cb89baf0ac45a64dd5839202f40ec80a100ae01642ec92f304564cd41164ce181de06c205ec1c9099e02f2036d19900da440a05ec37d017a33842e84dd1809e349e019807699c30df405e832d19c134963fa82df0dd133862738d8b09ce12fc97d917a99a70ff41c745d189ce461a1c0cd0d05be0dfc58840bd83920df427484eb070234942e88ce1099e057467e8cd303c605540ab801b017a02e4053854b05be16dc3fc838c9a4b132c6708d25099e334e669817902fa337a669cdd5030a334a692c15d1a4a133c67eccfd02f2058c0be8d0a9a4b078c0ab85b326c64cca67ecd25030a05c467e4d259a4205b47754ce1899e33847e981851a4933860bc817d1b35329e30d8478987b1ca43f98bfda5fe2134427876d0fbe1d5475548e1897e12f43de88e093f31d4c31d86ec92d728cc5158813145d0e061c084cf0391232605286e10b650e061c081c906fa13ac4b5832d13f233847258dd7053a0224208887510ee251447288c9127a0c0c15b8bfd26d2394a5fec4bd0f722aae2e5857a93f30cb44b58381039227e4208829103920bb455581e3035e4d9c9b94aab85da30ac2258c3d05da2ff24fcc2ed1fa2348c14e89f903c606bc9b3844b0fba3f9420987b9155527e6691829d1fa20bb4615844b0fba3f9420987b9180125ae1c081c906fa13ac176829f12d610441968ca71a4e37441be81c9070225ac1968ca708220a7c17685d70e521fcc4fc85af07ee1114086854b06e61d443aa87df108d349e0da8411053e0bb40f181af26ce112c3ee8aab0f6e1ef46ce8f1f1ec1329e208829f09d60bb46538d270bae374622587dd19563002693c5b30fe6112c3ee8a3119571edc3de8e4e994f104414f82ed17fa175c22587dd08220a7c1768c010f6e1ef48c14c3d8a1227e25fed2ff089616cc79a80a492d70a7c1c081c906fa13ac17684bf065a30f45fe81b503c606bc9b3844b0fba25ac55586bd08263bbc9968d26987b12fc66992fb1ba92ff699c8bfd1857175c97f4bfd897e30ac62692fb17f930ae14f82ed08961f744b5933b1a4e104c600c2b1163925ae3db87bd1fa90c9619280ee91734cb435e43818392133c1c048858f6e1ef48d4440f88220c0a1c0c37d09d2464c196837d09d2103c14f8380881f13a43de9046870334f425f92f8865b132c0e4c37d09be42fc1be84eb09be38b40e4837d09ce137c2078381065a07640e68f4309b205c48ae43818392103c1be84e709be12fc25e832d036a07640e691691e861364148915d0f7a0e02196c1c9081e0df427484e709be12fc26c93390142029400d82b726a23004148888511be0cb4655934f1879221625f916922ba22147a1432d86fa137c0e4840f09d2300445c832c91bf30ac8b087b911bd0cb61be84df0522103c0e480a100364d4405282b709b212fc18188c7134625ac1968c2b0d790cb6148832d194b0dfc7a34c2b8f6e1ef479d91649173103c0e480a100364d4405282df06fa137c148805700b2104c46f838b056e0bb425f8c2b0d7a104c203896912d626844d188b9118e0c0412c90a11e963d141a985db0fe61c8c3c6884e98570e6c15689fc92b726644ad4c018142006c9a880a5056e136425f917522c63d2414f88858f7a4d3a207c1c906fa139c26f840f036a07640e68f43052235fc0b684bd2629103e1be898709ce137c99c840f02ba32944428c0102da05fc61e9243185532960ae8ca51afa05c40c19340994b05740b6817f030a4c2a442c15d110a35fc0b6817f1e86490c75f4885994a4d344428584994b05746c1816d02fe3d1c9218ec0910b0a443db88849197239446548a98456089c1b884468b0b05746c3816d02fe22a2207d33906fa137c4c3829109ce12fc2078c01194e32ac2c292fb1949161699c84bf269a32bc3db92f8881f103c1be84df03920a4427385851ba245746bf91690f7a4cea6e8c37d09be40bc1be81c9081e161426f89870522221426f87b70f7a373c8b248a18292003c146458589be261c14884e70b0a35fc8b4933b01121ec43db887522da25142ef88c906060c1415b8259014e459c02c80570e464bcc42687f51941161626f8987269a40bc26f82910b0a221699d8d308b0b137c3db9032881f072499c837d09be261c14884bf081e16146008ca525f632aa2c2c37d0392261c26f82912672103c27384bf11420df40e4898709be0a4499c840f0826)))) (q (q (ReplayFast.packedGroup 6 0x19c04a8113036a089a45ec051117923d621582d90641237e30d8694917b014c1a9486b90d603aa454c69d0db5224e98b806710ef0d848ef486b803601da3efd25304b5161e2318585a47e1aea27bc48b005a0efc27f4445804a111225dc8e510d511161ac83bf922e2bec042437d892213fa1acc49309fd0206137807f80fe005c04042f78f7a15ea046c045262d01b604690bf00da137c38690b88523016416e80a284270da407440bd83ba0d4a046c06d011a02f447a808d00da02f488f40f5a6da139c274916a817b137c270870d22850236036808d03b202f41be84df09d2333c07a87dd11be029416f82910142006c1768a0f05624d441c58a2722461c2c65240f580da02340ec80bd06fa137c05284e9199e0b7c14882ed09b2175415888a90b16283c04681d900da02f41be84df05da136415885d505224ce42c28cd1140d02f604681d90142015c02c80a500da03d41098f3b0bb601b437780bd09d245d438391710b66176c979822d0fee1fc41a98ca1246a0de43ef874f0eea46ec34942138bb60764050805700b200f499c86ef269a13649a585b1017a1fdc29c84e9195a45d46c2802506a64bcc14f8707010e48d4116917110ee0de465088e50f6212ea07ac08d00da137c6e780bc811b01b407a837d09be3204046817902fa32ac26c8e4e811b01b407a837d09be3204176844b0522104417689ff13a6023415840f5888a13dc07a815d0ba232ba07ac06d09ee0a4422284bd01ea06d40f182130b720bdc20883bf1baa0d621dfc411097a0efc1bf814711262684451820a877f3d043de8f4685ef355c17b421380da13dc10982910dde03d40da81e305da44fc3d882f708220efc79f43599e823ef41ac42f7897a24ec77382f70b0d03d607a82130fe613dc22292ff0b724ce414888bd0822447c6ad8934917b4ce41488fa31aae22f207ac291088a0bb415880f503c621be0d789ca81eb084c3f982910d96111440382ed10de104407a486f84261fcc27b8291088a355c4d78d588fdb09c41a944f780da137c43740f58b1e024415889cb035e078c05282df01e9111627b896f269a078c22284d90fda05e49a447ed9a3a05b4773444589ee25bc148934d05da01b437785d3227e078c3f989870b1e13a40f384d908891e0e1bc884e888b0e2c17682b1144a201c4e58a1113fe27f42c483ef0fda11144218a0313520dbc50689ab13da1d7433289930f05289620889fd06fe3b9a4b7c98709ee25ba46cc34511de23624c3c4f70ba601b437782ed017a4d34148913f036a078c3d890b5130d13de2e9806d09be1c3427b80bd269a079c0f1838b1e720dfc5124e53909a4d944274e4fa2c21c2c8b24dd58416329c2bd493b877e3b9a45ecdd509be24d445e48959346225249ac4df097a3b142bd893b126a25144d188e3114a0eec107837b1946045c75d837f1e7e063c0ab48bd897a3ed42bd893b128a238c1dd837b06fe3b9c0ad88bd0b6d375626f84111f65356e26f8ec50f7a455a6acc4bd1f6a481c68e4d579f761ef47da4caf995e05c40be8ee6995f3ed40b18f40994f49b449a49058d361a642f9863e897712fc25d8973120a329a437c70d22651616036837d09be0a442d886ef0e161c1c6c38caf0b0a45cc012808910ee21bc47289a311f6241443384d109be32bc0228539097643d4247846308f201a42fc861b04a63432653c6bf0bf21a6c3498489194d354e3c588509a1b12cc34a4cd1904245da667d27b22f132ae6c1870b1b0d32067dd870b1f7d261e7d18f2f08220efa1bec37d224e1c548a6437d8e161c34895421380da261c05ec0bd224e138c8a540bd8dee1c34894406d80da0df42758e0500da07241be84e7017a057410984cf1aa6320426590cd02de060478c83811d4132062738f8f02f6132c8664213817a057403681c90426133c0ae85d1099611722e8c1e30ba1117622e8d171a0205946a8445d88ba05840bd8f1688bb3e340b78ee0817b01b41be80bd08b901ae12c806a9803219c57dc9a310dd117627390c2817b072426780bc865b0dd41a940bd80da07241be82ed065a02f42ec81d9267211746e78dd50fba0ac457d8d511aae356c14a87b516992bee1498a0a88bb13a486c8d5921a632041508089267621dc47288fb15f502f6196806d03920df417680bd1956345c6a88d57052a117422587dd1ab610643da8c0088bb175c22e4cab80da431c15081c905da32ac28493469957072426482a106fa01b419680bd05da11743ee8ccf11921c940f181af13c22c447c48caa999f0a84727445da6ce117497f4caba1ae1ed48674c3d8832432a588d0a50f6a42b257dc4e90f6a436c26490ab1f1200b486a873725da122428640bd89d24322036c37d00da02f4442c4e709d638f205ec1c9099e22140ae806d017a07241be84eb09962bec0c28171030633447d68cce95f7057466f816d02fe48e46e292431b6925c601784bd0976148c2be8461127324e44bd88f6910b072426788849173148c6d9488580da0df42758e41110a0df40e4806d09d6337414f84bf099632ac35e8971128a21d4045802d09923842442c37d09d613a40e480bd00da390c2ec84cb262230f2036c0bd03920df4273806d02ba084c0ae84cf0996111c0e685d19f2e0552223c4471b2a05c4686444782da06147ac4381839a490a109c5d903b2) (q (ReplayFast.packedGroup 6 0x4f8e99793b9110624f29f0c1b501314d6644a9358a5cb4b9403c53df849617d411b53db809e25f44cc93daa7bb0d4c9edc12f1ba1479634e91e48fdb09a43f652158d4248529ecc1dd0a914f5e2ad93d589da21524bec0a112fa028a9e9d39501154f4616e82df06a54f3e0f281e706a525f6200897ca79b14642a5532f8b7e4cba46ec2b70145150e4338afb1e69146e2a1851a919b2334194474b870a23743a553cb868e07aa9e4c1b90ab605129b7c17326de4ea279ec4e91e7902f60f080bc924b149c488c92512214f1e28785ef0a4e180c4a989229dc708f43ef92c29253143c29e85271dc624a29e2cd570b6d4be62aa81b725f205129e1c12f11794f0605480cea77f046c46c893090ff4ee410487ef10fd4ef60938352a777017c1a953b989de06fc04a53b7891a4eb29dac04b09d606dc0b093b3812a4734042535f87fa4d7a9d8c29b12954ebe01f8066a75b00b42ff93aba72a02129d4c11700cd4e9e94490aca74b1f8443949a78ee6269a9d1c1c112a14e86074877f01d5334e3d58cd2a73f076499c539d85224b1499c539b86d20cda9ccc4e90c3e11ca9cbc087272b4a24231539390f64e4657d8086a71f03a4075877f066d4e3623b938b856e186c37353898c52244a9c3c6a712114e164848940a70718e49c0c7570a914dfe2778ec0a6fb094c034537b8e363c7a9b3c4ef26cd269e1b6879281e711dc4d38cd081db03cc00c80eca6f34ca46009316a6ef3b1416d829103ae074c9628267087a0c829bac5ef047a18943b3937392b2253c301537187f64d7a94cc16725314dbe6008084a6db0604291928aa6cf070404a536590da4d768e5933aa6b325042d15315806a4c529aac04f0422075c0e99353933201da3e4c7c90eb1263643a886d23fa472c4c6534f8a4611829a6d33b10f62bec044534b90da022a9a4c851109e1ea4402460b87fe1eb440246078c16181a9a3c6032683254c486533b857233428e7d1cf1d814cde27882cb1d810d164ae8344a66b0adc18053338142015c1a951d389e2474a998c28102914cbe2a78578a39304c48e4532d8c52021298fc8fd11e14c7647e8476a5974b2c98853198fe64c128fdc02f23f54c56251805500f14c4e3f985aea62302b40b58144a61f041c0858020a61706d447892ffa396025297cc89910fe0252976c7b50e161b0296fc6b10af94b2e6df90aca577006c03c52918eae185a240c62f090149f6478855510a949ee3da870b0d7949e69278482a4db101c68d52538572494c43d8096a4a722ec35082b91212004c144524b90ba244a91ccca508c547de15c91f71ab5485e2478460a3bf477c1445211926615e2903c8bd00ed47ee35d923f2159477e4608912a3a700fc8fc51b9888608928d8c443045946a61f58958a2f34b7c250801708d9459e32c865b00d144fe0c39242a2531d542a5512784de0c82891c53908f5436e02d82b7014d43662958758a1af110c3958320a19b0604015808aa1731af485ac4c50af5393e0c38e4e8387070c46c50ad8a461192850c8610e953f963f9884c9f7b04a44cc4fa38c1a1b627c4c03500aa128c03d4f45a38e15547a281449ecf153c42a4f4ba38e15540a48f458022215270ec5551c393cf630f84769e731b64306890292df10ac4b74f35804a0212693c12b1a4d3cbe16d80a29e4b099c1904f1f8c5e1b9a789c55b12a13bbe01f80949dcf0a849944ee1824a4cba762c2db01493b0601f809691db1a8414547bf91da1efa750c05b014d393e05a80ea9bab021c00080969ab71a846acc2b90515355e3d683ff071932ae1618cd09367070494d89a5801202524d1c69d05861b6a4d0c05b25bd2666132826b06a5264602d80a0931f00fc43691cb012d263604b800b0511224e012889290b7114442d498b809e485a4c4c105265d260e01691fa92a300ac655444589be11121bec4df06f90d6626f835892971144987492180664b2a447c167111d1186228846088cb1144232445f88a2117a231c45108c511ee229847a88e7114c239447988a611e223bc45308ed23be32291b888eb114c23a435787ca0d5a1c0c187070103d607a84df1241237647788dc916f23bc45b489191de2242487c999121d23564cc88d491cb26644a8485d91ca2172460c8e511812276472889c91132394444488391ca220a484c9a3121100564d18014925f252c497492592962492483c94b120d254e4c1895287d726941f5494f934a253a4a2c9451365238e4a288e290af264442b496593222592480c991120121564d0885490a726844294975934225d249fc9a1127d1d2e4c7874a922326343a5490f93121d2a486c98b0e95131e48784c69217243426349099216131a46bc911098d215648484c6868b235c1a2401590aa005242ec85d0029215e42b801490a7214c00a4d1d88a2126c2ff80290b0d334627591d2999f146495d4caf86ee49f24bdc49b242120fe41f927892f31a1c92549438db616944bc897b128532ae0b380ad2522022a652c8f310cd32060e58352935304ac6e8826b04ca4b144d4822492fb0b4c1a9460d928a25f2304c6090c1a1d62513c7e50db528962ea92d493570b6c37349a9a58a10ac186835300ae027a4c3c2b70db121ae095886a92df10f445e493b8096114c433887b11fe019c0348095012e11d407c83f10476224a49ac86710f6) (ReplayFast.packedGroup 6 0x447c24c90deaa8b123c24990ea91d743f4899848f196d230e46188eaaa6700a491c954081cb0394a995543887608aa238c471226103fe08180ff0041550624c802900cd54ae2728096a56f139401f92b7012d54a6a94952b190954fe0d1953d8fa61632a9dc2a12a6154e648a84fe9367471c8e584ef136554de57d891709fd54d62ff849708c54eae01693aaaa671dfc19d55319fea0a74800552faa3e34ea083c10700410bce01f809284c30f9c179823b04c154b627280988137012c275809aaa57126c24a90dcaa53125c248849d1905549e27284feaa4b4acc27f5523805e1182578c4ff005e52d2570caf115c1548612c8c62aa3f0a8414f8d2aa7e71d7c9f9551d805a2164230551b89be13faa8cc03f00d1545e02e8484930711444c154438606072496e9442a537472c66851c5a38a4a6aa8ace41230e3b349d18f5295ef125c24890de95e32bc457b86670cb22bca57bcaf115ee19845f54af18cc619a432e8af095c722f403e4ae195c22b8c5d6865f17652b8e32d8665175d2b865708ae30cae2b72a89c71306f9544634e84e310a9543e3868500a5ff00fc97f886caa1b140c35d84890bf211b20e3c7f3038d542e15086f70d7954260da85b0a783044c9e0550782de15540a25505806201e2a81c181297254069018578a9ff530424594fd922e53ee479934ea9f3153c2708908a9ef4ab4a5854f5809611daa79c40105c553c620084030b6553be085810100f153b60169462a9d701e403d824323d553a6900857ea5e34bc404554e7886e0c7aa72c18d02a9538e0258474a9c307442d8500fa01e407ca6fc03509464fe2a6ed1c926a5536e27686a7144d034670e80d1074215f2a6cc7bd0af94c462aa9310a9af24e42be54d5887608baa69c12d087a08baa68c461127215e2a67c1cb297e22f49a954cd825600cc2158437087a4e3c45e80b326a5532e0e680a0a993073499c54c785a64722a62d2ad0a01530e012803f1d82025498b806707e203dc177823b11255306245944ca97f04bca5ec32f01d152ee350828ca97300ac0c08084a96f011423a54b5a5661182a59c16f296300b404254af88a200b42918181010a21b4438887310aa48f490094ada5be1192130c35f04c152ae11e864904bd52a640187fd068e1d343c954a78916123c65154a58dbe528e1278638929b22444a648b1804209241a9426184c222c421054a185be527e0eb80a4a93b0aec145549b895201548eb5499891613f2923c979248e11b2a4bc84f109a1db49164bb188a212644c148358f5220d43ec4adf80b6028a20ec80f07d2107229bc74d0ea2169c29b46538ca62b8c56f864515b9194e5d8865f0ca62eaa5d8cbb10c922ebaa4ac70d06b1524e27284ff28a6025aa48c7a910014cfe2a7933ea91f07042ad942101293b8e4388afb247a3b8c231548d8e421b9aa45c4e30df613fa485c45312155226a298cd0a90f16ec27d5485808a3cf437d9483a8960d62a40c7e517bd0efe0bd83bf289951fe2028804a8fb171c37e84faa8f7159435c54798e2e2604a3bc95b12561d2631287490a7951d6119823f051108d611a8233129d3b8e022886711fe019c034847706c23b8aa05c0450a9e502a1fec3fd2485253e12d894f0c0551ce022936f0052114443388ff122e019c23a84fd022a170c1008085251621c4494923d0ece118aa38c56308c151be0ec822ca6ef1c9c9bb546d856e33424a7c94f115d51ae02b8966a753009c9d450d98a5e4362a34c18f2485519ea3292ad28995196012946382f60212a30d44909f9517e97f8864827f22ec57d86a1053624240448087027e0014146545d898e48042bb4fad830e3eb2459c8b304b5516e221822e9a37346c033545988860c8aa2bd2ff122951562e481b709ca513c27e545391062472a28c8551229513e48a91cb1ddd51362e484fc92173cf434e890aa89312ec48e5431a86211da222c4df28921112192c0a90649511e022936f804a4dbaa1fc4df004a50fc9c89446a897240448c5447808a219c47f9446a8930114042886d10e223f4434944788ee193c0465445a57a510e48d84fea8834704043543f804a0df4a1ed2ad010d50ee2aa8908a8730764762543783b216caa1ac02b010d50ce01394318c9247d2a17d1cb118950b627781bf013150ae00593fea85318cc1a9458788a217fc3838586a84f472c8ff5425803601f2a11c8f308c150864418912a83f00a4275848f1dde4a5694a84629f473e8c46b5385a70a168a68ec7071a390e3e3d5838ea83b1a84489889d11824fda90ac2952429506e129831ca83313a49c35417897601a2a0ac97d03cb07940505413801201929fbd3f7028950463508854a81f48cc1c6490b9202242aa05c5530aa200a4247847500ce03e4a05540d8c6e1bb2a05c46108c611d423b85210bde47a2a04c6a11211501e99c8401229d50160f39338a807168c29c8482a8030b0c04c53ff8d420a5414453fd85724fee3508288a6bf05649af8154a7f30154242898b09054fde0078288a3f313c48fc532f8a464d3c49c932ea7eb1ed42e5857ea7e70d743c253f1859633429f7c639090d4fb647b88fb0fc212ec9f5c0cf0012019a3d6c7ad07fe1ffa652c03f005e4ea4652934e87fb0ff40ac534f805e4d3a9f4ca37149611c452853e783c64ce29f2c5150a6921fe0df85bf10fd))) (q (ReplayFast.packedGroup 6 0x597e38682a12bba4ab4af2565d91e625da42dc61f10b5596e01a84ad23dd52263899488acb300cc43556578d562152857c15f215d50ae48a91cb122e22ec15c942b2b4d595615b8ec0aca713b47d14935807e24d2b28c0f71125593e06b8020ac9b13842dd84fcac731384b1c564b8a9e15eaa0bc2a112954fae24d8259282e25ea444c5c9093200a4291811702ee4b4c25d888927d559260c78e6aab0356041ac56478ee21e3ab22c4e30dea13faa0dc2b72835590e1598a00ac83114c2a784e710a958fe24a890aac7b153c2be540389de500aa27c4e5289e513217ac8f111f648f48e584bb1232025c03482f509fd58ee9a7811eac73170c27e54e3891e538ab1bc4e52899505ea0b88faac6b1cec28656338a9e4f527d5c4511f5558c62488f3cac5f125479e562d8e0a0df2b15c04f1e5d58a610b8448ac4f0f249b85625816a054ab11c61509a61842b10c105026933f6401926907f20f8222eccfd08b9587e2cb8122ac3b08fc36891b2ac371d6c32f83630f09265e4cb877786ca1dda0f8c10d03e11a2e3459236ac330d9c3bc8336ac2f210c1b991f0ac2b1db43c7561384460c8ab08c40310051fae407879b0fd5583e1ef960d87f60e42b05c1d503b64d4a97fc4e525fe3cd2143c67b0dc9052690991c705160a1c262800f0291573627895ccab530a6c81d528f8aaa56a494780888f4b1e943f55609837e3d3a2a1c025007e150c03448e78526239a3bec3690ef9581e83184972111581632d93aaac0712948eb47958ee61e52afed5fd02892356023804911a9473e43691cb10ea47f48e756018e2613fa3cac36d0f2957fe1b68773066d3126275938c877b05b41bf808b077a312443955fd897a0252afdc2b7064157e6afa95f79dd205bc7e055f582c205ec7a655f38ea6183aaf8d5f102c2059c73755f19cc205cc77455efa2821af294fd29f1159492e41b85b2850b1d543ff428185020a149254dd3abde374c0dc8e3cabdf07040db8fc2a9df0a6c04540e586d603929a6c29326993e5e0e68f9726a14b96200807900f653bc972812f04860d4aaf6c771245157ae3fb81db0b6557a651f95e7a45648dc03f49479106251aaf2c17b011156ce01895b2a91352241be55e386020d7c18155bb853a0614044468d80f21a3403b47d589ca00fc12c849d2b75010e3ea87588083010402155e1ab4e54e68e59538a85f569ca178300abbf0ae418055dd8b921402a4ec6a72939576e3e18758ab7b011424995bd06b157661b58334abaf08dc01055cdab9a025aaeac05500f53d2e1bf86a71e95574e949857aaba30b6c56f5451a8a213eaae7c04703760252a2fd45f00cd5736440860d0db5572e00e86130909572640d86daab8f13a4aba4f3989d23ce4aba55c5894e570e02a8484ab83044c2dc822cab7f139401f84ff2b7b512403455bb89fe512498b55b985864c9690d8088913710dc99244c38982004426195b506fe226c8fe828cab6f0684152808eab6b0dfc0b88148817302e40e58154ab67068404755b180b6475aad7c1911cd556b60ce843b07c556ae059812701dd56a60b78144ab4f0ae404b55678d4e559a4a1c0a1014606d415b8942ab4b5314a5c55a3842a2642ad0c5bb2b3f138428052cf89fe4b3c281559d89c61384887547389be51caacdc03508d956663de869d25e151f6271934f256651f2acbc23d2b2b17bc31343d187a21f72a18c029122e245448c88f311fa21a4a188462ab27138c37a8500ab231c4c281557b89d655ea68ec6a11a39563e27184feab1b0a4c043558b8d3a1a949a35589935a1faaa92c4972a4a54d29c6c04b239623f49c6809691af1a8414c837f098e235c44c91fd0292003ca5d55878aaa05940a242f782fa16fc2a782f6ab0b05e40455583852a1c3435085012b03450435d557f80521264230557d805a118234fc5ef0bfe1a7c8d491b2a807153c49f91cb0b7e4ee40df803d280555ee47e91cb0096538c04a95798a725422abbd475236555d60228476aae70a84043557185424ba2ab7c0a1045a015c02c92f2aadb04342a4556b82f64cb62bd932d127955a69478084aa031f44364521daa0202221a1c7132439048e07e80de823b048c1a1811ca7771e6c3f3405d80ba4eeaab3c7e50dad55963878502a2df45bc2459146aac71cec34d5561893200fc272886d10e2472c4348097012a01a4aa080f707e208ec1b09264a8c35184033555f8b82461aaaec045091e019a021c04324cd556e2878526aab31c542815553a2ae554c87e48d18cbe09544684879807e139477788792a81555e0b094b0aaab016c2415553893232da224c37108915546082854aaa9f126427e554d89c61c0427f4a19872e2862aa5c4eb29c554ee27284fc946f28dc521845b149d54c60d380ec8eef1d743c345818b021ddc3ec552f880a200a6a5cddf1bd617fc6f640e3890a152a06cc0e301b200826a0ca0709f228025afc3ad07660e8c5af4aff95fe0e7c548839515290e7e57f8399073e2c02586cb231642195c5924aff95262bfc1d48b0c96072c0c598d53b2a5d2c0e581829b05323502581d5311a951d96aa58b310eca2c0aaa5c76b0ec62c226a9d13321fa122c8ab47cb8f96354aaa4c1a307c1551e5899547052e34eaaa3c2991627551c58e8b09072a2c4aaa3d547161a0e84580554787360eac57f5545aa8a) (q (ReplayFast.packedGroup 6 0x1a9c36c532789fe4c9c1805769834a023a8f3c033024e02cc075404d809a479aa98c12f065e54c2bb3c6a12da55d960c88158aec711dc23986d7009a54443d1859b23cd5d86350829523c64ffc18095e3001608cc12f8477115a255cabb575fa4ce22b412f575d82020d4a207c29f081d5d6e47e8f3c8223049c0598110aeb3262c699914f00624fe4254903b1fde1c3415b90391dcb17fc35082951dca00142c2575792365d563069726aea71a742c257518aaa235e0b888d6ae9f1c1437a909c82c715540b151ad8e021c4c8d64ee5a42a3b949ff574d94a65d2e2e192e6ae93450490a542989522484a148484ae8f13842e184faae8b0fec17157278d4e5c9a4c3c4e30d3a261c75057438606436e0da90daae830a7c7554fb983c63ee28f1c29523c51fae37b869d0c1a4b7495e82950576479435e86db0db20c0418195e30fd64a7ca5557398aaa5ce2b9fc49919695cf615b8adeae770aec36d573982ca15e24c5c98b204d5cde20c85c504154846b20854f0b7e05dc2919210ae6b1554aee9733aa222452b98d5dd2e5f3d1448a49af8d3a245c4bb9593135e1b6ab96c48b1ad926be3f189ae9317122c4c59018ae5706e42ad85a2918f4a8c463416382c6235ab94c0b5031e03aa9c2c54f0b7e4e124c5c98b0912016c24286332b6253ce4c894f315bd5c9e15d86d8ae47122c898498b93161224b9197252e42324eb93848d0936324ab93d125091e32a2b92cd81091a35aab91c4890932125c2458c9b1ae65c86027803125cb4ce4972914e93171224b9096d100b61214241898b1a615c8624484972e42016c2428483131634e2b90c4992e3f125c65a48c592ea2312b8ec4971b195c6e2e59719882a082a736c17902fe39b2775c04f00b612da72ac2d7014a0fdc18f488f911e39540b981811dd539564478e551cc55c5e8dd84a50c7139660bc81731cb15c560bc81851f695c4e0d996b1035d5c3e016816f2e1e5c46901808a83cb015c0f2570f8aaa05bc2bd570d886e0f8ab85c35100b225f2b84c2d701495c1e02d899103a625f278dcf1b02da06147af4f1b9e3605bc8694f8d9f1a06140c08e669f1b3e340bf8e70ae0b3e4c0c28fd2ae0714542985701852e400ab7fc2d703ae027ab7ec10700fd36fe9a78dbf26215bee27184e123395be656f82d705a6041c25496f7a39201fab7ac4e309be327ab79c4370886432ab78c43d04da0c8ab77d0431d0b148c74256ed82563742b75c4df09c23262085c72102155ba615387d78fae1b22b30d661269d5b9e01696e5a87a13fa628cc510b8e31327edc5bb0b8e3f6ab71c10715be5b8616b969f27b5041e56f82d71322013c135810700e61214241810d237d041e135826f15be0b5c16989912c56013c9fc96a9090e184c08356df809e00cc258807aadbb138c37d84faadb713a4a5b56d989be0114a1856d7852e31e2b6ac4e12da7156c42a56d1a2aa126c65153d58a9e1a9c9ea464990e221a443688fd09ce02343249574ad9f0114b444f438aaa153c7a15415809e5052b66c55b0372051a8f7c04f006647bab65c57b0afe12f422d84fcad93138c7674edf82de3b7a8cfc5c30b9a467ab63c0a103ba25f2b62c48b09fd580624b9600ad87122ca8d56c183c60282b5fc39107f6028ab5ec04f2655567e2e1959ea5674acc28156bb805a5632b5cd2ad2b195ade48b95a0ad6b531404256b383b2029279cc61f1e715ac605a815aad5f0f74b56c18b072152363a687530c294cce962933282170b6ca468f2f0dd20c7418f80a5021610141b791bead572464b2656a9821a0d4ab53c3dd029a0f8ab52c62f29195a8e18e831f06de09e29ded3bd240d289e2768a26ad4312342314107809e26640398106ad3f049c6e8569d8fca29a2b4dc5e304555a66b208914ad2f118c959964cad2b040409a56938f621b22accd2ad2bb90ef614b83bc9e9705c47a5556785465662a47c4ef291d4be60b292f8931700c44c552cb805e4b2a8fbc29523ed298e4c88a6299fb49c467e4dd589ca3752947c16f251d2d7e2769566873f2d7c1cf54c189be5302a99c4992a654e8e2ad93a2888b00942225485893a52124d1c6f7134558a625791eea9c713aca7155b58aaa56d23eac7130fa957ae2ed95ea8987004c2615585804a561268ec2951a3952fe01994bea87f1254a1f548d85b652329b6c45126d9356e14a8d5aa15b00bc856561d87ee58a2ad5c6432c3953d601995aa8fd70fa43f547a589d653d21f7c3ef0f49565e3249596aa7f177ca9f561983a23cea70ec16b1c394b0e32492c28b0b161423143cf879e5862b48c841254132be3b78caead1f25dc36d568d8d4e0a32537ca6d1466207c5375687ad0e13fab45c43706455a262468f3cad0f4acc23153e1a7c2490ab42c41906055a0e24b84632566522ab40c497291559fe2b486b8acfb153c2d1567b80aa4caab3cc86d127e1692369c6d30b4959de019812b1c9d49de93b86e4ac2712bc040873b04de584c28656758be619cc8db53a7805a4e9ca5c55258e0a5492b39c5c70a0159c6228928a819b045c066566f808a5502b36d4fd289959ae26f84932ae959a695984faa65f05dc997415383160e1c0e781529f7b59a403c8fbd00f559a602980512392266403f566783a2062c0aa56658b7e153ca81532b80664caab31d33929e6453ab30d2892199) (ReplayFast.packedGroup 6 0x4cac9fc8451225e44b489a8f311d5a16ec19389332eed554e244955327f2354ab6cc69d0db142e624584970932122485c80312f3942e665a95b119293ad69cf9321192922de06b8d332eb23fbc81d96d9116e40ec38697832db23e5c030845121725e8475a954caf4346249909134a17340ec38697832db23e5c0308451292a42e475ac91b122a18341938eb51e9d5e0eb6c903b116e5b6426c903b0e1a01848c0954d123618348bd8eb589c611640ec93212d6612cc15b8a3d11521d0c3f18eb4adb340ec38684512db25e0c27097a0af071b2c85c903726424062b6cc4d91f2e40ec38696d909c213fc48b84e108a25e0c7a656d9adb2136482056d98d9613642c79321217244b27afc19b011d22de014870d09c213fc48b88f308c617f4abf8767122a246c30692dd03e611447cb84d92db222ec95188b72f063d7abd5c5bb2f534d3c49c9776af4f1a842c250b9808a1c3401484df06b2245c48a891911e623f4434957f2172118abcfc0a1003603a41b38224aeef1554291816b0af15d6606b8d332eee5e7cbac8c5aaf471d54bc7c54b0b6d5d669cf84d91f2e5e3c84290872eb21144a4389151e160c9c846578f9f2e5e94386939f2f4646247a784e305761554bc757a589b240d2bcfd777196e422c26c939f22fe461c2dd84e12f3e5dc427d579f88a224549ea9192aeef5ddc7fa8c6b2f3e13647f8854f09c21144bc6d4092f195e7e9cf8ff2aeef40ecbbb8c5aaf2f450427d578f852a1a843868451281221548ef891712d223c400284fb2f2e34babbbc70d0522528402780312672074cbcf97a32eee5e3abd1c4e108a25e862a79721290d5e3e26c914f056e5e3abcfd33903a6453c15b804f00620a44a509777273e103c825579d809e0a44a5091c900f15dde8e49776af3704ec52d496392c619aabccc4e309c25bd49908cc6af2f15bc2305795852252841b39332af270a7c3de86c0af230004485578f881e410abc6c9172c995e2e24289910c66075c0e996f78fda5bdabc4c90912ed5e1e2e38502ac7724c4448963aa4ab4b0c92a963aaf0b011485cc029217201a2bc1c55b28115e0607c80dea17352dc23b966f01f242e2a43c4e1290d53960e694e4aeff59a49a7577d848609d206bc0d7204d48fe231923f0d7d5dee34e9632aef3145420d80e8aeeb114447e940b10a94fb634e84e910a947a634e84e91211262e290851f23d11e160148117269e148c0bb93ec8cef0fe440140d781ae262c3c28676aec316ec27d94f9122d5d6637a908cae9b00a4a925735922e4b02b90d409122d5b662a794088fbf4b0c11e811b0fbd1e163c28feea9d30adc37554ab8b924212a3ac0df125a55daa02c6a12c814eee9a7852302ee53a447b53758906121c31784b8a6e718dc2435231808a137c0148917122a2464b6c88f311fa21a4abf84632aea4dd403447858f0a3dca561c0b503d51e1662d84d920761c343c292c120691e1601489171236246447992dd0c1a21a4abf897b08c61d9c2fe903511121e142e4935725461c3450e851f25461c3422886a1052a34bca7c927b0f6615d481e8e7f1ff640dc81c903f034a243c3f98723135a4eec56150b981be24b496150a1ab6a431a772cccf01e203ac1b592308f0b138c3c24d2f8d420a5435e45138a2646a2287c50f1a3b2444aad4a4f8d3a1af250fd67f08bd287614f87bd133705f485c48538ff21eba061c0c310a522be0c793608ebb17bc9b986248cef35246898d8f01ae262c5ff80290cee22bc69e46778d96035c4c58bff00521c3415786a1052a34742c28a01141634e43ae86770e4634bc69f805b1322121c2e68a0711a716a42f548b78d3a0a5415d949d10aa1af418195e30db61e841cd851121421072457c4e32a9a245c48d891911e64b7430688692afe118c3b385fd0f0b1a74479957f11764a8c3868451052a0aec9ff828b2e4e242435e95e3060651d400587a107ca1444aa083eb022a234a3aec5fd0c0200a43868451292a137cade8917122a4a8c479890911fa1af4abf85110f3e55d4342c3eb12b24b0a06bc0d7204d1a068a98ebb265e4542207c7071dc90d8e15b840e81af262cbac8d3301ae40ea193c5552a21097eb9984fa81af035c7b9423992d20014106d21327fd065e2ff8f7881af3fbc22c870d2eea035c12f820d064e501c0899339229e5c8415b8075032d0836ba384ff09be44ba0cbc1b50c821c340188061122e246c48e88f325ba22ac0cb820d09b2023c1b1974b0bca08e41478a4f13e219dc34495e30c02294452a94ab13361e12193c1012671065e0ae81b503d608240cb974a84bf035c22c870d2eea00c4027868d09b208e62f2974c81af1164bba80d709be406206bc04f00621c34a0281e52eee044c8a782b7267206d4b9093e70c82018422884ff122e246c48e92a311e64b74455840f041a1a0426c86710d0a035c8f182b705c608e414a86410602578c12f88af116e233c4cf83272c3628743448a1e8d0b1c347408e572e6a3a22340c70d09fe245c479891511fa246c96e88bb25460adc03086cb05221364338976f2ec239ea338d34f20690d8e32085f90ce21a14340845f13ea297c532823d06c61d743c2899b04bd083620c85cd0419035e097803101ae22c2bbbc7ed00ed5dd62589720aee700bca9257718e02464abb7c12f06a55db69a7917eaed7))))) (q (q (q (ReplayFast.packedGroup 6 0x28f2befc02d2a6a38fa143c2872fbe5f82bf1d1510a463aeabf0d0270e7212bcbe857df88860a1c39c826f06460a3c89382b7005a5f3c6f257c791f223c447d92bd10aa18a435f856d01151a6639c862f0d32545cbe38266afbb02e413357db8d3a1bd435e57d98d3a1bd435d4287850e316abebc4f12fab0b2c4c6c98d010d1a6639c8698afa738b42458e1eafa317842864f6789de3d9abe7c4e51d6b021c43a886d23fa472c75a54b5a96a13fabe6c4af0a193ad675a8096af971a5430d87a4af9306d411556578952575291fc6a1247d559e0c29566850f0a1cbe496568eeb17cc3ba869aaf5b15a442a5657af5a0a1c6f2829b007e00b42289329130654744368afb122e409c27a953b2cae5f2c2b19046acaf1394b2b9526af97472c27295272a76025435581b510aa158c2c98f3b22f55eb614d97aca47300fc147802d252a0adc18d82532b7e01a435a9238a617177c22190bf2062068c3e9953f2e1a13c428e80e508c24c2c1145295807e00b427294931d821ad494a54238a3a508abd6c2872f5a5f2624c90268d3318bc8eb86992a2e017c3c683532f8f0b643fa86ea8be71a6c34c85f30c2d5eb66f284430e72177cb9ec02d010e21b48e5887110d200fc033811300d2094c11683212e6f06d415b82f2ac9706d411442cd81ee0fc41668892abf700b4bd654f589ce3b8a45bc8b7109d05261bf816d02924d2a143c4cb050d52b601f886710f64c5c76082532bf50a1e0168287110b0a6c0434287a95a110c39c85e10a1a0a1c3f986cb0912129432082ed203200b44428ee2a95b1ce42f0850d09121294221802d08a253d4147831f0646094c347884f10a2100c3d488052032163c046886710ca2becabd94ad010a562e0ae822aa9eb1ce42f0850d0912110c01680871bca21b4438803f239621a498b806704a6044c190822d056e024e0da8092850f0a1c42754ad9bde4fb46f48de703a215546dc5319805a060429191fb2632433299ac17b15554c6e0b081b92e6d4c662628873240221c491e94ac95571ed455552e5891a463a107c407041d42be0198f13809e4b92053c0a71fdd32660e6822a935f526c7fb49258dea5d4a27ac6f509c65b92088c111066f151c3a8851523ce53d40ce833686c7059c9eb934a831b40b4a4d901681f7094c99a40a7814e409a06bc5bf2c95029e06b802d08a20d8cbe38641014e122424c848b124a40ec1509573031a2bec48b9019215e016c24284f50c3603ea204cf131ea903ee81e8c99206d029e1b180d7014e03ec15fc2a12075029e016903b0e1a0a84ab996e5287a21d457d901909c255c496e891700b640dc28180a703b23cec15b931b207d0636016957315f61c349cf81d919720afc75084e3056e26ba07dc0fb0e021c348c940fb83e600b404880872dca5474a1e887510da2bec25e84e309c2147496e91c7122e464c89a91890a0655c402d939f0b7215bc3d880a71972460415b958b0b1a0c0caf18301219205740c6839b0812095407d8f54a60b0dfc0a447eb85265b921b1c0d7005a5f1c81d870d2ae621d430683630912122c3f58fa500b656c42428fc90c36138cb9347eb86c6035c016903b2ae62bec48b97c7124a1fac857d59320791fae016957310ea24943868afb122e567c24c84f50fd640f27d7d73d2db1249624584892b6240621b1c0d720761c3401682a12dca55c4ab98afb122e140c270954d287a21d496e97c708b20d8c7d28fc31f92016ca4d937513222b7c2d682b7260a0c0c4128fca86c7035c81d870d005a0a84b7295712a3a55cc57d89170a0613844c185fd0c025534a1e886d238e21d496e97c70b9a0d8c81b9019263240fa1b1c7b10ade16e428e84bd2312460489a858d1f5e05741b18f55215e05140a380b10f4224921b1c1e303323a841b190c89f5f06d40fe8faf1d415f1e06b802d207655cc438923d2a6a40e20c9c1931cd554f60d3953c9aa711646a957c58d3a1bc490757c3aeaa23c2b50c02d0bfe5a82459c923023622caa6cc5230a9e5362be0c43b031608a2561c0b315855efe0cf858caf7b0604bddc7b525e15ee6247808c8187030c03357b799265ed6b428982aeab139cb6948638ab2218ab7ad58d23824852ab4d75510e9327e0b09569193d5a162ff902cab2b1c2cb424ebf82e6058475f81e31cbd1a96352855910a94f26127863c993f05849e44c998d3a1bd4043887510da2bec3069511122e1b5c2c88500857f00b4ab98afb122e21d430692bd10da0a8422896f5193e140434e951123ca16e435e879f0c0217f42b28c972f6a32642c8855711521b5c1f582bf12b25652bdac69d03b226bc2d982b7057e1f8c05386d700365654a728959187615741f5521ba43655cab6cc4e32db15ece27196e6a87b50f4a8d57b1805a5492bd7c8fd2cd55eb626f8ee2af4310d4427579987360c0aac5c1a30b191a8e351958aaeb30d9c1a956538cf21d02a1ad53728693eae3828faaaaa74ab4b0052cb8aaa4b2aa79c55b2ca542e602d848515be093ca7940d781ae409a75ac00b27f502de05b8530814f076405348b78dc21b8c34940d781ae34cc45b84890932122c75a906f18d600c49fc4eb589323ad40188c5a9d6b12642458eb52172122422c84511f2e1364aa9870d2eb2325461f9799197232cc02d8adf090a156c34e82b72f07186c7d15759809e) (q (ReplayFast.packedGroup 6 0xc4681e829b08b20c442598a0086231bcc34e8807050e4c844c88adf03ae0adc4018a250fca289c5948b4f12ee0c4434492a3163e2d4c40f8a4e944b5ecc81546918b8213ea142c5d525fa28940ec96b300ae152c2d982d705090a1e143869105365fa49728f670996460cc0c91d525116066bef848923221234768967b226d5f7e8c8849b19754e8e8ee8cbaa513433494490aca5cb5fa4972872d0d22122428685b909963d9c14d82870d52116409d94c327461ed498c87032e1e1aa47a88a0914ba4e9c3ee83c907b24d8476553a39ece5fa4348848925ca530c354845902761cb428685d909960a6c14397df303a32c402a95e72656120c9d1870322f94e8e6678489168638ec8be8ec722f62b849d183071e9a6064374581da2fa123489657df893645f2a20d4412fbe123464a57df996a510624d848f22614b967b392e50de61c0c8c752e58d223d9cbf4848925ca143414d85dd206a1ed4bef869d303e4c66a2086c0a5cb60747b3829b0d221bbcc118489304a5f7c34e92e5226a015499594c326323b3abefc7b52fbd60963da8cb92882293ac11d7e93043132c81a581f8bfe4152c0ecf670d22606e24d9038a43f18bc24095170dca49dc90f527587c249d41ed4f67afd21a44244873b0a1a17642ee829b0d423d9ac0cd22124d2056a7b3c02d010e114443690351bca3d9c81b581789de2152bfdc4ed2ff560563da8a4eb027464465d949b226d60462d386e4afd3409c348849720721a4424c848b2fd24064a4d8c5ab01f06d40ab57e9a04e40f414d802d2fd23792c06d2bd2fb545ce37886f322e5602e30b8696b01348042be57fb8f6a1a7422885bd0a9e58cca2e896908b65feac03c7550fb16016381920ea4fb49f49a757fd80ba151424357fb8d3a1bcc35c5737807e4ebc98b811304a60894b9b8318a8bf00fca2f46918d225ed614d97339306530e2ff9038a95b5cccb2251f190ce21eca61469185361a4276ac4e52a4e514c04c46919bca0a1c34897b4915305fc0c28ed48d2340fc39d82ed0d2222a426591f1086e52b2b28c4c50aed52b681e84f118b64ca457d94aca3e31904354802d0fba5ff4bfd965118a522a6348873b04de12bcb09850d00fe177410f8129025604c41119127056e47c447c92bd0c1a600c379869d09e222a45be880f0d79600e7449661208d47c639d86a9005a020c23185f90d2a558c12789a723e20d4c1fd964387be0aca348d8032ffe1cec1769643033a1a4447d86292652316a348c6cb0c8200b423184610bf2147462d93292e463b8c089901901da129431789a70d21590e365864105da1aa40418c5b26523b8c80c84a52c85600e26598019cfe598481a57ff8e7609bc257850d00fe04a4098822324be449abfdc6f32ff55ff686486410f6e32e49948a411dc6129489a57fb8f6e299abfcc6310dd5559e37995669dc700b477157ed8de61a74bf657f78e124eb2bfac5d90a195fce0958080afdb1edc0bf92f0afbf00b49714a4f8de6293abdac29b050e37948139753805a4eb4384903eae7b1bccba94ee389d63b8ab91d32918024ebab28c2cd2651533e48b92a32fb54e5e2fc93969297125c813428792960a1c81c849709125cfc813530bae4646e68aa8c15891a447a4a5cc15050e46e44a5829b08861cf42f0973f094e00b498585ff08c623c447d91cb0c52022c0ae822f045604ac03a81b506420adc265809b2036598473d530bae7e129c2f0873d088600b4985807506420adc043886d2396334480f530b888600b411791b102ba06d4045886d239647fc80f51b9a3721bbc143930b053600b4a6785ff2f4d533e0169155275b1394b72530b853646e439586ef050e00b49858e331c6e17fcba951b9850e46e414d97b526ff00b42729525207146e614d802d0d5211641438d4b08c623ec3148c150886022c0ae930b26fe177c7179661030a05bc6d890bf1b8204ac01980b502a6533c8dc537f82ba08bc0958db12cc205fc71790bf0fa65942985c02d050e5f946f5523980aa12c260ac28724723054bf6844326161cf42f0809305361cf42f086a908b204ec221802d26fe31842ff846311f618a4045815d045e5f7c91f537f89963172049d73d051e0c8c18f8253056e024a985d68526fe1bbc3958c59005a118c47d862911f24af44788451007e4ca49d5828f054640c4985869d09e240a442a856d0d714dfe62c802d2d0a118c47d84bb0c5223c48e58443007e4ca4034828f205a094c9d6831b0bb60adc9bf902aafe323ec31497ef85364ca2166c4f1007e21b443891cb10d2025404b82cd00cd51060169440a75b17fc016846311f612ec47891cb007e019c9d680690226057412982292e6e0c6ab28d6510b19024e01f8543262e0574432822b2396024abf6c4892e7e5b4292fc8f524bd5f7e3d885750ae62144af68bba982b0a1c91c8c1512970a6c4a54c1589123054b9fc73d2fa13056719849b1829252e143894b1c7d5946af68850a4730a1c221802d2fbe1394a92965118c2126491c5651afbe0a1c01684e52a4a5cfc1769650a47300b4272952524721bbca9397eb922a24648e5886929855fa616597ceaca300b4043886d09ca21c443491cb2a4a5f3c16282c9196a00fc04a965100cd5f9e14d91d0afcb1a847d557df850e00b4bef88fb0c522212a3dc69d2dba51eca8857e18972) (ReplayFast.packedGroup 6 0x4c844c8955503a615243a8832b0be509e614380c7050a1aa4041845904f228a49d1427998ce126481940c7850e031c8a7828705a609e4063804f2dfe58ac14d835f06aa0f9a1afd2f106bd0f9e14d8279050e031cb15922720610d56143829b018e58ac13c802d09e6489cbf2905484f3031c13c96eb08861ce48934279850e031c5128279204d0b460c5822484f30a1414380c7273e58ac13796ed056e0b4c13c829b207e013cb7f844305a20cae3c6933285a33b5c9a485df300509e61428739207d031e14384590d1e0b6c14894a115be5acc89280c70e5a1b9c374863b0ea6230c40040c7a24a0a1c3478f2f007a3b140e682db2d662b7c06390d70536094c01684510d4209e4b428ef9202e40acbe1846284f300b49548fab18c1031e14382850d1e0a6c89282db15be116425a82911d8a1b2c04881f305da1aa4016813b23aa118c5908b5b11f618a404582d119520c845bd827906ea0da41bb83e706aa2a045b58baf08421d7c06383a906550b461768315062e2b741688b7aa24b0a1c9bb868e918712dcb9f435f850e0a14016981f08c623ec314808b02ba416c22185e10e7a08ac11781d926920de499942d187ce08ec1af82d111861082527c1d306a51cfeb69886c8d1f40f41438285005a0a6c3478a4f0e7e029405180591952075cb598adf0d3a4ba4265832104f20ddc89285e126914496016923f0d3a11448ea91492346118c27497c6995310f4962473f8d1e0a1c5278adf0536116425a802d247e1a74354813b23422d6c23189250b0a23c465491250da223f4ae3468f850e293cb59873f014a075cb75873b08865f442f083210d1e4d22b75c285207d4f5e9eb8914acbb06140b68f40949f0a6c52792f0a8834d24a4b922d0e9a2012978c02d247e40e2974c6ef0e7a47542c2523f8d3a17fc3788584a44f260c8d0c02d09ea5a127b1d3d5030a4d2a76bc02d0dea138c49285f90d26186cb6c89770c1a4a8c48d97db09f61ec42dc8850949f0a1c14d82850d521cfc041873b09960b5c169903f088617845278ed705664ccc1a5878d1942213c3e288049daf1cec16b82d31d635bc49994a4f85ae0b4c0ec946f0b622624c004a29894a5cfcc14473f8536409c37a97b2850b0a1c1428a290e7e0b6cb158f628e7f0a1c39f8a290912132c1428ed7009e4cacc16829b149e607c82a848d227a4a2475b4a4f850e1cfc76b8a2909124e7c8a782b7053660b4027932b09961a743798a4f0bfe1234be2896912ea406c51392891d61293e143873f1dae53245148489273e453c15b829b009e0a14c16932b099600b452787b530393b5e1438a29050a3b5c7b1cadf28813b5e244944105a64c844c8805b2aaa12140e9938294530a1c39f8285100e28a416d829129421cb456f96b30dce1ba431d87531001293e379869d149e4bc44b48975144e3b5c0b38f6294531cfc142802d053628a437987030996607c8d087b5247d28a614d8285005a28a401694c32e7925b6b2e897a8e7f0a14143896d25d2122439f9173b05a46e239fd2e9091225b41428807050e1aa46498adf00b6121416d92270e7e45ccb428a5aa2e7201c8b9870322e14ba614d896d050a0a1cb75962b25d15bae14d896d050a0a1cb7582db15be5edab75c28512da0a6c974c02d2d0a5cf4818496d850a0a1cc1797e1053625b4143962b0e120a140168a29b03e5e9a4b6c287050a60bc14d896d2fc21c240168cb905b62b7cb5996eb2dc925b6384802d08b20184b73896d09724ba40438a01062e2bec5148917104a140ac17c489092e12649858cb5305b5bf40989706aff71edc52757e1805a269e14d84f492db0184bf04311adb2183448d9644850b201c14386a9010611641428311091225b439d8a2526ee14342ec89a7304e5fec65c982b891e44d2c13ccb3091e44ba4b6c311050a0a1c4b697fb2fd30a1cbf494a72c56609abf4c4892df256c4c11496d92da529c9cf94f292db4c84b7c97e886230a1c403831126ee0a14354808308b260a414d903d12da13a480c5829894a269a4b6c7b5005a114434e86f3149e4bc44b4896d10aa48f42b58460977f1f945df4f67a6ee40f2142c807050e1aa404184591ece12241428a250996269cab1ccb1091e44b24d3c73b0a1a1764512899115be016caaa84852b46075c0e9821905a6333c2a4924d0c5a1d4411b861704ce0084ab1803b134e03b2142cf6709120a1c142962b2b62529a142cf67050e0a6ca7298230de60a12a72c489050e013c9cf96f904de5bb403d801929e65394c13d159304b122c89a54e5805a114434e982522a23aec1b194e51e7d60960168451091644b475694e506c63cc2a79d153091644ba142c807050a5fa4a5394f33047456424c8cb8a94f529c22c9821aa8a3252a79c69d091211444c88adf00b612140e682b70c3653cc79f849918b55fa68a9849919650a1622c93212a8a0a1465852e5a24e085c04f4f67b0420c42512c73b095e4ce404082190a190c461439377050e0c44b7c903d050e4e7c07a86f3206e28943489026944b1f94379869d050e246c30686db056e453a188c29b062240f414384590de628942598f6701ea5b9c8134f67ad660c2c51e4a258de61a74403828708a24c844c88adf144a07340eb82b706160c2427687e51006289c5cf89770c1a4a8ca04891b149e156c41284fb1df1))) (q (ReplayFast.packedGroup 6 0x319c8dc9227005a118c91e891911f612ec47891cb051e3dc4398802d09ca54ec2dc84d7252a314421c87d110a20c8c34386c8a52b5464a0d8ec0a44f0a3c3988437063e0adc016819d08c623ec25d88f123965cdc91e891918b2476e272953b013216e4be451b9805a118c91e891911f612ec47891cb051e0b348dc8c4f1f7600fca8c84e52a4e025c12991daa37300b423188fb097623c48e5828f059a067421b973718c5319e0168463247a246494a93ab18ce372a8a4c16f1e8d319e6f184d72292379c7d6964d1bd1024e14785f9258a024c63387310d921f5c3d887d1005a021457d891723723dc47bfcf7f244e3dd28dcc19d086e46e2633c2cd005a311e81784e5010a2bec9544093a58a17e414791b30e621b243eb87d102ba024c7b88f7f2bee311c7ba84e50b8e490c01f8c4daa7606d4a2b409382ba10dcb788323063e094c15b809318ce316462e85c709ca54ec0b78915186a472c9f04093856e00b401f809300d216e44328869239624647608cd12a7613c42779017206240ac31782d92ffa164a619cc3318994b162fc828f059a4b1494a87d723a94b162fc828f252a1cc43eb815d1b96452421b80b501720c8c0a98266a55347c46315295859a37b28dcc02d010a2bec48b91b918ce316462e92278b8e54ea8dcc02d010a2bec48b8873240221c4434886d2396150c9d791b904a6044c0da831b04520adc2dc8ec12a7612f42bd9028a3ab00b40428afb122e21cc90085f9051e37b439886c90f621f446f18de71be2171cb6551b9807e0bcc03482b704a60c6a8d9c2cd207546868f88c5ca29336e40b78de68faf1cc43eb5125837e47fa82ac03300f64f0c03f4fab86f204d2771c61b29d139b63d2954b23fe334411f91b3125a587a654c3f90dd1290601693908f871f0c42648c38e761ce481890bf2ff640ca347ce6d217d164e16a8a40859b0a6c4c194c31dc60b3414d802d0d1e118c47d8629011605cc7d58e7d0996164a347c68f04de230c06385f91f56415499c873b095e32a282acee3204d3eae771868f1186013c0199629204d3b8e34788c3053600b427a8ed7ac5640f2654c69b00fe0de4b4a42cd8d1e09bc461962b0536031c354802d08b23df427a8f710e7612bc1664c9b9d9e526c75648c391865ed25d8c19124852a062eb850c91871a3c461829b0d52116439d84af04de0b36286807f1502260c1668a3c91870a6cb999027053600b4043886d11fa472c43a91fd2a3a260c1aa86410d1e13d46f293ad0d5640f4a4d88c320312dee01697d696d710e41914b5badc65b7a56ec4a72ba92a06b48877494830b641a94a29ac6e263e95694ec9293526c6f0491199a21b443d248c389d6012c3d2954b27e2573c9dc9474916b05e40bd8c788d4b099c18e468f98b60a1e9d8828687db10c419043c99d5a42c4bf69136859b1acc5204287a0720a6c4c18287018e1aa4041873b059a3dcc1e483ed140228f426582b30d6629041ec89d50b2705ec0b98e8087db031c7b984a507da4dbc02290188793031c39d8f7313061aa404180c107da280451e84cb05661acc52083d9079227540b0817b26c23bf21f6c0c70e763dcc016808710e248f4434886d11fa260c2fe86012a3a0bb43548083094a40643508045011a019c129811507da0acc347903d0b260b6c1489037014a0c8421893ce8d1f23f422884e927da5b6c34797750a22556c352891087db17e4505831d06461acc16d8a0f207a585c1f642cd850e00b414d8087130617e439d887110d221b447e91cb05da379401f931704a60b3434a861b0f4a406499b862f20790b3601684a520320b347714287850e5ed2449c08715f6245c43691cb09ca5c8c77781fb2a751a3e47e869d09d25b6cbba8928850f0a1c8134593805a53d2210d6db11fa21b2145c73905150fb6349861b2b8d0a1e62d829b005a13d41768641010e57ec143901887cf031c7d24287805a0a6c0438afb122e0d54b1c828700b613d422c83e71d4240f4393862f26ea1bac2d6903687cf0b6c81e4355818e3dca145c43906350a1e8138c5b0c820bb40168451050e139401f835505362ec4b9193292a3a4eb4bfb92b125520d8443686290d5608ec12d91cb122622d404a85631292164c0fd85ce83eb139448b891512322bec8e588691e6a3bbc0fa93ae850f0a2c32082ed005a0a6c27a80872bf6378414d802d010e2bec48b84f5018e372c6f796390e4e18bc6f486eb0fe60a1a1afcafb11090a2e1af8ca306be0adc320802d1c5a00fc14d9723265221d4436887123fa472c4348ec105e612fc07b82b705da4fec145823307da224a1afc3e7181e00b415b835e87cf0adc1aa8de486bf0a6cbe74355805a139494a898f010d0a1eba98de484f31f8c4b5881510362952063c28704f2453c063432b82de395a142c4970916126464d40c7850e09e456f80c709120a14195973f27450cae143827915be529c0634279818e1224142827906565cfc26591d505366064944918286570a1c13c80c709120cacc16982f23710cae13c80c709120a14195973f2fbd0cae13c8287018e60bcb684279850e0b6c063848908a209e49cf91ef2df22894a79829b29ca5fa434e963310da433473e848b1d5909e614380c7065609e4244973f04da0b4c9628991294d0cae14382d705a6031c24486a908b209e439c973f294e) (q (ReplayFast.packedGroup 6 0x49601f88f111f648f48e584bb12323142049c09323663794092896f099a0a2a7b0c055094e4caa192c16f13650a2e19284d7051645521dec5530af50a2e1458fc4864b135c7b091552a3a1474b3b802d010e21b48e3812b00661394958917d0ade43147a88f7f064a0ef27c5c4430fe6525a7bfd0c51ea256d48be4f61825632fc8aa85b909ca4ac2661c37f1bd525be0928de52366024c06084cd12dd325601f8fc5277246124b7d1550d0e32d2092d1b3099a04948d98de5012600b47059397005a25bc6618c951ec242fcb8a808b10da1cc488f91cb09d64fc49c691589ec300b40438afb122e224c89696371f493256661896f04de1cc41538b7b0d9200b4043886d239623f464a911f19a21e9415b861b0636585c3494c95912632547d24cc384de00ccb2b496f8e6209bc019812b00ee00f4b2b802d010e21b48e5896f224e0adc668809709ca447a64ac02d010e2bec48b953b0b9a44da63cc5cd231531de9509617045d049609284cd23651b1e1a382ea824b46cc6f280930182382c0928c7719461b1c63bc02d010e2bec48b8687196258dc6254125a3663794049812519461b1e01697232a3a4ca4436887110d248f423185f92a320d8412988fd0e620b34363845909665f2c88f46c78ece4ca443691cb0e620bb499b91591e3e0adc11a91ce824b382c8d98de50126030444986871efe1b1c398802d010e21c491e84630bf21b2427292b10b722bec48b886d239632547b0844310a221343c68d5718f20adc183809923b606d40c3822d18ee049492f4c79a5ae31dc05a818702b11b1e7bf84e525623d8422187310d8e3e2c18f4c77805a021c43684e518f230fc63b8f4b197131e663c82cb19853e2e016808710da472c27282b7013206d489f8c3f029231da63cc02d1882052463c4f7f805a021c438923d08c617e427292b10e622dec7b0ccbb0b8e32c2736d0cb0b9a17047c74e0b89ae46ca6f5c4bd097e22826e6c0330d92585c349824f2779372e1378731054e5a2a662c02d030a5c446234cbf833a10dc11748919122047a623c7b9267d2dee153950091bf17e446f4893805a021c438923d08c62bec48b886d11fa472ca8e93ad18ce54ea446c6a716f51a1e994802d112655821e2c88d023d09fe3dc857e81270a5cad484cd012507de05a818701d1024e0498c4704fe07dc34383c522a90f4e0db9586878b135c145ca2922f907de16681f7217e431c51484d7218107de1378033051e00b422895a90e6207dc0ae8191034e4a2c9d580850a3a17e44368afb0d92472c47e89170fa20f4c1eb831b056e33441e2828b01de006c03e84a9223d0f1627296372a7602642e681b71ec107de0fb902685174a8434d86930952186c3d2911e83ef1cc4147802d09ae07dc9d580850bf22bec36489170fa258dc991953a83ef00b414784d709ca09bc398803302c205ec77e83c511e248f48e589192a7617340fb8099056e0a2c8c143c5816a118c23085f90a3a1b240ac83c501e11f5e254848284ff311c049827f0fae3ffa633c9111cd91f5e3eb902c90d704ac019807f247201da3ebc6871f8a1394147802d033a04ac21b8cbf044a08bc13581b50b7254ec48b891511e6472c23091ff0132025428e82b7007a135c8f3831f0e6a407c2f181db0b5246fc243427f851e09bc13f90bf09ca319c3988f8b006600b4095831d00ee0adc01e809710f62bec479808508c2057428e886a84ff09bc14782cd04fe1f5c398968b1ee11f5e0198fbb033a04ac21b831900ee089400d805300a21004a5f835284ff09bc147802d198a1cc4b45827f275602142fc8afb0fae1b2448b87d11efd09fe137828f198a1cc4b4584e5005a11440ae84d71eea05bc6e58dcd122e54ec2b8856708c223c413f88549b9b0574137828f0e625a2c22888f308c215ac484827f84fe02640da92431dd1372e43d91cb11e6245423085712a753316662826f059a0a3c016808515f6245ca9386ef2d163dea662c26f051e0b340ae8fc7197f04ac21b968b044a0c6437781b5056e3b52623cc471bd647547024c478126311c6f54c7da566118a623c033051e0b341378c471b9a382c095873100ee25bc1914c47859a0a3c1378ded0e625a2c6e54093805a024c6238cbf217e31f470484e518fe400265fcc4701263314816828f244e47c4272802d275602142fc886d10e22bec8e58869122e58dca9386ef2dd24a5465f51f198fe3182662cc471bd5314e37796932d95311e0498cc5217e0a3c0168ddd09ca311c3988c53275602142fc886d10e22bec36491cb10d2245c94a96372a7631e42e687cf2195314e6298c7f89ca00b40fa91f12a9d311e85f82cd188e31fa954c5cd2a7533168ea9027051e00b4913873123424aa49d580850bf22bec3eb86c9122e1f44b1b953b0b9a3312954c17b09ae31728d0c28f0e62139401681f528ce3134a9d846323e217e404287d715f64682913c2cd18c6311e27282cd005a07d4a9d8c4723e307dc100945ea3ab0a3c1668ded23e24eac8ea85f90fad47c60bd91b989ae379a626c8f111f6472c25d92948127024c85f8ddd18ce314c272802d189a0574800c08515f647c2626c4d7007e13940168ffd23e22bec4798085296611847798571189a490a633c2cd2001024e049903898a34ebc272953b012a044c2dc964a8d0f0b3482940938126) (ReplayFast.packedGroup 6 0x263ca604a378c1a1b5a4bcc26f0961252e08081ea8f8f409c3e392b091db5d2c9584081810223b4135804f0142074c61948ed810201fc8a7804f18a1234e0ad815503160e32040c081008658ac8a788d3020e09ec1879039147628f4321864b147225e451f48d38102010c166802d08b258ac5ad8f73207640e481389ef0fb63a2437d9683147a197c39a95e88fb705cc96493ab15f6196c48b958f20791b163ab863887931cd45b54261824e01e209ac04323650206027826f00fe04d4b7f94c7026a4e7c137807f009e07cc8f7864100860b34b158061013e073410b821904220c64893828f0e623b34016845101023d4c0b38a8d155e2aa4aaf8261153904d602182cd207609bc027807f23de1b140504081a2ea45a47a386a706c5010e2448081215e122402184cd08b2020409a813b229e0b5c16993390106013cb1583c9091a1f6c08396fd2aaa5714080863912fa1d5c3a7875306e20de41b5854915c24f9c39e830b072257c426587d903560f7413e89ca8fb744cc7d2913518fe3ab42ff869d0de205cc95f43c988b212240408043207204d68a782d3099a4ce4b1591ef04de1cec03f850d02023eac48285f32aaa1d442d485488087252c81c80810912013c8f7826f00fe0f2402182a70e620c8c2188e6680870f24244826f00fe044c8f78081005a1164b15914f05ae31344c89555036a040409a843106f20dac02185f30d361dd419187510e9a17e4147854903c616a42d6839110960f7c0ae808b10ea21cc95e87ef204e1f6c10485cd207d1f6e7e497d91f8d010e244826f00fe47bc0408c4d1322040409a83c90862013c242862d0c3606d4aaa914f05ae0adc089802d2c561bbc39c830b0cda234c02187db2be23dcc042887510e618343f782090b9a4654b6c905a8fb7078c9278f73146e1f1e2e18c7880872644080813506d600b404187db1a8207ac2c785411ee23afc04589cb10ea47f48ab81ab11da010c1bd83dc80871f1c0214d418fb6040409a836b03c65a9c2a487510eaa1f646a08f709aa7056c0aa83c1078e0c8a6a0c199139605cc73e4c9b9a82282a63fc29b20411f6e14d902e8b1b17248cf458b8b9645721e4c08308b231fc26e8081079226442449555010647bc137807f18fe09f41598101026a0dc4191873911a648841b583790b1a06a40a6858b03c6326a2c6c8d3020216340f195f1139516362a4924f0ea21d543ed858c9867013c4be48c387562a6a347d4c5010d09f614d827c879331fc244826f00fe47bc0408083009e0f2404f8c330e7258741598318879331fc6a9848923de0204016962b05a60a6c736873907921a3c0458875257a230a1e4c02d09160f24c124e6d809e09bc03f91ef2c5624141bc8e67826a04040504c9baa8e432c85f8e6d24822cea63fc48904de01fc8f78081189a2644362c1010e6204d41b8837906461b1434d4c33809e30ca626d0271883122c80c4c33813e0c840808371026928962918eac810312245128c4d144a031c244804f18663104040873125ca12240278a2518820204628d6ff298d31062448c40982b4c2c24b8c14989b190424b9172988360b49854c3398665be46a94c33891260b48b74a258912031c2668a25305a30ba4a8c54f12a130be810848d20a51dee619817b02c2310230ac87b10fa472c4798869122a118c8b384fe851b1dec29887570c29050e0a18147001e13141464c29807e4ea2612c41507750f561ea80ee934b148c8bf496f8bb208aa3e7c1b7134a561a2a1c54302f206147e845439f2205ec86843518e9a57ca126c401045508d69a788f724021f842918dbf015a5ddc0da95c1019d024e049903883eb0a5c862412580aa129c2414093a366133404940c386a20d2409a4093812637940618e0b03ea3aec7378a291d01030e6f280c32366024c705812503eb4db481a41259b963dfc73e8893111a326a08cc4df29310326458824d06a5030e8d984cd0185031614b8ddc818703246518119019200b4062808710e248f4231951d01260b3422882ed01863aea08cce2d0193031416682ed1bca316c016808710e248f4231951d08a21a1c061c767010e21c443480c310d9031606291b303ea135c9b69028818b07d48d987cf018a4db470596d726da0b3417680c902fe3ff2064c02d08a20462062c1f526da46cc3e784d718ba031426b936d23423dd2062c4d726da10dc658828f0e6200b4228803f0a8605740928461019203149d78235256d1f3e9b691b88d8f0c6c1a486c683eb25bc8d980931f1e3aec3988c2f03ea30942728c7f14523e347dd41f589ca0a3c398802d1852313423185f90d921f3c6288e6703ea4aa2733c2971ccd30be26b8e73184b30945148c2e9ce70a3c26b84e5005a313423185f916f65faca9d8c7f1452171c7394c7f89ca39c463f8fbb805a40022a1c4e50a863cd4129886d0636472cb2a4f8f83e6135c7c78ebb005a3a746168ec7030a558479a4f8f89ae3aec21b81f3005a13946168ec72ac25fac042953b02ba15c409284609eff0a5c74e4c51852e432a614c297185125be0498db28d47137caa784df005a245c48a891911e621a4918846308c25dd43b3851f0d450a2e14b90be84fb0a5c86340c3ae4600fc061951882334eac945808510e221a44368767007e150c9d780c38232030a11ac86704fa005208cc1190469)))) (q (q (ReplayFast.packedGroup 6 0xb4c16b8a8d04de266425882608087041c02183c989924022083c10700860f248044107a04e19c4021804f201200d405184910df6187c274804f020e5bfc15b82d323924d4c03b81d3061a08b42dc96dd12361834bb54107820e135442d46718ce240e2188c613046e4e0424341078086041c5579008820f34cc5ad83110ce2010c6198c4d09c6403c37d81070793537c80c410780863db473c9011200a4b240838afb11360f2448b901518a317342804c4da00e537c80b4c338ce2409c81c8f730df60df448b8afb259239fa5adcb5b1a652dae7a2893296b7409c42d94df0ce240e480c86fb16b50c4642d8aaf06220a6c6994aaf806a12ac789431190b6537c338804f20722abc69994df009e0c440514b5b8922138cb72800115c3546ca258f3c86230adc188849120310c4627186f1062250d473d43118de2187c1884aaf9a623dc473e9017005605cc04588750c1a1bc434e84e90c3e237436c4a1f853634b24bcc1050a992596acf90f892c70a8c7fc489b852e3fe242dc043201119c6021804f2cb64022335c02b1cf10206152976880870204021885b0ce219ac76b485b80665bb40cd914f060e023a335c66b0086226c4b2808109b25b8c42d825304d6505426784512d0a40b4814901720561bc430f93d512c5216e46b80808d233744b4f812f12f919ae021889b12ca116404084d92dc613cc5ad82530cd60794348466b8cd61bd4271869d08a225e42ff885b0b9213ec48b92a311e6287ca04485b9ede3ddc42d854f2f2125e68258f7929f2245cba3466b8dea410c7ba901b208217fc30f866a9137010c26780430102136444d845908a225945ad826b208a3dec8179053282a17244bc904c92cb020413788d79ba204bcb4f8c328cd719acba3896512310206b1588d7010240f246bc0430ce31224567810704de133c60a40818102010c2678f97006256dc26c939f11361144b158aaf0ce239f4b648e831cae3a0473b855b11ad19c644d8081273e010c26c8f97099e2abc5b5902708a2138c37a867115c223e4478923d2096410495e89190bfe51ea5b5c081008600c402796ff04de01dca63914e95c31a74228867111e25b4c77d4aafa05e3a1c8268f012f564112040c08100851a46027869090b7065c7b7885b1ef1020673f804f155e5b0499c81b509b20202557d0371ee64cbcbd24aa99ada12346c64a9d9aa606cc0aa499fae4a122c24b8d7292f34f5448a96dc91db33cc9a78d888087010c699489b80861f6e26d8d328e7f1bf4a4046db89c613846cf469184d625f22c8c1671e2d06a60bd95f6826b5a9c0d54043826a133402140819df636fc81a4043826a06a4040845900865b8c4bc96ec88131c3c34842d1839a0b42021d027008639fa1b1d3d51229010e0d4845901021f6c258962b009e4e7c4c89707087a041c1b1828f06461cd437796ff15be0b4c8e482b7039a010c01686810812226c117815d0b22411c11a8f028b23138c22886a70ce223e4478923d0c1a215448c86db09f6164481b4681852e3fea1b1d0270352116404087db096258ac027939f13225c1c21e96ff15be0b4c8e481cd036a041c01684510d020f241b196c9081208bc0ae8ecf1d92398404586a70e7d102626b85e286c70d8c204918886c700b422886a71df60d8c81b468193222b7c15b81cd0d0239dc01688ec8d03010cb30899115be0adc34047db8352010cb15826f1b961cc43ed828f1efe5c041458323133e51f44f8c4d72069267e14b96f28fb706a46e5802d229e0adc3ed94c91cee23b60a48e6090c349ac0b681851cc51f6e8a7804f035202846e582b700865984340c02d039a135c7a6814921810d5e3f28a58835304d40d4828f229e0b5c040804308b2013c34080a103c6135c1ab96e3096209bc3988dd1064604bc6e685f92bf24eaa1abc4d70d02013c05081e303523dcc021962b111e0d5c813828f008600b4b15808510e22bec91e89170fb640e4b4086711d111f6e1378731064610c4a0a4357ae020a2c1ab8f7e8d0306a41478f73229e0b5c0408043005a1164b1586812dc612c407a826f0e623744191812f09ae37342fc8463247a246481387c7ae9613f2340cf730086135c34084d70bca1f1c7b9914f05ae020402184592c565d2c43084b12072041c1e489f110061f6c52c8e891d161f947414861895203d427e891715f653b49648e808f8f06a47b9914f05ae0b4c040804308b2013cb15970105160d5c7bf96e3006612c413780772d3e5dba1abc4e309ae59b481a41a98f8e013c05081e306ae3dcc8a780810086116425881072dc606a415384d710c106a60418e59035254749d589c913960c2c26b89dd0cb65bba3e3c3571ee6010c016962b204e021c57d89172c724b84b7291850df646221abd14f05ae010c016804f04de1cc43e380a103c60d5c15384d7064610c443093971b992186041888f0356272a1abc7c7009e02840f181e5010212a41378f73229e0b5c16980432c564f741c5873101060bb48138e59035227449d589cb0612274c26b835306ae17b44ec85c926450d5e2fc89c9100e1e3434989df0c7e586c3a7899f067a21841ab89ce8f8f0204254826f1ee6010cb1580f511da0f243e34a8dad3e4f72476d62b00863dcc04084a909ae03d4016845111da42fc8ac90291ec640da51fc0b3271d0f2615383c8931f) (q (ReplayFast.packedGroup 6 0x5d6c4b4462382c6166c26b86228d03058c50946238c46010c6314623808649640218bff059a31522cdc16312650aa634e859a82c70aa426a82a9009a00dc26d808109b2058c274862309264044805891f1ff1188e0b19006855313a48138d330926519c81a84d10551166e37a95808553058c81382a9092613a46b0946709ae402a154c2a91ac1149e0b08f228553009424989a721f90a2e51b890282c701341458163050f00dc040416385161a9c014848f009a13a43658163290a0a1c15384d710c634d4a39904315f623cc398808508c60574afa85f91cd62dec8208cfd0bd2163439f9048850f123c02182a911ae263c143904485531a9ca428029091e0304274845300860bb42b082a9050e51cc57d88f312120214abf846302c214443b38f010a4e064c491904d12a658e430189150bde5eba154c48f055248f453842a98ac200a424780c12afe118c6c78767290a1a9c014848f09d2114c37a96450bfa56f448b891b122a2464484860d10d21444619966f0a4e188c45941638d4e13a42298d3102c60aa4814416389ae123c22c804302c60a1c817416382c6360a154c59b28c90a2e353848f009a13a4229828b09b2136c34082a9124a3ff2154c6a7091e13a422982a9124b513448b8915123223cc48488fd10d2502a154c0c10552411248fc2991d751a0614584db08b231fa145c6810516235c4c78925052e3ff246bc6a709d2218c69a428b8d4e13a422990bf1a620a2cac2886d10e223f442a8869247a502c8144863891e235ca2646818ac2218c699868112490aa614c82a890c715843538029091e011402680c109d2114c85f8d3102f24a2ca5893ab10da21c43b388fd10aa21a4aba96db0a22019c310955b022a247c4318928924b00a4247808715f651ca154c029091e114c49296450c0217f448b8915254623cc8f488fd2fb655fcb6d879f0a223472026cf73204e2aac1548d41008631846138e6d009a5a026a0d48520710aa68138aab008635041548e6d1d7e124c02284e9275221a448c944d1947135480542a98552328c5558c798086136c63142a9a04e328c6a08aab0552122c2748e81289a1a9c46bc917122a399c48c42a9808a122c22c84e908de045c3c293a92a66219443485f911fa2464b3596c511ae58e430d86ef0086411482090490552079463c8e5504cd328e6a090271556010c6518e59092639ca72cc0431556409c6a08e5919463afe26a8e789cb3010c65186f51cb239ca75dc6f50b921ef4a6784fa9ce7010c736c4d518a9328e6518c270dea1a742748359122e245448c8e811ccf23cc43497749947122c37a84e91cb2328c62e4e59808a0d64a2493a89b9b122c2498c869ae7136c7664d4189b22aaa686cc89064e30e2651c5c92efd31fe0b1902e98f31ce468645fb91fe2beca77459b90da21c447e885510d248f4a05404d8d4e1bec30f802f091613a422989171236245447994190c1a23f423084630a221b5cb4493990a4a17ec3d1859b009931362ac853c986723f437a869d09d2114cbb14c25a81650225afc1e30b6129c648c8a7096b7591465b4aaf808a122c48b8915123223cc47e886908c659ac03485f90c36094c3494aaba04e010c62d8d3309263dcca238e7e94e359146c74a4b808a58ba509c043180526a6aee8cb092fb0dec0ad49798c1a2d7a499c0431945235e2e686fd0a0522fe2e686fd0a01216e247944684c3078c0aa416384c240240b184cf0f8e123c1668d328f8f010c62d416389d2114c0218f7118b2123c1668d31006e13640409029217e1ef40be833d205659240b18ef88ef315540b28aaa8dab0114274963e8d231ef486546718f6e30922a3c97b263e5b3a296ca712bb22a42130c261204e0d8e2678d32867b4f5449980d684f71de419e42618086098413d82cd1f3109ee7cc848f189509860218261059a321ca238ea284c3010c804848f18b5069e45f82088223156c9ac929880873b5c08884d50085041e7a589148087010c08884cf020d04460218111034e5b8c80c41f58ab606e40b084ed193e0214008886d15f624fcb6a89170b4a1b34acf411184f600ccb71804f2dfe5bb44d4899904d64d5408841a7808609ec0fa8d8b008609ec0fa8fc3008609ec130804f10b6596c0fa918506c61244a458917122a2bec47e8f3d000202140b0817b02f23d640d38f1886c7216c55781f5008609ec81541f583ea347c130885b155e07d41b18d7b0b86124468486a70ce10d8e027965b1b19069e2969531034d09ee0f29415068e4f6a0fac85b155e07d413d86911f6612441b1427b90b609840fa8aaf009e596c348858f00865b8cb1585e50a8e09ec3e3454780865b8c027962b2d3e151c2c785e503d61f1c1a6863c8d23134442d4547adc2027a0fac04f2cb63f142c78aaf009e596c229804300665b8cb1591550b861a442449639122e2bec0fa88d704d609940d385e50daa0d3c0598021046e1d5c3a98547100a292c52c859b28311b56b15827b0b1e266416b86d4834f013c29681a723ce25f20fac1f5011205e486246918066134403d80790bca09ec4bc93e884c3013c02182610d210d8e37d84531f820d8ca4347c78c3e409c2e18a508dab3f142f284e908a645542e187c71426294448b86d529f245f2338c4532dba5d5448a426184d6013cb634107809e028c01996e3009e) (ReplayFast.packedGroup 6 0x1264a18960098f3171caac4c7585362232639c0a308020282630c5610a4614cc54b4c3b82de021261bc49309be519a619c519021202fa460c2932bc9228644e88c11141301ea41966a980b1f641ee413f95f62214003813e975306d479d4b6180b612125adc61b2e4d2b9eaa68701122e5b9445d8aaf800a47ca555c4e51d8129c624c954d28a6474a509c29311191496292875c9353010c05349a7854e539a32dc6610cb64eb24c3c2af1415259648b891515f6472c6ea407180e201bc010495380522aba499c5c9005e59b429184bd29a11a1e24c86869253137ca7f492588a6137ca0449238e260964ade48d78572522245fc3ab07362d82431c4c50af91fa6012849d0e0a5b923d3c03304de01f23bdd35709ca17240b285552bba2424356857a8ce72454ac9453f852e22320fad42710d902c626f94c102ca5cba057c55b0372170c270802503ea327c0b08011016202bc79a886d10e62bec8e3893f2da61fbc48b96cd2e5616943d3820b2c72567c1f288190fd2124c4d6892b0a7d14a6075836b01e110e614b8f62864f016caaa8485199e18ccaeb419389ea2aac8138327087235b437a84e30d3a010c0c9852909a2325c0bd92fb2bba31d448b89152b5e2bec61d8d1d010914a60c986f509c63964268912c8327010c29486f509c6396478c90e103263c740b089231e6910e6193902709ea35b4021843918ad14a64928c8288731bd42718e59004a10e42688d41227110e678c80250dea35048714327864e34ca1afc49d1b190c9e21c835f204e2aac021852909a219cc4d48917122a2bec739877b010a001c431832718b9218e0218c348ce7134437a84e31cb2168c27f891715f63cd40ae81611cd63bf22d1c49d22f914a6354852909ba1aa402181930b460b345ad8c39122e058457d88628b475c7c64345299e32009449989a688730d7c5559027087214a42d184d11b1219cc68445a380861344365803900b602d40108613090e168c0c88ee50a564f644c845a398f2564c48b93571a6e34d417b8d2a8a53010c5ff84e31a5a00a44944439808610e42d18c05122e2bec26885290ef6218a294c6cb0086301448b8afb0072016c05a80210c26121c2948863853602222d1c439004a1344ba58c7e8a53057401c80431dca14ac5384439808610e46308a1318a910e637a84e31cb2009478c843912a6441221ccf1900b61bd402184390a5212e44b29555090a246c2a4861b0c1a04344c344399e32009463f85b90b9a170c888910d2a7a127485382a302c50d7e8138aab06be128426884390b4639cc43146738dea138c34e88d70ce5218e02d8c7b090a186c37a84e30d3a564c48d860d2db20adc75081b51a123624339c1652e61168e555902706be10e425084d1008630cc33985a3180d19ce02d84a1090a186caaa84d100721bd4021959312361834b6c82b71d4204342f285490a5611b4772866d0ce605745d48ae700c630da21cc05b09421214319862d2aaa13440218c731ce615142a0843910c626a221cc6f509c6396421c891715f63cd40b08efc88731bd42718e592b2622fc2dc91832bf21ce44b384391e6a1f0c86088750f620a8cc064c7389a2010c63988631e8d31ce02d84a1090a186caaa84d100721bd4021974b2b26245c48d8afb0c1a3cd4b6c815d056e3b94750852b2ad90d7e555902706be34ca45ac00d2a21174e4b3884e86bf010c1af8f3d0ba626a448b891515f622d4ad788851976001c68648b5916a31ca4d4c6f509c626a22e9cf3d0086064c2e9891715f6315465dd4b102c230fa2e9c05b09c6010c45f9645197612242e94f3d8dea138c72c8f1921ee3d2cad78f190dea3cf448b8afb1e6a058477a4f4b9e321bd42718e5921ee064c79e891715f63cd40bc81611e213cf602d84e309fe22fc24491010ba7555424287390a8a150431686330ba50d7e79e804306be00b462a435f86be3d1a639d4b101120a8c6394f478086301279ecf19004a1bd41af89649e3312641664f1790da53b2451c8a304113b5e2fc851d08d90e2605a83892ec910e621c8ebba6021f0a739c05b2d8139b60b0855b193e13b404280112711399eb19886c8f872144426878d0fee0d4a2e9c9670ba61f2c3ac87f10f852aae27a8aab20313966acc94649a830d7cacf4d1d800e0c9a602c6f52b3e32ca2d1cc050a9e564c02d84850c36555429c86f509c6246c48a860d127e5b6486d85a295572aac73f4c7fab260d7e1af891695572aac8134c7b8b923622555caab1a6531e62e18d8a986f1bd4ac9891b123a22ac306820921b65b62619c5c90b863652555c05b0dea138c964887515f6183448b84ff0912121430d8fae94e315240868990946f45942df916c9427125c1664953893a269a499c49d21f524a6a928d8c924b529c166492395f6245caa284fe923f05dc6b148d7836a2642459c6bd0f7a3fea311c86d1109166ebed92bd12360d6227ac04d1ee5058e01284f4809b188c26a804c81030c9c48a404d8c4601340b1859b18f213a4229804324b21bd401b8081008622cc2e484fb122a0c9c48f8c3727aa592463d48b389b21a060218c5c8c47058c311893309a213a40218a131166010c14d86f50d022bec48b89a89167134c6314863922e2bec14d8681abca3172311c163008631540b186231266010c340898f18b91cfe91f97c50002))) (q (ReplayFast.packedGroup 6 0x4c9219cc2a120890c3663982e285d7141c03f8243061e0bac18682710e4a0ba45279338861b141c03f830d2656013c19c430d8a0e02e41868471069615349cf833900fd11c67c7807e861b141c03f82eb061e090c18682e08673090c175830f05c10c36283807f06721ca434586e10b5e02e4931830f099a132c26484cf29924ce40da813b055e33e4ad4830d069e2cd47c88b4108e22c821a7d4c320750ce6175850700fe0c3c6d7430d9ac23a8c87b90f912a23c82175c3f5080208b205cc0552b8a129c241824f16de0bac28686df01720c3c33c82e9061a0fd41a740b9ab8a129c175850d0dbe02e41478b6f00aa120c03f8765061b093ca528757239253c420d42eb81722dbcae2824f094e01542418f61099a132c2f085d90a120ce4175822107ea0c32175d5c5094e015424185e10bb2267426784cb099a3d8412780b90a120ce403f8b6f099214cc23784f300c20d3c4b7813b2bce0bac81c89070cae127c3c4865d1785127e299849e8caf14cc32b86630f122e92483c53315922a845d786b523290bae09d853305d629fc5648819170a2dfc4838b9495932f245f58bb308b62b1e6b0829b21f929fe2998bef17ea2f3c5dc89078d6a116c87e42eb85d620544148bed179a241c5db42eb85d620445c18b7d120e2e4a175cb99173e29fc5c082eb17112a8629986590f122f1224fc789174d0c2e1858ac717e50d3e05c828f069e0d1c20083fb093e089219cc28f0262087c55091c90836100c1fd87510eaa1e4c3ec83e106720e7c8658a6f849a29ba563c30b159109361268bf306162b1a126c8111032202c5d040b98172133c26684a7049a2b2a186c21b06192b2e03f8307055d2b264118bf8861720a440a830a958f20444048b9c8617207c5fb424d81722dbcae2824f094e01542418f61099a132c2678131158e09342f085d91542472420d83fb0ea21d5419d87d92c850936127850d0dbe0c2c17483f504992b1e10f850d0dbe0c2c1724a799012204c5c74789a30644042918ed083e3418c84285231d2502e65b784a700aa120cae280b903e20d3c1a383f50802100c1fd849f043e14342d986df08361d5ca528765ac260b9224fc4a700aa120c7b084cd0996133c03c822d003217842ec815b0a9206c43a88755067630120f8c0b916de571412784a703e20854108850d00fe0c3c36f82e883e302e45b784c909963d8429984a700aa120cae2846f099a13cc03081f100fe127c2f082210bb214244b7813b2bce1e243b2899d8dc648ba4b7c24f04de18bc17447898f122c6c5a58b25165e2d1440c8659158d1e263c48b2d16462d0c483c65d08b643ea3c4c789120e2c348c849078cc646423b2cb33169e2ca453c8b4916a60bae1b2876705d5127e28692350cf23e3a0f8d5c5049e472205ccb6f2b8a093c253805509063d842378061017207c40da849f23920c3602a807f044a0c341b782e923ae09d224fc4c9099614cc26684f3068e0fd420183fb150a0cd41158225073e17842ec85090836432c3ee87510eca1e4c24f878916162d4c594835d05d51e2640888191635127e58c8b4d101e2d3a05cc0b908020fec0ab40b981722dbcae2824f094e0d4c8e4807f04d60b82175c663093e1e24483899c83e32dbc26484cb1ec214ccae2861b094e015424184cd12de0bac17291d70dbe1b8c09d97d10a1a579c2ec8a8503e22b2c5648ad7159a2b4c56888110cae2b1e22d9116950b0d1c21383fb24e90baeae2824f094e01542419613086e0bac39682d90a1a47242ec81f1044925be5b784c909963d8429995c50c36129c02a8483099a2b1cb09973f0276579c3ee82eb0e5a0b6428685d903e22b2c5428ac915aa2b345698ad10aea195c22d910485d7093c1758639069e0fd4200875712de1522563d5c51ec2129c12782e505c24a1436f86e3068e0fd41fd8ad1158e5f4456b8335073e20648654b6fab8a093c253805509063d8426684cb099e4e7ca649339008631cc0e985490ea21d543ab8353239201fc3f6836f06d25294be8850d0fb2568c15783912a8e0f7c5818d4f1e2a32ec4e54b6596ca2e5c1d38b6e96cb0ebc1da8b649a7334ec69c4cf999f23ebc6968cff19d24b2c69a4faf9a5a34ee2ff8d3a9f232d045908651168933e66b28da31b2e343c67c94c325953e3e187977c9eff05dc43f4f79830653627b8c6ed0dce1fcc3a34eb585420ae475a4f6fae26055a3e7c89523961f3a7b1d1cb23f13d6602a84852cea01ea7a5d2dd06053d1e01684510aaa21544368c3a9e7b06542e84ee5ad82078c7dc8ec180b25d140524e6b8d3a1bdcba04e5983c616ca6a0c5db1fc928762e4870d2bba245c9ab92a31439231e15095e510ea21cc95e920124f6131499a479d852a0ae493d88c72b2917c62f886b10f3a4d1a68ec16f1e69343638084e30a0117d612585f50c752e8e044887510e64af490090b50d7d2bfe0218092866f0cdc2a64aa58ee24f92550c22306e2588233fc67f24451a162f78684873f2bfc1cf8aa5153e0e5c5504aa5874e0e74552482d9a1a20b45c6881917c520b640b882d17453436414882710222e42680c5c1190532ee0b7839f1976059c74f41038202040c0504cbb873e327e6a88ceb02d6340264bcc97230616ec8ad4a5984f2296264bc5bd0b824542641d18b22a6171c8bd4c7f8e12432a63dc04509be) (q (ReplayFast.packedGroup 6 0x2b82120c24100412fbe22893d497db148ca814bd189360b325e7c48b059908d60b58234979b1fdc20085b29797264405080570a992f266e98ee92c12370a5e2c4db20752da61438ffa96c73fe41bf8ef488ff11fc7ce4b098e9a4922580d0c706fe3bb20cbc459032e11fc7ee4ad38b9617148bd45318eae1d3c2984aa3a92e0c8223fcf7b0bfe3db2087cccf004211fc087854c8273018409c493d8cc240e2450c02927d51f3e450893c89ef13943e79636876f59c49d584f715f60edc5514aa7a3fe514c08c4aa3922e04624adc16112b52a7e00095248ce75444339495b936621b4aab4857a896549a141c8570506131a3afc6ef1891108e0228a7e8773153c27794ae876f21b447e91cb15a6319a1d9c5232cc90ea61d483b707720ecc5b443b787522c741db8b0087530eb41d883a91611107e4ad898085df08ec177825a876b0da41a9433f88460cfc20f43a5874a0e741da83b3154d0e961d28a9f07722d8a1d2c3a507462a8a0f6c75f03da4fca1d7c397075e0e9c5b14bc184fa34aa5dfd63928a64ee25dcd3b928a6567a5d0c0350946015403e4b9984b240e25cbc17b02e63a7a126c7e3049929e640a8a788e7f123439f404d83e601325cac4532ea92e2638691ac970f1c34ba74285850a324a5c2c1f32e952e0e2e48fda9703093cb8b4445893a11125bdc4532831268e27889a287fb02d41fe466b805a19aa39ac73516f5042608493cc927713ac49d4b7f89e6510a4a1c4ed12851a7e300869e96df01749664b5b893650c25a6c98f28e525e614a92529207292c30f897912052d2624691b2968b07344c84b4183a206249e28156966b02d40c781b502a92cce38095b8965f012c3f980f38dd21b9415b861b01e52c96252963496430c1c9c74b19852252849994b0d8dea5b62585c05528512b9622993ec95af05bc27881b71e8a21b4a31800100064be256ad21d10ea2bec28e92bd122e5432569c86d10e223f491e87a50c86118a449c48b11252b46016848b28792b365ad8b608f9f245c3e78914959706dc5444ac98b9205ec62992c0954313fca2493ae952f128434c46a59e5e015c16d87271caa1a92542cf2f052251aa53fc4df09265182527c7570c2126768f292a5195525be93b82e092a31a74a85490b8eae1d3c29a490789e25002035c49b00d5239ea8b924c8f27089c1158371026d17ee27295250002524a2bcc4af08e31cdcbe843e18f6a1a4211ac02f04690c3e1509020860f006495d40b981720c1c5c4882317a10c1e4058819170d02e65e58b83101e2f32037c4cf1a660f2403785050bb202e426684cb0bf60c3c02180c708e245fc8c383070a9e01fc32b812b043e08640aa9514861f0c3c26684cf055d0c3e2fd83c900de17642f084cd09960c3c8bf9195230e33142a790c707c208540ce818b267254521f0c4cd00de17848ca85fb0792132c8bf85d9230e33148638505099215e4095932b0066006c029805101d652fc1a992330b020fd41fd83e08af31e4c766430f8bf601bc282850909961324187807f0256087c1118579141627fc41cc2fd13d915e6299908503e23a4c0c08a96861f17ec1e4802d00de14242ec85e1017213342658243061e15e43ee8a0b2ae6283c38586ad10da44dc8c5964123051eae5058a0f0d6628223c9c18118c115e6121830f0bf60f24016806f0bb217842dc80b9099613242bc94c92672013c639821504360b8c9ce83690f130f6c1f187ab072115e612182b7250a0b8493f8765150a0574045857910ea21b495e91cb0f1213142a7927b231515e6045886d10e6472c90085790f1344b46688e3a8af315e42bd87b50f111d96095819d04490c3e2fd83c900de17642f085b90996421484790870a9e1ed4b87830f1e163a4ca649285227d17ee1e480b9099a0a3c4738471ac26031c61791b2861f060490290cc85d7152c3ab863a8137026cabc954a80df01bc28684af091202e426684cb0992133c1758d33008646cc87e8e1121f643dc86f830f0a9e155487c8f211f5a074475185b1030200ac29c85fb2a950c3e22980431c22012c27582b7121643fc16a82d923921a8414d940923be244c43d80050c52026ca7781b502ba089a175c06f0a1a12bc24480b9099a132c26484cf056e0bac8449063211635248379085005a5a8447891cb11fa0c3c6fb809b2a9606d429c85b1210e153c0e085971e1644fc0f88e9303025342187d39f280a421a175c06f0a1a12bc24484cd0992133c699903b20120a841a7898285d34db4766406f85d604c428380b9099a132403782e9061e1cdc39287650f2611c48dd980a88e31d5c3a984708ecb1d443a68471aaa21d942d7430f85d201bc175812b0a0e02e426684cb09920f24187922b245220e43a895510b5d0c3e09d92630a6611c418747658dc2100c3ff46578032006c03d42e980de0bac09580b90996132417484c90996141c266873724c640241a79035027614cc81c86570dbf148c73f4657974a2b9432a8bc0893f148c4eb4471a4c604ec1a784712072123480c44718ca63a145d2430fa1ee45f4c0e865285d340d481b85331cfe40fc80485230b7a290a037c2eb026204ac37784cd0996132426782b704a601bc121830f1f1e1cdc392830d05d20fd42008403045616cc0ae849f08e234ca24fc533211e07c48429087211a16f45df4471857e) (ReplayFast.packedGroup 6 0x33ae81a8f731df6409c81d832d1bc91b4e372824f0dd11b3e0bb817d19d51b362a784e50b921b4ca7c86cf0d9a251e04c89470b493ebe38687b50b8e400238dc71b0dc93ad615082b91d6a1a8400280010512470cad348ef9f5e23ba821d14f0486598a1eac3a115210afe15f8d3286170f5418542ef8b8e0bbc9764a6383b2298a816c2430ee5407e0169572a01f17e439a468f89ca1a3a800d57117213ffe5ed8bdd103e2e2a5f1c6dd10952e46ab992ad2a1d2d56b5c8500949725dc513400da3961a7442a800d23f10a2e3f284ed0c3e0a2c525416782ce3bea5a8cbe317ca207c5c84b1f82ce06047a6432b86563b1a58ec7d10e5e1b2258dc34b068e07ba1eac3d5163a202458d43d5902a203c5a8430b96aa2c7c40f8b52849b09341858b1e86bb0f5407541ed86ba07b27f2c8f7240223e495e81830f7a15f45f3c4c50d711f863868be681a302b42aa8523269e23c447b91c70fc248040684fdb89be124ca2645878d420a542c34fd18cf246da7ddc4e5012a514cb1b4fa78002515a327c029008a01a4327966a91eb1c9c13788f51a812fae34e84e505360b2c4c6800500022fac9fd4629854247944b48973239618a48fc80012ae53e7657d97349f3716ecad24f918b4a0adc3f186e89ef70154254807c95c312445704f63a396569a17ac03f09ca00a424c82f49eb747fca29962c9e8b096424e95be9e2b122c478923d2af624642dc811894a3187c52845f18ec217c2776cc7303d5228601f88a0881f0ae42074eab80be18dc2424e99892e505a742d54d0eba59aa734c56512a1396eab4958c98ff1c0463f4d978d420a647554aaf83d6101437447bf8b8e55922b9c293155e563210bc2172d2910761b987908407080c2b987bf08391dce200975c848300d4120930886771dcc1b6833a81c71454071438f87960e3a6b2c49d2915358e27186fd2ce5355613796569a83350402980512ded350603c807b04d24722671c4e509c6338a69cc4431a8134a608b89c09a33123caba49038df2240a687c69d09e2244a685c6a10c36138c37a86d89a0712bcbfa4ced804a4b8a672c2cb2925327e2b28ae491ab009446a8086991b4ca48e091e492eb0b0c278942e91ab3004bdc48b5893256fa2cec3d9045d0fa6271896912ea25cc46591cb0586268c8fc80990606578c1f488b50b3a23543d195888f37138c8e582c3134647e404c83032bc61e6c1f488b50b3a2354ac44c8380963d8a63fc04b09d60b0ca174bf1a3c64a94ad34beba38654aa5f4c86715f656325f3c4e5285613fa35ac4e51d690bbe8a0950e84771264014803f09ca1ad427f9493154256fc48a823b06c2472c1778095115a2f561f880f724cd2f1e24c8aa0975f00fca994bab852a0a6c6a14859805a216423244ab895e12ac09d491f9a6a0a4c7f845278a4e358a41dc3f910761132447cbab1a32247c676415f911e2ebc6858cf502be3482565cd031ac605ac676485f82ca2b2a3cec6a10f391986330885f1cd119860b281771cb50a1633082852a512eee3da8a9a975f2ebc9378ce6975f05dc0b28ce4975b00c40474845908a1d1a5d5cbab1d4a05cc7cd4bab82f6060473440d38056034a5d1c17b030239925c2c48f05992ace27297729543139455045758aea2aca19cc3391a692c46ad48d32857f0afc69445278a4e3e6a524ca491d092bd62918f4c9583148c73040d3830252e49d280d295731264b734ab395822acc2b78ab895e71c34842409f809e027a577c2ad011d1936320863b0c992af635482ac956f2e147e045758aea15c42b98bc68aeb2eec2ba8bd4950f002c8ef4a4982ba2a1c5244447888e430a0a4c29702912ad664b8c8290c3017c9b946559a1e35540b88d968b23195455a88610302164255ac655193d2a2e0b681851eb52a260c08e9891df34e46b24669a18e31fc85f46638cc62c4486346638f721edc8834661850a2a24872849321e119761fc97588cb30fd412797588cab195432c8ce502e233d232cc16924e519560bf88608ca72024576464d8c9a194a328c17f1d49193632686470cc2197457a464d8c9a194432a8af28c9b2bbc3348be88c971964325864d17ce198c5f4464d8ca219345f5464b975e2eac3258bac8cb323bc51d86590cba2fc2544c28519192a1e2ba85731485166615187bd174516562ca8599156a167c55e45998b32165c55b459595122a1c2ca8a8a9d3f01640504e85949227642b789d694932784524857114ad395672a906d0dea418272ac70d0dee43ca122c6d10eb90386070964e848309141204dd383021112590c54f0b762fb2109c07f060e084c59045778a9e16ec291934f11e223dc91e9641240224642bb86ad290d228e0db89b3114534ee37082e28da706fc2a784e50b9221ec48b894101321b4caee4cf982ee4f8a65dc7b5267d324e8e595090129215e02584912c621bec42b4c67a39a4ee2630c02d27264ee2629c733218d192632493aa965f13ac5974a7f89be00a42478045023229fc48b8915123223cc47e886908c252dc034851f01f20d84b1d853c985f193c8fa4c0580524e5499440f3809613ac0794bf9a8ca05ec7d3477b89ca50aca87432d89ca06dc97c8095002221ec8e589150ef5040e027829100f201ec639810306592fde2508b6097e71394478923d239623f448c91ff2a96165c27e4ae18df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c249845306b25d8448b8a7f125723cca38940891bf00a4249806109e6245c48a88f311fa118cb3584b311bd14f644f892b0a79255601484df09264fc4162887b12aa553a8ebc4df09265a1ca5a96c31152301cade85ef0ece246411e8869129e0d8465746038052180a289d495180e245c48a92a3117623f414a86a11a5e478ca049577296e1e7c3b085ef0a254756b4394b50ece1d728d4c2950d42502469791e32aee154c2a887bb0bde46a2742d2552d0d36fe12a8e8492ab23cca388b7a912336fc774460389be5b0c41a84df09265b0cade9687296a301c48a89190ece148c2f788fd10d2180ca5b8caf12aa03e41b08890a39f1c24bc351c38f7a1af44709796a3770a4c2e748778f821f22162c03f09ca245448c91cb10d2025c04a9519275e0b2416280f710ed46e605a8039004146be0c39624a35b1a9c15d91a1af12289a8cfcf971af545ce2678d88a2df134cb81516d8aaa4b6a8b4cb610c5a0c9a232c02908c94576ad284bd2a05456e28e959a9637125c3df41ef816a00dc457815507fa07bc58d810127424ae40745139809613ac97c80032769094624c80928497092c12880209fa3100c064437d89be3f441be50db8056059c0454e699cd25442868d5210bfe31525f1cbe310a1342e02d8adf056e342c2434b3d8e0e2cf285ad64d20cd42be7f4829f1ff1429e5488b0c8faf05ec3eb46cd837e1b32829c5bb154d410e4d48e40a05b137c08c8fd1a89611da101c3b104052f1e0148bc69f4f13fc7d394b49f1b2fbc48a46078fe2181a4d2c9a51d99313e65b8fc7022e3b32621cc431982313c27b8c1e8387070cade4f718aaa25e2788ce7f206a4db469941218eb604823d0c34906d224121f2c48b20dd0e163d083e507093a965c48b87213539564d48de49beb15944844d3f8aca215269dc02d27a534e638080a71caa41aa690c2bb059637d268bd545294e321a5a6c48f169934062018d3a801f05840074caf80525572654c0432085326e3958d3886b70d6c9434b53900e2d4a630c02d08c52f561bc8886842f0dc410b483b86e620ea421c0372e511db63b688428d47122c351493b804a24ea30ac49d0c29234612b88d0975704b4bcf469f8d3a1a7a5b7c02b2f792d6e1a597fc96a713cc680493382ee24ca066c0270199064e0f98192835315840d44b4b88a647a2584c17d2e3507060e08ee895e316a40f54acb878e355a54ac7b520151ea63b687a90fb10fd61fa8ca886832eac87e42638b122b2a12ec26306820972548cb5305960aec6f949618ade402a4a6c02509264ca457d893a92235c442bd48c382de3c42454c4df2d8a20d60228b5a8faf06fc9d947878d5a5902333c2930ccd1dc62758eb482870dfc0a14667a6ca4742308c55515c9173e38096e48a6f472c47e89108a6b012c630452d8cce581228bc29920b1070e12a825700520bd42308463009613943869495180e524c48a891925860b048e588fd10d25e144b081c31ddd113e38096c487ff2f54456825a87f7122c275802d08c25474a5a88f105e24a6a1dbc48b09d600b41db94b087530a3cb78438784a6044c03b43658a462bc20b4c7130e0246ba068c169005e0342007c00f0016471c8e58b4a861700cc0c7808e84fb0154028854a824303e41b281210f0d093602a87d684470b2ca9642199a0e33c40b58d7c81c704ac0948113006a132400d86110baa087c10c82230bb6135403d85cf09a620d42368517089e242c2c085350efe1dc405f815707fe0e1c1fd85b701c609348db86e90a6e0c54185827d12990c2e18590cb07522a54461852c849b09bc33c82b51622093486583a9139520d601a801b00f6134c3be8caf115202fc61987510eae16dc41a83ff07be1644b11826f056a2c444e548a982ae0ffc1c382b30fba253413e830b219622a454888c31529253669f82b316220c2a308c01b025600d426484d109a6135430881db2bd64d8c2d985b107f20ffc20181091866146468a84850fba01ec7ac846d121614d43bf91b71fa2449c1588b032a8e326c85f461189a6006c0958129026200d403d8d4116de0424a7080bf0ea21d5c28b861108d9173e00d8129026200d403d91bf0b9e16dcae181088b9f04a40988035003601ec8df85db025613242d391c91f7a3504121894d0b9e1ffc23684d3161125362698f708b9f16c42db85d50bb6113c3ff411d8b9e253408e4d15831607440ab427f8b8e09fa05bc0ed016e03a267accab28a655325a5c1b72bf92c7e2a78b4a8813138420446cf8e1e423a2c4cb1f25063a920bac6cf0b1205e40be817519e9193e24e864f06b12d3ea6b90ac969716f499648439086107259fd7e321d52cee5a58b4f167e204459d4b53a0da0ae470c4b4f902e209c5a94b4b96962d3c4098b38907320e4505435d81de0d74aff4ce789de153c4bc49758dee0a844ba82c30002486a29bc5370e8e1ba2633cc6725912e5e25084808e334a8c9ab85c70f6a594493d46d186ea40b21f4c6f707d25f6a367cf8d0b12339c0c18d208c870a5468a4619868e0d241a594dc8b1316245cb86cf1aa116267c68d16820b0dc41fa877306a604142db441f87ee0fd40524245847e091209bc643083d03fe2c4861880e30dd407f8071026d097e271825e842700cc109441f8da256ac20f8718a09732bc3645001aa6e0222195c1670655) (q (ReplayFast.packedGroup 6 0x12cc51e43c5a3d2379a0e1c4d512aa136c32084f30552070c053910912a641b20e1c64109b6255426a82a90386254c7fb41c38926425472681c322110aa624980830162066c01b84f308a61bd4b228915078a02447cb80a7011e0a3c154859b0ec216bc37a8c070c42124cb22891709e6497c5a586050aba157c9a043c588a6124c0608083016207cc1e280812c8a24548e592551bee47fc1ff81b5227e3c1292ac4932c8a24548e58cab1bc90f1624984df2c8a245447e94b7123221a448b88f30dea49546fc8e1300521184231966f2b7a1d9caad80f904ae0f1292ac4932c8a24548e591d307fe41924a9c9532929255626d849301061904058819b09aa304c4aa8f971a720a1c863849300c213cc23784b313aa45fc0b88f529a7313cc62180a71a723ca4967855524a925560418641016207cc9358e41208a2554808526b89261c04aa68915239632ac70b86031c95304e26d9192923b122c2498c1284132474455891b25ba0822645cc131916592461c5267891643da1f5c02907d5040e244848b0926384c0818c88a4c7010c71d45138d96137c2299263191241943868512a4c71aa427980a7183237e4014870d07d5497e6e280a71e45310e05391068247122c45d92a30dea137c2298123281234bc0028569296930c62e48c1f191e2a9c2458929036a310ca348c30a4ab2dec48b52538d4e50ea5f3c7bd17ce1f7a924c4db09aa441a921c11719e502c60588d32a483134c81d502d8f8e37921c3c38718a930f661e8c8e9cab135c81d492d88b213cca6184b1027628e2312c4db014d0ffe227848b00520ffa058c4d90161037e11f80df125a18924f0c9e1211e105482e442389aa4022196c0450926137c0148119205a108c48b8915022e23cc47e957f08c611d43b393c681631f6c69984d520763dcc81a80b1065a39524cdc7bd0b92577448b93572546266a91fc917122a22ec8e594bb23fe0decc07432d865a402291cd1f52bb90cb6025832d0b9224a455381b51df651a473f5227a8d239d28d4c5c90ef5419e02193e720cd39562798e54870f377c0218fe8841300c4027914f26720adc0da8301070e08228a0c45309be17248a0950ea08740344d48de89cab39548044db99b7226a477a4fdb854a06545d644f58b9240442458929154e13dc0da84f4987b385c021906a984b13cc8214bbf9bda26a480840b1816240e2212c459298604ec25a8a3881633dcc81a80b1084a316a59ac4df08a6153ca109124884b012c2498fdb289e515448c81b510d24ea427a91e90096124c7ed891910d24ea448a944f177e51542798c25187a2cd47448e751d061c9c2128510987b124c7788f030e4e3122612cfdb12a7245447e966b122e0bb44a949ab9cf251a477a44f59d0e51a478040b19ee640d405884f518b51f7e3de934289eb40ec7ed891511fa59ac30d84f30fbe13546ef84f520261c9c4d547df9fb6245447e966b122e1f7c4a9c8bb2546137c2298fef0e1a46a23efc04509263f6c48c886927522454229808108a6379473f8efb2c924f5481b45af81023bd4b2493d520190d762d996a90b5d06f61ac904882470aec9ff40b189be3dcc24590350b9224a4a608917122a23cc8e588fd02463dcc81a81bd29822464434891511fa245c47989290b920bb42298c250d960d743ef8c27181e3b140da86a1016253e461a964918bd1f7e24580450052108cb3580690fbe118a1aec727122e23cc7438c631bda00dc01484232afe254c3528f2f0226147400d835c984b530448c8869122a23f448b88f31252172426f845309e6489c27a9057184a31925d7d41f03f62eba1ffc04b2c8a1bd448a949323960ffc8ff41bd8916137c61e85c91252530448b8915123223cc8e588fd10d248e4091c04b177e13dc7dd8cd12b9e1e94aa581b5037a08fc0918c2728d230d2091c029084655fc9df8122a47323cc27980a70916137c2298ddb181e37b46d580450052108cabf966b00d2118c089851d0a3e095434f8843246350ec6dc52278916114c6f78c0f1bda36ac0408029084655fc6dc8113244d30f661e86cb09e6029c2458c5d1fe2379c82281c380521c340e14c3d89e6029c61e522f80325092913c51d1085488600495b4a43b134c804521b805e3a0261ed0471fe2113c6f348df923221a42458459008a00a49be88de93c3104461e45ed822e108a081c03102051546389802d092e5b9229ed5c9060509ee4f0827b139d10963f985ed2af50c7616c831d0642109415942cf8d3a1bd402584df08a6591404094932ec2245c48a82cf1696472c47e855123fe11d407e853d038945062a79720993f4b8c64f886c9ac760548a08d62a40b1c34b7251f5a282365a7eacb831fa947ce30d931c90df11744374ee38e023b8a8e2d1c526cd47be382849123dd47c62618ffa81030204b22444f89ca113a8f7d4451b2d47a69f894532c893b8e1619492989b122cbd44c2faa724cea550c71d165d113e6559453089d257e25894ea8af7153c2dd857a8987130cba843ed84da0fb24acc70520710d6638487b72bde0d62497c915123223f44348c2f2cd5144602291cb11fa54ac771966a87ff301c11f84932b7a2a841b083fe87d7137c249845306b2301cb4394b52b7a245c48a89190bde1804961940911fa21a44ac895f0a2252dc65783eb125e03e462651db8d42) (ReplayFast.packedGroup 6 0x1f8466041038336136c279805108b211bc25a84df0206070c143842513aa431c0b88f0118c63eb441a82a9ac9a41320e1c10309b6137c27980a703860aa44548c7b0e0a37f2154c4f3014e11642ae8c1f2e9258020e1c10309b6137c0258ae1038622a441a8c7b0dde1c14387964d213e425c597908e8387137c22988d718e21c14b1685ff122e4a8c479845f037b1a84b3f94088207066c26d84f300a2116423784b502060a1c21289d5218e05c47b480b51f2e3eb49a88e51235606d4829410383e6136c22c805109e6029c0818e51183a37ec38682a90385040e0cd81f309b613cc028845908de12d426f8453037a00a418387411d4a2ac4b6195bf180e5a1ca5a856b047a147c2b894510d3e040a183c05121121b2c0f9805103860916386918c837b31bc3f08cc8820700a448b891511e6472c47e86032afe118c66887a50a420912028c4db00a240ea07dc4d509b643f2079c5bb1c79014607d80830c8202c40cd803709be1aa408184d502560144393828704de5fcc69396590912533400d803d0a6208bc9d080e90c2e16e4aff84fd0d2647cc48a40518106190405881030256066c07d803709be06f4183848b00a2245427f84fd0dde1c3438485b901e6423c11783f90882481c21d8a3f0fd901460958050860f06f404186410162066c0818bad09aa03ec01b8ca307fe04ac26f848904260c1c07483cd0eca08bc0da85b923fe472c48a950f20c50ffe09584df157a158c48a8051a39623f462491ff19a21e9434681b5056e186c00d805100a60894376865d01d106f635484f307fe029c24581bd01061904058819b02062eb409584d509be114c3508abd0ac6245ca7c85131f5a410a2b1c4ff09fa473c38685b929aa423a289c4df08a648c21ffc0830c8202c408184d507fe1224b5e8dde87ff06f404186410162040c26a819b01f6137c279845307fe1c3427f891725461a84a048d2f1bea15b46ef89d913ba4e7c39185e2837b020c32080b10206135435480fb09e606f40538e3a87d71fec0ed85b6837b384c091d39d04e25bb2081c0fb01061904058819b006e13cc081872709aa023c09181bd07d6124c92d43eb89aa066c14384df08a6312407988f1122a355c27f84fd2c9a473c45783eb1ff6144cba88c348a2716e4014957f08c624d42b186ab12110fae26f84f308a60b243f990f885931aa433497511e5906f604186410162066c07d810309aa00dc04781230e4e137c0de8c4910ca245427f84fd0e1216e462e804b20165504824811328b5048e9bb891d1bce303c9bb8ddf05921a840918de88593137c01480450e4e07cc229858f14fe16e4495886711fe550423b81130c3608bc18486e6820713546e683eb020613543f08c6b20c6137c014804b010611bc32080b103e6030422991db0dde237c08c892b10ce21ec47f954100d247fc66887a506c208f407b82c924c90fae08180830c8202c426a86a901f613cc1f5855d0926144a2aecc11014e31a2289c6a909be13cc22983ff014e37da1ffc19b006e37cc7cb8b190d423c145d5943b03b2245c85a43eb89aa373438681030106190405884d501f6137c22984ff122e0fac951870d0d5213cc350829524f65d84a1d8c8b014e3034611961918350fae08180fb0d9619044a941c389be13fc48a88fd296e301c48c8869122e23cc014966f2b7a03e412b8e84820703ec26a8641020606f43f0906518da1b2c57983ea837b122c2498c888207040c2894123ad32593207dc0fb182603ec0de80830c8202c40cd812309b61354631812b0086533411782250b7206d487e8aa71bd9048e07d80830c8202c40cd84d5038604ac5d684db051e048c244848b2d7a01fc83583ff1c2d048e04186410162070c26d819b0246135407d855d0b3616bc17293f1059621ec8e589cd16f624542b381188b5f136c612459ba0d633d470b455d89b63e5c69c41c389aa03ec0de84f309b6323c63880a7089e307a091c4d501f613cc92484db2126310c2278e4a81f7048c04186410162066c07d86a9037a137c2798453208e070c632812b299a08bc11285b9036a2a9c4d48dee838700dc0cd84d5050e32442ae812b1c9e22bc1fe940e824703ec35481bd0106190405884f309aa070c091848b21fd070e0538c912dda501c13882692665048e07d8def0fc23fda07dc1bd01061904058819b006e1bd426a80fb050e023c147812303864af448d96c32c8a1224bf98c8683871a7437a88b2824703ec0418641016206f426a81230912122cbf98c8882471a041e240fb837a135404186410162070c07d84890916166c09196bd24b1166e7f4869d0dea137c2298cab10f6472c95189152a1e37d469741238916377a07dc4d50dea1aa404186410162066c01b84f308a65914040891b25ba166c0918f97014e30e40478f052dda453c14780fa8b3707cc167412389aa376cb2289170246377a0e1c1bd09aa020c32080b124ce070a1ffc25318fd070e34e86a909be13cc2299645122a47a46f38f97014e497c64496d3273e440a0dec0830c8202c40cd803709be114c4aa84d503860a1c047828f037a411c1ff8f970abf3fecba88f028abb42acba88f2a87ff124c26f8453202600a46f7828705da3fec16297512c9a3c0c7d6904e837b11bc249806109e61bd42cd83ff037a358c34841bd8d3a06f47fd43ff8e72))) (q (ReplayFast.packedGroup 6 0x1a474a909320d64d3c5f98f15212d01a600a84db00a243f426f8c2f0dde1c5462488f1122a5db47698edd2c9a586476c401589b240d426a84db05ce00540348f731dea0bb427b855509be513448b805108a607141ff9409187901a600a8f21002a0b9c26d8069006256dc26f845321fa5d447fd406998aa114c26f8525008a14dc013816b015a155403481a10502272a034c4f30a26219c48b806909fe13f412986ef0b8e5164164911a85030a0470e889711320a0a29bc4df051e0a948f890108a4b014473c45138aaa2254a0490a08a1f1c1437d909e87ff009c2e485ec87e317247b942e79fde3bec00a84db09aa137c2aa845321fa1c34b9084fe838b50247534015838a020c00a80b100a2137c740802f2a4a0d640e2c083002a02c47b9805109be13cca268929106a395c61384f71b56136c4d4411f8e72516200ad035002a1aa40f984df09e6114c23781c500c201140149525023e4d3c29188f111f648f4a5a91cb11fa12ec48c87090dea1c3428795410232593408985b90a2603f47ab84250886370c9bb946f1ec9047e0e280511cae137c0149525008a07cc22985550102249443388ff122e550403494b72cd659341b0823d01f2047c445823f92ae0b9c3a441c58d5207cc26f84f308a611bc1ff802f269e148ca9288f1247a52d48e588fd12321bd4386964d0a1e144c07e8dc3008610949bb8c4481fb47fc66887a52a960fc411f80fd038a51dc44f451389e6029c6dd8f151e19143e291855524fa05ac35686ab169d0ffe02883ff0a1e3982288cc27008636aa287c45300a2137c61380312ea256dc73b4475a82223c21ffc05108ea0ffc72b44758d5213cc0538daa87ff155402884df009625e473a423391e223f4b358029008a23ec25d8069047a550426f94b701f248f448c864f05ea14dca3c4015a06a0054030845900a213cc23782330a6612cc287852302d6034455681a11ff508ce26d8f00802b0144237801504660d6626d917e8467116429984f3046600c426d95b7218e3d4c0688ecc846711642598a350a4630b20e1c04b2389005600a8f0b07fe3fc200ac05109be070c00a8359273e08cc7318dc515ea548c0258f6311e108ce0288359273e08cc6e143599e9a39849a7923d2d563d3a00ac05108b214cc23a939f0a220d6405680151c7514469cf850f02d603449a7852313ae068478a8e048a1f01446b94475a06a13cc1e68c4d01a208d42dd8ab50876430a1e6c0511cfd070e0e183cd182d0ffe1ff844f989a034411a85c720ba10ec84743ff80a2136c74a43cd89e61892119c0511cae4d3c9ae88f0802b00bc227804b09be114c99d887b10fa472c479801512022454a91846304661e94b00852486b3014474041c398ba070c028c4d900a10c5e9a78db283874cec43d94fb184d040e478934e80a30144081848b0922135487d410382060c5c23a81c3079a498c26a8051020611d40e183cd09e611bc25a8c8909b60a1c88390a50d421c1414c948506b228f4884872b22150f3626a84db050e3fec26f83cc838711d418b810300a200dc04184f308de02c41ff819b2b6e070c26a84b51c2a42a44ea8f9702e23c9a23ad03508ea0c5c081805109b613542878fe909e611bc3899513122e4a8c288804f006e257c8a745119c2e352c8f1450f9fd213cc23784b504ee04ec51c89ef04b2434223ac3170206014404180b109b611d426a84df08a638548348f970e1a3c9c27f85552e4111d626a9112862f0c5c0818ca287ff040c02884d522090c5e1ff84db0096040c060831708ea3dcc7dd84f7036a13544d54475806e137cadb8ffb09aa0f368f79010862f0ffc08188d709aa3fa20e1c4d5033604ac01b84f308de56dc1e6410380a213cc08181c309b626a418b8e4b1c921c14b168917254648543508df9241e0a1c14c8e06862f136c0e18051062e0a1c1ff804b15c2116409d90450e0a17fc52d8ffb208e1cac3ee90490f6e297218bc1c309b641143f08ff08387040c02884db038613cc4d4845908de04ec6a584b11471070e08184db09be0ffc0e18287062e3dcca26891726ae4a8c22fc5c908b213d47fd87050bfe2f9a18bc04b15c2066c0958bad062e16e4a66822e862f066c14384df08a62a9c18b81b520ae44fc2af41c380960ffc26d810300a2030422f8f731f7613dc0da845909ea46a40e1445f833604ac26f845f0b72089c0da8f5b23fe3fd48e589152c01117e22c813b00962b8426f84f309fa2a9c48a81b5044e08944228c491fee4b645c48a5a87ff014481c43cd8962084a18bc4df09fa2a9c48a81b518920c5c11243078ebe23c20e1d2271de1040e060808309be114c08180b1060e070c382962d0bfe549448b891500024a8c47988fd06fa117c23a861d0d42502435c879f0ec6143a0e1c3070386020c237810301623dcc26d805109be33044548835290a1bbc3879639023246948d3919b0b721fcc1e68e4b05b60a441438a8513f2394a1e6c4df106a046445486ef005201145d7851110ca459a183c083020602c47b984db09be114ca26891711e60c1c38281bd8bfe117c95181bc860f020c0588f7309be513441a8c62838711bc08184db09e6014421284df010602c47b981c3289a20d427980a708b230c2081c4db09e601442378103084a41120e1c1c3115231ec3829092838713cc0538c6d1832) (q (ReplayFast.packedGroup 6 0xa4c56893068237430c6d68fad1b79046665c80431c8503e6a4b9458809b1c74a804015802a01346994069a3924972026c06905da137c27980f909162f3c0168093023201148eb811b296247440de94ed009a2d3419688f30b9a0804abe8c610e2e55044c0886511ca23f48da9574837b01a407c848b01263dcc1768bcf0232046c8e894b102ba06f414b90351ff61a8ca5984370b72326477d41bd979e395208dc48b09be21b443888fd10d248f4aba97b92cde55f4630823d06c217bc3b3894e823301a407c848b0f8e024a07cc11920120c1c61b80f909a206f207cc119060e01a4012804509260bb426f97ef10da21c457d837d11fa21a448b858f2aea52dc03393172c8a03e408d823d04b608fc456437d89262bec48b9639206d0c1e03490390232402492084d1084640b481a85c9060e0a6caf243078096137c4368afb239623f448b8cd123fe0df4ac982b7036a40fc183903c8847108c81b804b09a22ee4892887b15f640d459a86af2bc9108e268816306721a8414d964107f721b4af243399bd2010c62f41638d02379a08cd0090232058a0dec4d32089046603482ed1ee640e419c8119092613440de9035206e3474a5c8efb1f5a39fa08ccc5b248212b408c83b797d640f219cc06905da3dcc81c84df0672124c26890352c9a5fac4a6433989a249042298c5b206a12b408c85bb0a9e19cc81e4163a01201a47b9816320710bc62dd903482c7490414d82f1205a058c7b38de485e3124c81642bd80863792138c5c70e121a3a091c4df09fe56f448a8253239651b418d4119806a23d2079c37f1ff501a67f780151a6603cc034829318b6474457d891710e221a443688fd091654744c1876709be00b407e8dbf2f7103ce2118069002a117c079811902463dcc4c7891e82330a74147903909be122c01680fd002a0fec1db82bd0e2a0bc4668887b239623cc48a8c61023217e42b882710671048e034842308be40e42458015207a37940918f10888359dc77d4271a0922c747fe40f380d2108c22f903909be122c01680fd08b213cc95896e51126260c3778715177e17e40798f730b9240d2079d1d110da23f48e3848b09be4ac427a903f09be122c95885b901e6013c692829101464ccc138878d088222da079c48b09be4ac42dc84df1c7603cc3f996190e36370c30d847708e6002429c9507036a16d227ace43273e46042dd918888bf01a426b84df091600b407e845909e6199c5df42bd8916137cb618915239623f466887a5057a4752211c06909be122c01691ba879b53e4b5b406980d23fba1e2c7c110910b9e02783c480d301a4804420395f622ec2b94069846601a481e820324810a062e4817b2d69080e26886a909be0f3410182e705024e7c81b42e7a0720a0425696bd206a0b9c73f42818502316a101cde50d3a0a8438084df009632ac161899d10f62204ae6896515f64a8c5a592dd2a1e0224bed87a30606578c406876104050ffe3de886325f50f166398d4080d33fbc1198069201240e426884df078a0e1c26983cd9ee640d4b2f903a878b316c140924080d301a46f24387806a12b4bce437d8e1231421acc7152ce50c5e3508d3f124d0a0626f8493004a03f2034c0692012134c81d82811fdd01a6034801509a23582183c7230fe61bac30d91230b6d01a60348fee85df061462342e78b76153c26f802b030252e4ad2932d0f0e21b2034c0692012134c140903a80d300546a480151a6a01a400a8d61059f134c6c742c98b8e543c48b82ef0e320a0e2fc915a8503137c75a4233802a34ca0decafb127503f61509204802b136400a40fb91020ae47a540b19886392a034c29500961a8426f870d12f21dec99d8565254d005600a84d509164022028c54f0b76574cad04015a06a03ec26a8069002a014404184df01fa3dcc058944d122e23cc1198043037903f67cb8ddf1b5608cc26d802f0a4648f46f694b512321bd4384964d1bde37c4b0c8de881f7135403480fb09e603f414084db177d0a0607e8061002a014427986a92c5a245c47982331f2e4f9c0538f73201a45041c34233862e377a07ec01500a2137c07e8f971ee651340dec1bd07fe24a462a41bd984e20d473c40fd9bbe376c63d8c0e81f7005404180b11f2e3794034c0691ee603ec26a835909b613d207dc08300d202c47b9805109be03ec26a82c9002a03f4b16891725464d5c35484df037a5dcc14141bd80a2309c73c8fdb08bd03f600a8f5b036a137c07e977323523fa207ed1a9244d03ee0418069016258b448c88691ee6014426f974d18523afa034c04b002a01440c4806909b6135407e864115c204ec0de823301f641141408edb25b2333416789da850301a426d80fd009606f407d828120890b3e7ed8183218d0a0602884df1d0e148c017934f060e52d2119c4df208a3a1c80888a9106a4d3c387964d046506f626a84db0c8204ec028870506fa0a0426a805109be06f4164ce812ee6402a0ded62d122e23cc382801509be114c0de84d50507137c62a8fdb23de3fea140d62d123221a432084df09e611bc0308835096a39e4a198a3881fb2f1404880fd05020f14823428181fa07cc167903c81fb40d400a86cb03e604f41e68423269e15dc07e88f080d33fbc3f0806905023fba07ed1cb11fa03f2140c04b1dc640f20e2c92f2c9901a626a805109b6) (ReplayFast.packedGroup 6 0xfd4170458d96ae20345ac458b8b1a17343b0858b1f6d1e5e02a8eab239201f2357cbdb0d5e2f723c3d191092e440232dc65b0f0e208c4148a6a8f0f28bc40e8a308efb00a4017802d17f51d8e94086ac8b1b163451b8fbe84f325ac13c8a59105629b23b0c5c50b7a3ed22e6c5cd170617047e6475fa1da16f487747498e9216f42e3907c8e9342442e0907a8d9f2994534880914cd193e5ef8bdd101e2e2a1d6c64f14ad0e765ba839d16d90e8e36790be872f0e5c3a483ad074628823a4c9fd073227fa1cbc9d113960e5c4e946af90122f7a356c6af0d5a20a440c8a6c8d5b299440a8a688cb7299c532881f14590e9e1d3865a87431ab45b98b6707422e7202eceab00b91c865878b05072a2c5230bc2930c2d1c76016932c8e3730cc01047198b8e17046ca8e472332185c88147179ffe1c5c5f08829171d1c5e4118821103a2e32329caf90ca62ba2367d0c5092e428a35ccb5114f22f844078b8c878b0f143e48848874f0e9c1ce8a18874f285c1d38a208d5f28b4517881114650b8636982e10dd11ab645f8b71072a2de232ac655151643122b1c563217d100620284010dd105fe0bf8d7d030633c20bfc18502fe3af22b1d65d0ac635f21eac3a515360f5454946ab8fe6176c42746a3905a49145ed881517151a4645592d2875f101c1d78b1280bb5aa402e84828b1b16347ea404d89b60132343c2b91bd115ee08b803f1efd117e949857a80bf017c22f46378c6e2b62340d2e70b762ada026c04d204d19a61bd8d148cb727ec4fe839513fd18de575880f15d9159e25c89ee882b1ee45848415036a25f41dd404d89ae0132248c1bf02f2159a085c7131e8901360268c5b206a34cc24890190216487230ad6b5068705bc77d410b8c2a1264012810b09c216ec32d92ae82170d0c31b810b207237943ea8fee82174dec31782b70e361fcc6f28fef207e13940858aaa8c6f12649b68ff31bd20a4c34343438c6e40e432d8adf056e0d0c7f746378c5e1c6c81b87f30c6e196e1498fee8c6f12649948afb1fde40fc48b8c788c2b126434086410e42009402695d11bca139401f861515560adc37386370cd200fc24c8025180a196c9bc4681a0725a9404945af89ca16ba334c28f2d45193e529881d14a9013681384db09ae15dca4d9039009a193c90e84970e2634cc334949b20724e7c81b84e1024519a67b990350cbb3e74a76464f80863fba31fceed014110b6a4d842c809b013481346218a6208da026c4db0099187675591ec8c0b00249d9404d89ae379490e804d0aee40d4a4d8d33145217b624b90388b5f518c1df886d0912500a2b6d3df090d127e019849e809b01347b9449fa7be11ca19fc9e113fd0b5657b8c1521c9013626d902709ae01346f240c58a9e2fb2026c0c51a6615dc269921d009a526c16a833f22fa13947f8891f0aa10cfe81c84e51df63fbcaa994b285ab526c302818b006604ac89f81f72cee02d49d081cf03960cbcb81886106a50136a4d8721054e269cb45831f05aa47244cc856d0e420a9cb45826b086e0bb41c981f3009a2ad42f18797197e29544e18a2b14a614cc414833f1486265c474411ba01a3e6c73c40c59a6615dc26980c51bca526c804811b09ca40e47f78ffb053a154208dc7212936015481a802d1ff606140428afb122e046c57f8489265614cc0d8849f1d95046e24b85ed163654ecb268d27207e16e47c59036818b15dc699921d0b5e526c71d8e3f092e031406096770a3a55f491e89192ce2593408d40c5892e0314b308daa8c070614b5a45afa93601542d786028c2f00b424b85e5275916be2d786058bda40e2301d03909ca125c2f6913f2cee06d428e8fa70e263fba2f6c4971e21179638986ce8adb2d6c0ea85450dc616da026c721054e0c7cb45804d0ada0a343be819d23cd16be019812b0c3214da2cdcba104ea0d2c2a4457789224062216c4a3262a3e2475591ea85b30b643fa842d15450c7e16c842b063d15ce2fc828f1a7515b621b82a70e6a1f44a4696af2e19159e2e297188acb00ac73e41c3838626cc001934a8ac705c468341c1837e07022afd3652b1915760e691ae8a6f02d40c3938e8a4b076c9b145138832172c105450f9876518c77444f5a99a0892249c16f1df11236246936c81f703ecad34491800a409a23bc27713d911ce05a802088bf25bc3734445934a43f2211c50f21350df6734959286c3480c1ff432d8bca2762186c24b0c7d0c1e38682a12001096e0c2905c8467122c119423f85262b9a119c49121f508060bd817921a50716389918e837b0c34051411b830a381c0b7811a82470a4c2a8410ba39624541ac40158d4e5cea002c233002a12440029485004a50fc2228923051e042c0de8c371ba606140b78f731fde40f473f8ffb1df656a421b8fad0e4240dc0e28122837b27c40de410b802a0014a1f828f004a248ca42903d037a3fbc0858de4837b001400a95a9287d001618381bd000a096c3908201047e005424890372c9a312448a4307837a001412d8721040208fc00a84911542312448a87bf207d096e00a820110ae40f211fc9f1000b080400a849109be40ecad487052c5a5b948008917000a057409f923f1df5080681681bd9fde005446b81bd002a544c48b8afb0e26124426f88c105263dcc800816f18b63794a648efa837b3fbc81a80150e26)))) (q (q (ReplayFast.packedGroup 6 0x4011887f02263dea057c70f100e17a42e081e901ea02bc7878dff12b63e1a057c5c1100e17a40f480af2bf20184a58886d023226cc7aa40af93d207046ec8dc9015e308207ac0831f3e38648368f2b2212445400280af09ee0584451885f21ce32442448113035601543d3409f89ae027c8a9834703ae027c07a8f971b1503d60268347013e075c80681cd0812430c07a96fb233a1bf421c9091053a2ae499c8cbc8873010c65e8297157103d601685c70f72061407a87150c0612f499640f58b8e00b407a86fd09c6180a07acf97009a42640218b450faa331c07a865a8813013404f900d08120d1c04f81d71fe6062c0e68807086e5a6a0ebc09f2056027c26d81d71b15102601687150526563443a8afb25ba183448b918909c61a9c15d853d1a19075e0eb84e3013e1a9c204900c86730ce47f944099dfe3d1c82041d7813e0134827409f89ae10e40eb809f0812136c6be8d5f0a9e114437f84ed235910e620481d70dfe1792142c20312ed075e26b809f20f2075c04f8409068e401c22882850872467c85f8451096a131c7a1855b1e81131e35384ed098e48046239028896b136c2b1443989da136c4d38d7d056e1a9c2a791a0850b0d1c204809f200e010c3fa8285217e114421c9028850b0d1c20485cd0086075c3f28807009a269c3b09611096a0a145db45cd83ae027c20487e5068e016c2e6874920f6153c35389428b9b016c3f28807009a5bfc4018a6883af135c04f81d709b634c20ebc09f0b9a193c0eb45cd868e027c20485cd20f21d864d382d705a60a9c758475fae0e0a9cb7845cd8df240e20ebd0eb013f10241a38807009a1bf43af85cd100619dc9389611013e075c75094a90966529c5d98bb5103e2df23afc347100e01342e688032c22075c7508719800a40122f2c6a70576080c52545cd8bca102204fc8032c22075c04f44098b9a013420485c109c21c5480984db1b2200b45aa4409809a10248ac465b89324ac2204c409009a404c32d84e10b82013426d8d3d068e010c0268c6509325c0495846ad89b6364232dc04d211910261a3804d0cb6423426d8807009a0a9c21b89a7064658443568641092e102448b88f31b22201c63085f90ec61b22356c2a720720014b7897072045196e0269012868f136c32d86ad068e1c646f18a131a611c6632d9006868f0d1c32d8fec8d5b173432dc65b1bd21ab402683470cb6462437e82c30e230b9450a46ad868e421c32dc6ad09b2196a367cf8d2b411ab63568d8b068e1ab402691891fe637a4509900c8d8f2f7c33b8b8a8d5b01341a386ad1fde34cc37e84e10b82140410189168d5b17047fb8d3d202637bc38a802d05261a3a32dc65b0b1a1bf422886ad079a379a356c3470b1a1bf427085c11fde0b0c280891b0c1a536a32fd095018a3a5a32dd00d0f7e013480986fd2b3a140448d860d068e013454894da868f136c1a345cd809a45622c6c04d20790d1e26b858d1a6216348a9858d0b9a0d1c327d0bf0ec245422e6d0070b1b1634026864f0b9a362c2f28d908c9f163402683470b9a193c86191890dfa138c806802d2082180e2e386028c9f40f42f2c6fd2d39173640386770ffa49c4b0891270e9a196c94e8320868f16344038dcb068d1636026858d0b9a11448188c592056378c81484ed0a9e1a9ca1093368b9b401c2c6c5cd0b1a19042f286fd05da193c66a8bff1a6e34d40148499058a5682327c45104a2317c62e83cd8d4e0f322f2c04d1a7a094463245cd809a1efcace85cd0a0224548e585e48b9b013437e90128b1b201c1a3858d080e173402687b716a6193c81c84970a06245c48d891915f623cc4a288690d5a33546958bff1a7a34dc69a80292a325a0c3f287b90cbe20ba356d1d12962318414785f90d921ec441886ad030a41043f290468d5b430c3f290028b1b201c1a3858d0b9b42fc2e68c59205634c48148029030a1ee458f45cda1da357c3af90ef0f72153c3fa85cc8b1b201c026858d0d5a196a327cb532b3a140448b93571ff2403480582ef1a59163602688070f462d4c3db858d100e58522c6c8070c9d0d1e1a3858d086e013493887c08bcb404c6ef933718a9163621b82a7068e0134363434789b6134c388804d068e196c33b85e50d9d0d1e91d804d0e220d1c2f2828f0f461634327c5e30c9d16362f282e50e321f246908b5d104a16321a3c9850d9252343b78791083a0d1c1ee96ad07c51c4602682a7086e1b24a4687fd244629ba356d2710d591a8e41686a30e2220ac40d8bf48e231a8c4168b9f10262e6a2f2c5e50f8e1c448b88e331b02284c83f47f5804a00b464247d5852e367a363d2810d8e49823e4d1630b7a45aa3e3d0f10df243ca3e0cab50bc61a8a3dfc5c70b82440a3dbc70f0dfa369488a825119951c4637c87112105179638a85e50dfa42723d1c8030ffa0d1c3a687908f3f24cc756416b82d61e7c0b38eae88472e1c21147a186da1e822e7c4e30b9d17ee38285fa84030804b82435b8ed60d6a3cdc6f70f3508ee2ff823a8eb71d6c46842bf8d520afa12fc6f504bd17ee24b85fa8cc7114493e447f900e198a120c0530481065e0cb847e8a37530c80440bb8176146a3cfc16b02de059c72e4761852e33122e6c1852659036e06d81b087eb0764bc7425b9a8a096c838416b9ade33bc0b58d0485ab0b5460a90dc85c3) (q (ReplayFast.packedGroup 6 0x20c432890a490630614544482d905a42940b68f22905b06144614821892e4db2192ce371e92458c192916a83eb07d404447c5a102001483b43e58a9e1384bc643db8ff641e2109c19b0256084a19bc3e520c50c6e0028d44848310ec3b281cd2dda013c0ce8291055e09d4051832f2b5a0f6c3e2960c82a74c5402a84a3006a526c18d848280d3067409580b5066e054ca5f8241117a3204034481d935e4222404c19d045d1ff67c18c6b022e3a4a3fdc00520dd1d2627087050e91096e0038fee80a3001482e907104b61ef402847f58e021c4c88c949b22251f5608b8ea28f93122430d8b608f8f4b7430691cb04791f063bd8e108f7f3ad470842bb95220aea3dcc2a11a591ede01488b4887300b43898551092e0a7421c94b4800f001c81d47a789121f8215fc0a71bc907060028de0800f001c26c82be812b070404a47a3877e465a15fd0270e1a0afc4c34791856a547c505420d97e225a4005820c8e3b00048fc4007800e40ea2cdc055293612a49958533134a5dc45234007800e1c742cd90f68edf08cc16a470f8ef638322cdd0370a9e1c3c38684e10b351d8e1a2949b1c311d8624b917c8e932a7c5dc471da06a1c3c81b870d0a9e114427097212b4119ce2288a470ce638c238bc70d098d1c3e00390eb22a2029c716903708a213bc2a786a1052a0ae48ef800b19cd1b1e7bc8939269d1ab638386f722be526c8b14519800a3572128c2511955056628c81588b3756842cd89168cef06049d3852325bd197e4368873302e4804358963c8c9f001489945a3a31a127465b4007800e40ea2a6c005203110b63bd8e1e85e300142dd912c800f135481382f10922001c02a84a3262a49e42164491800a35b218dcf590921092e2518055006a092a178d0270e1a0c6a003d027206e34cc2a682f109a20a8400284e10b46543c5c88c5718ba001c2a7867318ca268478f8c0f056e2592178c4d109c200941788b908c1725443d88ca08a9b316c2708025172216ec268854c8b4716ec658459b936a50222a6c4e1196200942d180fc88bf117ca43441b8526577a170c2e110990f7e30583de81e3333cbbc80f0866f15341a583368497120c9778ccf0496106c28a86032b35106e20d859a8c5345442618f3e8c071d4452745cd8b9a35f22f5c707207110b601a84a308da10b47ac45e58d3a399a2e6ceb51c5d1716012956a8b8338b411e91588b5f0154256867d090916962778eb4838705bc0e145a1854234c22cac5231fca4d3a2c5c4e52f6114f69ef810e8a2738f42728eb51b15131ea61979a896b139475a4491a49e566a21cc51d2a7e431a20cc70d000a35c471190e3054200b4a7993ac8813128431788e7172d0fce18088c516190efe4ba825305860a8431485f90d2a186c586897712fe2bec4418dd4867b246c19e8914868f0b0c5864345806212a49fc433d87d24b74306879a86370a844c3423d85421bdc34e82c309e218a44ba91f9134632ac48395e30db208f4acb804707e60d12172d5cb021d07a68fe92dd05421a840f482b92f32356215dc2e515f909464418d0e84730a7c6cb897311964d6a0f4c2a10d4234bc15c823925c5075e14f87bd1bad06e62b7885882873a7c999411985760a4c101933c81eb0a5c0a140c580520312057c4d7015d031624c9686815f02bc81580af013e201c2c585e9009a04648c440af89ae136c0dc80f5015e031485f915103ae11440be87b90679075e2e2804d22c636142a7817d0f721c720dcc0af200d031626d80af01ea027c40385e903d20134128831b0fca171406286c7083241ec1a38d46818b201c2f4831b09da1f942e286ff20f6351c016817b018a0a3c0458bef10d903166a3854f02f601340628e9103ae25042d085a50a7206d40dc8f09032233f42ca431b8b8a01348b190830a9e136c6c2817b17da53b476188730fde4c6c2898f49036a2ec2128c5c5100e418487986ff08321f9436341e9813e201c2f480f50b8a02bc02682a703d209443f2916321e60c6c26d8d848637153c3f285c5005a05ec55d831b1c6e010c656946517da4cb44398ec3101e1fbc0c8820b03723d2218dc54f12b62fb47a481911d85094640386c717be101c93896110e2e412c18d41e989b607a407a80af04a235ec814834797de3c5a128c04d04a217148b18d850a9e00b40bd83471c6e010c656946517da4cb44398ec310461fbc10581b503722ec47a4434789de06fcb3c94b084a317143f2880b22c636142a7802d2ad507a604f80f5015e136c02690ed100e17a46af817b0a9e43cc27687e50b8a201c35381e9008632143fa9465265a21b44118855137219dc4db41e989da383c0df82cb128d03d604f8fb3015f027c0578715100e17ac07a40af89ae027c40385e901ea02bc02686fd0d5902be26b80ae83af2beca5840af813e201c2f480af0b82046637e8a52815f027c057804d21fe4234021804d1efa411c01684e130460efa057c09f100e17a42e080af14a503d62e08a52815f027c40385e90b82013438780af01ea046410094b110e61fbc90081d703d2393424890d283d30bbc7fd41d79fa60bbc7c9411984023e7c70c90ab221212446538c4681eb013407a8119212a197c7c3817b0322276208cc093304a09440169181023216bc7e440f59f3e38648369109222a00140df817b21ce4bfc648826f0b5e) (ReplayFast.packedGroup 6 0x48b41da822910a206741c783a3053a0aac39084f916862cb422d82ba8873409c0028d6d204e0014015804d01e24e7c21c8e1f09ca08fc0904439800a01349cf811d09e25f4c706411db04a439a07ece0d092e3892015c02b211600ac08e902701e23524847939f1bee1fec07e8857087103f69cf8df701fa10e65f5908c81fb1fec9cf86cb1bee3a4c8318ab3103900ae81d902701fa0474078802b0922364c21c84d11b1110e69cf8cdd10ae128caf5805509061514977861b006a36440eb834712ee1c6c951818b1cd6353a015d02701e24e7c25a8e4501e2409c08e80fd096a4e7c213885725de186c3868db31c86138c0158e5a884f00149cf8e1e83af18cc3f691c9174105b6150800521761e6c4a840fda04e03c421380fd1b1e43f49cf8e41232a193c27285db00aa45fc21c95eb231a12a412684850a8a15042ea40fd823a409c078939f01fa00140b68d930e1a0a843028ea91c3600ac0eb93ac8c0b391401682a10e1a4eb4244878729361e8a07ecd33204e03c407e8605273e38422eac6330c5a1752302c4e5273e1efa07ec2a1273e3a648e88875257a03f4af584b500aa176c9cf8e3f09520934a4d84850a8a390c319860a8bab4bcc65087cb2bb503f60029345005a03f475a97d28b3712d471f4551800a12d470f44278ac213721bec2a10e1a11448e8887510da21cc57d92bd2402245c1be8ecf2192060429183fe87e70744be0411d823a3fba1f4c433084e0d4a1e7c005226d0e8625a8e20800705bc94780030c090476078811d207e08ae2ed822a83af12243c383bf293644720b6cd791c5643a4272802d25a203f208ec11d232a05b408e90cb053e409c38680f1025603042c781f32306175403082b5110105b6813811d232a15843ee90cb0e1a075a08ed02701e204742688fad02564e7c00283a1079e431c89d8f5d1b32392c5d0816d053a215c1298b3323490f3e1d09027000a03c408e84d102564e7c38683cf1aa2337c6b7829f25de2e8442b861b04a6366c16183f2879f0e84078811d079e13440958ba104a64e7c71d897510ae46021e7c0f1023a409c00283a10e1a13449cf8e2103923ad21d0d027023a03c41e790c709a2176c7d6812b0c9e015425192ef1742120c123854510ae4bccaf587ed171246dc64e83a0879f409c08e80f1079e353c14f87bd09224e7c66e885707d236421e7d02701e2047409582830d9e2e84129939f1c0a25d442b90c885071c343de95bb030a4bec43a8873097e131495e9201060e15f4bc984890505047607885db204e163c2a8811d0b36431a08ec55101e2176c813858f0f22001408e83cf111635d23c8c55101e2176c813858f0b371c3408ec12b018207cc03089c5023a294a2a8cffb01e2409c3c88d8f273e0a7487e80050ac215442cd91328f23409c386879091171c043898da72936368a1e7c29d000a44cc7d682b5079e3ca488387f502da067c54c43cf8bb604ac060858f03e601848bf819f2bd6220438087131116547428e97bf01da479caff83cf16161aac5c4488b8912570c8c9862f231908f611e913c91032ce408e8a768aa3463472084e50aa121f60028ef6909f176c095819b045e10ec43e471b8906572c38d442f8952595c6a095c30fee10bc33e884e90ff176c0c481d102ae355c2d946ad83120744356815490fb00c40cd8aee90ef12a412688772b852186316867d10c10e864268851237a1e541d04493892640a243bc5450a82218e316863325e621dc3e14861a5e6217e3fb83c4831710ec2ed818a90af176c25188571d5614948e44857a9361fcc02a85db09462e842418eab292e1514979422b887620220c5c1d1031608aa2d7c5af248d1ab608485b083d31ab40f448498bfe34ea410c2a12c32447c79f8e2d02da2082404c12b101120865d481f487630b0c37b829d10f6220495192dd12a20ec418145cda2c241ec8908e2f09d617323d0d08f22ee44ac6c387711c7103c612d84db01e11b3e00290b084c7001489640f184b6134c0784121800a408a078c0f11a92096c26b80f11ac203c46c580f104b6098c0904615ae5a0f366c48d9119e616ec9a787012cd1098e02684511b12364438083cc824335ec078d027024203c4002901902d3013c254978a81e3096c26b8121204e096c0268169211e03c48319087005a07c4b038461247a24648449085211a16ecb6e4169809a05a407885330c2a56740e58a47299219ac13189dd2d6a06c43e8896114cd1856367861482d32ad42f1816914a51b3e42b8701109240d2090c25b09ae04820e7c4f121fd04867f7825b009a04840e74615a30a45ec4108ec8839f38f427891888243048480441cb8e021c4c88a4121a04e096c02681210d9e00b4270903d0e0218540958033227e59dc0fb81cf039614743f694b51ef612243d08ae28243409c12d804d02421b3e42b87010d9e21662788e3a90af3b3c5909180909313842dd871dab4a39fa090c121005a40f43808615a06a0a3627085bb0c2904860958033018201840c39677016a07dc14693a10f2a5c0c09087012079048652689c514ca048452d41d3891242e460a40f1809e00cc09596bd1ba212c456f899118e6090c0e983b525e65104ad180ed01e214c48db848689e30b0c27886a70526080c4c6887b0e3921160da913e906b41447458b21209120c6a7b96808ca3))) (q (ReplayFast.packedGroup 6 0xac04f82332032111425486792b8508ce026829306c1027e813809f00561d042a684450952594cae1409f8056409c119809f09f338fc74c8e40813f1bbc04f44f18d6a4632119c00500c21904a4d8723302608cc327409f89ca00b481d82a1013d0d868e88afb122e40f4b409038851b0a3481b4307830a1ef4add830706c1131e45390c705423532183c02d263255c422d8306813f027c5c8422b80aa12a4b2b86790909072e02a861c80a700ac3a08439006204ac0cd808f055a072c21d822b0eca202495a883d00a612c402a8d271f1e503413a405380f201fc029827488f70a7c817444f809e00cc095868c888b00cc0958f7a88731d1c0268744885f21d43e3886c83a7029c02681d2884745645098e2c8373168481741a18a9e13ac02582a1030a482404481f510ea21b42cb92bd11fa11ecbc986472a95027ea6181b9263100ae7f7802b09a60682015c1a109b60684026802b013e40f4699939f09e23792042c565010a40a40c08e7c87c3122ca3e424589ca001438a85c72b4a39ea0d0d03b0342135412243cfa386238426295d309f509167f782451a650f0e01a80051ade358c1e1979d1aed0f0e00282c909ca33621dfc70b03ee433428e88752b364af42fc92ec846b00d42d741a19fde40ec813802b046a0efc1e183bf0e2a13644038e11009e4e7c55a85e3079e0684ad98c7307c22a545ee43e1900e31dc1e894910d450f3e403847f0fba2f721e1c71509b202441e183cf293604ec28d8a5a879f2a4438843c3800a024487085c70e1d0efe38a84d90062131c2a68055293612a49958a3d0a66291c22d8f5914b50a76147829f2b66377211ac235211608d483182351a9226a4813829d1bed0e262ff8c7c853b00142c5906f18ea207211ac23521fa08d48138d8f135200ac720829d135239040029133293613c48c9429d900e185c8c64269805a1faa11ac2351ac20916813802b05421c544c342359a6626a481382350aa212a4a4d8de5077e40f211ad0271d3226a42cd4233805a3eba0fbc1810f6a43345b78873098a60220e5c1f7078622ba08ec54f01fb50444b48d2e81e31f741c487d881a345246c1407d89863812015c02b09aa03c49cf807d1c8a01f48809027005601f407e908f09b6136429983cf230603440d091950e1a131c4ee8a47293615ac2b8867281a303448c140fd879e015499584db0912423c3f0905881a31f748ca870d07c2299a03ec02b09b603c42ed802b00624e7c03e80fd1c2210bc03e80f1273e5f4c01585db0d5a213c26c902701a2001471040fd80fa00ac26c80f1109e4e7c07e811d0912072c1228e1101a2392c7248db5005e161a068cdc31b66034411a843b1c09072e2ed818903a2550c43f40fd80fa00ac26c80f1109e176c813939f0d5a12c407e8df70a66384471d82330e2622e45d3407d81e2176c015803100fa10bc0e5807d048b00ac26c80f1109e07c42999027148e108c365881d0e0a422a0e5c0f1005601f408e848909b2213c81381cb048a1c343fa42458a66291c3f084448397409c078802b09b2213c0e587130489072e2998a470e2e269208ec0550062570ca82807b0262091c13a407da04e00ac26c80f1109e176c01886ad00fa04740e5826920c613945979085053a422c7858e930d3a198a0e5c4e5000a437c0e5870d0c9d072e00284ff122e23cc896934f1d5904762998489066e00140e5811d0e02291c8968a2521bd072e2928d4080fb1394258876f0396001403e8a3c8467371c6db80d1046a10ec70440fd846603f214ece97089e3c3a134d05f20e23c1c74780d1046a10ec82e41cb800a41dc82f8e8f2ee641d203ec7130e1a451a015c0f1005601f40e2cd93009a4e7c722908f09e2465a03ec02b09a601f4813802b009a03c49cf87fb0396352426b9607211a422437d948b122e2bec4798df7038a07c4abe8e8d297241920e2cfad2c0e549c48b8afb20c64214a598f0a80fb00ac26980f1204e00ac026826900fa07146b08d912a9a245c47984d711d907169cf8fad1ac2338c6c8954d122e135c2288d0924a6362203ec26901e200ac81384390396013403e81c484d303c401590270872072c134971d1ac109a621c802b009a409c13480f08397176c43b41c5a73e071427c81cb0bb6549c48b8afb21fe0b0c771896500020a3c042815d09ae19443e8843b07c61e5442841c5a73e00b40e28e4309c61c042e79687051e0a742fc95011c09071601685db09ca071438082c32a9a173cb438ed5122e0a3c2fc81b515f61b24a5885b3106e562a0e2c1c509ca00b49d69687051e0a742fc86c90fa24322134c0550bb64e7c24495c3090615142a0886304d2384415dc4971c7d09a627890ff092e463a03ec43900aa03c4813802b009a00cc095807d057612a41268f7b1242570c2a2854104d221848df42bb82564e7c15d84f99c860e3e271823e85773eb42ed82bb0e020b0caa68ee31daa259448b8001036a0a3c57d808502ba135c114843b0caa20b4b4185f924961b2215dcfad2026135c0e2802d09ca549c9d69687122e0a3c2fc8afb0d9202143e88f1a80fb04ac019805501e200ac24495c300fa120c12385450a824bcc15d8b0b0c5a19f442f42bb81e2015424484830a8a409c01595c3006604ac03e824725e60134b3a8fad0bb64e7c8db94970e9e135c3fb85ad22de) (q (ReplayFast.packedGroup 6 0x34cc80089fd07322dfa024c0012992013431491568003012402880870001014600a84d32936014a000c015005603940158439002a0124000905d009a4bbc36e811a809300043fd800120f1011e002805120e5000600a8001024600040438047002a00ac026949b08724bbc36e804901623812023c0150002011c091c4d300a70054251803500561d043a18053174204a4977866d03ae11b412695eb249d011e023801500021354015804d293610e497786dd0236431c25a8d4e82370124058d2ef00aa128c2418eab2936135401a824b056a176cb0c85450b6606c4af592f30f2e0ed411a839f19a62f8a023c087008e378a043c4d10029011e00a84d3008d014e33c92ee808f42fc00a800109aa00ac377805322ae35ec14f811b008d014e00080150093128cb3d4047894600d4044887510e64af4900808703d1000600a84d1002a011c813804909a2134c26a8005098e193c85880051ada00141418233227a07140008089076247e2024c12309aa014a023c0470092005426a84d10246014e2698cdd000a389c1418e20808f0124058802b002a1bbc26981c90e46001425684d309aa13442638047095a134426984d5000a131c0298131229a44ec1ac92ad2b7504c625684d109a6135400284c7096a014a024ce2d002a1344058813100561c8c00a84d5002a134c0248d7c8263005409890bf023600ac05884ad09a600d4377829302d105b697d84c5241104c60588131217e005426a802b0e46361c20984d31b0613446be86ef047104c600a80b109a6134414984d5217e00ac39184ad006a1bbc098856302d30224439920110ea4af48a8808722ad04c67d68ab522a2455c90591528247001470140b1802a00ac05880e589a61d02058c0150162039426a8490823713540bf40e5802a02c426a8d7a8163013400a80b109a200140728e03096a431a072c0052266001414183a081630054268804d0106173485f802b08721bbc05891551c5a447c41081a122a502c60269156810f0614bc98ed707fd014e0028d79078635d2024d0bf08f61f746c182b50f7a283a023d0b321960b2486340159fde014c26c80151a5a00542bb805309b2011c0b489910162532495582ab11362d8c4fe4047802a377c00a8047039e013487e84b51bbd011e803801580a6136408d8d3301ca00b401586ef00c2048c0988641010e1cbcac6887515f6183448b80471bde37c42718119002a206c6864047805a563443691cb10ea4b7414984e50572284c20d95a70606578c82d8049008e1034baf40878262048c072802d0aee014c26c802b0dde2c441578743010e21d495e91fd02da068c5df8def1bba5f6c08c839b2939068e0168a130d6a415a0b6c5df0952068ca9f843b0fa60934ae185152a920f8c33a862d0efe495c425413182460394016802b0dde0a4cac68afb122e40e424b9681275a37ba091c0e5005a15dc02984d900561bbc026949b162240e474c8497275a37b2072c05301ca046e26b80a681cb15dc211802d08de013481796f5031902c601584390fa610eca9f81a30bbe4e7c11781312bda03949ce83df1095014e0299008813f333c2a480210eae08da029c09f0c4a027c26d811b1c22027c2bb8031005608ac04f902702360aec01586ef00a637b414e812301623a02091cd4b0d4247ec6d5411b813e15dc018802b045600ac813809f0aee046c87e874100621e9c0e5411b813e15dc018802b045600ac813809f0aee1d0427280310dde072c0298489206a0d9473f40b1805e02c42c38e48813f048c8058123013e4e7c813802b0dde05b426e804d2b3a091408d8d6082db409c38c8123813e4e7c813802b0dde029c02681232df605b40b481d304d236220b6d02704c6048e04f80a7009a4e7c81381230db608f40b481d302da09160278c7315be36bcb76423d813e4e7c053804d204e048c36d802b0dde08f4227872f048a18546d08cf707c235c2122cd771b3e33ec24594fd290d08f604f939f014e013481381230db6267c25896bd02db0f346c54123813e4e7c813802b0dde00b4a64828c801b1394ad0854f001a245204fc09f1ac2027c7088123013e073a091c09f1c22027c0269027096a43f204fc09f1b12048c04f816c846744ecab981c590da472c43a860d25ba08f489d4123824600b48138005013e0134a4d8e210d6a44ea091c09f024605b642c91808247027c813804d0465027e6998123005605b439786ef204e027c0e285c7048a36ac291915c848b139438e41c5813e409c0e2883482db048c813802d08a205b4122949b1c82390c150808709c621d44368b91257a39a2122c16d0382409a0b6d02709ca048c01586ef013e05b4a4d84a90e86091421d8e7f2b4a4e9ca5c85b90b7617e42998307049a570c2a085450cea18cc316930110961fc43fb875906a60cc43c04307a31210bc8c3424586fa40ea0b6c4e50dde00b4002830f048a4744347887510da21c443985b90b764af496e860d1c524804812872305d206042918361060e05b420c887d07e64f04b3344198aaa3d1c33b8a1322950c1e002830f060e40820b6c16d218d0d86002841922850ba60028e7a8247409c04f82e9009a048c15d936d1b65048e27281231426463a174d02709f2409c04f83611d32125c1744361805a13c204fc09f206908ce8bf8e992071027e6999027000a) (ReplayFast.packedGroup 6 0x5bfc01c8991036a138c29c82cf09a6461c7a98ecd0b76044204fc34908d2575a01cc3490696016c0ce832f1dc200e407684672aa900e601c809e80a302a42798193132206d4028805b0d9615849909707168a5bfc21e838b01ba430c22380db036205a206ec6f52b42246c48a860d127e342c29c80e481b74c8406d90c280a33fec0288d1e8153055c05480dd132206d42698d8f1f8e3b348b68f5281bb055c2b08175036613cc4c881e3030902a60ab805b0ac200e40bf81af08ba02a425084d316c25554863863322d215142a08991255616a42d693cf27be008408380dd05660e7c1ea843f0fb9041e236866f0cda18243d785d30fb902a62b0815702fe11740d7803900b61b2c0c58991036a063401080a909a6431c2d181071a463ba414b928e820f138ca33944d020e34420c6d2ab00b6184c24385a909a627644e885c91601062e2b0845d035e13cc0c2c681065905fe0ab856102fe134c863854302fa348a0bfc05b237205fc25093df16c105fe02d96c100b646e436595cb0912138c0ab85610d0213f448b8afb1e6a0b3a0b5c05b15be264416981dd0621055e5a2805b2dfe0e2cb83843d0ac2055c2c881b11ff605a64e989d1072a0e6c13d41578d965c1c2b08ffb01b72d1402d96ff071610f41a4834b264200e402d816901b600849ef8bf70621036e06d8157074d05a61cb815789a60aca091c4d50a9a11bc9208123026233741af86f5007e3392098c4e305361fa40094123a4821534320846f1a66004e37a869d09c6009414d888525c6358c43a886d15f61eec3d992bd0c1a47f448b85012b420c5c009845708aa0a24b46890f121a0b1c4d6895d07de189c36b411d83b2028400d81e51f72234c6ab875507e9012681e80492ba2153208dc7310ebd03f657d89172c9a413a072c4e10b7659f2068cd1d1e0501268048de5207a13cc026903b01d6001402490192072039406840eb89aa34ca072c72709422e5c31785450a821b9493b87f904ce182434a40d18e4e128454b921e810b02143ef407d9bc2137c03e40b189c61bd491c408783121c9c0e8815502ae021c6ab85b70dca18bc084408783121c9c21b82a506460c7cbee408586fe1f3a034c2990985017614c84e50985014e02690fc80a31a7437a92fa80930a6c27287e8808f4cdca298d6480571c8c12d400d8952570c02a849e8007005426880018006014400a84d5008e000418d8d468003011c0018051002a1354248801500060004023800d273e014426984d500561bbc6c18d6b1afa336c14a845309d61a840248d870f6a49ec07e89690aaa484c68386691ab1012602380150002135400180511ad600349cf8cdb09d6012c6be84d31b06062c7b88d06808f011c024800300a21fea024cfed008f00340018051002a134c04380470006014488f4047802a000c269800d273e12b400084d5005606e4024804700a60126006939f1c5a005400184d3001a4e7c02884d500ba01242e6405d800206740958015000612b4269803500561d0c21d85db045207540ed87ed15c648bca5f4049801a3eb400a84d309aa0124068934c809300ac0018001033a04ac00a84ad006a0124341922f08d603aa024c015000612b401a846d0a5e14ac0158723001a13ac0258fad0002067426984d503724e7c02886ef00ba094c33c942f056e1bb43fc87d9055e01245dd87a080bb06740958035261248bc13e94bf07d62b8a023ce351c5e01746d887230316433471b8dc10c2221b2006c0150006134c028802b0dde021402380690ff6070413180050c9e4074002800d204501a60018051008e005404284d309aa01a46a38d831ad635f46bf8cdb1b0a114c2a7825080d30054001808500d23fb2042c4ad006a0b9a034c0150006134c0238051202e01a4716808510da320c43691cb10ea183496e85c122e901a600a800309a600040238051095a378c26a81b900d202c44368493011102c68e58cab0649011e00180510a9a00ac0018723002a0e1c02884d309aa1bbc058802b00061c8c00a838700a212b42698641000241e426a81b9008e0174029818c808f01a488f804722a502c66c38d471b0635ac6be8d7f19b61ed422984eb023901766d88e351c5e0efc71c4003802a134c01580150002135481380030872124402e8740800700ac001874109a60052043c64f096a109a001c015000200ac21c804d09a201741ed9027000a0134187802b0872005400084d5006a1bbc001804f2992090415780a3267205ac4e582b7042242f49924003a04e0014026830f000200ac21c843b002a135404385db2c3244b4001816b011221b48e38ead1e622ea49884003800a0c3c095819d045206d40028de11dee13940014087800a1354899851305e20014216405da5de18d436e84a300aa120c21d80350496176c2a085b32602149402e8be306ee1e5a036d41110da53ba029c5650abd012604180d102de1dc46e04047a2a238b40e18f3e800300542688001002a00d402384ad05cd011e00a802b01ca00ac000939f002a537c377804d09aa01243e2804720f10126000804d002a135415894c9166201242c881b113950126000804d002a00ac26a8b3129be01b402780a3056e1bbcb5e96ed009212241299327217d0126000804d002a537c036804f01460adca5094c9071600ac37784d52d7a0ac459884890092))))) (q (q (q (ReplayFast.packedGroup 6 0x11da085c4d301e903de2718701024608fa07ac0072011006631784812a2e1522003cc5b0032055401f84e501ea126407b80072bc103de0aa801909321f8407a8005226600a400c8155021603d48c680f5028600a400c815523260bd4abf849908c61d9c085803f09ca18bc0bf87b7178e13fc12a89150eba472c51d8a5f2a563bbc34482c101ee1d6c530417f8dde1c548ca87f32605055600c80f509e60bb415f400785da13cc37780068287316c279801905da03d40538a711bc9050605080171755048e2448acc81eb03d462d4121ae86081a08ec2ed123d03d626d80f51a6503f667985231b1103d607a84f30b1903d600c8499071d03763938f24817b00ec01040b18cde0f12057c831012500de01b818f03de023a043c7f30e461b9200cc0191fdd0216a6186c081030b5ca4f404786fe0a646f54019808e136400c40478032004c24c8e0b1a6500660238bc5008e021c009801909320204ae884f3015e3dcc49983f1010a3cbc02b801700363b140da829105b61aa400280b10e4e1a9415280f503c202f41338321080e2a141b3844907a20dcc2f480dd075a3ae207ac727080207aa057d5d126ee02c2040c005010102167978057002e006c76281b52ba2001424c943903ce078c7b9808107e224cc05780f51e6e3acc3508287010a42da07ac29105b61c9c1a9826706422a141b383ed080e0fc47b980050892037472e811d1d35037607480ef02ba1474348820a81631aa42124081aba2406a00cc047010e004c07a80b1206a03f4152828701020654047801902aa06d40a180050052126427186f5296a148c73d80dd1d9103f60098047010e03d405890350932116407e81230242016c56f96c705a605040a1ce8911123df20a0c05b006e063c05a85290c4211ca091c005010200dc811805b132218fc086856d261d03f637a964523ea3fea058c0f5008e021c009903501620a1c79e80818932020407e8991036a3a24444889081fb00147b989331d6d020622880811dd224cc72b40b181fa02c208ec6a1010903f600284992c92078c4c8879f1ee502c624c903d08a2020477480b11de503d60098047010e03d407e8f97093211441f28eff09321144040918881fb12647cb8451208e1a74b228efd27ae410207acf97000a126422c845109e64c84b5981d925fa12cc16b89e7002e56dc1c58a2301ea03f489a853301022b0451a40fda5fa005cb5982d703b2066c5d5814281eb001489e8f33028252b2062c4b90a662e92043c0871bc902be0148499015d021e0628157002640d4062804701ea021c24c8e7f01a332947b94087802613cc0268047010e126422c84f3298604ec25c8a38810f13940149525010e00a424c80d1206d021e2728499010e39fc77d86a10cc503d608e80f501f9047601b81692b6e0a3c7fd84e501ea046e2618efa81fb00fc279804d19d503d62728029093251a40da88791dde044c43d9423108503160628de481e758dc7b940c58026011c062903481a30b14b2640c5978a40f427280290932114437a9645295a52d406289170ad24a8c11d97da808f13cc00980471a66126402691b2815f1c141c44047808e05fc00984991a6640d40c280af01e6034409080f501fa05ec7be40fd81fa52c207ace73093200a4287887110e62bec91e9201122e118c2fc80f5054e2b247be40f5893200a42878871247a118c2fc8afb122e21cc900886910da471c43a91fd040203d408d85c90cba5b2c37787b10d920a3c08e916720064884781411d9ed6330c86a411b9dd23e4c1bf82971bd503d62878afb122e21c4434886d238e519c27f8fdf1dd23e4c910916681e7034424c84e328ce3dca068c54d024602be002811d2046047406887310052126422c84f301e602bc07a94b129da08047ec8fe7201e5a5a07ac49901f903ce08e80d10e6239cc01484990a1e21d4436887123fa471c91e84630bf23f24afc8f550b92519c2aa932d0f621b2414782a701e637aa068c005093244d49908b45023626440688f1b036a21d44368afb23fa471c48b964d218603d47b2411d8932138ca338f73000a406439884e308b213cc9909707015e5bc4147865b0b7216ec08e9050830b061481a412388b213cc0914185a326126427194671f8e0014899849926422d14154891715f634747a94047a07a138c00980290932114469980932d021bec48b94b515f652c4023856b270d011e24c8093008e38ea0bfc0131e321244009817f1e3212646c8845109e6064c69a8d1301022d1467f417f80263c646718d9100521264228869d0dea591469a8cd52d0e52d448b823b254624242b486bc82474c840914175822e39fa0b4c0371ebd055e2798131809a40ea091c4b92e0e2d84aaa834b06924e0a08ec4430e72016c99097072dfe1e349a4401380264022088c89b0d4e5f52009c01301b5041e43a8afb0c1a245c58687c92c8903960ce82b281b7134481a40a9acce0472042c1650aaa0a64042409f82fa05c4774401380263fba028c4f300931bbc12d403992d2249a009cc5b2012135480480490246153402884f30a9a048c009846f2482064c0988d1e80274c84b83834b0d962d1456f805b2dfe00e406d85490eae264466781b508de02a406e809f16c2528c32080131b15036e02d9555090e1284a5186130eae02fc234802081534c84b838b4500b6) (q (ReplayFast.packedGroup 6 0x29ca5587fb1bee001c2548055090a186c320881d2b26246c30682cb1619041e02e808e81e713cc00380030002068c0d080f3009e041c3868f73000a043c0188345280e4f9c99c8f1d03ca3c4c0da81650fda122403b92c10226069a087c001000a1c340038d5d293612a46b38b6109c6564c30d9756820f068c07984f3000e000c0d0858f00023e046a19067068a501c99c914f1e0a417c19b81e5036a0adc0b2855508a6137c3f6825f20da0a4454686a1283a07c4a2886b728b903ce279800700060684000810f0e1a041c07980550952121430d877b0ec6138cbab9592820f001c0008cd702461394a4d87b92a1e041c6b3410f89e6001c00181a10002001482f8055293612a4242906d0c36564c48d860d214d042e3f08e2081e70014000870e80fb017403e80f90bda40d481c8705011e17247f797490a05023e2798035000d01f602e80f9021e001c01884f3000201f4244800505aa015403d8485048e47b203ec08f09e6001c00181a30342000403e80f321f6001c0d28bad051e054cac8877b0e0a00040038ddf27ce3bd40b2820881e713cc00380030342000485780f320d242a4386810a81e7000485784f3000e000c0d087050216428a047c4f3000e000c0d181a100620004079811f011e1224b038af727f21f0208fc00121f5023e03e84f3000e000c0d0803100021c1408f808f02ba06540bf81532b22377c14a820882ff000427b8f20823f1c14279800700060684000828f023e054cac88ddf09e6001c00181a100024f9c3308208823f1c1400084e5030a054a079c1a3000201f427980070006068485780f32c0e0e8c386817e81e7000485781a300fa13cc0038003034200c481c8705055a023c0d693e701e63804085c7bd02fa0f3a079c705000213944cd90a280fb0004279800700063db203acfcf1ce21c142ff802f0d420a642c2405d800e34cc01880751aaa09bc320819301f201747b9807d07e23104003811f1ff63f6c079810a823f001c02182ed0b1e01841c987bd02fa4eec174811f061602d40c788af07fa0a3c9af8d57071a0f3c5478ac50f321bd4384825d253e1f9a08fc0f31bc901f600380311aaa098a02ecd3300ea064c0c48007006235546208007006256dc7fd8d550372010c00084f300ba05a4147811f00fa36e208fc4e50235017600380312b6e3fec36f805d023e24dc91e934f1cfd01763de81c100ba060c4b8411f800e00c4adb8ffb04de023c08f815d04fe40fa0e0c28f023506e60e881b902124d420c4c0071a6600c403a8d5501f2098a079c4f710f9017600380610a22017472b4075832634cc07c8075206a000409d80852986001c81c8ffb092e3f6c14385331ee6042c27b8ac1148902160038189010a0c2c00380612072125c7b98efb09ee40b2042c7bd051e001c03090390e0a125c04292bd123603cc816418d82fa399203ac193000e34cc01895b700ea3fec0c48007006256dc00084f30426063425841898bda530c4ac85951cfd01d60038d33006256dc0c980f903823ff4003803100aa1864adb818d066a000409d94c30386023c0c481c500ea176c11087dd16ca2c1c58b83ab168d01d61328055039201d48e485250e35072602a960b045a16c421585451331071630c80770252087c10e8211063216cc2d88c331fa1070e14781c2831b0154018818c83871d84a6189590d42486c2c241c1832603e43b0892c837300c4adb8b408347000487b41a180024c320c9c00120110636095819b0317582c27a41858a36004a0abc6f509c60b0c1a3897f0c1a232c441891b0606241c0fe950e82a700047f4412380021462087c0011ac103e626c8d3281eb122c89640eb9d6a41ba071ceb51f0500d60018f728003000401a815681b71cac21b8c9b0d5603e43e69228806b00d400380010a9a526c81c403581d6001c000854d09463aac02a848325de18d401a870501b60a6c07a8f72806b01542518035262a08dc071410b857a001a07cc0f9086e326c2ed859c81c70084071810e81f31cac22187f30bb603e2000c4d1000a000480c41079ac60cf206cd7571a19000606c80070946015401a84f30002596c7de932b1f120d349779225236e242cacd40d981b2041c0038055094600d497782e50905041e0a9800681b3001c251805509061514977803527be4c547ac92c701b2566a07ad5e515f6245c2e48501097a12fc00380352bca05ec56a4013857208348f1400798b6041c003801301ea042c3548122820f1354083849d000e004c12c80f505da13cc13b8566820f40e407ac0f5020e34ca07ac4d501e905fe50e817d11c1041e2a6810b000e004c07a8107031605fc773886d239621d495e82a1004a1c34279903d081245e426885f90d7612fc0c28b91056e2ad43918f1e82ff041c0bf418b800e004c083810b01ea05fc2508ee710da472c43a92dd05420094386903d0c5e2e5c8ec8541030a0adc268818b031a13943478eef010e1bb43fc860922f217dc86c8aa50d2e094c18281fd1f8209c47e5418d9dce21b48e582a1004a062c2728eef036a3cec81a8271207d062e3178e3b1f5e021c7224185955637920bfc0070026042c773886d2396474c6f2415580c626ea083c10701ea268481e41078216016c00380131dce237408340f7850a03da085c10b2075050e23e931282470bb458882af1732) (ReplayFast.packedGroup 6 0x13ac6c480fd0a6607cc396921102ca362c6848105153a364c0ef85ab042e3eac3ba80b884330a7c20887bd0775084e11893fc841b316c804903b2936530c0ab805109960832108d4c3041b40d49d38e7e83ef1c2c0fb420998d6024490a805f1969080690a84cb22f907be80f8875257a3ad490a84ef230907ae673809e83d314cc0008bbc83831a8415c81c083af1d44c0341298d420a6c97140f3a822188a06dc02518763b9c782409b90da23f457d809b27161e92039c72d0bb2143422181d701b6050c0e1406f8e5a1784b9f844305b201bc07990d7025201cc39685e1088646c416c806f01e61b9c2fa930e83b7073c02f41d78886021c33d86aa83ab1d4494841d38e4a340a0e8c5790349073e39684a503725cfc90f41cb833a52f202fc7250c5e017cb01400b9f9e3f747c282932d763ad4350887510da13bc95e91fd23963f5c93d93fd1fc2002c0d641c98e062dba0e2c4a5243d070e26587290fe6175c5fe41438e52175c0a1850c838313bc2ad8a87291d06e639281b882871ca43f985d702861b920d2c729034906e6252862f0902604428641b79486142452341058fe61b4c08241ad8bae4daa082c7290bae1fcc9b48a830b661dcc0828782824b1cb4253812515ba14342a285a704d6164c37441a7836a2a720d2c7f30bae16cc28686d32626129c372810d05d5068e14d853483431ca43f985d71099066e39684af04de0c7482a41958a7a04920c9c7371501063e041817b0a4d05960b281b716d65ce20c6d0c32ace4442054ce73015102562778094831701843fe4183a456060a0c4c3492e15061638f804c82fb05f420a40f380de03ca04dc87b11fe026a0c1c9852c8e03b20bfc2a3011505a6266804c82af04dc69941538996014209bc4cf00a1048e625811f9f4a123c7cc4111980635842478d6c8003000459f410f8002158a085c001043103e6000813681ef000485f40f580024182058c0011af902be0009160813f00048af409380024592047c00121d9021600090f480fb000475e4075800243ca02ec0011cbd01460009026806f00048034035800240aa018c001206500be0008e7c802b0004818400d800238ba003c00122a100160009078800735ec000c051005e000c00080f70a9900060008de480073fbc00382bd0003014402e8193006e11440008031002a40dc3669034800300dc37786fb2072024401780010126122400386fd000a000c80c903f00aa093424285450a8218b4319853f111a259c01a8ffb051e1fdc0588b1c800300bc0008031000e000c01b86fd0df61bbc00a800509ca402c81c9005202a12a402a824d090a15142a0862d0c661a9c4b3803515ae1fdc77a83c5001a19bc33587350221017601b87011fdd0146279858d000500de00a8031005e13940c9802d050240d201ac00704de12a402a8003049a12142a285410c5a259c1a9878d0d36181c1e240159ee600bc01a801500ba014200ac02f006a00042798007002a014401b800280a313cc001804d20721bec81e4035805e00d4028805d800213cc00380150006372c7fd804d0a7e40f2028c003000213cc0038015006f372c00284e5009a404c8028d550046044201ac4f30006013481e800109e6001c00a802f09ca024401a8031032600b401b8497296a02bc28e90350dbe05bc2204037800213cc0038015000a024c24482d50ec2461402a854f0b764cac5f68eca806b00bc0188193005a00042798007002a139404890390a9a125c02a94b5015e057401a86df206900d600084f3000e0054019812b031500c626b8002805f1f6c001d03b000e13cc0c989a91bca001c2a6800303264dfca4d83b680070174018805109e6001c0018d33005e00d407c8f73000a01d44d480372b3e245403e800709e626a422893d51bcd01d6002807480fb25246f740758002001c6ef8345200900d601b84e500ba00c40288007005e001401a959f122a472c03a942b135e3faa03ac1bf044500d6003803109e600d201bc05d206d00c6699802f000e00c46aa854c805f01740c98d33207200dc27094c3005e001c27989a9011e170c3a495831bb500de81c802f09e6001c4d48de90bf61a1c7f9402fa07203d400384f31352021401b802f16d239943a48daa805f125c382802f2a6a48f448c9747290e13647e04037810a125c38280f5000e13cc4d4807509b2042c01b810f013e01f2087c00700c23dd43a481628217125c3828e81031a01f203ac4970e0a030401786c72a6a48f448c974709b201d2042c49701ea0bb404290c309b20a1c8208e83269e48f448c800700c20ce4b1b8f76810b03d426c8085208103d607a9038820f11d485640f58bfe1c1400380312b6e000409d8107033605a407a8ffb0256042a083c107000e00c4adb84d91cfe3fec24b86c72069041e81c8001027617fc24b8705000e00c4adb90c309b2041c09580f5033605a4085c26b0626089418a853717264aac55f839916ed041e7418595208103d6000800709e621aa079c9990641036665d90ca80fb1ef422f405d80ba13cc07c807d01e6029c0038107021e1c3407a85c902160154a4d84a9090a186c8d48e4309c60362085c0052352387a07ac107021e017427980f900fa03cc053800701ea0154a4d84a9090a186c71d9181052a055a07ac00501ea042a087c10700ba13cc07c807d01e6))) (q (ReplayFast.packedGroup 6 0x5a4845409f812e025402884cd00e5025e02884cf013e025600080131f5a055c04a90df225e031c27780ea812b40240ab8013018e054c01684eb08a600047d6866700df421c842854f01e5004e028815700de004c04a81692265025604a81691f8d0256068802d276a05a47a9401380de004c0ab8051012a437c7d28f312aae21b443991cb238e4804265912d0ef20f4c89b80090359025635484eb01c6132cafc809521ee44e479040958d5200b49db93b51ea202543338f0a812b020c00091b30336123c61f406f82ae05a403790fd22660594039d13321fa020c0288001169246cc8c6819b11d501be028816902ae01bc7d284eb01c501be80c815700020144265801300e643dc03790a30f7a0a8c85181570002014426590f702f6004c05a816901be57940da887510e65ac447187ef06f605f41dd9101080e070a039c4cb0cce0004016806f009613ac7fd8179054605fc9d9887510da21cc0da88e3239623f490096b1012e0dec03980950f7a0eec0fe859902da15fc07c845b0f4902560d6918280df2ec40da829b01bd004e028801300de13347e3406f8026055c02884cb012a437c899912f225a0614037409580a2034401684cd0129034626690fc812b012c27591870fae45fa009c15700a21aa406880131f323f0c7d2804b020a3e0cb5d91cd0129004e04880d11792055c083801321bd041e27591ff10f62becbf3813f1e410346354815700a203447e18fa509de038e07181059f32020c0008b4923663f14247819b1895034602884cb02ae03443b8805121be44bc896806f118e3ea206fc1f523fe05ec43d8a4121ed03460ab80510d52132c0688ffb02f20a8c044886d10e6472c90080df037e0bdc8ff912c81bf020c028800121f244bc8438b49236646140cd982681a3000402884cb02ae034406f90df225e41bc396806e81bf05ec06f40fb853650441fd40df809613ac3548083176206d40fa93b3005a2b1a068d0f722f6068c89640c58a76095434f409f899a363a039c1790ce101be78b893f2396069a034c0830a4e063c76f404796562cdc2b78b46806b011c034400182d20002017c5f101ad004e897895b1e610006804903b1cfe01bc0098001005640e2000c013000201bc028802f006a15842918533009222842ff84cf1a9201cc3968d930e0604ec5e14049899e3632017c01300de0184099802f0ac2148c299804909360342024cd291f8900be028801300de40e44bd849b11f612ec61484cb1f81004e000806f007e00bc0288049013e52e44368873239648040d681b90302148c89b801327ea0f9c837409f80a200bc000806f037206dc024c48f0ee2132c9b691b3210900be000806f00a200bc26785d90996362402481b91ad900be028800100de133c01740939dd21e747ab402f8c82163c3658d1f037200ba024c48f269e23c447e94e30a7213ac01f8c92806b132c8b9402f9ada123c2758029022e30a4a2f886710ca06ec47991cb11fa118c2308cd129c634642fe80de80575fc44bd4001800239fa009c2a103ed000681b800100de0ee401f8c6709de054c0098eb52109004e0638fc080030004267801280333e0c4508fc4802701bc00981531b12153c27784511b1a11d44bd40138002133c03781530002004c81a803f19ce3522009d03500c2004c0e784cf0a9e13bc22881110209004e267857b1a3d0006017803502a601bc01f8001114207ac1768049007e00ac673803f012613bc2288295038247dc4bc80fb002615642ab8413081a18042fe874a8003054c03780610032027c2ff849b000204ec062409f89de027c2a784512986041a00cc4ef02a601bc0028177000e0184244848f3042006434c81d70bc6325c01887b503d105de22880070a9e041623a934e80df316c037900881731a8414d81c880df08340378051017204140bb8eac834f13bc0df85bf0a9e3e44a1641778cce3a4a082c1051d9a031c73741059d5a07cc8d9848909961cb4016808309d6012c5a493b51d8e3b2c730817b04de4ecc32b81a681730144037820d017204140bb913320de3e9415085a5225e074c89885ff251206de265912c82ef02e40b280b902ee132c27581b7203e0a84438923d2d42038c0e981d122fa464429181f6836f42147c1848d03a642220bbc0b90996199c228908503e2421c0c093a72972153c32f4105841a4064037820d00a202e408281658cce422a082c10500964b24439920110da472c0b984cb02ca148c9fa81ad207d05963339084820b012c6338667210d02e605c810516920f9c899410586aa4634bff8fc6817346cc05c9133259221cc90081730e5a122428685b9099614cc89685230afe4e9c35981b681734b2443987ef10da472c0b9872d2366122428685b91692334415b80b904de463439691b3091214342dc8173259221cc3f7886d2396334415b80b904de132c10840b980fe0c84089820e80df014410684cf19e601bc26585331b1235b46a48d8f01fa02e4554840f1b1902e639284af0172347cbe8850d1b2616e438581b68173012c67c8d8b095e064c3ce8d9280df132c05c84cf0e5a14cc6c78d1f01fa5ffc0378aa91b1a364c2ff8703178612ac5d340b9899e33cc2658d891ada363c07e817701722aa49a7932f11ee362c90081a527ea364a05ccd8f0e5a09bcbe684af00fe195c35081130b72) (q (ReplayFast.packedGroup 6 0x4baa042c0031ee501f61508c8c80eb0a848f2407189360094a31817b0c91019e63988b10145013602681cd030e050458c4053963252841488176809b1574a6581cd1d8100de2eb87290286143426484b680630a6c04d8778803b078c72c8d571edd001e3f281648007000402881e50bb24c84003800303b216cc00e85b080571144438923d10da009427497ad242d007689480f6800f01442ed96b3179a176c0ec81e51d3e55bcb5992fd002e006c0648ee106f2001c97e801d0036005c03881d903ca3a7c266932100064e7c2a58757061a00ac39b86030a0e193481c402b899a5f4426484b703aa1a4a003c5db25a9000e01884d5006200ac97e801b2872000c6e784c9000e52840544003a94200c426494390056373c97e8fad00ae016400b801b06a63b840e58002806300ac97e805700b2016c01e8017003650e49cf81d902d2373c01b804d0bb200c4b5994a10b6250dc46484890ff21b8c26780a90722014c58c923500ea0de4089898900fa12dc3be80fd0d2611842fc88f911f64af425d8d4900ce3024605870b23c501f6244898917aa554492888870f2606c425b81d706e20dac0ae83dd0ae61a4a03ac227045a5e542198ce080a70134b5985d925fa006ca5080a903b2133c15b80310912373c0b4802b00ae016401e9439273e321c1a08d61004a014c7969329029221c4865886907d2346a029c48900a6418c38590fc80a7009402990651e0a05bc83586a12f75014e012932910ea21c496e8869060649b403340379b9e05a401592fd00ae016ca1c939f03b2298c2ec80a7010a4a3468b84b32466014c07a808f00ea16dc2c087b5176a1b84b59403183b22324bfa402ba872135c26580a709a200da001c10f0005001e0158003806204c4002870b0262000c00387b5027d00ae0858167005601f2026d439009a04920bed20d1f9505e6a588c0100d5043602d89912aaa31cc0868af082ef10cc0ce8ee102ee1784117417788660674770832f05a208bc07680df2466028c2c0960e82db3ee43d68e5882cb187c5ec409f8fca1bbc34e84ed0ac2153c2de87b513722f9404f86c317ad058e0f39708828b078c615413f85364bdc49340f78ffe079c07b40d7abca480c06b411d85421bdc34e8025023904a62a78ae4824b029c01b411d993e3b9a083c72d06410416030813281f351fc40280f788060292079c653083a18da043c62b010d01d638586ff00a601d2008c01109820512000c0011bc903ae15092f70d81038e4fb82f91419037e00d801701d1036616d81c6819f139ca084027804e033a044c2a10111003600690850002058a011c73d0992016c639899103121294aaa810d0a925aa413387510f1a17ca006ccb101be00340008de7000e008c81c804f05da1b2c8a78c7305c6093c26495c501b1008e02786f70d3a1aa417686cb00a2453c2578ca921720adc03d8acf00460abc50587371a6a406c824812904060464274880f2d1d037e02e917e8163129485c40af8e6e1e3434d400d800202bc00684cf0526337a057c0df052645cc17680a7015e023c15084d50161037e26d811c81b344b439f90f6819f045c0674001826e000204fc855121226c44bb809e81a3175c39e850c8003000469940958d3a025204fc6d70c8a20ba04dd2f5302902662478462811302248e089508003000402880990791002e2f38fc11f96002c7e1409980a21334ad4888c812f0f2402840958de6289a049c0d921850006000903c8123461c039c0c721f101be34e86f10515017e12c8fee80bb13340284055899243fa025c051007f133481d403998a603da015c18102de017200cc3c71f7206aa009c54f0071003e2648050800301442648000801716f435c4001a012000409884cd20760006000801300a2002c048815703b600b4ab98875257a485481c400180260144000800b1ec2055c063809118d6076c01590888017002c009815700a200fc176805f037200b4ab9886d239621d48fe92bd0542000410482b9242a356c9fe801905e60dec00781b52d623d42005c01300a2055c01f805f037200b4ab9887523fa21b402a806f00160694039804a801700b4ab98875257a0bb43549215001501ce150800f27f901be009805102ae00fc02f81b9005a55cc43a92bd0ac2080202ac01300aa00040198157007e00b4ab9887523fa0a84109847280bf055c01f82ed00a2004c048805f03dd00fe0288157005a0244039806f007e4224350829b0bfe221443a92bd241e601435f86ef211e1ec43f985d705c100fe02880130002024c02881570d5246cc265802d0d420a6c442887510da21cc95e91cb2402316c01f8bd1035a45f48c887b50d7e3f140bd845b27e9024e019812480df01cc0288157005a114400980010996024c84384ef00dd024e049802d0c461aa48d98489239602545e88c94812b312c65894031965024e01981952b8901ce02880130122017c252869903721c940e2404b81263d3201cc70328221ed401c401380a201cc06890df0096114c04a8f2102ae004c02887710d420a6c831948f09961cb487c97f521ee1764244816f01360222039d019012e055c333816902ae01cc8454097a032055c33381570026031c7f740958002004c04f8097012a41bc7d6912f09de437c016958d057221b48e5884501310256028809501a2025c333809f012a) (ReplayFast.packedGroup 6 0x26d42768fa3270a215430d853910da121ca328d6c813f001c39e8f730002532c011c5e10179004e0008047000e06244b384cd003a002c2528adf0e7a132c06485490eaa03e428294411ca6213419183d92c4e0562005c001031255545b0854900461b12003c001003a001c16d80a5039a002c3968047099a03240c483530d4a0fb426782b280170004797872d01cd001e00084cd0086316c00586ef0996001c0f981cd168a005c05282b7002646548cb91370d3a125479c4013800213340f98017168a3e5c00e804318b60e04009917b230e362c05c8ec88027004c8c989032265004e04f845309ce01bc8c080131b21027e8968d6d01723ab2003c00100161cec00e80470312001c07885490a0e5552003c001003a132c005873b099a010c62d8007231646448ca9197230644dc2a786d4800f0004005873b031218f400e84cb0bce001c7e19189230a44bc5698a50800f007426585e700161cec0648803000e3f148c78ad306ad001e000800b0e76062431e801d0996179c0648803099a027c7e3919322662b4c003409f803a002c39d84cb0bce032440180f3226a44b4264809e81e700040238189001603240218c5b099a007439d83530996179c401806f230216f43da8a570fba5854218827881e300043ab86390a0e2d8204ec0010086316c8c78d9117a243fa005c09d0016132432080c9003a200c26684cb002e133c0f98ad30bce143424480f101da1bcc52940f1a30e0d5c8c940ed9b220b3487f409d80161324320801d099a462c8809195232e1144276869d09960004266804318b6005c26791831b26153c9c49464808f000402b81dd0141002e2658001013a002c0c489910c7a000400e80a1017a179c0f9801b01921414469874d0f1e192c023409d8002002c05080bd0036007426680c9099613242f3835111a5011e26680168017000408181cd03ba007426681890086002c26780ed013a132c2f3850d099204ec25b80fd230603c42ba81910566432c28b804681e303c40eb874f0a924fba076c001039a0074073c0bd0996179a05ec0010a1a1324775409d8002027400580b5099e040c0e681dd0192007440184cd0312010c26585e715a61434264813b096e05ac1a98021017a05340c880e70fba0acc076923724760c8a076c2b30d461e043578b3b06de03cc5e090390cca0e7205ec1830d4610c4224975901d9027600081cd003a133426580bd0bce132409d81971eea2f4c2de8fc2801700040e6809d0996002a05ec0bd0df21c0c7f140bd9fbe1bcc7ee400b8002010c064801d100613342f384cf0a1a13242448eeb096e028c05e8309199e121c5c0874f0ea61e3c3ec86a30016462c8c19101265e3b4204ec001008607340ee80c9003a200c26681892d46027426585e7099e14342648489096e02f41a9814b02a2333c2438b810e9e1d4c3c787d90212462c8c191011da24cbc7e5410994de2cec21886590211040e00081cd03ba00740c48043249a13240814109874a2f02081c0010996179c298850d0c7212dc7758486817b0004021816b0179032600082d703c20292048c0251221005e0008043021202448c68fc709921cec7cb94cb039a2d141c090fd11d6363c00d801700ae0294766966105ae0ea40644091800204240818f97039a02447628d910992031c87f4103803a3f142648f9902060b34087410380021cec26480430912048c28680230bcd02462648001168a3e5c34e801d008602446b081111b160e045f7810319e502460008b45003a031c04890df2c820a6c1c0886d219a3a8a084c0011f8245fc7cb84c91b12031c87b4107a016530c82240fda0b2530c80a40f780020b6c08340f580020b6c39686e68137007400c809a815329d454181fd14f5026e77280008033000400e81e3000605a402893e7028a132c04d80a90992133c00c834116062ec4099853301ea27040f880fd0542269200cc00100a2133c04d80a9028a05a400e8003003256bc22582b1067d00660008051099e132c0b4801d000603dc15880190ba103de0008003003a05a402893e7028a132c04d80a9099e03d409989bc81eb316c08b818b189e05f407b92428153000402893e7000602a4264812281530144264800102160b7c0f18113024a04240ad80a92b5e0e343aa81e50a9502a60008003003a05a4089808302160494084826100a2132c0d980f503c6056c1e393e7026602a416e81450262396468081e50a9607544de87ab189d04c600185a70a0a14245948b23164e202c7e541258002020c0288169003a078c0018b5f0b6e14147dc85d1159603d4500411380a2000c087c4cf1a3d042e00081e3014903de4638ec681eb3f1c14d864281530f2c9b8401d80a2000405480a700ae006c0f18163099e03d439d84c904ce00746a984cd056503d600081e3014a0b6c053801b02b6015c02d84c91dd603443d697a30002029c02b805b03c6029416d80f50a961d5c2648eeb099a1d44307801b04c2056c0b1838d07820f2c9e4816d0ffe1e3c284864b14de464207ac00103c62d7c2db85d701ed02a60008fb90ba2053c00082610332078c0ad8d570b0616ca00ec001014e016402b816306a6016c00e86a504ce014439d832306e62412053d6c100010076000804303c6000c00d805b00ae12cc39d816304ce354c282801c813739cc000408f8852)))) (q (q (ReplayFast.packedGroup 6 0x27e003844c813b001c1554095800e0ab2049c0070569024600382748103001c139404f809e0002039c0071fe901be052800080db0284000406981460002033c1e30001017e0f3800080b7016c0004059800e017a02bcf571f96460c8b68d92809b000406f80e915860282024c0071fdd01161bc87728087019c00040378002016412180a28063001c13b4023800e0134000401d800e0aba00bc1a5006d002e26490f6800f0174028903b00621324005800702ae031c790400b800240ec01884c9001606240408157018e4ccc0968ea3000240ec01884c9002e156c0ab800702ce007456f8991056e06d435080ac803b000481d80310992008c0ab80c7002e001c0b3804318b60094a77804510da00748734045a07600c42648157018e005c02484ed0d3a011486f404980021a740ab800702ce156c56f80e71321002e264903b02ae00c40638003001643e200bc00300e6055a005c001009200c40c480812076055c06384c92666010c62d8025000e002c39d826d2de2132c1478589011621b400e90df0002010c62d84a500da005a00ec00708a6139cbb38f208017132c00080490062062404080030046055c2649333087a0d2c0418007008601a4005822f003a1cf4a209459017a0f6401d884d017e03e200ed03b02ae00c406384c9000e162487b91010002153c0ab804318b616f43da829b0121002e000903b02ae00c406380490992001c2c480230006010c62d80250106178402b95a3042a029415b94ef00de0074005911680df055c04188750c1a025404e4057806240ec0ab80c700921324003858900ad01a681d81570062031c02484c9000e162404181b100af04ec28d89da809300040188189010240ec001802302ae031c26493330086316c0128083000e01a407b81770126258c41684b701165cfc4398057240203c4024806f05de002a049c00100621cec26584c9010206240ab808301ba5bc2034c00100625c1c07b800100620204b838adf056e40ec0ab80c70992020c50f81890086316c012800702ee20b4045806910d901260ab808301260122036c0012b462c92034c0071e424c147fd40578002010c62d8157004a03cc0c691028063132400081572076001c02180310e7a01a404f82cd09120344286810d00ae048c7989135225e1a8407e4069899643dc000800702ae132c034903b0086316c01280cf1dd21554076845301b2029416d806d1f3d036600080cf0062001c0818f9f01ea036406441038002033c0218c5b2076001c0ab84cb00d23ba42aa80ed08a60094036c4e900d903b600080071dd23e540818adf13221a74073c2b7036a02b2067c001000e055c26580692076033c86f95d115be264415b81b51e4243fc2aa869d0159033e000804318b6055ca32886d006240ec0038f210aaa2b9487f82db01ea4da4067403182ae40ec00384cb006201a487b91010002055c0218c5b004a53bc003887324023e643bc8f20806300040ab80070086316c5e880ed2ba2039c8c88fc5231e3d44018917c81db00040ab804318b60b3404f80071f4a44dc79880ed2ac5040e0008f952ba23e7a07ec0010086316c0ab80251cd903d6000818905b6008c05293cf01e903de2ee819f29a500468e380112da502b6000804318b6055c012829b29de21d443691fd238e4fda022c001015a055c00381670ab6010c62d804508a600945ca891310da227442e933121b503d6396805681e7055c887809f228903c68869113222e32ec88240ed8aaa1ed42e585c48103020400040dd82ee0aca05fc7550ea602fcaeb402380023cbc39694a126ee5744001818901ea037431d87530046200206ec0dd0001039e0008007094a043459240dd85b61ba202bc001000e0b6c79780a500ae2aba067c0a501930d2c9e540b9808a11e204fc00100862e1462d4007800e0142037c0010086316c00e806f17a2366c2a38d6e80df4384881806f22110126000804318b642946a88bd1219d0076000804318b6442c8d18bd11b39005e4ea81551391004e2a780ce801700040218c5b2316153c0058bd11af2151c6d4400ba1d21b5488e4007899a40ec265903506c6001c320809f001600740bd90370002010c62d802508a6139c2a7806c800f0004005845309960074266804318b6005c003918522fa139c2a786a110aa21b4a328048800f000400380470192062400982db12ce0372009c0010992002c229846f099600740218c5b0026123c26790ff21ee43e408884e90a9e00940bd806c80271324265801321ee0b348b94013800213240058453003a010c62d801321fe43e49ea886d28ca133c6b04013859a0d8a005c001000e1cf400e8047099a03240c480130172132400590df12ce0d4c133878d01ee241424482cd099e35b2005c00100b6580c252800a8173000489884c92ba2002c87d8489059a0122009c0070996007402384cd01da039c05c8013225a153c897401380021334023801d000e03b407380b9097a1a7437884cb0086316c02d84c915be004c15b8487206e186c2a786d912da43da076c0012ba24062073c0e7226a122400540b98c821b2c05c40e78992133c07640b98002007481b80b900b6406205cc00101460adc34e86f1099613b405c912d0992004c87b848708a25e0a05cc0010d3a1bc404f80070e7a010c62d84cf0002028c15b80a1036a) (q (ReplayFast.packedGroup 6 0x7b432080308013054c09b8045005a132408781f3080e14cc082800b0bae39fc0ba8d3302e600240548a7300ce06aa004c153021e0f2409b800b1a66011473f885b005a175c00487370992101c07985230822430489684a501d6037407885410a8a18cc75d400b826e34cc1e4810f001639fc1d9903680170f240048137021e01140a984c91d8e216c896803b094a03ac0734009826e34cc014800902a6002a004c153008a009481c8059021e00a4002840b0822105c26481f3026e223ca31887110d238a43ea8ea300ca002402080cd0212009a035c7b3077900a681c8137021e0114014849b00d61e14674406b82a634d2014c10f008a0124014807b03fe2fa4035407b82ea048a022c137099a04cc0a984c90a66013c0368077005a043c0f9804501861b4400e8121140627b439480f305fa282a022c153021e07cc02281ab02be00744e5404580a6054c02284c90a66013c036810f03e604f400e8a03137a283407981ff0eee10444e58993132a06cc0a688db119e27f403d835b141e0f5c4fd4045809e01b403b802d0992043c0f9804502a60cec299810f03e6101c099801d13f6280c0798411137a027c0ff80cb1082272c09a8e9c808b030c0224057809e03b4090810b018a0152016c15700a6043c09f918b010600b4027806d014e06d473f815300a607cc02b402d80a6046c08780f7027253b44388e2910d205ec016840b0822105c73f8523022e02ac01382f9282502ae02980f729da21c4714886902f600b42919289022e009c069800901561da4032832904aa478209fc11b021e04e41d980531d1504e602981532091046e029811a824b014c880411b89924402087c0231ee5040e39b85d70a8a1f0a07cc0531f95038e4249038818f4a5c53e806315b5028e0518050817f1224030405380a2014c051c4cd026500360a9800d0145008e0a9805100460f22052c12b00c1014e0288053099e01be266801c80d3054c030815e80a701440528a1100a627fc40c880f103620545058a0f140e283441f96910a1602fa029c0a5142201bc028880700d2014c1b88373017e283440888131416142c50340a580de014440380e31416141c06389ff014a01a41b880be818f054c02880e31416142450384cd1056209406340e382a6014426680e313fe20a441180c7941a031c50740e380de01444038103014a01a41b88a0d017e209c2828a06817f26f44f68a0100c601fa037c15300a2132440380030046001407c8a1124d201bc05f810f099a5244507847f08660f744ff836906da207c07140f982a60144011800309921f8c07c8a070236205c0928a0b22061c943f2910881f3054c02880230006132409c8a0d102a27fc10d80f913c628142cf90f88273054c02881391416142c500802300061324403868b0cfe27b4504893d201a1c943f290128273202c4088819141e2834b0b89fe824b054c0288023000613242de90f88237281c50888131036203450689ff0eda283a084c76b119904061508b3c81d718b407840e582c2051a062c24908e6030a04fca07137a08144ff4079820204e201fc03f00a101d6019805480e340e424d813e80d3042404f4053821201c201fc4cb004700fc1b19035009200b402980fd00b6013c7738871247a406490b80230dbd014e81a80490542014c0da806d017a013c7738875257a01a460292ed0912606c23891dc80d3014c0da806d0092013c773886d11fa02f415080031df640dc80c848f11aa139ca5b8b95018a55d2029d03500920a8401680530656022c43691c71df64c4473f4053a06a0d0c81a8049054200b4045887510e24af491e806912f6014c2328c0500ea4bb424480790bc240e48cb80b323b901e628e82a101061aa428686ef01d61ec42b78a4901ca281a029c02d206a0124150808b10da1144a6186a90006132481b977b207a02cc02990191ff6139c08d4069899201a4244812b0a3634ea034c033024a01e201ec301262e0adc01e8068827f125486f413380920a5481d4131809e04b4021408d80920a84994887110d2023489a412f9fce02cc7d840ad808e02b41a9410d80ce043203bc04f00d10186027803300da01a403b86d100f100ee030803a81030184040403180c200c203cc07918b501de03b8c5a80ab015462d407f80fe316a093c12718b504b60978c5a825712bc62d41258256316a019c03318b5013e0278c5a805f05ec017405380a6014206bc17b01ad048e0bc8048806b05c401a410d80063dba003c0b5000d01ae0358048818f20cc3d4407b87360e12000c0b30001017e02f936280f3013c03c4077809e01ea02ac04f00ed005602a8014814b0fe4038c36f013d00bea328873240221b4038802f2c8101bea97961100dd001605284c9000902ce25280c68163277c0f689ce8037037c2da4007803602cc0864001800e02c40004121800e06f4000405380a60002089d6bf0001036e00380da82230484000410f96320002086c63f0001042e0038dae8213107c0004103800e20ea07ed4cb000103e65e5800081ef001c84740f596be0002079c00703e103c65b0800081db31cc00040e7864e000206fd3cf00010376aaa800081b34f4400040d19d420002067cadf0001031ead88000817f528400040bd93220002056c291000100160038004814b001c83140a3800e4252050c2dd0001) (ReplayFast.packedGroup 6 0x2fc1bd80150022005e31880a10dd5005600587f30026021c00e80090f624c042be851d00be02ec1ae80d92ff1004e00e878d2f4100463f9800b010e0074028884710a610a421a878b00360d4c04780bb0eb10036000806508a6012c09b8d330012139c2a780fa800f0004024804b026e34cc773886d001202140038065280a015a003c0010092012c773886d0012114401f8fc300263e92001c003026e0004024804b0012001c6998ee710da0044228848f0019001e69980010092012c773886d0012001c008c01500ca04a402b40078092012c150800908a25474602851f000e0036000804900963b9c4368009226a5dec8974007807e00240038fc9005e4622003c04900963b9c43a92bd00121a74015895080070004024804b0012163c00181370016003407a801f1a663b9c15081a910da0214008825504ae0084003951d180a17f400b804900963b9c436802110e648044388869238e002465781152f02262c49887b30aa601ac46c808903f63d541c180e4804300040258009007a00543088064803f000c00080b70b6206d46998001009200240258ee7054205ec43a887325ba1fbc026806300421bdcc158014801b00040248009009614e4042801f001a34cc77382a1002a019443a86f7023a4b7404180630041007e29c80010092012c003848f1a66005e0499134800f0124004804b1a660a840bd951d000e260c290851f0022005c2b780892079005e024804b1dce21cc900886d11fa17bc004817b00d62434342895d2db6565a008c0010092012c773887525ba0a8404686f70041001e024804b1dce21b447e8093000d003669980010092012c773801508420192003c001002a44d424780b88003012402580070156029c09b800d1a660a847e4800101f100360558137002e000c05780a7000e016c237804b001202b400f803f01fa02f4022800d015200ec0da869d09da21b40b78010803f00240258d3300b2014c77384510bc9001e0258007114a2bec7738156800f028c05580a7000e07cc004804b02ae3b9c0bd887525ba008401b809d00c60adc06881b500de007c000903c803f012c7738875257a0024020807d003d02ae03c815680fb54742b78950800f002402587070dee001c0bd9039014e04dc6c84007826e34cc03e80a70012012c37b8007231216fc03781b50179001e02586f7014e0104773886d238e21d447191fd002e03c431980dd026e002400390c904320dec05980351ea901f62f5804a80f3012c06090388003012c34e86f7002e03c431980dd003a3b9c03e8ced10ea17e43d892dd004200dc12982b70156034403c96a9080a0fdc000884c81271bdc04940c5a43200a2061c253005101460d08050814b0294028400180a20004063400f801e2b1a060c001020102fe00790a2816f003c08f405380a2014c09740b382a60432058c12b00a102be2388050815b014c8c540ab815e0142054c00f01b5029e0598050813f064c028409d80020442049c001023102460a9886e811f003c0a99702810700045fc4081801e146a03dc00f0cd501ce0a995f880e3054c0d5406f8002082a033c00f0275019600790de80b3003c0298fa080af003c87c40558a1a0142026c001040d01160078053223901060299196807b003c790403b80a6003c796403780020c0a014c00105fd00860008304803f003c092401d8e6e014200bc4a500a1003600780531ad1002e2eb80508013054c81a400780a2151404780288003014409b810f03e600240138001014a007420884cd000a00cc027800b0042001c6998017001a2c4401d400b803e00240008033001600c403a803d006e03a201ec1530012000400f803100ea01dc124810f03e6002c00e84cd009e01b40768033099206bc0a68047076a03bc049923301fe0eba01cc01f009a00de9d0939a806300cc0938130803b002c7fd40018016043c0248411003a00c412984c90002133409b81331a66428c46a90b0803b043c013800b0092104400e8055008a025426d809c803b012437787370072133c69990390526016402484c91dce21d443892dd10d200f2005c153004e13240878137008201240058031173200743778733027627cc477810728ca21d443892dd10d200dc01ec301007a0adc0678070806f0d3c563401d8082002c0188049026e133400e400b8016133402b400b80a6190408780410726009c00480c103e600dc040878d065e0dd403381ed137e08140ff81f9001602c403289e480cf010401b808106ea0024197810f0726009c06081f3138e08140ff81f90016277c4f580658bae06440644057804e1cdc02481370039015602482f905f627d2022c83900910076099801d1071010600480a5009e01b40768009006601dc013810f03e6010402b8191008a015403280d4808b013c03680ed00ee00dc08580450121010603b832f0082019c03a80370121019e027806d01da01dc07080659296092400b812080af054c02b804f01da00240198077026e132408781f3080e02dc0968041099a00743c440418066010202bc00900660ccc02b80b50322011c09880e880af002419980270f9a1d340278137080e044c03783dc808b005c0644041809e03b40568056807705ec05f80e300e500b606b86b12c8100a625280f10c66037407585412602040a013c053207d002e52a8a1b00a6))) (q (ReplayFast.packedGroup 3 0x252c03f8253014a01ec0348005001e0314045401380ba019c051804b0102025c0ab8001026e00fc0398d3b0912018403889da802306d40054007856e001a006c00301d9002e001806c800f000403b4003809e0006013800102ae01e40244001826e34cc003800d000601240258ee710e248f40128001013240dc024804b1dce21b4150802d0011000600090188007012c3548003026e34cc00381f300920a8400c800b012a0242005c01d00061fcc00b800b0026037c2d9400d8096000c09b8d330012001c0bd800100923b9c439920110da471c43a91fd054200740328453001a015c00c87f3007a155407d80351bd6) (q (ReplayFast.packedGroup 2 0xe2003c097000e00440ab800101460124a5888730fde21d496e810f005200dc03786ef0a5a16e481c80b100a9003e02380048017026c002c049014600340058027000e04dc0008157002602c4057809f00d20014a58887525ba252c061807e800b0034005802700020174003813702ae004c05880af013e) (ReplayFast.packedGroup 1 0x3815d0002055c011800717460022000c005001e000c0008023001a002c0198473016a00c40218075297a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40083 : (runProg 6 (evenMask 217) (s40083,get4 s40083 0) p40083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h72 h82 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3260 u123 123),(R (R Z7519 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z790,(R (R Z4803 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1596 91),Z6723,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,Z7118,Z2558,Z2558⟩⟩,⟨⟨(R Z193 u72 72),Z3388,Z7664,(R Z193 u72 72)⟩,⟨(R u21 Z1047 21),Z5015,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6837,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2685,(R (R Z7209 u18 18) u82 82),Z2685,Z2685⟩⟩,⟨⟨(R u91 Z544 91),Z3645,(R (R Z7753 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5432,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6921,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2869,(R (R Z7317 u18 18) u82 82),Z2869,Z2869⟩⟩,⟨⟨Z689,Z3828,(R (R Z7821 u44 44) u108 108),Z689⟩,⟨Z1457,Z5716,Z1457,Z1457⟩,⟨Z2367,Z7012,Z2367,Z2367⟩,⟨Z2998,Z7424,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3278,(R (R Z7536 u18 18) u82 82),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z819,(R (R Z4838 u8 8) u72 72),Z819,Z819⟩,⟨Z1631,Z6746,Z1631,Z1631⟩,⟨Z2606,Z7139,Z2606,Z2606⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3465,Z7688,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1111,Z5116,Z1111,Z1111⟩,⟨Z1847,Z6855,Z1847,Z1847⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7243,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z589 u44 44),Z3708,Z7770,(R Z589 u44 44)⟩,⟨(R Z1252 u72 72),Z5467,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2134,Z6940,Z2134,Z2134⟩,⟨Z2889,(R (R Z7355 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z711,Z3866,Z7838,Z711⟩,⟨Z1507,Z5750,Z1507,Z1507⟩,⟨Z2403,Z7030,Z2403,Z2403⟩,⟨(R u57 Z3112 57),Z7452,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3302,(R (R Z7552 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R u91 Z964 91),(R (R Z4866 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1651,Z6773,Z1651,Z1651⟩,⟨Z2647,(R (R Z7155 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z459,Z3525,(R (R Z7712 u44 44) u108 108),Z459⟩,⟨Z1156,Z5181,Z1156,Z1156⟩,⟨(R u37 Z1882 37),Z6871,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2779 u38 38),Z7269,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z634,Z3752,Z7787,Z634⟩,⟨(R u27 Z1364 27),Z5494,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2207,Z6971,Z2207,Z2207⟩,⟨Z2908,Z7371,Z2908,Z2908⟩⟩,⟨⟨Z739,(R (R Z4742 u8 8) u72 72),Z739,Z739⟩,⟨Z1529,Z5802,Z1529,Z1529⟩,⟨Z2443,Z7060,Z2443,Z2443⟩,⟨Z3186,(R (R Z7468 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z141,Z3339,Z7644,Z141⟩,⟨Z1014,(R (R Z4895 u8 8) u72 72),Z1014,Z1014⟩,⟨(R Z1734 u38 38),(R (R Z6802 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2663,(R (R Z7181 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z499,Z3602,Z7735,Z499⟩,⟨(R Z1195 u85 85),Z5378,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1960 37),Z6898,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z7296,Z2841,Z2841⟩⟩,⟨⟨Z673,Z3792,Z7805,Z673⟩,⟨(R u27 Z1402 27),Z5594,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R (R Z6994 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z2951 57),Z7387,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z764,(R (R Z4766 u8 8) u72 72),Z764,Z764⟩,⟨Z1550,Z5850,Z1550,Z1550⟩,⟨Z2481,(R (R Z7086 u18 18) u82 82),Z2481,Z2481⟩,⟨Z3210,Z7485,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3265,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R Z799 u8 8),(R (R Z4807 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1608,Z6728,Z1608,Z1608⟩,⟨Z2570,Z7124,Z2570,Z2570⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3420,(R (R Z7669 u44 44) u108 108),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5066,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,⟨Z2690,(R (R Z7213 u18 18) u82 82),Z2690,Z2690⟩⟩,⟨⟨(R u91 Z554 91),Z3661,Z7757,(R u91 Z554 91)⟩,⟨Z1229,Z5441,Z1229,Z1229⟩,⟨(R u102 Z2051 102),(R (R Z6925 u44 44) u108 108),(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨Z2873,Z7335,Z2873,Z2873⟩⟩,⟨⟨Z699,Z3837,(R (R Z7825 u44 44) u108 108),Z699⟩,⟨Z1483,Z5724,Z1483,Z1483⟩,⟨Z2374,(R (R Z7016 u44 44) u108 108),Z2374,Z2374⟩,⟨(R (R Z3076 u44 44) u59 59),Z7435,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3282,(R (R Z7540 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z826,(R (R Z4849 u8 8) u72 72),Z826,Z826⟩,⟨Z1636,Z6753,Z1636,Z1636⟩,⟨(R Z2619 u59 59),Z7143,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨Z406,Z3473,Z7693,Z406⟩,⟨Z1137,Z5138,Z1137,Z1137⟩,⟨Z1854,Z6859,Z1854,Z1854⟩,⟨Z2753,Z7256,Z2753,Z2753⟩⟩,⟨⟨Z596,Z3718,Z7774,Z596⟩,⟨(R (R Z1329 u18 18) u25 25),Z5472,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2150,(R (R Z6947 u18 18) u82 82),Z2150,Z2150⟩,⟨Z2893,Z7359,Z2893,Z2893⟩⟩,⟨⟨Z718,Z3880,Z7842,Z718⟩,⟨Z1512,Z5770,Z1512,Z1512⟩,⟨Z2415,Z7036,Z2415,Z2415⟩,⟨(R u121 Z3132 121),Z7456,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3312,(R (R Z7556 u18 18) u82 82),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),(R (R Z4874 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1655,Z6784,Z1655,Z1655⟩,⟨Z2651,Z7159,Z2651,Z2651⟩⟩,⟨⟨Z472,Z3550,(R (R Z7716 u44 44) u108 108),Z472⟩,⟨(R u21 Z1162 21),Z5212,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6878,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨(R Z2801 u117 117),(R (R Z7273 u44 44) u108 108),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R Z643 u5 5),Z3762,Z7793,(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),Z5498,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6975 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2926 57),Z7375,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z750,(R (R Z4752 u8 8) u72 72),Z750,Z750⟩,⟨Z1535,Z5811,Z1535,Z1535⟩,⟨Z2450,Z7066,Z2450,Z2450⟩,⟨Z3195,(R (R Z7472 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,Z7648,(R Z164 u8 8)⟩,⟨Z1025,(R (R Z4900 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u102 Z1751 102),Z6819,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2667,Z7192,Z2667,Z2667⟩⟩,⟨⟨Z506,Z3616,Z7740,Z506⟩,⟨Z1199,Z5400,Z1199,Z1199⟩,⟨(R u37 Z1970 37),(R (R Z6903 u18 18) u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7300 u44 44) u108 108),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z677,Z3810,Z7809,Z677⟩,⟨(R u91 Z1422 91),Z5606,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,Z7000,Z2335,Z2335⟩,⟨(R u57 Z2955 57),Z7392,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,(R (R Z4777 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1560 27),Z5854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2485,(R (R Z7090 u18 18) u82 82),Z2485,Z2485⟩,⟨(R Z3233 u59 59),(R (R Z7502 u18 18) u82 82),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3269,(R (R Z7528 u18 18) u82 82),(R u1 Z16 1)⟩,⟨Z804,(R (R Z4812 u8 8) u72 72),Z804,Z804⟩,⟨Z1620,Z6736,Z1620,Z1620⟩,⟨(R Z2589 u82 82),(R (R Z7130 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩⟩,⟨⟨Z300,Z3439,Z7673,Z300⟩,⟨(R u21 Z1097 21),Z5089,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1824,Z6846,Z1824,Z1824⟩,⟨Z2694,Z7230,Z2694,Z2694⟩⟩,⟨⟨Z560,Z3668,Z7762,Z560⟩,⟨Z1236,Z5450,Z1236,Z1236⟩,⟨(R u57 Z2070 57),Z6929,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2877,Z7343,Z2877,Z2877⟩⟩,⟨⟨Z703,Z3854,(R (R Z7829 u44 44) u108 108),Z703⟩,⟨(R (R Z1499 u85 85) u89 89),Z5737,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2385,(R (R Z7020 u44 44) u108 108),Z2385,Z2385⟩,⟨(R Z3100 u123 123),Z7441,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3288,(R (R Z7544 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z830,(R (R Z4857 u8 8) u72 72),Z830,Z830⟩,⟨Z1643,Z6761,Z1643,Z1643⟩,⟨Z2627,Z7147,Z2627,Z2627⟩⟩,⟨⟨(R u1 Z424 1),Z3510,(R (R Z7698 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R Z1145 u85 85),Z5153,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1865 u108 108),(R (R Z6863 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2758,Z7260,Z2758,Z2758⟩⟩,⟨⟨Z608,Z3724,(R (R Z7778 u44 44) u108 108),Z608⟩,⟨Z1346,Z5479,Z1346,Z1346⟩,⟨(R Z2164 u108 108),(R (R Z6951 u18 18) u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2898,(R (R Z7363 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z722,Z3887,Z7852,Z722⟩,⟨Z1516,Z5780,Z1516,Z1516⟩,⟨(R (R Z2430 u103 103) u109 109),Z7045,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3158,Z7460,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3316,(R (R Z7560 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),(R (R Z4884 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6792,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2655,Z7167,Z2655,Z2655⟩⟩,⟨⟨Z484,Z3572,Z7720,Z484⟩,⟨Z1173,Z5218,Z1173,Z1173⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6885,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨Z2813,(R (R Z7277 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z656,Z3778,(R (R Z7797 u44 44) u108 108),Z656⟩,⟨(R u91 Z1390 91),Z5506,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z6986,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2933 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z754,(R (R Z4756 u8 8) u72 72),Z754,Z754⟩,⟨Z1541,Z5816,Z1541,Z1541⟩,⟨Z2463,Z7074,Z2463,Z2463⟩,⟨Z3199,Z7476,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z181,Z3375,Z7654,Z181⟩,⟨Z1035,Z4906,Z1035,Z1035⟩,⟨Z1773,Z6826,Z1773,Z1773⟩,⟨Z2676,Z7196,Z2676,Z2676⟩⟩,⟨⟨Z510,Z3632,Z7744,Z510⟩,⟨Z1205,Z5404,Z1205,Z1205⟩,⟨(R u37 Z1974 37),Z6909,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2860,(R (R Z7308 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨Z681,Z3816,Z7813,Z681⟩,⟨(R u91 Z1426 91),Z5648,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,Z7004,Z2342,Z2342⟩,⟨(R u121 Z2975 121),(R (R Z7403 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,(R (R Z4792 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1570 27),Z5863,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),(R (R Z7094 u18 18) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3240,(R (R Z7506 u18 18) u82 82),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),(R u65 Z21 65)⟩,⟨Z810,(R (R Z4827 u8 8) u72 72),Z810,Z810⟩,⟨Z1626,Z6742,Z1626,Z1626⟩,⟨(R Z2593 u82 82),Z7135,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3446,Z7680,(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),Z5098,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1831,Z6851,Z1831,Z1831⟩,⟨Z2698,Z7238,Z2698,Z2698⟩⟩,⟨⟨Z579,Z3691,Z7766,Z579⟩,⟨(R Z1248 u72 72),Z5460,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2106 121),Z6936,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2884,Z7348,Z2884,Z2884⟩⟩,⟨⟨Z707,Z3861,Z7833,Z707⟩,⟨Z1503,Z5742,Z1503,Z1503⟩,⟨Z2392,Z7024,Z2392,Z2392⟩,⟨Z3105,(R (R Z7446 u44 44) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3295,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R u65 Z70 65)⟩,⟨Z936,(R (R Z4862 u8 8) u72 72),Z936,Z936⟩,⟨Z1647,Z6769,Z1647,Z1647⟩,⟨(R Z2642 u123 123),Z7151,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z3517,Z7702,(R u65 Z443 65)⟩,⟨(R u21 Z1151 21),Z5172,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1870 u108 108),(R (R Z6867 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2774 u38 38),Z7264,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z616 u108 108),Z3746,Z7782,(R Z616 u108 108)⟩,⟨(R Z1356 u89 89),Z5490,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2170,(R (R Z6955 u18 18) u82 82),Z2170,Z2170⟩,⟨Z2903,Z7367,Z2903,Z2903⟩⟩,⟨⟨Z728,Z4671,Z728,Z728⟩,⟨Z1520,Z5787,Z1520,Z1520⟩,⟨Z2435,(R (R Z7054 u18 18) u82 82),Z2435,Z2435⟩,⟨Z3174,Z7464,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3322,(R (R Z7565 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z1008,(R (R Z4888 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1712,(R (R Z6798 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2659,Z7177,Z2659,Z2659⟩⟩,⟨⟨Z489,Z3579,Z7730,Z489⟩,⟨Z1183,Z5366,Z1183,Z1183⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6892,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2829,Z7284,Z2829,Z2829⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3786,(R (R Z7801 u44 44) u108 108),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),Z5541,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),Z6990,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7383,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z759,(R (R Z4761 u8 8) u72 72),Z759,Z759⟩,⟨Z1546,Z5846,Z1546,Z1546⟩,⟨Z2470,Z7080,Z2470,Z2470⟩,⟨Z3205,Z7481,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3382,(R (R Z7660 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R Z1039 u82 82),Z4965,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1789,Z6833,Z1789,Z1789⟩,⟨Z2680,(R (R Z7205 u18 18) u82 82),Z2680,Z2680⟩⟩,⟨⟨(R u27 Z522 27),Z3639,(R (R Z7749 u44 44) u108 108),(R u27 Z522 27)⟩,⟨Z1212,Z5415,Z1212,Z1212⟩,⟨Z2028,Z6913,Z2028,Z2028⟩,⟨Z2864,(R (R Z7312 u18 18) u82 82),Z2864,Z2864⟩⟩,⟨⟨Z685,Z3822,Z7817,Z685⟩,⟨(R u91 Z1430 91),Z5703,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z7008,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7407 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,(R (R Z4799 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1586 91),Z5872,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7112,Z2541,Z2541⟩,⟨Z3251,(R (R Z7512 u18 18) u82 82),Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3262 u123 123),(R (R Z7520 u18 18) u82 82),(R u1 Z5 1)⟩,⟨Z793,(R (R Z4804 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1597 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2563 u18 18),Z7119,(R Z2563 u18 18),(R Z2563 u18 18)⟩⟩,⟨⟨Z247,Z3390,Z7665,Z247⟩,⟨(R u21 Z1049 21),Z5022,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6839,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2686,(R (R Z7210 u18 18) u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u91 Z546 91),Z3649,Z7754,(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z5434,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6922,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2870,(R (R Z7318 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨Z690,Z3830,(R (R Z7822 u44 44) u108 108),Z690⟩,⟨Z1463,Z5721,Z1463,Z1463⟩,⟨(R u102 Z2370 102),Z7013,(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7427 u44 44) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z3279,(R (R Z7537 u18 18) u82 82),Z35⟩,⟨Z822,(R (R Z4839 u8 8) u72 72),Z822,Z822⟩,⟨Z1632,Z6747,Z1632,Z1632⟩,⟨Z2613,Z7140,Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3469,(R (R Z7690 u44 44) u108 108),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1115,Z5125,Z1115,Z1115⟩,⟨Z1848,(R (R Z6856 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u37 Z2712 37),(R (R Z7250 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z591 u44 44),Z3712,Z7771,(R Z591 u44 44)⟩,⟨(R Z1253 u72 72),Z5469,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2135,Z6943,Z2135,Z2135⟩,⟨Z2890,Z7356,Z2890,Z2890⟩⟩,⟨⟨Z713,Z3868,Z7839,Z713⟩,⟨Z1508,Z5751,Z1508,Z1508⟩,⟨Z2404,Z7031,Z2404,Z2404⟩,⟨(R u57 Z3117 57),Z7453,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3303,(R (R Z7553 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),(R (R Z4869 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1652,Z6776,Z1652,Z1652⟩,⟨Z2648,(R (R Z7156 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨Z463,Z3540,(R (R Z7713 u44 44) u108 108),Z463⟩,⟨Z1158,Z5189,Z1158,Z1158⟩,⟨(R u37 Z1883 37),Z6872,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2790,Z7270,Z2790,Z2790⟩⟩,⟨⟨(R Z639 u5 5),Z3754,Z7788,(R Z639 u5 5)⟩,⟨(R u27 Z1365 27),Z5495,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2209,Z6972,Z2209,Z2209⟩,⟨Z2909,Z7372,Z2909,Z2909⟩⟩,⟨⟨Z742,(R (R Z4744 u8 8) u72 72),Z742,Z742⟩,⟨Z1531,Z5803,Z1531,Z1531⟩,⟨Z2444,(R (R Z7061 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3187,(R (R Z7469 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z161,Z3341,(R (R Z7645 u44 44) u108 108),Z161⟩,⟨(R Z1015 u18 18),(R (R Z4896 u8 8) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1735 u38 38),(R (R Z6803 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z7182,Z2664,Z2664⟩⟩,⟨⟨Z500,Z3603,Z7736,Z500⟩,⟨(R Z1196 u85 85),Z5379,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1961 37),Z6899,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2850,Z7297,Z2850,Z2850⟩⟩,⟨⟨Z674,Z3793,Z7806,Z674⟩,⟨(R u27 Z1403 27),Z5596,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2330,Z6995,Z2330,Z2330⟩,⟨(R u57 Z2952 57),Z7388,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z765,(R (R Z4769 u8 8) u72 72),Z765,Z765⟩,⟨Z1552,Z5851,Z1552,Z1552⟩,⟨(R Z2482 u108 108),(R (R Z7087 u18 18) u82 82),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3211,Z7486,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3266,(R (R Z7525 u18 18) u82 82),(R u1 Z10 1)⟩,⟨(R Z801 u8 8),(R (R Z4809 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1614,Z6730,Z1614,Z1614⟩,⟨Z2578,Z7125,Z2578,Z2578⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3432,(R (R Z7670 u44 44) u108 108),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5072,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1819,Z6843,Z1819,Z1819⟩,⟨Z2691,(R (R Z7214 u18 18) u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u91 Z555 91),Z3663,Z7758,(R u91 Z555 91)⟩,⟨Z1231,Z5442,Z1231,Z1231⟩,⟨Z2054,Z6926,Z2054,Z2054⟩,⟨Z2874,(R (R Z7336 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z700,Z3839,(R (R Z7826 u44 44) u108 108),Z700⟩,⟨(R (R Z1494 u85 85) u89 89),Z5734,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u102 Z2375 102),(R (R Z7017 u44 44) u108 108),(R u102 Z2375 102),(R u102 Z2375 102)⟩,⟨Z3089,(R (R Z7437 u44 44) u108 108),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3283,(R (R Z7541 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R Z827 u72 72),(R (R Z4852 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1640,Z6756,Z1640,Z1640⟩,⟨Z2621,Z7144,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z408 1),Z3475,Z7695,(R u1 Z408 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5146,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1857,Z6860,Z1857,Z1857⟩,⟨Z2754,Z7257,Z2754,Z2754⟩⟩,⟨⟨Z602,Z3719,Z7775,Z602⟩,⟨(R Z1330 u25 25),Z5475,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2152,(R (R Z6948 u18 18) u82 82),Z2152,Z2152⟩,⟨Z2894,Z7360,Z2894,Z2894⟩⟩,⟨⟨Z719,Z3881,Z7843,Z719⟩,⟨Z1513,Z5774,Z1513,Z1513⟩,⟨Z2418,(R (R Z7039 u18 18) u82 82),Z2418,Z2418⟩,⟨(R u121 Z3138 121),Z7457,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3313,(R (R Z7557 u18 18) u82 82),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),(R (R Z4876 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1656,(R (R Z6786 u44 44) u108 108),Z1656,Z1656⟩,⟨Z2652,Z7160,Z2652,Z2652⟩⟩,⟨⟨Z475,Z3551,(R (R Z7717 u44 44) u108 108),Z475⟩,⟨(R u21 Z1164 21),Z5213,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6879,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨Z2806,(R (R Z7274 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z645,Z3763,Z7794,Z645⟩,⟨(R u91 Z1381 91),Z5503,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6979,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7376,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z751,(R (R Z4753 u8 8) u72 72),Z751,Z751⟩,⟨Z1536,Z5812,Z1536,Z1536⟩,⟨Z2451,(R (R Z7068 u18 18) u82 82),Z2451,Z2451⟩,⟨Z3196,(R (R Z7473 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3359,Z7649,(R Z166 u8 8)⟩,⟨Z1032,(R (R Z4901 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u102 Z1755 102),(R (R Z6822 u44 44) u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2670,Z7193,Z2670,Z2670⟩⟩,⟨⟨Z507,Z3617,(R (R Z7741 u44 44) u108 108),Z507⟩,⟨(R Z1200 u85 85),Z5401,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1971 37),Z6906,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2857 u103 103),Z7301,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z678,Z3811,Z7810,Z678⟩,⟨(R u91 Z1423 91),Z5611,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2336,Z7001,Z2336,Z2336⟩,⟨(R u57 Z2956 57),Z7393,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,(R (R Z4781 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1564 27),Z5857,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2486 u108 108),(R (R Z7091 u18 18) u82 82),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3234 u59 59),(R (R Z7503 u18 18) u82 82),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3270,(R (R Z7529 u18 18) u82 82),(R u1 Z17 1)⟩,⟨Z806,(R (R Z4819 u8 8) u72 72),Z806,Z806⟩,⟨Z1621,Z6738,Z1621,Z1621⟩,⟨(R Z2590 u82 82),Z7131,(R Z2590 u82 82),(R Z2590 u82 82)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3441,Z7675,(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1098 21),Z5090,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1825,Z6848,Z1825,Z1825⟩,⟨Z2695,(R (R Z7231 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z565,Z3670,Z7763,Z565⟩,⟨Z1238,Z5452,Z1238,Z1238⟩,⟨(R u57 Z2076 57),(R (R Z6932 u18 18) u82 82),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2878,Z7344,Z2878,Z2878⟩⟩,⟨⟨Z704,Z3858,(R (R Z7830 u44 44) u108 108),Z704⟩,⟨Z1500,Z5739,Z1500,Z1500⟩,⟨Z2386,(R (R Z7021 u44 44) u108 108),Z2386,Z2386⟩,⟨(R (R Z3101 u108 108) u123 123),Z7442,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3291,(R (R Z7545 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4858 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1644,Z6764,Z1644,Z1644⟩,⟨Z2630,Z7148,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z434 65),Z3512,Z7699,(R u65 Z434 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5159,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z1866 u108 108),(R (R Z6864 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,Z7261,Z2764,Z2764⟩⟩,⟨⟨(R Z613 u108 108),Z3742,(R (R Z7779 u44 44) u108 108),(R Z613 u108 108)⟩,⟨Z1352,Z5480,Z1352,Z1352⟩,⟨(R Z2165 u108 108),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2899,Z7364,Z2899,Z2899⟩⟩,⟨⟨Z723,Z3891,Z723,Z723⟩,⟨Z1517,Z5783,Z1517,Z1517⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7046 u44 44) u108 108),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3166,(R (R Z7461 u44 44) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,(R (R Z7561 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z989,(R (R Z4885 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6795 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2656,Z7171,Z2656,Z2656⟩⟩,⟨⟨Z485,Z3574,Z7721,Z485⟩,⟨Z1180,Z5219,Z1180,Z1180⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6886,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2815,Z7280,Z2815,Z2815⟩⟩,⟨⟨(R Z665 u69 69),Z3780,(R (R Z7798 u44 44) u108 108),(R Z665 u69 69)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5507,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2284 37),Z6987,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2939 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z755,(R (R Z4757 u8 8) u72 72),Z755,Z755⟩,⟨Z1542,Z5839,Z1542,Z1542⟩,⟨Z2464,(R (R Z7075 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3200,Z7477,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z183,Z3376,Z7655,Z183⟩,⟨(R Z1036 u82 82),Z4912,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1786,Z6829,Z1786,Z1786⟩,⟨Z2677,Z7201,Z2677,Z2677⟩⟩,⟨⟨Z511,Z3633,Z7746,Z511⟩,⟨Z1206,Z5405,Z1206,Z1206⟩,⟨Z2011,(R (R Z6910 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2861,(R (R Z7309 u18 18) u82 82),Z2861,Z2861⟩⟩,⟨⟨Z682,Z3817,Z7814,Z682⟩,⟨(R u91 Z1427 91),Z5659,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,Z7005,Z2345,Z2345⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,(R (R Z4793 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1572 27),Z5869,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z7108,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3245,(R (R Z7507 u18 18) u82 82),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3274,(R (R Z7533 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z813,(R (R Z4831 u8 8) u72 72),Z813,Z813⟩,⟨Z1628,Z6743,Z1628,Z1628⟩,⟨Z2594,Z7136,Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3447,Z7682,(R Z326 u5 5)⟩,⟨(R u21 Z1105 21),Z5100,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1834,Z6852,Z1834,Z1834⟩,⟨Z2699,Z7239,Z2699,Z2699⟩⟩,⟨⟨Z582,Z3694,Z7767,Z582⟩,⟨Z1249,Z5461,Z1249,Z1249⟩,⟨(R (R Z2112 u97 97) u109 109),Z6937,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2886,Z7351,Z2886,Z2886⟩⟩,⟨⟨Z708,Z3862,Z7834,Z708⟩,⟨Z1504,Z5747,Z1504,Z1504⟩,⟨Z2394,Z7025,Z2394,Z2394⟩,⟨(R u57 Z3106 57),Z7447,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3297,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R Z87 u82 82)⟩,⟨(R u27 Z941 27),(R (R Z4863 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,Z6770,Z1648,Z1648⟩,⟨(R Z2644 u123 123),(R (R Z7152 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z3519,Z7703,(R u65 Z447 65)⟩,⟨(R u21 Z1152 21),Z5174,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1878 37),(R (R Z6868 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2776 u38 38),(R (R Z7265 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z617 u108 108),Z3747,Z7784,(R Z617 u108 108)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5491,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2181,(R (R Z6956 u18 18) u82 82),Z2181,Z2181⟩,⟨Z2904,Z7368,Z2904,Z2904⟩⟩,⟨⟨Z729,(R (R Z4733 u8 8) u72 72),Z729,Z729⟩,⟨Z1524,Z5796,Z1524,Z1524⟩,⟨Z2437,Z7056,Z2437,Z2437⟩,⟨Z3175,Z7465,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3326,(R (R Z7566 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R Z1011 u18 18),(R (R Z4890 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1726,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z1726,Z1726⟩,⟨Z2660,Z7178,Z2660,Z2660⟩⟩,⟨⟨Z491,Z3589,Z7732,Z491⟩,⟨Z1184,Z5369,Z1184,Z1184⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6893,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2830,Z7290,Z2830,Z2830⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3787,(R (R Z7802 u44 44) u108 108),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1397 27),Z5545,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z6991,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),Z7384,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,(R (R Z4762 u8 8) u72 72),Z760,Z760⟩,⟨Z1547,Z5847,Z1547,Z1547⟩,⟨Z2471,(R (R Z7083 u18 18) u82 82),Z2471,Z2471⟩,⟨Z3206,Z7482,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3384,Z7661,(R Z190 u72 72)⟩,⟨(R Z1041 u82 82),Z5003,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1791,Z6834,Z1791,Z1791⟩,⟨Z2681,(R (R Z7206 u18 18) u82 82),Z2681,Z2681⟩⟩,⟨⟨(R u27 Z524 27),Z3641,(R (R Z7750 u44 44) u108 108),(R u27 Z524 27)⟩,⟨Z1216,Z5417,Z1216,Z1216⟩,⟨(R Z2032 u38 38),Z6915,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2865,(R (R (R (R Z7313 u18 18) u44 44) u82 82) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z686,Z3823,(R (R Z7818 u44 44) u108 108),Z686⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R Z2353 u38 38),(R (R Z7009 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7408 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z784,(R (R Z4800 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1590 91),Z6714,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2544,Z7114,Z2544,Z2544⟩,⟨Z3257,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3263 u123 123),(R (R Z7522 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z796,(R (R Z4805 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1598 91),Z6725,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2565 u18 18),(R (R Z7121 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3415,(R (R Z7667 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1051 21),Z5058,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6840,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2687,(R (R Z7211 u18 18) u82 82),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z548 91),Z3651,Z7755,(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),Z5436,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u102 Z2048 102),Z6923,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨Z2871,Z7333,Z2871,Z2871⟩⟩,⟨⟨Z691,Z3833,(R (R Z7823 u44 44) u108 108),Z691⟩,⟨(R Z1470 u25 25),Z5722,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2371,Z7014,Z2371,Z2371⟩,⟨(R Z3074 u59 59),Z7430,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3280,(R (R Z7538 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R Z824 u72 72),(R (R Z4842 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1634,Z6749,Z1634,Z1634⟩,⟨(R Z2616 u59 59),Z7141,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3470,Z7691,(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1135,Z5127,Z1135,Z1135⟩,⟨Z1850,Z6857,Z1850,Z1850⟩,⟨(R u37 Z2714 37),Z7251,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z592,Z3713,Z7772,Z592⟩,⟨Z1307,Z5470,Z1307,Z1307⟩,⟨Z2137,Z6944,Z2137,Z2137⟩,⟨Z2891,Z7357,Z2891,Z2891⟩⟩,⟨⟨Z714,Z3875,Z7840,Z714⟩,⟨Z1509,Z5755,Z1509,Z1509⟩,⟨Z2406,Z7032,Z2406,Z2406⟩,⟨(R u57 Z3118 57),(R (R Z7454 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,(R (R Z7554 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R (R Z4870 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1653,Z6777,Z1653,Z1653⟩,⟨Z2649,(R (R Z7157 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z466,Z3545,(R (R Z7714 u44 44) u108 108),Z466⟩,⟨(R u21 Z1160 21),Z5192,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1885 37),Z6873,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u102 Z2798 102),Z7271,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z640 u5 5),Z3756,Z7789,(R Z640 u5 5)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5496,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2214,Z6973,Z2214,Z2214⟩,⟨Z2910,Z7373,Z2910,Z2910⟩⟩,⟨⟨Z747,(R (R Z4747 u8 8) u72 72),Z747,Z747⟩,⟨Z1533,Z5804,Z1533,Z1533⟩,⟨Z2445,Z7062,Z2445,Z2445⟩,⟨Z3188,(R (R Z7470 u44 44) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,Z7646,(R Z162 u8 8)⟩,⟨Z1021,(R (R Z4898 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1737 u38 38),(R (R Z6804 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2665,(R (R Z7188 u18 18) u82 82),Z2665,Z2665⟩⟩,⟨⟨Z501,Z3613,Z7737,Z501⟩,⟨(R Z1197 u85 85),Z5384,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1962 37),Z6901,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2853 u103 103) u117 117),Z7298,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z675,Z3795,Z7807,Z675⟩,⟨(R u27 Z1404 27),Z5602,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,Z6997,Z2332,Z2332⟩,⟨(R u57 Z2953 57),Z7390,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z768,(R (R Z4771 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1554 27),Z5852,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2483 u108 108),(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3219,Z7487,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3267,(R (R Z7526 u18 18) u82 82),(R u1 Z11 1)⟩,⟨(R Z802 u8 8),(R (R Z4810 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1615,Z6732,Z1615,Z1615⟩,⟨Z2581,Z7128,Z2581,Z2581⟩⟩,⟨⟨(R u102 Z293 102),Z3433,(R (R Z7671 u44 44) u108 108),(R u102 Z293 102)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5078,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1821,Z6844,Z1821,Z1821⟩,⟨Z2692,Z7228,Z2692,Z2692⟩⟩,⟨⟨(R u91 Z557 91),Z3665,Z7759,(R u91 Z557 91)⟩,⟨Z1232,Z5443,Z1232,Z1232⟩,⟨(R (R Z2062 u72 72) u103 103),Z6927,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2875,Z7338,Z2875,Z2875⟩⟩,⟨⟨Z701,Z3840,(R (R Z7827 u44 44) u108 108),Z701⟩,⟨(R (R Z1495 u85 85) u89 89),Z5735,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2378 u109 109),(R (R Z7018 u44 44) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3096,Z7438,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3284,(R (R Z7542 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R Z828 u72 72),(R (R Z4855 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R (R Z6757 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2623,(R (R Z7145 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z411 1),Z3508,Z7696,(R u1 Z411 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5148,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1860,Z6861,Z1860,Z1860⟩,⟨Z2755,(R (R Z7258 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z603,Z3721,(R (R Z7776 u44 44) u108 108),Z603⟩,⟨(R (R Z1331 u18 18) u25 25),Z5477,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2161,(R (R Z6949 u18 18) u82 82),Z2161,Z2161⟩,⟨Z2895,Z7361,Z2895,Z2895⟩⟩,⟨⟨Z720,Z3883,Z7849,Z720⟩,⟨Z1514,Z5775,Z1514,Z1514⟩,⟨Z2427,Z7042,Z2427,Z2427⟩,⟨(R u121 Z3144 121),Z7458,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3314,(R (R Z7558 u18 18) u82 82),(R u1 Z103 1)⟩,⟨(R u91 Z979 91),(R (R Z4879 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,Z6787,Z1657,Z1657⟩,⟨Z2653,Z7161,Z2653,Z2653⟩⟩,⟨⟨Z480,Z3563,Z7718,Z480⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6881,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2808,(R (R Z7275 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z647,Z3764,Z7795,Z647⟩,⟨(R u91 Z1387 91),Z5504,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6983,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2931 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z752,(R (R Z4754 u8 8) u72 72),Z752,Z752⟩,⟨Z1537,Z5813,Z1537,Z1537⟩,⟨Z2455,Z7071,Z2455,Z2455⟩,⟨Z3197,Z7474,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3372,Z7650,(R Z167 u8 8)⟩,⟨Z1033,(R (R Z4902 u8 8) u72 72),Z1033,Z1033⟩,⟨(R Z1762 u97 97),Z6823,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2674,Z7194,Z2674,Z2674⟩⟩,⟨⟨Z508,Z3619,Z7742,Z508⟩,⟨Z1201,Z5402,Z1201,Z1201⟩,⟨(R u37 Z1972 37),Z6907,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7304,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z679,Z3813,Z7811,Z679⟩,⟨(R u91 Z1424 91),Z5635,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2339,(R (R Z7002 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u121 Z2973 121),(R (R Z7401 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,(R (R Z4784 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1565 27),Z5859,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2487 u108 108),(R (R Z7092 u18 18) u82 82),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R Z3236 u59 59),(R (R Z7504 u18 18) u82 82),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3271,(R (R Z7530 u18 18) u82 82),(R (R u1 Z18 1) u5 5)⟩,⟨Z807,(R (R Z4822 u8 8) u72 72),Z807,Z807⟩,⟨Z1622,Z6740,Z1622,Z1622⟩,⟨(R Z2591 u82 82),Z7133,(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3443,Z7676,(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1099 21),Z5091,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1828,(R (R Z6849 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2696,Z7235,Z2696,Z2696⟩⟩,⟨⟨Z570,Z3689,Z7764,Z570⟩,⟨Z1240,Z5457,Z1240,Z1240⟩,⟨(R u121 Z2093 121),Z6934,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2879,(R (R Z7346 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z705,Z3859,(R (R Z7831 u44 44) u108 108),Z705⟩,⟨Z1501,Z5740,Z1501,Z1501⟩,⟨Z2388,Z7022,Z2388,Z2388⟩,⟨(R (R Z3102 u108 108) u123 123),Z7444,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3293,(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4859 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1645,(R (R Z6765 u18 18) u82 82),Z1645,Z1645⟩,⟨Z2632,Z7149,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z437 65),Z3514,Z7700,(R u65 Z437 65)⟩,⟨(R Z1147 u82 82),Z5165,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1867,(R (R Z6865 u44 44) u108 108),Z1867,Z1867⟩,⟨Z2766,Z7262,Z2766,Z2766⟩⟩,⟨⟨(R Z614 u108 108),Z3743,(R (R Z7780 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5482,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2166 u108 108),(R (R Z6953 u18 18) u82 82),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2900,Z7365,Z2900,Z2900⟩⟩,⟨⟨Z724,(R (R Z4035 u8 8) u72 72),Z724,Z724⟩,⟨Z1518,Z5784,Z1518,Z1518⟩,⟨(R Z2433 u103 103),Z7047,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3172,Z7462,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3319,(R (R Z7562 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z995,(R (R Z4886 u8 8) u72 72),Z995,Z995⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6796 u18 18) u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2657,Z7173,Z2657,Z2657⟩⟩,⟨⟨Z486,Z3575,Z7728,Z486⟩,⟨Z1181,Z5220,Z1181,Z1181⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z6887 u18 18) u82 82),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2819,Z7282,Z2819,Z2819⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3783,(R (R Z7799 u44 44) u108 108),(R (R Z666 u69 69) u109 109)⟩,⟨Z1394,Z5508,Z1394,Z1394⟩,⟨(R u37 Z2285 37),Z6988,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z757,(R (R Z4758 u8 8) u72 72),Z757,Z757⟩,⟨Z1543,Z5841,Z1543,Z1543⟩,⟨Z2465,Z7076,Z2465,Z2465⟩,⟨Z3203,Z7478,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z187,Z3378,Z7656,Z187⟩,⟨(R Z1037 u82 82),Z4928,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1787,Z6830,Z1787,Z1787⟩,⟨Z2678,(R (R Z7203 u18 18) u82 82),Z2678,Z2678⟩⟩,⟨⟨Z512,Z3635,Z7747,Z512⟩,⟨Z1208,Z5409,Z1208,Z1208⟩,⟨Z2016,Z6911,Z2016,Z2016⟩,⟨Z2862,(R (R Z7310 u18 18) u82 82),Z2862,Z2862⟩⟩,⟨⟨Z683,Z3818,Z7815,Z683⟩,⟨(R u91 Z1428 91),Z5690,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z7006,Z2348,Z2348⟩,⟨(R u121 Z2977 121),(R (R Z7405 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,(R (R Z4795 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1584 91),Z5870,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z7110,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3246,(R (R Z7509 u18 18) u82 82),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3275,(R (R Z7534 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z815,(R (R Z4834 u8 8) u72 72),Z815,Z815⟩,⟨Z1629,Z6744,Z1629,Z1629⟩,⟨Z2597,Z7137,Z2597,Z2597⟩⟩,⟨⟨Z343,Z3449,Z7683,Z343⟩,⟨Z1109,Z5105,Z1109,Z1109⟩,⟨Z1837,Z6853,Z1837,Z1837⟩,⟨(R u37 Z2703 37),(R (R Z7241 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z587 u44 44),Z3696,Z7768,(R Z587 u44 44)⟩,⟨(R Z1250 u72 72),Z5462,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2117,Z6938,Z2117,Z2117⟩,⟨Z2887,Z7353,Z2887,Z2887⟩⟩,⟨⟨Z709,Z3863,Z7835,Z709⟩,⟨Z1505,Z5748,Z1505,Z1505⟩,⟨Z2398,Z7026,Z2398,Z2398⟩,⟨(R u57 Z3110 57),Z7449,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨Z88,Z3298,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z88⟩,⟨(R u27 Z945 27),(R (R Z4864 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,Z6771,Z1649,Z1649⟩,⟨(R Z2645 u123 123),(R (R Z7153 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z3522,Z7704,(R u65 Z450 65)⟩,⟨Z1154,Z5177,Z1154,Z1154⟩,⟨(R u37 Z1879 37),Z6869,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2777 u38 38),Z7266,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z618,Z3749,Z7785,Z618⟩,⟨(R (R Z1358 u82 82) u89 89),Z5492,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6957 u18 18) u82 82),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2905,Z7369,Z2905,Z2905⟩⟩,⟨⟨Z732,(R (R Z4736 u8 8) u72 72),Z732,Z732⟩,⟨Z1525,Z5800,Z1525,Z1525⟩,⟨Z2438,Z7057,Z2438,Z2438⟩,⟨Z3178,Z7466,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R (R Z7636 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1012 u18 18),(R (R Z4892 u8 8) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1732,(R (R Z6800 u18 18) u82 82),Z1732,Z1732⟩,⟨Z2661,Z7179,Z2661,Z2661⟩⟩,⟨⟨Z495,Z3596,Z7733,Z495⟩,⟨Z1193,Z5376,Z1193,Z1193⟩,⟨(R u102 Z1957 102),(R (R Z6894 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2837,Z7291,Z2837,Z2837⟩⟩,⟨⟨Z671,Z3789,Z7803,Z671⟩,⟨(R u27 Z1398 27),Z5582,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z6992,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2949 57),Z7385,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,(R (R Z4764 u8 8) u72 72),Z761,Z761⟩,⟨Z1548,Z5848,Z1548,Z1548⟩,⟨Z2476,(R (R Z7084 u18 18) u82 82),Z2476,Z2476⟩,⟨Z3208,Z7483,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z191,Z3385,Z7662,Z191⟩,⟨(R u21 Z1043 21),Z5008,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1799,Z6835,Z1799,Z1799⟩,⟨Z2682,(R (R Z7207 u18 18) u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z531 27),Z3642,(R (R Z7751 u44 44) u108 108),(R u27 Z531 27)⟩,⟨Z1219,Z5427,Z1219,Z1219⟩,⟨(R (R Z2033 u8 8) u38 38),Z6917,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2867,(R (R Z7314 u18 18) u82 82),Z2867,Z2867⟩⟩,⟨⟨Z687,Z3824,(R (R Z7819 u44 44) u108 108),Z687⟩,⟨Z1450,Z5713,Z1450,Z1450⟩,⟨(R Z2354 u38 38),Z7010,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7409 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z787,(R (R Z4801 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1591 91),Z6716,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,Z7115,Z2547,Z2547⟩,⟨(R Z3258 u123 123),(R (R Z7516 u18 18) u82 82),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3264,(R (R Z7523 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R Z798 u8 8),(R (R Z4806 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,Z6726,Z1606,Z1606⟩,⟨Z2568,Z7122,Z2568,Z2568⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3417,(R (R Z7668 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5065,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6841 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2688,(R (R Z7212 u18 18) u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z550 91),Z3658,Z7756,(R u91 Z550 91)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨(R u102 Z2049 102),Z6924,(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨Z2872,Z7334,Z2872,Z2872⟩⟩,⟨⟨Z698,Z3835,(R (R Z7824 u44 44) u108 108),Z698⟩,⟨Z1476,Z5723,Z1476,Z1476⟩,⟨(R u102 Z2373 102),Z7015,(R u102 Z2373 102),(R u102 Z2373 102)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7432,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3281,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),(R u1 Z37 1)⟩,⟨(R Z825 u72 72),(R (R Z4847 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1635,(R (R Z6750 u18 18) u82 82),Z1635,Z1635⟩,⟨(R Z2618 u59 59),Z7142,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3472,Z7692,(R (R Z352 u69 69) u103 103)⟩,⟨Z1136,Z5136,Z1136,Z1136⟩,⟨Z1851,Z6858,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7254,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z593,Z3716,Z7773,Z593⟩,⟨(R (R Z1328 u18 18) u25 25),Z5471,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R Z2140 u44 44),Z6945,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2892,Z7358,Z2892,Z2892⟩⟩,⟨⟨Z716,Z3879,Z7841,Z716⟩,⟨Z1511,Z5757,Z1511,Z1511⟩,⟨Z2414,Z7034,Z2414,Z2414⟩,⟨(R u57 Z3123 57),Z7455,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3311,(R (R Z7555 u18 18) u82 82),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R Z4872 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,(R (R Z6779 u18 18) u82 82),Z1654,Z1654⟩,⟨Z2650,Z7158,Z2650,Z2650⟩⟩,⟨⟨Z471,Z3546,(R (R Z7715 u44 44) u108 108),Z471⟩,⟨(R u21 Z1161 21),Z5211,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6876,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z7272 u44 44) u108 108),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z642 u5 5),Z3757,Z7791,(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),Z5497,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6974,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2911,Z7374,Z2911,Z2911⟩⟩,⟨⟨Z749,(R (R Z4748 u8 8) u72 72),Z749,Z749⟩,⟨Z1534,Z5805,Z1534,Z1534⟩,⟨Z2449,Z7064,Z2449,Z2449⟩,⟨Z3194,(R (R Z7471 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,Z7647,(R Z163 u8 8)⟩,⟨Z1022,(R (R Z4899 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u102 Z1749 102),(R (R Z6805 u18 18) u82 82),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2666,Z7191,Z2666,Z2666⟩⟩,⟨⟨Z502,Z3615,Z7739,Z502⟩,⟨(R Z1198 u85 85),Z5399,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1969 37),Z6902,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7299,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z676,Z3799,Z7808,Z676⟩,⟨(R u91 Z1421 91),Z5604,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2333,Z6999,Z2333,Z2333⟩,⟨(R u57 Z2954 57),Z7391,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z770,(R (R Z4774 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1558 27),Z5853,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2484 u108 108),(R (R Z7089 u18 18) u82 82),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R Z3232 u59 59),Z7488,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3268,(R (R Z7527 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R Z803 u8 8),(R (R Z4811 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1617,(R (R Z6734 u18 18) u82 82),Z1617,Z1617⟩,⟨Z2588,Z7129,Z2588,Z2588⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3437,(R (R Z7672 u44 44) u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨Z1095,Z5086,Z1095,Z1095⟩,⟨Z1822,Z6845,Z1822,Z1822⟩,⟨Z2693,Z7229,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3666,Z7761,(R u91 Z558 91)⟩,⟨Z1234,Z5447,Z1234,Z1234⟩,⟨(R u57 Z2067 57),Z6928,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2876,Z7341,Z2876,Z2876⟩⟩,⟨⟨Z702,Z3841,(R (R Z7828 u44 44) u108 108),Z702⟩,⟨(R Z1496 u89 89),Z5736,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2382,(R (R Z7019 u44 44) u108 108),Z2382,Z2382⟩,⟨(R (R Z3099 u108 108) u123 123),Z7439,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3285,(R (R Z7543 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R Z829 u72 72),(R (R Z4856 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,Z6758,Z1642,Z1642⟩,⟨Z2626,Z7146,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z417 1),Z3509,Z7697,(R u1 Z417 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5150,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1863,Z6862,Z1863,Z1863⟩,⟨Z2757,Z7259,Z2757,Z2757⟩⟩,⟨⟨Z605,Z3722,(R (R Z7777 u44 44) u108 108),Z605⟩,⟨Z1345,Z5478,Z1345,Z1345⟩,⟨Z2163,(R (R Z6950 u18 18) u82 82),Z2163,Z2163⟩,⟨Z2896,Z7362,Z2896,Z2896⟩⟩,⟨⟨Z721,Z3885,Z7851,Z721⟩,⟨Z1515,Z5776,Z1515,Z1515⟩,⟨(R (R Z2429 u103 103) u109 109),Z7044,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7459,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3315,(R (R Z7559 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R (R Z4883 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,Z6790,Z1658,Z1658⟩,⟨Z2654,Z7162,Z2654,Z2654⟩⟩,⟨⟨Z481,Z3564,Z7719,Z481⟩,⟨Z1168,Z5217,Z1168,Z1168⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6884,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2810,(R (R Z7276 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨Z650,Z3776,Z7796,Z650⟩,⟨(R u91 Z1388 91),Z5505,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),(R (R Z6985 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z753,(R (R Z4755 u8 8) u72 72),Z753,Z753⟩,⟨Z1539,Z5815,Z1539,Z1539⟩,⟨(R Z2458 u44 44),Z7073,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3198,Z7475,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z175,Z3373,(R (R Z7653 u44 44) u108 108),Z175⟩,⟨Z1034,(R (R Z4903 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1765,Z6825,Z1765,Z1765⟩,⟨Z2675,(R (R Z7195 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z509,Z3620,Z7743,Z509⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨(R u37 Z1973 37),Z6908,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2859,Z7306,Z2859,Z2859⟩⟩,⟨⟨Z680,Z3814,Z7812,Z680⟩,⟨(R u91 Z1425 91),Z5641,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,Z7003,Z2341,Z2341⟩,⟨(R u121 Z2974 121),(R (R Z7402 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,(R (R Z4789 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1566 27),Z5861,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R (R Z7093 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3237 u59 59),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3272,(R (R Z7531 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z809,(R (R Z4826 u8 8) u72 72),Z809,Z809⟩,⟨Z1623,(R (R Z6741 u44 44) u108 108),Z1623,Z1623⟩,⟨(R Z2592 u82 82),Z7134,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3445,Z7679,(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),Z5093,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1830,Z6850,Z1830,Z1830⟩,⟨Z2697,Z7236,Z2697,Z2697⟩⟩,⟨⟨Z576,Z3690,Z7765,Z576⟩,⟨Z1242,Z5458,Z1242,Z1242⟩,⟨(R u121 Z2100 121),Z6935,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2881,Z7347,Z2881,Z2881⟩⟩,⟨⟨Z706,Z3860,(R (R Z7832 u44 44) u108 108),Z706⟩,⟨Z1502,Z5741,Z1502,Z1502⟩,⟨Z2389,Z7023,Z2389,Z2389⟩,⟨(R (R Z3103 u108 108) u123 123),Z7445,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3294,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u65 Z66 65)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4861 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1646,Z6768,Z1646,Z1646⟩,⟨Z2639,Z7150,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3515,Z7701,(R u65 Z441 65)⟩,⟨Z1148,Z5171,Z1148,Z1148⟩,⟨(R Z1868 u108 108),(R (R Z6866 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2768,Z7263,Z2768,Z2768⟩⟩,⟨⟨(R Z615 u108 108),Z3745,(R (R Z7781 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5488,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2169 u108 108),(R (R Z6954 u18 18) u82 82),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2902,Z7366,Z2902,Z2902⟩⟩,⟨⟨Z726,Z4527,Z726,Z726⟩,⟨Z1519,Z5785,Z1519,Z1519⟩,⟨(R (R Z2434 u103 103) u109 109),Z7049,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3173,Z7463,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,(R (R Z7564 u18 18) u82 82),(R u65 Z125 65)⟩,⟨Z1006,(R (R Z4887 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6797 u18 18) u82 82),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2658,(R (R Z7174 u18 18) u82 82),Z2658,Z2658⟩⟩,⟨⟨Z488,Z3577,Z7729,Z488⟩,⟨Z1182,Z5221,Z1182,Z1182⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6891,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2827,Z7283,Z2827,Z2827⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3784,(R (R Z7800 u44 44) u108 108),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),Z5540,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2287 37),Z6989,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2942 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,(R (R Z4759 u8 8) u72 72),Z758,Z758⟩,⟨Z1545,Z5842,Z1545,Z1545⟩,⟨Z2469,Z7079,Z2469,Z2469⟩,⟨Z3204,Z7479,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3380,Z7657,(R Z188 u72 72)⟩,⟨(R Z1038 u82 82),Z4962,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1788,(R (R Z6832 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2679,(R (R Z7204 u18 18) u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u27 Z518 27),Z3637,(R (R Z7748 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1210,Z5412,Z1210,Z1210⟩,⟨Z2019,Z6912,Z2019,Z2019⟩,⟨Z2863,(R (R Z7311 u18 18) u82 82),Z2863,Z2863⟩⟩,⟨⟨Z684,Z3820,Z7816,Z684⟩,⟨(R u91 Z1429 91),Z5694,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z7007,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7406 u18 18) u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,(R (R Z4796 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1585 91),Z5871,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7111 u44 44) u108 108),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3247,(R (R Z7510 u18 18) u82 82),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3277,(R (R Z7535 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z816,(R (R Z4835 u8 8) u72 72),Z816,Z816⟩,⟨Z1630,Z6745,Z1630,Z1630⟩,⟨Z2600,(R (R Z7138 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3463,Z7685,(R (R Z347 u69 69) u72 72)⟩,⟨Z1110,Z5115,Z1110,Z1110⟩,⟨(R Z1843 u44 44),Z6854,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u37 Z2708 37),Z7242,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z588 u44 44),Z3707,(R (R Z7769 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R Z1251 u72 72),Z5463,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2122,(R (R Z6939 u44 44) u108 108),Z2122,Z2122⟩,⟨Z2888,Z7354,Z2888,Z2888⟩⟩,⟨⟨Z710,Z3864,Z7836,Z710⟩,⟨Z1506,Z5749,Z1506,Z1506⟩,⟨Z2401,Z7029,Z2401,Z2401⟩,⟨(R u57 Z3111 57),Z7451,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3301,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u1 Z89 1)⟩,⟨(R u27 Z954 27),(R (R Z4865 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1650,(R (R Z6772 u44 44) u108 108),Z1650,Z1650⟩,⟨(R Z2646 u123 123),(R (R Z7154 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z455 u89 89),Z3524,(R (R Z7705 u44 44) u108 108),(R Z455 u89 89)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨(R u37 Z1880 37),Z6870,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),Z7267,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z628,Z3750,Z7786,Z628⟩,⟨(R u27 Z1363 27),Z5493,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6958 u18 18) u82 82),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2906,(R (R Z7370 u44 44) u108 108),Z2906,Z2906⟩⟩,⟨⟨Z733,(R (R Z4738 u8 8) u72 72),Z733,Z733⟩,⟨Z1526,Z5801,Z1526,Z1526⟩,⟨Z2439,Z7059,Z2439,Z2439⟩,⟨Z3181,Z7467,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3337,Z7643,(R u65 Z130 65)⟩,⟨(R Z1013 u18 18),(R (R Z4894 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1733 u38 38),(R (R Z6801 u18 18) u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2662,Z7180,Z2662,Z2662⟩⟩,⟨⟨Z496,Z3598,(R (R Z7734 u44 44) u108 108),Z496⟩,⟨Z1194,Z5377,Z1194,Z1194⟩,⟨(R u37 Z1959 37),Z6895,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R (R Z7293 u18 18) u82 82),Z2839,Z2839⟩⟩,⟨⟨Z672,Z3791,Z7804,Z672⟩,⟨(R u27 Z1399 27),Z5587,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z6993,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2950 57),Z7386,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z763,(R (R Z4765 u8 8) u72 72),Z763,Z763⟩,⟨Z1549,Z5849,Z1549,Z1549⟩,⟨Z2477,(R (R Z7085 u18 18) u82 82),Z2477,Z2477⟩,⟨Z3209,Z7484,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3386,Z7663,(R Z192 u72 72)⟩,⟨(R u21 Z1046 21),Z5011,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1811,Z6836,Z1811,Z1811⟩,⟨Z2684,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u91 Z541 91),Z3644,(R (R Z7752 u44 44) u108 108),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),Z5431,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6918 u18 18) u82 82),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2868,(R (R Z7315 u18 18) u82 82),Z2868,Z2868⟩⟩,⟨⟨Z688,Z3825,(R (R Z7820 u44 44) u108 108),Z688⟩,⟨(R u21 Z1455 21),Z5714,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2355 u38 38),Z7011,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7410 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,(R (R Z4802 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1592 91),(R (R Z6717 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2553,Z7116,Z2553,Z2553⟩,⟨(R Z3259 u123 123),(R (R Z7518 u18 18) u82 82),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40083 ok40083)
