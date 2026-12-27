import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s20565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 130853897093212) (lf 99517413531813) (lf 99517413531813)) (node (lf 811075) (lf 90165322760228) (lf 811075) (lf 811075)) (lf 16980549861)) (node (node (lf 9887652997285959254020) (lf 8855446047466539712540) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365905588388) (lf 792718200033984524) (lf 103365905588388) (lf 103365905588388)) (node (lf 12618104422856248672278) (lf 130849266434118) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889525313)) (node (node (lf 10805780631) (lf 12013461516) (lf 10805780631) (lf 10805780631)) (node (lf 1515699) (lf 846754799969337358) (lf 1515699) (lf 1515699)) (lf 53332555735073) (lf 3195173)) (node (node (lf 52228882882575) (lf 98416626106394) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399599773) (lf 103364428267546) (lf 103916399599773) (lf 103916399599773)) (lf 1957999) (lf 3195235))) (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 666607517010395144) (lf 6912532515) (lf 6912532515)) (node (lf 1477224663142154248) (lf 11811913776) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 17249018041)) (node (node (lf 82814444134824463330082835) (lf 8486313016404165951532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176731410598) (lf 12616957964) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101141145) (lf 1153052355081388112) (lf 15101141145) (lf 15101141145)) (lf 141303956250849)) (node (node (lf 85232590957988797898440714) (lf 98415418376200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 6936696429023057936404) (lf 3825639465) (lf 3825639465)) (lf 7315693667) (lf 3408183)) (node (node (lf 122606218076303) (lf 98417297424420) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 999883785980477466) (lf 4362592303) (lf 4362592303)) (lf 7584211053) (lf 3391859))) (node (node (node (lf 1006706695) (lf 131954818023496) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 9127378952) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989263) (lf 14898937936) (lf 6375989263) (lf 6375989263)) (lf 70926889361469)) (node (node (lf 7822230220957885309074) (lf 9150620983040286703660) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 122052099489804) (lf 106114751766697) (lf 106114751766697)) (lf 53332555767837) (lf 3195149)) (node (node (lf 33537051025421) (lf 12013240332) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 9932996628) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7584145509) (lf 3162439)) (node (node (lf 53328528777241) (lf 135801497845808) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 130852622024736) (lf 17114325151) (lf 17114325151)) (lf 7583965233) (lf 3539327))) (node (node (node (lf 9740205143286557491204) (lf 9298023787849274884120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828755251310133384) (lf 74774039101448) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916691) (lf 96764271657008) (lf 14295916691) (lf 14295916691)) (lf 141304358756543)) (node (node (lf 14429642887) (lf 9150593972437638709312) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 666610817424326670) (lf 1482805) (lf 1482805)) (lf 105785658228184424664121374) (lf 3375385)) (node (node (lf 103914654638229) (lf 806234503185203220) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 1071938082557263892) (lf 33539064504349) (lf 33539064504349)) (lf 8120770601) (lf 3375445)) (node (node (lf 2617548835) (lf 12013240400) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171361) (lf 1153009474127757344) (lf 106115557171361) (lf 106115557171361)) (lf 2056403) (lf 109961363914776)))) (node (node (node (node (lf 90119) (lf 92369580261406) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 74772964802568) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554284164) (lf 90166128148516) (lf 125358554284164) (lf 125358554284164)) (lf 9298276040562678857908)) (node (node (lf 9961593105864873598986) (lf 8855211866882985787432) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61027123585039) (lf 1071941381091704844) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967038103) (lf 1153043558988234822) (lf 14967038103) (lf 14967038103)) (lf 70926084087873)) (node (node (lf 10805780629) (lf 806229004821676040) (lf 10805780629) (lf 10805780629)) (node (lf 2023609) (lf 1071934784022298638) (lf 2023609) (lf 2023609)) (lf 17248821471) (lf 3408175)) (node (node (lf 88521357615255) (lf 1071955127940530202) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 10335649818) (lf 106115557073053) (lf 106115557073053)) (lf 110621361578709332567834702) (lf 3539307))) (node (node (node (lf 1409359877) (lf 102266258800686) (lf 1409359877) (lf 1409359877)) (node (lf 11342766215) (lf 693629114103578632) (lf 11342766215) (lf 11342766215)) (node (lf 647179) (lf 12617121852) (lf 647179) (lf 647179)) (lf 8389615675)) (node (node (lf 10403111059) (lf 8486367059599694495788) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 14898937868) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117010369560772760) (lf 140746079174748) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9482770504547611443392)) (node (node (lf 837756402579759250) (lf 98416222961676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 90169885884436) (lf 4362543129) (lf 4362543129)) (lf 64328745918501) (lf 3391803)) (node (node (lf 7010483411371519295630) (lf 1466438) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 84669643849754) (lf 4228341791) (lf 4228341791)) (lf 8657969263) (lf 3375481))) (node (node (node (lf 1543626759) (lf 136354475212896) (lf 1543626759) (lf 1543626759)) (node (lf 3288670217) (lf 792708307382304776) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078771784) (lf 884828) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 141304224719037)) (node (node (lf 1677910035) (lf 9372062976718496792620) (lf 1677910035) (lf 1677910035)) (node (lf 1080961229026328744) (lf 6174670860) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12839492372788973043740) (lf 3326221)) (node (node (lf 33537319477269) (lf 130853897093132) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 792714903646765076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121098343) (lf 3457353)) (node (node (lf 10625756950164884652056) (lf 12013142086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221944865) (lf 87966299504672) (lf 35738221944865) (lf 35738221944865)) (lf 16175186096) (lf 16107044875))) (node (node (node (lf 756688309476966532) (lf 6641602571436743295004) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 78070023307276) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995624981) (lf 103360267599932) (lf 51132995624981) (lf 51132995624981)) (lf 9445881521099733975230)) (node (node (lf 13745439023113) (lf 8855446071655795523656) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568007182266614972436) (lf 720654010402734094) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 123160269340830) (lf 3522841)) (node (node (lf 103364831715476) (lf 81369229582356) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723839311925) (lf 1071938082557493268) (lf 68723839311925) (lf 68723839311925)) (lf 13282196226605524254760) (lf 3473751)) (node (node (lf 15235063971) (lf 7248412723) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728417) (lf 96768029491236) (lf 141300197728417) (lf 141300197728417)) (lf 1728691) (lf 138548666662936)))) (node (node (node (node (lf 286739) (lf 109962437656616) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 78074452492296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1153011673150914596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974935)) (node (node (lf 11678113926) (lf 8412616109902717845544) (lf 11678113926) (lf 11678113926)) (node (lf 97318524477583) (lf 87966299193356) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150809) (lf 122052099670096) (lf 14430150809) (lf 14430150809)) (lf 141304359002361)) (node (node (lf 101715631349897) (lf 846775145363636232) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 1071934784022380558) (lf 1564839) (lf 1564839)) (lf 140752589668512) (lf 3178801)) (node (node (lf 88521357582479) (lf 135800424103968) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 846761397039104026) (lf 139100905906333) (lf 139100905906333)) (lf 140203907735727) (lf 3260781))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 6051252706886319079432) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 140750105870396) (lf 5436465223) (lf 5436465223)) (lf 17114833147)) (node (node (lf 1220629) (lf 8855337969871575646252) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681343016) (lf 96761721257996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6241869907) (lf 3318163)) (node (node (lf 102265185853586) (lf 1466380) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526453) (lf 738671708923527188) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 3277117)) (node (node (lf 1318945) (lf 974928) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 738678305993293856) (lf 12953575611) (lf 12953575611)) (lf 8657969261) (lf 3187075))) (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (node (lf 97318121824393) (lf 74772159971336) (lf 97318121824393) (lf 97318121824393)) (node (lf 1513271053890756680) (lf 17180917868) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2089087)) (node (node (lf 84023517438318590189256710) (lf 7084387492795500675124) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 140746078945292) (lf 434227) (lf 434227)) (lf 53332690034719) (lf 3260687)) (node (node (lf 51131384602653) (lf 806234502782550030) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001394393243) (lf 846758099980615700) (lf 138001394393243) (lf 138001394393243)) (lf 6912811049) (lf 3293515)) (node (node (lf 88521357631641) (lf 7248330803) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862469153) (lf 1153009474127577120) (lf 70922862469153) (lf 70922862469153)) (lf 1007699) (lf 1008892084880957468))) (node (node (node (lf 900812294652502150) (lf 8855220867485170778140) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 9932275724) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916693) (lf 1153024867290366012) (lf 14295916693) (lf 14295916693)) (lf 70927023808625)) (node (node (lf 10330428900450345598996) (lf 9150611991234194735176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 738668411462385678) (lf 103915996881045) (lf 103915996881045)) (lf 1843297) (lf 3440927)) (node (node (lf 18144022421519) (lf 98416223551508) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919687708) (lf 720660608143589402) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 13355992209000642732130) (lf 3293533)) (node (node (lf 88255274414894044227608610) (lf 130853897093200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197630113) (lf 11006607396) (lf 141300197630113) (lf 141300197630113)) (lf 8121131093) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 5682263782215928414216) (lf 2751782947) (lf 2751782947)) (node (lf 5436416071) (lf 1153011673151143972) (lf 5436416071) (lf 5436416071)) (lf 2023639)) (node (node (lf 1543675923) (lf 8855464068462118993960) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 90164651393036) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950549) (lf 122053039210576) (lf 16711950549) (lf 16711950549)) (lf 141304358772929)) (node (node (lf 6789122479188201341064) (lf 74774777298952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023575) (lf 693635711844433940) (lf 2023575) (lf 2023575)) (lf 15369789603) (lf 3375413)) (node (node (lf 122608365609119) (lf 98417297113124) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 999883785980395546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 139654084812974) (lf 3285391))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 738665111048454152) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 884806) (lf 6375989319) (lf 6375989319)) (lf 2072701)) (node (node (lf 83418980732527781374738436) (lf 9150593961442522431532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333661736) (lf 103358791122956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 68725987057755) (lf 3211529)) (node (node (lf 33537319477275) (lf 4698038284) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 9932685332) (lf 12953526441) (lf 12953526441)) (lf 135255904018658) (lf 3408193)) (node (node (lf 35736342749209) (lf 1466476) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 10737991712) (lf 12819325087) (lf 12819325087)) (lf 70926084186161) (lf 3383707))) (node (node (node (lf 10134610055) (lf 139654620758136) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 1071931485487415304) (lf 101716705222793) (lf 101716705222793)) (node (lf 5839151123) (lf 96764271575088) (lf 5839151123) (lf 5839151123)) (lf 141304358985967)) (node (node (lf 10671546515) (lf 8855337977568157040698) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1153052355081388044) (lf 1482931) (lf 1482931)) (lf 69825364451359) (lf 3195157)) (node (node (lf 51131384569869) (lf 98415820800014) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 1071938082557181972) (lf 35738222026805) (lf 35738222026805)) (lf 6778593321) (lf 3244369)) (node (node (lf 8265006124671624773784) (lf 130853897093190) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691323553) (lf 1071944679627030560) (lf 106115691323553) (lf 106115691323553)) (lf 2056437) (lf 92369177608216))) (node (node (node (lf 221195) (lf 7379562406379015110684) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 81369229328396) (lf 103915728511141) (lf 103915728511141)) (node (lf 16443416725) (lf 7248412742) (lf 16443416725) (lf 16443416725)) (lf 70927023743041)) (node (node (lf 88520954929301) (lf 8855473108646722584676) (lf 88520954929301) (lf 88520954929301)) (node (lf 516153) (lf 9530212366) (lf 516153) (lf 516153)) (lf 70925010329681) (lf 3277089)) (node (node (lf 52231030448159) (lf 12013748250) (lf 52231030448159) (lf 52231030448159)) (node (lf 106115557187765) (lf 738675005982015514) (lf 106115557187765) (lf 106115557187765)) (lf 13429734148749317144620) (lf 3342687)) (node (node (lf 125905424130211) (lf 140749501890640) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 792723699739787300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7852433461) (lf 116558702215196))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 9126903816) (lf 125905692598437) (lf 125905692598437)) (node (lf 1745097) (lf 90166128066596) (lf 1745097) (lf 1745097)) (lf 16443547861)) (node (node (lf 1171471) (lf 9298167905236374257692) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 84667093172236) (lf 1433647) (lf 1433647)) (node (lf 12618104419007622332438) (lf 140746079043654) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889394241)) (node (node (lf 10268893321) (lf 98415417589768) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 78071500161038) (lf 1564857) (lf 1564857)) (lf 70925010313249) (lf 3227941)) (node (node (lf 52231030431759) (lf 84670381948954) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021021) (lf 10335338522) (lf 139100906021021) (lf 139100906021021)) (lf 62129856929895) (lf 3228009))) (node (node (node (lf 89070240841860) (lf 131952938975276) (lf 89070240841860) (lf 89070240841860)) (node (lf 6912598055) (lf 8191020976244990836744) (lf 6912598055) (lf 6912598055)) (node (lf 1646729) (lf 11812044848) (lf 1646729) (lf 1646729)) (lf 1153058410315284664)) (node (node (lf 10134659219) (lf 8855247897879028072492) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082833550) (lf 573452) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1117015867253227720) (lf 122053039210588) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9482770506747171700928)) (node (node (lf 87421711769747) (lf 1071955126732570632) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639449) (lf 720657309608706068) (lf 3825639449) (lf 3825639449)) (lf 59930162520101) (lf 3424567)) (node (node (lf 122608365592731) (lf 12013928496) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 84669643751450) (lf 4362592287) (lf 4362592287)) (lf 70926084202605) (lf 3424627))) (node (node (node (lf 1543577607) (lf 131955623329876) (lf 1543577607) (lf 1543577607)) (node (lf 3825541157) (lf 9127460872) (lf 3825541157) (lf 3825541157)) (node (lf 7449731087) (lf 884816) (lf 7449731087) (lf 7449731087)) (lf 68727329366109)) (node (node (lf 7822230218758660702340) (lf 9150666019036560490540) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 7248330764) (lf 132503030833321) (lf 132503030833321)) (lf 12839492374438441861204) (lf 3244301)) (node (node (lf 51129237069837) (lf 122057803939852) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 130851816718356) (lf 1531963) (lf 1531963)) (lf 8121016421) (lf 3211591)) (node (node (lf 53330676293661) (lf 103358791122995) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 846764695573987360) (lf 1581121) (lf 1581121)) (lf 70926083956785) (lf 3309953))) (node (node (node (lf 9740205152082650513412) (lf 7379454319987958022172) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 828759099802173576) (lf 1152996279988125704) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430134419) (lf 1071953475720052784) (lf 14430134419) (lf 14430134419)) (lf 140204578824415)) (node (node (lf 7895918115861830975622) (lf 9371954901322555981888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 693632412638461966) (lf 33538661720085) (lf 33538661720085)) (lf 140202833862815) (lf 3408153)) (node (node (lf 87971467575444) (lf 12013699092) (lf 87971467575444) (lf 87971467575444)) (node (lf 33539064438813) (lf 1153002877057892372) (lf 33539064438813) (lf 33539064438813)) (lf 13282196226605658701896) (lf 3391829)) (node (node (lf 6644080675) (lf 7986708560) (lf 6644080675) (lf 6644080675)) (node (lf 141300197728441) (lf 999887085454999584) (lf 141300197728441) (lf 141300197728441)) (lf 2056371) (lf 123155503644696)))) (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 74774038544392) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 999889283538616356) (lf 56630687899719) (lf 56630687899719)) (lf 991351)) (node (node (lf 96217938911367) (lf 9297933724652820332584) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142112670088899641358) (lf 10737680396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1108007568553951382) (lf 130849266565190) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 116061638510497148659695712)) (node (node (lf 101715094446217) (lf 806234502379896840) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 1152999578522927118) (lf 1564851) (lf 1564851)) (lf 15101321377) (lf 3440943)) (node (node (lf 88521357615247) (lf 10737836064) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 792718201510559770) (lf 139101174472877) (lf 139101174472877)) (lf 110620845065368920025317422) (lf 3178861))) (node (node (node (lf 2483101701) (lf 131953073193006) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 693629114774667272) (lf 15503532199) (lf 15503532199)) (node (lf 745539) (lf 12617220156) (lf 745539) (lf 745539)) (lf 8523833435)) (node (node (lf 14161207443) (lf 8855301941074556616748) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 884748) (lf 35737416622125) (lf 35737416622125)) (node (lf 1117015867253129368) (lf 1071978764487721054) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9482761497348356702400)) (node (node (lf 86871888846994) (lf 98416625664012) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120705081) (lf 6493992585651732906004) (lf 8120705081) (lf 8120705081)) (lf 15369789605) (lf 3440955)) (node (node (lf 8191210140627843104918) (lf 2023494) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 1071941381092376602) (lf 8523341883) (lf 8523341883)) (lf 7584211025) (lf 3408249))) (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (node (lf 3825541129) (lf 792708308456046600) (lf 3825541129) (lf 3825541129)) (node (lf 1513262256791076936) (lf 15972810844) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140754468946164)) (node (node (lf 2080579607) (lf 8855301942174068244526) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880044) (lf 122052099571724) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12839492374438441811996) (lf 3162383)) (node (node (lf 51129505521685) (lf 140749501890572) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104750433446281242) (lf 792714904452071444) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 7584145481) (lf 3162443)) (node (node (lf 10625756967207516225564) (lf 7986610246) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567473) (lf 87967104811040) (lf 70922862567473) (lf 70922862567473)) (lf 140753663541424) (lf 16107044931))) (node (node (node (lf 900803497552822404) (lf 6862963500321660567580) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 78070694395916) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045589) (lf 999902477678067772) (lf 64327672045589) (lf 64327672045589)) (lf 9408965512754617893054)) (node (node (lf 18143619768329) (lf 9371954905720602493000) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 90169483231246) (lf 103916265447589) (lf 103916265447589)) (lf 139653010940062) (lf 3162395)) (node (node (lf 1302559) (lf 98416223453204) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 1153002877058121748) (lf 35738221912093) (lf 35738221912093)) (lf 7449976939) (lf 3178845)) (node (node (lf 1017911383462019235) (lf 7986839632) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115288670369) (lf 103365099356196) (lf 106115288670369) (lf 106115288670369)) (lf 9224480056518695862450) (lf 92369446043676)))) (node (node (node (node (lf 548883) (lf 126455112319016) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 6936615357632695353352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1071946878650384420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040055)) (node (node (lf 11678236815) (lf 8486403086197690269736) (lf 11678236815) (lf 11678236815)) (node (lf 131403519221927) (lf 87967104499724) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255881) (lf 7248511056) (lf 15101255881) (lf 15101255881)) (lf 141304358969585)) (node (node (lf 10805780617) (lf 98415418064904) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 1152999578523009038) (lf 1564823) (lf 1564823)) (lf 6913024035) (lf 3211569)) (node (node (lf 122606352326807) (lf 98417028988960) (lf 122606352326807) (lf 122606352326807)) (node (lf 7084401006900703232156) (lf 846761399589240858) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 140203773452463) (lf 3309933))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 87970057289736) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 655430) (lf 6376005711) (lf 6376005711)) (lf 16980598971)) (node (node (lf 46731190542357) (lf 8855392013067104190508) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126824) (lf 96762392346636) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8255152219) (lf 3547567)) (node (node (lf 1286173) (lf 974860) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 738671709997269012) (lf 12416622761) (lf 12416622761)) (lf 6913024071) (lf 3309885)) (node (node (lf 18144022470681) (lf 2023504) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 738678307067035680) (lf 12953575599) (lf 12953575599)) (lf 7584194641) (lf 3219847))) (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222821) (lf 74772965277704) (lf 101716705222821) (lf 101716705222821)) (node (lf 5839167571) (lf 96762392526896) (lf 5839167571) (lf 5839167571)) (lf 115457138711704186634747998)) (node (node (lf 10671562903) (lf 8486403092794760036404) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 7248510988) (lf 483379) (lf 483379)) (lf 53332690001951) (lf 3293455)) (node (node (lf 33537050976269) (lf 12013649934) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004373065261234) (lf 81369229738004) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 7584129097) (lf 3342667)) (node (node (lf 123705863954589) (lf 12013371462) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 87967104892960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 679987) (lf 1080969471201927232))) (node (node (node (lf 900812294652502148) (lf 6862999529118679597084) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 792714901499052044) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916693) (lf 103361341521980) (lf 14295916693) (lf 14295916693)) (lf 70927023808609)) (node (node (lf 10330428896601853558792) (lf 8855473093253559795784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857885867424759972) (lf 103363622961166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690051153) (lf 3490079)) (node (node (lf 52229017165847) (lf 98416223682580) (lf 52229017165847) (lf 52229017165847)) (node (lf 95509714830349899919622172) (lf 720660610022637594) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 68726792478821) (lf 3342685)) (node (node (lf 88255274378863047984037892) (lf 130849870561360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7121298999747529801888) (lf 11006738468) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8121131061) (lf 102265050841116)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 6051198663690790535176) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 103365904662576) (lf 44535120453641) (lf 44535120453641)) (lf 2039929)) (node (node (lf 1812111379) (lf 8855473075661373751336) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 90165322481676) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239449) (lf 1071978764487606352) (lf 15101239449) (lf 15101239449)) (lf 141304224751857)) (node (node (lf 1269787) (lf 135798813491208) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 693635713723482132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504007331) (lf 3391797)) (node (node (lf 87421577519247) (lf 90167940005924) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298010295745849426076) (lf 84669643669530) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1144046262788341934) (lf 3309935))) (node (node (node (lf 1220741) (lf 139650862661696) (lf 1220741) (lf 1220741)) (node (lf 2751782921) (lf 738665111853760520) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 15972810822) (lf 7449731143) (lf 7449731143)) (lf 68727732019293)) (node (node (lf 83418980840616371454885892) (lf 9371954890327439704108) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 103360267517964) (lf 132503030849709) (lf 132503030849709)) (lf 53332555816989) (lf 3227913)) (node (node (lf 51129505521691) (lf 12013060108) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 9932767252) (lf 12953526425) (lf 12953526425)) (lf 1108016365720846502) (lf 3440961)) (node (node (lf 53328528793625) (lf 2023532) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 10738073632) (lf 17114325179) (lf 17114325179)) (lf 62129722499121) (lf 3408255))) (node (node (node (lf 11208351879) (lf 8855139800492854706200) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 1152996279988043784) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6107586579) (lf 1071953475719970864) (lf 6107586579) (lf 6107586579)) (lf 141304358985919)) (node (node (lf 14429642899) (lf 8486403099391829803072) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 81373390077966) (lf 1532083) (lf 1532083)) (lf 69825364418591) (lf 3227925)) (node (node (lf 88521223397525) (lf 78073312182286) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026797) (lf 81370035126292) (lf 35738222026797) (lf 35738222026797)) (lf 8121098313) (lf 3293521)) (node (node (lf 1008911880453079196) (lf 140749501890630) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744817) (lf 1153009474127659040) (lf 141300197744817) (lf 141300197744817)) (lf 2007219) (lf 94568200896536))) (node (node (node (lf 1206980094170578948) (lf 8265042150715703230492) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11812577444) (lf 81370034634764) (lf 11812577444) (lf 11812577444)) (node (lf 1761367) (lf 130849266335814) (lf 1761367) (lf 1761367)) (lf 70927023611969)) (node (node (lf 84122774184073) (lf 9150621013826612281444) (lf 84122774184073) (lf 84122774184073)) (node (lf 466967) (lf 9530343438) (lf 466967) (lf 466967)) (lf 53332689952801) (lf 3326241)) (node (node (lf 17044242358287) (lf 846775146571595802) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 738675006653104154) (lf 103916399665325) (lf 103916399665325)) (lf 13429788193594314407980) (lf 3440993)) (node (node (lf 99517413499043) (lf 140746079264848) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 792723700545093668) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16980582645) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 138548935098396) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 74771488407560) (lf 125906229469349) (lf 125906229469349)) (node (lf 1876169) (lf 999889283538534436) (lf 1876169) (lf 1876169)) (lf 16443547829)) (node (node (lf 9961593097067773902854) (lf 9150666010240467468316) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189316623) (lf 84667764260876) (lf 26941189316623) (lf 26941189316623)) (node (lf 14967038163) (lf 122053039210566) (lf 14967038163) (lf 14967038163)) (lf 70926621089889)) (node (node (lf 88520954912905) (lf 1112467182413004808) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515687) (lf 999877188910628878) (lf 1515687) (lf 1515687)) (lf 70925010214945) (lf 3309861)) (node (node (lf 86441664369572614550798358) (lf 98416626204698) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138605) (lf 10335420442) (lf 106115557138605) (lf 106115557138605)) (lf 62129856929839) (lf 3309929))) (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 8781316786604770230280) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 140749300564016) (lf 745551) (lf 745551)) (lf 8523849851)) (node (node (lf 10403094675) (lf 7084387488397454164012) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410574) (lf 655372) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1008923978503880856) (lf 1153043558988234844) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9482770506747171569856)) (node (node (lf 102815008792731) (lf 1112519958971924488) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 720657310414012436) (lf 8120639541) (lf 8120639541)) (lf 7852630117) (lf 3473719)) (node (node (lf 122606218043535) (lf 12617932860) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 1071941381092147226) (lf 8523358271) (lf 8523358271)) (lf 62129856946257) (lf 3539315))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 9127559176) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 15972810832) (lf 62128917192783) (lf 62128917192783)) (lf 68726792364093)) (node (node (lf 7822230220957683957892) (lf 9298239971626505338924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 130849266253836) (lf 132504104607917) (lf 132504104607917)) (lf 12839366271999406669852) (lf 3260685)) (node (node (lf 51131384569883) (lf 12013371404) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638710399003) (lf 140747421515796) (lf 34638710399003) (lf 34638710399003)) (lf 6913040457) (lf 3227975)) (node (node (lf 53330676293657) (lf 103362079539260) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 846764697050382368) (lf 35738356162593) (lf 35738356162593)) (lf 141303419363505) (lf 10469212171))) (node (node (node (lf 9740205152083657170950) (lf 8855193845887406506012) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828759099802157192) (lf 738668406630367244) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 117661972979858) (lf 96764271755312) (lf 117661972979858) (lf 117661972979858)) (lf 140203773386943)) (node (node (lf 1253401) (lf 9372062987713613070400) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 693632413309550606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699579551) (lf 3424537)) (node (node (lf 103364831715482) (lf 81368558493716) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738221977645) (lf 81371108966420) (lf 35738221977645) (lf 35738221977645)) (lf 13282196226605658701864) (lf 3408215)) (node (node (lf 10699552943005363372067) (lf 122057803939920) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557105825) (lf 9445732852826087604256) (lf 106115557105825) (lf 106115557105825)) (lf 1859795) (lf 131951596797976)))) (node (node (node (node (lf 286727) (lf 131951999451166) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 5460875831733246869512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56629748359175) (lf 90167201890340) (lf 56629748359175) (lf 56629748359175)) (lf 1040503)) (node (node (lf 95668115988614) (lf 9298023796645367906344) (lf 95668115988614) (lf 95668115988614)) (node (lf 11142328850567662002214) (lf 846764694902669324) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15101255893) (lf 140746079174726) (lf 15101255893) (lf 15101255893)) (lf 116061638510497148122693696)) (node (node (lf 10268876937) (lf 12013600776) (lf 10268876937) (lf 10268876937)) (node (lf 1466535) (lf 78071500242958) (lf 1466535) (lf 1466535)) (lf 141302345490593) (lf 3457327)) (node (node (lf 105014166282395) (lf 12013797408) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 792718202181648410) (lf 103915996946589) (lf 103915996946589)) (lf 110621361578709332567638062) (lf 3195245))) (node (node (node (lf 1409392645) (lf 131953475846196) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 693629115579973640) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 122058407919676) (lf 876635) (lf 876635)) (lf 8523833403)) (node (node (lf 14161240211) (lf 9298023798844391161900) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 15972810764) (lf 35737416622121) (lf 35737416622121)) (lf 1117015867118911640) (lf 3162371)) (node (node (lf 102265185861787) (lf 98417296834572) (lf 102265185861787) (lf 102265185861787)) (node (lf 3825541145) (lf 738671707447132180) (lf 3825541145) (lf 3825541145)) (lf 16443547813) (lf 3522875)) (node (node (lf 8191210140627843072142) (lf 655411) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 90170691190816) (lf 4228243487) (lf 4228243487)) (lf 7584210993) (lf 3424633))) (node (node (node (lf 4764852231) (lf 139653010145376) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 846751501434454024) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271052884099144) (lf 14899052638) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 140754468946108)) (node (node (lf 5838675991) (lf 8486403089496225153070) (lf 5838675991) (lf 5838675991)) (node (lf 1080969475564880040) (lf 7248412684) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1826911) (lf 3211535)) (node (node (lf 33537319477261) (lf 806229005224329230) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 792714905525813268) (lf 105016045559963) (lf 105016045559963)) (lf 7584145449) (lf 3195211)) (node (node (lf 10625756967207516225560) (lf 16576544838) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567457) (lf 999887084515278880) (lf 70922862567457) (lf 70922862567457)) (lf 17181843632) (lf 16643981379))) (node (node (node (lf 900812293645844612) (lf 7084324429206577840156) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 693635708220506124) (lf 33538393350157) (lf 33538393350157)) (node (lf 1531287650685304852) (lf 103361341341756) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2105473)) (node (node (lf 18143619751945) (lf 8486529204579442917448) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447573) (lf 738668408912248846) (lf 103916265447573) (lf 103916265447573)) (lf 1144037465621446814) (lf 3195163)) (node (node (lf 18144022454287) (lf 81371847065620) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311901) (lf 6051252716781923729434) (lf 68723839311901) (lf 68723839311901)) (lf 7315742819) (lf 3195229)) (node (node (lf 1351717) (lf 16576774224) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 11006427172) (lf 141300197695665) (lf 141300197695665)) (lf 8389599349) (lf 94568469331996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952670539816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 639585920051429384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 999889284478255140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2089207)) (node (node (lf 95668115988614) (lf 8855337967672552390696) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015240155279) (lf 87968178241548) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101255833) (lf 130849266434128) (lf 15101255833) (lf 15101255833)) (lf 141304358969569)) (node (node (lf 12416458905) (lf 74772159815688) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 78072574083086) (lf 1368215) (lf 1368215)) (lf 106993846205060452603936802) (lf 3309873)) (node (node (lf 105014166282383) (lf 12013830180) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697964) (lf 84667764621338) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 139654084813030) (lf 3342701))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 90169080578056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 753734) (lf 7449747535) (lf 7449747535)) (lf 17114816699)) (node (node (lf 46732801155093) (lf 8855401020266358947884) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 999895880608120844) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6241869851) (lf 3383707)) (node (node (lf 18143888236565) (lf 2023436) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 96766955749396) (lf 12416622745) (lf 12416622745)) (lf 7449927751) (lf 3350935)) (node (node (lf 35736342749213) (lf 1466460) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 96767761055776) (lf 12953575583) (lf 12953575583)) (lf 7584194609) (lf 3416479))) (node (node (node (lf 10134560903) (lf 139654083887216) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 999873890375745544) (lf 97318121808009) (lf 97318121808009)) (node (lf 5704933395) (lf 96763197833264) (lf 5704933395) (lf 5704933395)) (lf 115457138711704186634747966)) (node (node (lf 10268893319) (lf 8855337974269622157364) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 122053039210508) (lf 417827) (lf 417827)) (lf 69825364451415) (lf 3326223)) (node (node (lf 51129237020685) (lf 98415820718094) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 81370035044372) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7584129065) (lf 3178833)) (node (node (lf 123705863938201) (lf 7986839622) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241696) (lf 999887084515360800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 111830139851395718072385586) (lf 1080990361923141643))) (node (node (node (lf 106507) (lf 7084360458003596869660) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 846758097832804364) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007253) (lf 6174670918) (lf 2007253) (lf 2007253)) (lf 70927023808577)) (node (node (lf 10330428900450345598984) (lf 9150666034429723279432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002857885867424759956) (lf 9530032142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 70925010329693) (lf 3178785)) (node (node (lf 34636831121423) (lf 135799619026964) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714816837451367415836) (lf 90170288537626) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 68726792478765) (lf 3162463)) (node (node (lf 88255274414894044227608580) (lf 135805658841168) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595545760) (lf 130852890460196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8389566549) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 81372987424776) (lf 6912548903) (lf 6912548903)) (node (lf 4899528713) (lf 11811733552) (lf 4899528713) (lf 4899528713)) (lf 8658034745)) (node (node (lf 5570207763) (lf 6862999537914772619308) (lf 5570207763) (lf 5570207763)) (node (lf 131404458745999) (lf 90166127788044) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295834777) (lf 130849266565200) (lf 14295834777) (lf 14295834777)) (lf 141304224751841)) (node (node (lf 85232590831888008332066826) (lf 98415418245128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 6051252713483388846100) (lf 1515577) (lf 1515577)) (lf 126459139874978) (lf 3424565)) (node (node (lf 122606218076311) (lf 98417297195044) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808193998979228) (lf 1071941381092065306) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 139654017630382) (lf 3482023))) (node (node (node (lf 1351813) (lf 123158724870216) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 96766150443016) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302181903) (lf 17180917830) (lf 5302181903) (lf 5302181903)) (lf 70926889492573)) (node (node (lf 6641530511650192507012) (lf 8855464070661142249516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 5369282572) (lf 106114751783081) (lf 106114751783081)) (lf 68725718605909) (lf 3326217)) (node (node (lf 15944730714125) (lf 7986528268) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 9932865556) (lf 12416524441) (lf 12416524441)) (lf 135255434215590) (lf 3522881)) (node (node (lf 53330676293663) (lf 15973376110) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 10738171936) (lf 12819226783) (lf 12819226783)) (lf 8657969233) (lf 3441023))) (node (node (node (lf 1122313) (lf 8855211858086892765208) (lf 1122313) (lf 1122313)) (node (lf 828759099802173604) (lf 74772965359624) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 102157552558725185994768402) (lf 96763197915184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141304358887647)) (node (node (lf 10671546503) (lf 8855337980866691924032) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 666610814874189838) (lf 1466531) (lf 1466531)) (lf 105785658228184424664186958) (lf 3326229)) (node (node (lf 103914654638235) (lf 98415820898318) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026781) (lf 999880487445594132) (lf 35738222026781) (lf 35738222026781)) (lf 8121098281) (lf 3342673)) (node (node (lf 1008911880453079192) (lf 140754065293382) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 999887084515459104) (lf 141300197744801) (lf 141300197744801)) (lf 2023603) (lf 102264782405656))) (node (node (node (lf 1206988890263601156) (lf 8855337961075482624028) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12617908397) (lf 81371108376588) (lf 12617908397) (lf 12617908397)) (node (lf 52232641470535) (lf 140746078945350) (lf 52232641470535) (lf 52232641470535)) (lf 70926889590897)) (node (node (lf 10268893333) (lf 9150666049822886068324) (lf 10268893333) (lf 10268893333)) (node (lf 516119) (lf 792711604440793102) (lf 516119) (lf 516119)) (lf 70925010329633) (lf 3359011)) (node (node (lf 34636696870927) (lf 98416626024474) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665309) (lf 738675007458410522) (lf 103916399665309) (lf 103916399665309)) (lf 13429788191944845590572) (lf 3514795)) (node (node (lf 125905692565667) (lf 140754065293392) (lf 125905692565667) (lf 125905692565667)) (node (lf 581699) (lf 792723701618835492) (lf 581699) (lf 581699)) (lf 16712114405) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 139648446742556) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 74772159496200) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369674953) (lf 90167201808420) (lf 15369674953) (lf 15369674953)) (lf 16443416757)) (node (node (lf 9961593105863866925062) (lf 8486276985408123666472) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026184060943) (lf 84669643309068) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134423) (lf 1071978764487606342) (lf 14430134423) (lf 14430134423)) (lf 70926621089857)) (node (node (lf 101715631349909) (lf 806225706286743560) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 78072573902862) (lf 1515671) (lf 1515671)) (lf 12987084341976450596896) (lf 3359023)) (node (node (lf 86441664369572064459407374) (lf 98416626335770) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139101174472885) (lf 10335518746) (lf 139101174472885) (lf 139101174472885)) (lf 62129856897071) (lf 3391851))) (node (node (node (lf 872488965) (lf 138550008840236) (lf 872488965) (lf 872488965)) (node (lf 11745435815) (lf 84671522357256) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 12617039932) (lf 876623) (lf 876623)) (lf 8389615707)) (node (node (lf 14161191059) (lf 8486340038001930223660) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 753676) (lf 1450033) (lf 1450033)) (node (lf 1117015867253227672) (lf 130849266565212) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9482770506746634698944)) (node (node (lf 102815008776339) (lf 98415820259340) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 720657311487754260) (lf 4362543145) (lf 4362543145)) (lf 7315693605) (lf 3359035)) (node (node (lf 122608365592719) (lf 573491) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 1153006175592775706) (lf 4228341807) (lf 4228341807)) (lf 62129856946225) (lf 3252619))) (node (node (node (lf 4764803079) (lf 131956428636256) (lf 4764803079) (lf 4764803079)) (node (lf 3825606697) (lf 9127690248) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192777) (lf 17180917840) (lf 62128917192777) (lf 62128917192777)) (lf 141304224768189)) (node (node (lf 7822230220957885309060) (lf 9372026947921477763116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 140746078863372) (lf 864788446912544936) (lf 864788446912544936)) (lf 12839492374438441861148) (lf 3293453)) (node (node (lf 18143888187405) (lf 16576774156) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091634) (lf 792714902975676436) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 6913040425) (lf 3293511)) (node (node (lf 10625612834976808796184) (lf 5369282611) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222010417) (lf 846764698124124192) (lf 35738222010417) (lf 35738222010417)) (lf 17181843694) (lf 10469531676))) (node (node (node (lf 9740205152083657170948) (lf 9150341751067296202780) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 9529573388) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 999895881548021808) (lf 1744981) (lf 1744981)) (lf 9445881521099734106302)) (node (node (lf 18143619768341) (lf 8486466154184659615816) (lf 18143619768341) (lf 18143619768341)) (node (lf 93091568025198314593337364) (lf 87970459942926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 139653010940118) (lf 3473689)) (node (node (lf 103364630364308) (lf 98416223371284) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738221977629) (lf 999880488385232916) (lf 35738221977629) (lf 35738221977629)) (lf 13282160192310947151912) (lf 3424599)) (node (node (lf 11208532131) (lf 135804584968272) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728433) (lf 1153009474127888416) (lf 141300197728433) (lf 141300197728433)) (lf 1859763) (lf 136349643374616)))) (node (node (node (node (lf 548871) (lf 94569274638376) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 5682236760618164142088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768226848834) (lf 1071946878650286116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 974951)) (node (node (lf 10604372102) (lf 8265042157312772997160) (lf 10604372102) (lf 10604372102)) (node (lf 11142328850567594819598) (lf 87965628104716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711868629) (lf 1153052355081388102) (lf 16711868629) (lf 16711868629)) (lf 116061638501487749844697152)) (node (node (lf 12416393365) (lf 16577003528) (lf 12416393365) (lf 12416393365)) (node (lf 1466519) (lf 78072573984782) (lf 1466519) (lf 1466519)) (lf 17248821409) (lf 3506479)) (node (node (lf 122606352326811) (lf 98417028759584) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971885) (lf 792718202986954778) (lf 139100905971885) (lf 139100905971885)) (lf 140203907735783) (lf 3244397))) (node (node (node (lf 2483134469) (lf 136351522422836) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 8781343808202534502408) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519692063621130) (lf 12617351228) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8255266875)) (node (node (lf 7748434236364146507923) (lf 8486403088396713525292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 17180917772) (lf 62126769446953) (lf 62126769446953)) (lf 6376104027) (lf 3195139)) (node (node (lf 102265051635858) (lf 417804) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120639513) (lf 738671708118220820) (lf 8120639513) (lf 8120639513)) (lf 134155788370084) (lf 3178813)) (node (node (lf 8191210140077751713934) (lf 1466448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 738678305187987488) (lf 8523341871) (lf 8523341871)) (lf 62129856716849) (lf 3449251))) (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (node (lf 92919941079177) (lf 846751502910849032) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 15972810860) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140754468896956)) (node (node (lf 5838725143) (lf 8855446057362144362542) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 130849266335756) (lf 1466419) (lf 1466419)) (lf 53332690034775) (lf 3244303)) (node (node (lf 51129505521677) (lf 806232303759261710) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001528627387) (lf 846758098504220692) (lf 138001528627387) (lf 138001528627387)) (lf 8121016393) (lf 3244363)) (node (node (lf 10625756967207516209176) (lf 12013240390) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35737953509409) (lf 87968178552864) (lf 35737953509409) (lf 35737953509409)) (lf 1007733) (lf 1080947480969371672))) (node (node (node (lf 7379454317793297612932) (lf 8855211860285916020764) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 720657306387382284) (lf 59927477755949) (lf 59927477755949)) (node (lf 1745107) (lf 1071960072789737532) (lf 1745107) (lf 1745107)) (lf 70927023841401)) (node (node (lf 10330320810210796666888) (lf 8855464086054305038408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101716973625493) (lf 738668409583337486) (lf 101716973625493) (lf 101716973625493)) (lf 139652943757470) (lf 3277083)) (node (node (lf 52229017165851) (lf 135799618797588) (lf 52229017165851) (lf 52229017165851)) (node (lf 33538661785629) (lf 87971265249306) (lf 33538661785629) (lf 33538661785629)) (lf 8255283307) (lf 3277149)) (node (node (lf 55528088969251) (lf 130849266335795) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197695649) (lf 11006509092) (lf 141300197695649) (lf 141300197695649)) (lf 8121131109) (lf 95667980976156)))) (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 8781289765007005958152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1071946878650515492) (lf 1646665) (lf 1646665)) (lf 2023655)) (node (node (lf 1204243) (lf 8486529186987256873000) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 11006148620) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868569) (lf 140746079043664) (lf 16711868569) (lf 16711868569)) (lf 141304358904033)) (node (node (lf 12416393353) (lf 98415418146824) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 84672327663636) (lf 2023591) (lf 2023591)) (lf 15504023779) (lf 3326257)) (node (node (lf 122606352326799) (lf 90164651515940) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697948) (lf 84668569927706) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 131957436235950) (lf 3162479))) (node (node (node (lf 1122437) (lf 136352327729216) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 6493992579054663139336) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 14898937926) (lf 5436465167) (lf 5436465167)) (lf 139654890217658)) (node (node (lf 83417800140907063963435012) (lf 8855446056262632734764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678120) (lf 96764271394828) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 6376087579) (lf 3178761)) (node (node (lf 18143888236557) (lf 135801497583628) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 103364025614356) (lf 16711622837) (lf 16711622837)) (lf 6912794663) (lf 3375425)) (node (node (lf 53328528793629) (lf 2023516) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 103364830920736) (lf 12819325103) (lf 12819325103)) (lf 70926084186193) (lf 3359103))) (node (node (node (lf 11208302727) (lf 138555109113976) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 74774039019528) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107619411) (lf 999895880608301104) (lf 6107619411) (lf 6107619411)) (lf 115457138711704186634616894)) (node (node (lf 14429659287) (lf 8486403096093294919738) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 140746079174668) (lf 417811) (lf 417811)) (lf 52232909938719) (lf 3391763)) (node (node (lf 51131384569877) (lf 78070694699022) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 81371108786196) (lf 1548349) (lf 1548349)) (lf 8121000009) (lf 3211601)) (node (node (lf 864779649745649816) (lf 16576774214) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268019740704) (lf 87968178634784) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2023669) (lf 85772107743256))) (node (node (node (lf 122891) (lf 7084387479601361141788) (lf 122891) (lf 122891)) (node (lf 59927477723149) (lf 81368558239756) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745045) (lf 122052099571782) (lf 1745045) (lf 1745045)) (lf 70927023743073)) (node (node (lf 10330428900450345582600) (lf 9372063005305799114848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9002839869819446395028) (lf 9530114062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690051105) (lf 3211553)) (node (node (lf 52229017165839) (lf 806234503587856410) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899516968988) (lf 6493992588950267789338) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13429788193594314408036) (lf 3318163)) (node (node (lf 95119098552483) (lf 140746078945331) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933595480224) (lf 792723699068698660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8389566517) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 666607516339306504) (lf 3154436131) (lf 3154436131)) (node (lf 5436416009) (lf 11811815472) (lf 5436416009) (lf 5436416009)) (lf 13872528070710259515448)) (node (node (lf 1812127763) (lf 7084360466799689891884) (lf 1812127763) (lf 1812127763)) (node (lf 855780697969049742) (lf 11811553292) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711950537) (lf 140746079174736) (lf 16711950537) (lf 16711950537)) (lf 141304224686305)) (node (node (lf 85232590957989897477251082) (lf 999897532694511624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 87970862596116) (lf 4362543157) (lf 4362543157)) (lf 1876069) (lf 3359031)) (node (node (lf 105014032031887) (lf 98417297293348) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 84668570009626) (lf 4362592315) (lf 4362592315)) (lf 1974385) (lf 3359091))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 103363220307976) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 753744) (lf 7449862223) (lf 7449862223)) (lf 70926889492541)) (node (node (lf 7822122132367603810436) (lf 8855473077860397006892) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 6174588940) (lf 132503030849705) (lf 132503030849705)) (lf 68725987057749) (lf 3178765)) (node (node (lf 51129237069845) (lf 7986610188) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 122055723565076) (lf 16711622825) (lf 16711622825)) (lf 135255904018598) (lf 3547567)) (node (node (lf 35736342732825) (lf 16577839214) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 10738303008) (lf 17114325167) (lf 17114325167)) (lf 8657969201) (lf 3473791))) (node (node (node (lf 9740061028098481635332) (lf 8855220865286147522584) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 792726454291169416) (lf 999873890375827464) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 999895880608383024) (lf 14430150867) (lf 14430150867)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 8855446067257749012544) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 666610815545278478) (lf 1466515) (lf 1466515)) (lf 105784551419033653416149022) (lf 3227927)) (node (node (lf 103914386186389) (lf 98415821029390) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504365) (lf 81371108868116) (lf 33539064504365) (lf 33539064504365)) (lf 7583899689) (lf 3342675)) (node (node (lf 1008911880453062808) (lf 6174670899) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171377) (lf 87968178733088) (lf 106115557171377) (lf 106115557171377)) (lf 2056419) (lf 105563317338136))) (node (node (node (lf 1206988891270258698) (lf 9150485866255372320796) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12617883812) (lf 10334978060) (lf 12617883812) (lf 12617883812)) (node (lf 52232641372183) (lf 7248511046) (lf 52232641372183) (lf 52232641372183)) (lf 70926889590849)) (node (node (lf 88520954929289) (lf 9150666050922397696102) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123072213014) (lf 792711605111881742) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313297) (lf 3457315)) (node (node (lf 52228882915343) (lf 84667764465690) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 738675008532152346) (lf 139100906021045) (lf 139100906021045)) (lf 13429788193594314358828) (lf 3539297)) (node (node (lf 125906229436579) (lf 16576774236) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 846766896073637924) (lf 680003) (lf 680003)) (lf 16712114357) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p20565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcee19d83f298d713d426342ef85de030a5e6c3dd03b92f0e21484251a35296e23384c88d931cd43644345868a10dc57a4a578852357a1a2ca5708660d140cb8c36868b295c0b58d6d0866109c1a28c6b18da2f0c0d0857b17222ae42148425026e34621a2cd6d08660d145e68d5707921e343d98713056a0a0c52d8a55169f014c0484a5b868a10cc5e68d57079235b46aa434594b60d1237cc7990df10d166b68a5702d606845dc83c9169e04e41a24b4f884e2e6c514857b00a61e3404887b305062ba638982b4868b109c1a2857b18710d161e48435086e10a4212878b0f1a1e443d887b30f321bac37b87130e62047c08e81c7056a0ae41bb83450136027c10d8321051e03cc372870a94b72ee41e48d6d084e2ba42bd8c7f1ace296c389876d8f661db2574c7910f321dbc52d8c3494b3005c00f8d6294af10dc21a8d6d0866109c52b8a5916122c1c5828b0b160219742bd8b030f221e643b78a5b169e2ba25e5c23700d1296e2128d6a94b310d46b68a570866109c52c8c6b18e231b46ad857b0f2231a43cc876f14b62f0c5a7c50d09d5296e2128501098e04cc09d814b17220fb45a74a59886a35b452b8433179635846b78a5514b2296c6b8c50d1a9d35be6b68c391aca2a8a5e5cd6d179535ae2808d6a9aab1e343d987131acd2f3e28484ea97972f2c1e48d550f661c4c6ae4bcb8852109c5e78bca9adb309c1378c389ad705442634d69883e11426b3c2490571295e2138a57086e10a46b38a69160234fc5814d67884e295c2148d671ac228145268d3f14a5359e2138a570af61e443cc87310f1a1ecc38982a71aca2ae41e582b9056a08dc11e82831532025400e8017003e358c0998abf028a04ac5414d65804e323a52bc437160e31b41e58c6d054e2b0c6aa87b30e260ad415c8283046e025400b801f00a6295c013823d00fa301c36387770e66358c0ac8c7e9ac70ddc170827d041935566aa8d6180a6023a6afc14d00fd357615a82830125356e638865d18dd355e2138c8518d609bc2bd4d558d821e34213857b14ae2b0c6a4c02700f9323e2138d4a97a3186430a84ee93bb186430a84e68a770c342f3853a93b7095c03744459a9210c42198445086a10a421384f11aae355427f8501191a323c4ee8c8913b62f440cb8ac709d613a469f8665091231c4047805b063604541f081dc9ab3009c0314d579a9210c421b8b0b09fe2c0a6a4cd571a912f3e5e78d3f151d355e2188435086e35542808c3b09e219742758af5032e2ee26aac4311869354e09b8d3301363452377c7990ddd35462e285989a9f19742754d4d806e01ba324c6470c9217aa671c23f19c534663c587930f621ddc37586c71a31352e69d807c9a9310c42198c369a8f04246a2c477017d350e13c82c69a7f191469f4d4188ee029401d80be9a7f09dc0ac857b196a01fa3b8cd2f0ee10f761ee83ef063534f616f82dd004534ee65a857a99c3009c1248ce09a7303940e2806f046e0ae269bc6ab0b221a9269ac7770e2934ce03a802d028e01ea0c8c191032a0c6a698c02d010232d42bc4d2f8eee1e4a696c03d081119a630a86689a5702940114d29806e108c20446a38d46126435347538ea610ba693c07d1a4b112c691c6c90e6a1d72690c0630d771e9c35d4d1f8f661e321a4c2d306911ede3dc87b69a3b12dc0bf811c9a37026c08e4d1980f6000c08e4d178e821e2a68ac11d1a2732e435f46cf8e8a1e9c3674d118eea1ec43aa4d0f821a01aa38ec7af0e39343637087278f721c9a1c3c22b0a790bce300833905b20e1c10282f29a17044c0354d0982260762678c613067e33c2683c3bf0b2d188e309833f0c453416309862299cf0614378c2ff19ce1bc2173c2d105cd340e3da876299ef185c67b4d018e761eb63d787ac99ff2eb45df827515151c6e38d87aa8e7b072436087b30ded1ace359873c99e733cc07a46e58f5e1b9267ec6130bfe0cdc3114cfb8f6a1b8a3cfc6e101e11ad635a879f0ba933e638d86e299ef145c29e4cf58e721c6e3da871a99870c8416882450476330c174471f8d6a1c7c17f4cc181e20bfc66086e099e71b943d7873a99e317ec3114cef8c0a0bda676c2db0c2a18d42f54ceb85b20bca17bc2d905ed2fa6086806e8f0b2fa46118275153d193e13b8c1a868f18a4152c2d3068d0a8e1518311054908d60f382348c9b193c2ec864c8bbf177c297473787420fee1eb82ff19821cda1fbc617045e146c29d430387f60c0c1fb43ed814a04aa1edc3ed07b60c6a358c6b10f0933a63858ce78f5e1c8a3dfc7bf0e1b1e743864cad85be03646564265845614fa12fc25f060a0992672c2310a2e14ea671c02f04d2338603e8cdf8566337636087b30e25333e20e8cce99b7131c66cc6c519af1e643b741f38a4e09140f94cd5820a02f2382c7770e09334e14380868e0700bc381807c99a319142be407d80ea01f2667c04700c5021e03b8086999b01b40358ccb867a0972664c5d50eca331e3da87a08e831ec43a04cc58b4e15e2661c2ff0e3233063dc871e997f013404348af8a6a22ba65ec6bf0d971ec43654cbb81fe0c6a65cc7b10dd532de37687b30d9932d63c987770d8d1c0e0f986c30f4e1c0a659c5270af10bf617d82fd07a932c61cf82d306b60d1a657c453090132b630b822b0635081e0fc8207004523d62a0854511e9) (ReplayFast.packedGroup 6 0x1ee614c80928f6b010404347b3814a02fa0f2c1e505fd1ec627587af8c6a0eec1a947a7850e32fa3d2c17f0eea1e8e00580848f3b008405e458d8ad60a1c2c6479984fa1fb210fc25104b20c6a10cc21f04320aca3cbc0791aa51e2603a8d308f0f00b468a478388622b2a3c0c43114d51df62188a588eef09bc3cc477580f23472240c6110901187e3088cae8c17182c30f44838c22120a32bc60d0cad194e30686528cab183432a441587fa10521a5c2d30695048603c8120823f01e408f440f87fa103a209c3fd08251cfe2a188f4823b01e408e408980ee0222172c2d105c90ba616882e8810b01dc042441187fa104203dc07500f501fe03a807e810301d40404735906610c4455472d8e7e1cb2374c73f0dd11c963d787248dbf1ebc36f46dd8e6a1b7236ac7350da914563d985148e431ecc39040158f660052380c7b30e0107963ce81e48e931e743a4475f8f6a1df2391c7b50e4502863da80a08e531ed439446af8f721aba383c7b90e0d1d463bb87c28e671ddc39940d18f4e03423a7c7a70f051d163d387448dfb1ec437e46ad8f621ab23a6c7b10f2d1d2e3d887748bab1e942ea47258f4617522b8c7890ae11c8e3c385708a2b1e0428a445d8ebe1172217c74f085d1c863a6842e8dff1d4421746fd8e9610ba17fc72505fd1b7e39182fe8daf1c8417f41e58dfe0792357c6fd03c9034636f80d081431b5c05040158d5e0052356c6ad002932fe21e8077197d0e1e30b83868cd7185c67242658c2e09921aac2db06a9199e30a866a8bbb185433340af85be02ba17ac2d905e914f630b853c8a73185c29c453f8c2e14fa0f5c2dd03d5122e30c848a8a77177429d4d1580ea04f404d8d15010133ee12c8251031a062418d4ce9852208d266ec29106351e6e3bb879a998f0a642cb4ae9820a2ba2638c3eb17d701545f54acb80ea2b2a5f5c05706352ba657480be9787147c2bf45638a6a158a5b8c2ff0e461ebc385828c95d300740344acb804e2b2a35ec7350d792b2e52c87570d8201ea535c4190899296620d844c80e709d45f5407180e2005c0394a578c8a131a4fbc0471ab124fe28486a8842f0bfc2ea8cc70e41083e10b801b041d22b602d829b012120ee0cd831a906731c421c843b193504e6419814d027120ce548814116e11e862da8c9e8ddb1ecc376476f83421dba3ccc27115411e4e35c86c18f661b023c8c20304bd1e3601387928edf04ac398c01d011d1c5e322857a8e2b009c124807d19ba0ae2389c3bf05411bde029803300d110a632f829d0b310fce41d88330ce620da1a2c503098d027e1a2843118520d1421e8431013e2bda190c11303b9027e04f8345087210c4190819718810c861a28431064204cc1f98ac9028a055c54283ed14f10fce099814102a6056437b43cb8e6a1c5a190cd61068a10c4214842707960d1419084310f420a9c21483f3159a01fc36387770e2a1ccc15a82b9050608dc11e8095181a005c00f88ad1ac50fce1a2832108621e8415384270e260fca1d3c017074d1c4e218876e87e735942bd878d0f221ecc3cc87130e620ad415c8283046e08f404a8a5915350c866b08345086210a421383210797281c52e8d3f14c10c861a28431087210a42138321068a0fcc21887a1079622b4621809f068a10c46b28cfb15a122b62188429127e19144568acc927f10c42148ac9115b009c03f86c10f661ae43c947a184de310a1f9c43b086210a421383f319391e4e1248cce813f0d14218809f18511df63d085d48edf191461f46f7973e0fb45ad46eb803e08421d3c01f0419027e1a28439086210a4213809f064332445658d3f1931027e1a2843d086210a4213809f14d62c3469f8b0e813f0d14218843d074e0f2421d8321068a10c421e83a713ee0f2421d8427084a09bc04f816b034205943be86450af61e2c3c687910f261ec43d987990eee1bac37b87310ede1b1c52d8bc28efb278c4ef8ac91abe2e7a04fc34508620e9c13783c9054e09f404f850906061934456863f0c8a325a379c77d0de5027e218843b074e24fc6a7809e93ef05340a88ac8927f10a421383f3992a34fc56743a78852109c5eb8bd31a7e2a4209cc13915090c864f489eb159a09b452b86c70eee1c5415a8283012605ac0d08d5f1745027e1e4843b087a10c4213826f07e605ac0d089f70c7e15ec3c5878d0f221e4c3d887b30f321ddc37587130e621b1c52b82b9056a24fc5428139043610ec21e8429084a0dcc1bb82d306420e9c08e809f19d127de56889fb13ee357c5d343f384de0f24153843b0862109c04984eb05060fcc31f857b0f1a1ecc57443f386060fcc6504d5f82720f24214842504da295c36386bf0d821ddc3d887b30e2a1bac37b82b50572047408f81c704360e9c04f832d19d30bfc674828e978710a42128a57150a04e45e1811d06ee071c53c809705c203940604d5b8a3e15e21a2c345184d34663b687568db31e343d98756868b34641a240678f661b62032c067000201926abc6c50df2073a6aac0bb0db71e9c36d47678f5e1d9a68dc22705410d4e16d83529a3330e43228c34979f19745e746fb8e6a1bea67dc1971ae1321e24786a498e322ac63d843f18ed22ae21a8433190d1d8e67d876287e7164413e88aa868b309c1a283f28ccb19942754c6d8cba16621f9c429084e31e455e8d3f18e9)) (q (ReplayFast.packedGroup 6 0x11c2094ea984e201f2647c271191d366e0a78d9a9b07131c6c187729d4f02b42324e659cca0202752cd1300f53a8e0a78d019cca01fa670c5c119c10bee1918d0081ef033c30f40ef81ee0bec0774ea1864a182a74ac0271d293a7e016807b1a463a1a74ec7a50d7d3a6e0d081309d3301046cc4e9782821e9274ac041086e045608a80609d2704342564d25808a1c7a468c0210036030a452cd2500f5227e2de8450913b005c6e4486d8e360ba2435c021042521a621e8e58888f10dc225436f82fe1f0a1b5c5f10c150d9e40f844710350d8e1b5836f06c623421b0c36706ba21a41ac886c86bb0d9c1ae8361113d09ce13b82728ddf026c01686ef02410d9e435889d06ce2292748c26d0c9e308a139c27317e53a3e21b80869d1b010402389548f4b32e436584410f493a2e360875708991cde06d80228ddf1bbc3628080855b0ab410d87369d1310dc2264e8788621132742c43715f93a0e30b86150b293a0602080629cff050403f4e7d883e010471d40bd807202f23baccb70ee939ee5f5806e9cf317043c04e778032005c0714e7588ce39ba739c56b086a1bf2738c5bb089d35ee0208d7b0d7d39be2288579082e147c2044d518cba3542736c2710b4e15ea735c16b09d139a60a184b50239399e0aa8e4d1ccb33642624e63895e10cc3904e61809a104a72fc13704e201fa727c6c10d96393c03d4e5d80ae0a7a665c06b00da089c6654e5b80d601b41138dd89a7734ec0404e59809a104272bc18f09d135f625a8d7c9cab143c1f481de9ca7348c2274e5185da02f2727c00101093936016815500f5392e02384109c93089c12e4e4781ea141c374c6e90efd391606581bb01e9390e00b801f0429390614e81950125380e01785271c0538fe31286549a230e8c1ea4d01816a03c226ec4330892344426e432b8cfe0cac3058d0107a938f62dd877c9c7710dc2268e13010d31ae2578c6a9c7300bc13a807c9c6f109c2bc4e35886a16ac2264e338a4e1c0a217c3fd085d38c67098cbe9c5f13cc2244e2d8cba166a6a3c0a51a8d38ae0238caf0b5638a23a3c5670d621d1a714c7450ef9389e0a78e0b1c1d1bc637883ec9c4b065c0ee4e2380b20f6a6dac31f042d354e0148db488f311e46a94e219c3e348c7074e1f804e38760a7807a822b1af42254101822a040418d4e1b9af61ada70cc143096a131270bc15b031e0fb270ac197011d384e36a875c9c231bf43aa4e0f8a02112a706c5b31c1910be657856b085d38360158db90f021af635e875c9c0f197427647838862381c3c14e05808e36660138d989c03167c3c04da78862009c7008da71c091d163a287589c17348c03d4e05808e1ae43a18e049c1322ac02d8df69c0f011c03d86bf0d861d0435d8e05882615344fb4e038af232d403e4e01804e1e046ffcd2300f937f625a87209bf7065c3dc4df9832e13aa6fbc7b9053206441f58253058d276e016807c8e231b2c388410b8216276a6fac6cb1bc937ce00e806e9be306841f64def81ca030a6f6c477018537ae11b82c89bd306940474de7803a030a37fcd2f0dfd3796026843d010910be3a2842e99a7110c6694de38c7a140c2654635862a0a822eec09b1b9d0eee31a83bb0bb91bc61dc812e8dbb1b743a941878de2061a6f0c6b70e8232ba6efcd851b821b543b94ddd845e146c0f54ddb82d60fb2662c56b1989376608b810306351806300852e887f10fc37e4cdd811e33740484dd788ca17aa6eac29b053a0c6a6e9c1a5034e0c6a66ec3bd19b9361627b8d849ba30a0c04841ff83fe008a6e7c16f096e04726ccc1471b3236d2177c10f05dd373602c805b063520ee0cf883a9b971ebc277447388e611726bcc4b502da35e408e4dc9803e084a6e3c10f01fa0c6a6e2c70d05191b4637c86d097d300cc5f44dc1888237026e1c09b017137060bb80849b7f12142324dbd809a10f40b681371b77021465e807a9b7309146674db7808201826dac0ed00c136ce27a84c29b6309a403e4daf82fe1e1a6d6c1971ac136ae45681911ac136a621d8535081d369e360807c9b4b026c09e87749b47104c14185310b2d351601d8d449b2311046c84da180420842063c4130d9e32fa060c0c7003203026cfcd490f2635626cec11503bd1ce60c587389b2f365c3c64d939b2601ea6cdc78d1b331e4c03d4d978f2635226cac03b1a8d364e36186bb00c136460bf80849b1f108c0354d8d8d7e0202657c43b195d362e04780590635362623784750bd5361e25a81209b0b12bc2624cbb822232ea6c1c6c900f5360635f807a9aff1d0c360807a89cf19742734d7d813604fc08e40dd81b203740114d7b8d9602126bcc6ef0da202126bbc63d0b7215fa6bac01d00d5180e301852e9ae718f42dc857a9adf044c0384d6d8a1e076a6b5c14300fd359e1f881dc9acb154c2aa80628e73056c1f647298e521ce26b1c59d09da14c423d84149abf12d408f4d5388e617aa6a7c3f10b8a0b323e0c72d0f8134c60aa802d010134762bd87b3885a131a23ec15b0f651176295852d0bd50276234847d013a117268ac5fd0a2e14ba07fc0ff043d004e65c84b5023a004c37e4ce5896a026c0904caf8a6a104a638c03504aa01a2565c5d514d71cb41524a5987b231c247ac02700f522ae14c8090906712dc3c347c380820212083c2711a9103e607c81070635) (q (ReplayFast.packedGroup 6 0x1aa27c9c4371e850e7613c839c9f2315ac2d2857a8af315ac2d285789a27056468944bd897a1bf27c7c16b03b13e360a783458c7a0d126f7cdcf02de37ba7c5c60d0c1e162205ec2f101793e2669188f49b57169421a8f428bbb13dc2ee406980a601a46d54f8790662e927c2c3e902ba07627b1c0a31ec53e0e0aa863d1a750bbe01c82ee9bc309246f04ea5826e3a946e74f8183d2008a703c5091c0d3dfe175831a9b9f04dc6e74e77891239da66fccdf1d5137fe6ff8e869efb09a46034f7b84d22fca7bcc0351a152f362878bcc9eef186430a84ec9eeb09bc322857e9ee7058417880c09ee319140a284c69c5f10cc7174069806a04440344f6f8db215fa7b6c61309553dae2b5843e9ed315ac21d86fc9ecf15ac21d87208d1f16e4281868e9ecb0a0c2cd4f63814a06aa347c3d10c7a1a3a28ec1e90a393c6e03c8f1a9ec315ac2bd4d1d84de19140a88d1c9ebf09244074def8392025c6f74f5d8d6a1ea27adc6510b393d661c682129e3712d47394635862618d249fc0a90045073616c82dd042505e632e893e81f716ac78d40e785e2030a068c03301f6028c05f40b3878a05e40e580b30399026612b824f0635013e04c804f01ce11fc0684f5782be04ba7a6c0d30635038e07d80a301c5036606c8f4c8e371c6c31443b7876e0a8238bc26f0e2d1cc60d087310261131625a84c49eab34bc6bb44c5827613127a9c29d034e02527a8c3d109fa072a7a7c079096a3b9c7398754817b02940af80bc9e9b0ee409381aa9e97140c1e681ca8417014c01a8d3c83ff082c0ff4da1803236827a4c2d905ba08527a3c14d02b22f4a6f4c1691e66059266ec0591bd10e76178816107ca0e725e2c05b19b92c9614a809296432c940ac815516412c965e2815316493d1614a819501191bde08286f69e8737fc22640fd80b2069424480a301fa038a5f2c4f309fe2f926c2c14f1b093d0621a85ab08913cfe25a84af1741047e25b816f023d2ec616f82db025d2db65d8814316d9329627d850519493cf60d0808e80d3095c0344ddb82be376a79dc0a502be00e417880c49d8313ec7604f3999ae31aa79bce5300f53cd60cb80929e6702940984f318c0a33aa6c5c1911b15374601f8dd08593186406f831a84c30b24165833904c13cbe78687549d7b0bc41074d799a463b9a689c2771d790ab619382ac99e704ec6bc401380f2004a0dcc1b919e50d8e0a18d1286bb0d8c1ae4daf896e36ba377c13d0ddd1e0e01387829c57107c7154e0384ea380a04ec3fd013916362d3858c9a7f01d469f437584ee0dd276cc5c11db1198628686609cff09dc73f4e9186ae3a42796c2710c9d01ce13b80729b4f10746d34515867e3922200c4010a291abe16a86ae81430b5c0504ec980663b22730c43d1cc13cae0c78d7099cb04fc6724e51834e0efc04a44df895e137a087c10f1ca13ca61f081de9b0f00cc082847c85a70b5c1698d869a0f341c2ca4ecf80723b3a78cc4371e3135566aa86c29e4f1404262437585a60b440ac864506e93c96218841b1d5532ee0ae834d031a04a207fccbb00d603fc0364cbb80ae015465d821f00e13c8e0c7815d02553c8627b8f1f895e399a638c10518e13c767738d231dd9342e0298d0a95d300cc5744f1b8a6a213a78cc5b308990eae1d584e09e2f0a0c3da4f15886613cc2254f0788663c1a789c0411b81177625784c6826b04d42ee4dc3826a370a735ce6b0ef93c463b68d1f098a10b42bc4f0f886a16942264deb850637aa3c6c0270f1a1e4c7544f0d87fa12bc21c86fc9e1710742174f09848a107c0158eda9e0f13ec22546d582ee110427b84af0da93c1621b8e0e9e071104042443f895e10fa780c419195d3bfe20e8cae9dfb15ac2d085789df716cc3c047c180a622aa316c26901010eae1d5862d054a1f0432a4ef9891213a2197c32f06d5344606f81ae99e7032c1948cf31a213a8613a8bee8c5317cc75043498c520d2267ac3b706a90f561728cf507a93b1e21b8d7b9af623d2195c5ed0655344e25a8ec71a2601fa025c04900961b7a77bc3b507e93bd619b85ff19d5368e21e8da29cb70ef472d411d80060472687c0331a1d1986330819909d53bce2fe86228dab1b5426f4ef184560972777c7811cb21d52776c14f00fd38c671887809dd70acc19382b49b6300bc6d84ed9886e01041248ed88bef0b9c2fc85f7099134960218d2486df11041b747118e220aca774c41f08993b9e280844e80c7011c20d80630ef93b960b58eae821700d40854ee3809a32ba68ccd19098d384670884489dc301240b880849dbf04340384e1b9c36018276ec0e503b11bae00b86ea9b7300ac6dc477988763aaa29cc5170a711b563bc86d501093b6e21b8041089a018e35e80629db3107c76bc44d0d7a356276ac41b0efa1af44fb4de1808e10746f08cce9da7337c03f4ed18d823932767c2f104193b360af8df09d9705841f4839c9d93028c07d80c29d8f050c08e4cd999b201fa762ce531c993b0e2798ec18866113a222c44d088a114275fc03708113af6322856b1a750e2e1c5864c9d7705d43e14eb9886a16942274eb78b82114272cc43d1cb13ad621a844c9d671ef432b4da3809a1b2c3a08da3010d3ac61e482b89d5f12d409d811c9d5b054427b84af14ad39ae36c85789cb31d04365804d1cb2021423d8e6a9d57) (ReplayFast.packedGroup 6 0x6dc4a586c10eae261420c8f04836f10dc16d82df176204cc03f86bf0d961f4404241b3928224ac13381b31372099c13a890d125226520d9c437004e106c0d98943089606dc47a494192f225044958bb10266243416d82df0fa23b1a4a0c92b12821afc4a58bb1026601ec03f802f04ce24a44cc494b930e38e44bb892904f2099c4bd814d00fd2506365843705b60b7c4a2808502d625024a2c03f1fd52506098897c9257259c4958945086e25044a586cb12e1259e21b89451282259c21b89718eaa16cc77349678d9632e43d1492b82d60b6c16f81311255252e6f2893a929337d435f4943804e10dc35f86c30d821b2c35d87571bd524a612a8fde85bb26344d18a8f05ba107c51482dd958e0b741858301061e00ec69e803f0ef20c347f0477980760b6416f802708ee030c06280e50266364a16ec2dd05be39cc3bc893b12ce34cc0768d990d8600fc35d802300ca00f412289988ef339cc3bc804712e2250c49489491aa60a6435b86bb0e821d644a28f250efa16dc298859f1c5a252a4b8c4311c0a38844b84e738f82240c4838913028e10c44528501123935e6186830b06020c3c7f04b9785b20b7c6f64a8f93461f04547890c958f1f044864a8f934626d45478433061a0c2c180830f1c423f82514c7c114512a3e3e08a4d883e28a620c8912943f107c48148a5805a2292502c0531fd51f460b58130808702fc19a80c4800f3b3c0218ffd0fa22a8c2d284350ad61f045028a53029e34fc7738a4d0eae1d5476686c11452001c03d4a058b4a10d46bc841f089a36ac3ab82770d8231a447a8ecd026e2e5a3e8cffd1d9e1f44551493d88ee3cea3e8c5a50ad61f0403a87d114aa3b043ab86c114a6053c8018e628fa3169421a8d791869132e004800f1ce510fe28f84670811073e05283511ead061e0a884ca808b10fc35f40439d9e1f047fe84350b4a010c50f8a051fee294a021cffd1d9e401c2668ff914ee169421a8abf151e052c77387570eda010c54181631e9e12d43e883450a122b1a021c14b01da169421a8ee70eba1bec0e481cf07461d6435d8939127a020c08d841f1aa6019402280430496061a803cecf1ffa3fe453b8ac10b4a3b043ab87590d7615ac55f841f1aa600240078e629af335e470f4ff98b4a3fe459c4007800e3c6a802c0ad08b9400e003807a9ff310d47fc47618d6a1d842364ffd9d9e30ca7fccd330d821d5c7744ecf8ef23b3c7fc4ffb8d761e72767ce2b1d9d36ae0138daa9d9f1de45dd4c739e361d523bccecf18e610643bc4caf8d9201fa639cecf0f823ff47fd8e350eae1d543608741195e0004639807aa00319041e6868c9ffb3b3c3bc43f784ca14e41fb82109cd715ac2d28e6a9d9f38ac5528ffd187d1e7601382f10072011c4fb8061046e03943ce8ece891b13ac24684ee9fff068404a4ffd9dfe19ec70f4ffb8f82280a274c1a109d13fe63e08a329b7f11740568dbe9fef14047624ff58d7e1d0477fc0471dfd3fce0d08f329fe302947ab4fef896a04ec1a24f0b808e10ec7854fed80563fb27e6c63f1f99168e31e85a28ef31f0452147478a6a168420e82450a4e1d1c3bc4fed84ea2d3e03e89bf8d861aec6dc44cb8c8a132a3e0cb4f1fda1f044df4d0b806e108c6854fed969e26ac7f68b4f0c2e14d420c8423107d3fb64d98b4f80a62d3c7f5c0371a793fa60298d0f8846343a07fc037084603fa5a7cb4f00a60a4414a8fe7806e108c7f34e879d0e1d146574fe79bb201aa7f2c4191d3d159e2b3874f0eb13f8e4ba897306353f8649a893106353f7e01a820c951f2a3c2808abe9f8f053c7e34fb183163ec26b3c1130a1e359a7eec619094d3f6e0a3814f029a2d421a9c131025605741a94fd98ad61e221b3c36710453ea67d48c38994b14046524fd78a0632427eac14f16b53f4e729807c84e701cc1394fd182c20bc41c94c739466053c5224ba990021fd433c880697272e4c0a0815917512e4e5c9814318e53f3e0208d529f9b0f341b94da19e2e3682139c273185d3c5e129824d06351e8e0b687a31d5d2f1e5e3814d02b22f7a5e3cbc7029e31ca243c6cb1e2d119624384649f97050c3d24cc18966131a3dac32d00821ed4042821b19813f263208c6a9983032c1d68cc09f8f04dc5d44fc582862dba5b9cbdf02862dca70dc16d1d5d070608680bc836f06dc0e08e1a9bd73a242cf8e811bd61ed27dfc50f1f0919960bb8de48347068c3324f658a623d92149c2931f7d3f0e0b581289f83057c1f6420d85b20b741064fbf852e0c6a7dec277147d161e65f85871cc13eee0a7814716613ee62128f8c9f6f142427347c380fa1b043ab86bf0d9610dc7cc87c30376111a33dc7410d7d19d613c8ece836710dc3ab87550eb21b0436586bb11ea1f0c0d98db687e719441f986750cf621227dac39104fd3ece0c581309f6305740eb4faf82b205045cf4d6d831605746b64e259e6a0a5428581971eee385402d81011b160fac7124bf584ea2fd26a1c3e51a853eb627c84489e733ce43624fab88821bf27b0c63d1ec13ea613a8bec8037007c00d806a9f4f335c26445a38ad6168c2bb4fa58ad616842bb4e1b8082386a7d1c6150b353e86572813d15bd3e7e21684c29f3b168c2b5863f02a634ea7b0c5a31ec13e6e0a980809f3335243c98db69d7b09e475e4f9784aa35ba7cac6130c2a)))) (q (q (ReplayFast.packedGroup 6 0x1e141358a968fef3f1c5b947f3828e2ef23f8cbf5182d1af621b86bc8e5325ec3c24461849e1ca2057c953015e118425146eb806a1bac0364317862e2f123f7cfd516451cfe02d808e828328b45048141149d1ca60f38210827304e46144605881630ca2abc8e90a9a223a119c2330a79154e2d98fe48a93154c2a4855711f2156c47d45578a9e152c47e454991e223b42a488ee8aa71cfc41f85530aae23fa2aac0271f3115062a085550c0a226c2a288948c0b151c2ac88f28aab150444c88ef0aa223e22a0c5410aaa15342af88ec8aab1504448854b112d15062a085550aa6224a148c2770c8a0d72046c05b05220232114c56b1a7d089611482248bdf05543c145df88321e043a288688b9f044c211807087b318f463543d3809a106478085ab196d0dfe65e8dc086d7153466742f39c3e053c6ab42599bca21a4269844a84a316ac743421f9006087c3fe85ef0c15087e4018251043e200c302836b04b20ccc15f8ceb05e6182a112c22500450bce1ab87ef0b9e17b440282f306fe0e3c3fa87f310521fb41558cb10e520f4a1b5c20504b31fac40185610fee101c1b587f8843f200c400821f0aba1faa10fc21f1005094631487f0843f15246fa87fe83eb11dc74941f1822635bc12c825103e206640c982c91eda087a0f8cd6f02263ddc0ee8a5907b201ac73b821e800b07d400281f08bb317642ef41eb8a3207aa414c39f074220a26fac517070d37ae21b86a71e091ec67998fc10f61377e0c98199013135fe0138d7f1cc135a628085b31ad136962cc8595046214f265bc7451d110dbe6d28cb706dd37260aa88a49b3b19344254115808e0452674c41d1c0919ae14e80948b27257c0a18e9c87f7164c33543278c1e0c9c10e83fa868f0ea41a34b519e0e384c6e047a3829e051c5a843ef8a1e0fba126ce910f4505ce1268ce8809f05cc0274be58a022f926c9c5b31cf90276257809c8b1b110c2c646f1814a1bc2174c5f905d1038e02a80e2931f06cc4c7442f887610ba6c7c6cd0d8236c26bac41f1c41354e1b086c10eae107c78a4d4f88322292673c1a1179d1e0e20d878299c700ec084847708f9031e026865d0b3216541418531018d336e22080770d961bf40078dc0976322b47208d8a87df0fbc6ce416d87fa3da2009c143088605b400986bf1c3a00040018cf2972f340436386c108ce34bc3ab8e6e8f473cb461746a78eae1e8c3aa465f8cbe1a9a074c3ad065a086c0748ce68d7b113435e8db6958f107c78c4a8f915622b471141158862106c08a46ff8ad61bfc6624a299a0e0a7a4e9c3d1186126962b58e6c93430a1c6714993806e363a4c6c63d0c8a30c24c3c2711ef9261600c8d7492f709c47bd497985b20ccc0c841d7820a05840eb497782aa336c69849738d9e21a247bc271183923962d085350ad610ec2c548e39eb20842470c1551a6218f479c47118e22021a15fc2bf1c9121de0bf8d7d196e37923b9cd85029e377c3b980010d92387243ac2991a9d21ce2ce85970cba17323d9cde902591e8e37686cb0f45161e36687430eae161c74443b79e7a0684398805b076e024a344c56b0b4e1c5a33cc1a109d516be28085bb1dce1d5c3b68d1f1a39146e1388eed0d8e1b146978cd71ae610b47c64365996a3bb21b0c14311e90d7e2d78435089d08be117851b0a790d7603f86c70d8a34bc66b87b30af90ba619180b505d10d6e1b0835d06be21cc1ad887486bf0d941af887681ab035434488e10cf223da344c6770d12239206ac6870d0a19c447140d381a6035404744519c2611424b0c0351b9201ba4afc14300f5257620d84311c41254e23180db015d253e0208f02929b00bc7c949419c523c92490c4191331241e2228a4d082e3e5c0d94445920e254c49087570eaa1b2c360843703660b6c16f844512f226544da803d1c9a34f44b1803f02b63f0c04244458d8226e40d98e7f132a26944da84451c9a05844b149219e3226e2483c9b90f8716cc01782751c06109c7a1425b836600ec12d47bd806633523bcc75b1d69111616d82d907ca09e41c9412985b60b7c094425b820a2e5a11ec9db00fe25840998cd4836f0b6c16f818b0253057409441b3861a0c2c180830f03660a9c0db84451326281449087791a7a00f401d89a104b63f8c08c823d12b91de622281b7140a24844c98d79007e274c20d8e050ef225ca222c1b7140a06cc6bc827105b20b7c22287570d8201fc4ed8d4900fa04cc483802508ee0312222c1b30b7611143de841f12251ef60d985bb0f0106de186830b06020c3c7f081b3036e253c4af82710f7a1d5c360807f1cbe04cc5d8894c8f7b06cc0db895f0b76253c3e18954836f10dc4c681b70d7e1b2c4a0804d135106de0d9898d137209c403e8e5f000206dc4bc471d8e3a1ef24b8c435086227624b3c5c119c5250616d82df010a1f444a0495d81da1f624a5c029128b17041248062928302140b6897885bb10b426441b393460b740d9898c92571d5c77d47c388623b9c4ae41b392a610dc49581b302da04dc7638941128a1f0c03d8001000633cc48e494584ce24a44ca82751371250e3ab8e4f0ea9250649581b3026e01fc3e1843702da1afc365894501091f0e0d9816d125604dc35f86cb1bca3b1c48941b39256250402681b31286252c013841b0f85252e0db8908928724ac4a081b3009a) (ReplayFast.packedGroup 6 0x108c6a645799d1601fa2b1cdcd012914f610d866e8463165411885988a77052c0a88a748a5308bc0114523886e1a9c227445b8b7618f427f845a89bf13643948aaa89b31ca43c244b98c323db2144c4ff0bc235da113c227051111fe21b8fd288b7323c21744459ca636c2217cea91a4639c21ebcd8b02023ca21cfc2691e8504f609e8155170d0e5619e833f09550d9e198833904250d66257863d1b650cae218841b1c1d0c7e1d0832a861f10dc0428e131e090b0625782c08617108c0f8c50b03e10c0678b82cc85b315ac16c42fb84e233143c587950d961b2466980011d510bde2798ec484a3106412842e99bca384c77d42df84e22efa0d4c48903510b6e0178b4e85b3168470142cf89fe227a162ce5b011d02a60548da0858301dc7d542bb8fd6200415787f4855b17c4229875e85130ef47a6425b85d233e417d4241806e08946a6423d8bfe0cdc17b40e181c21cda10ec0cd01e5083620f8e3483df02fc06182f102c906be2b584430ea5018e4d18063025304a412d89ae825f119c6944129841a24c43e081ef025e25644b589e1139227940aa8e4d10ee1afc36289810d96335c6f2816b1ace04a44fc8fc9185104be2118f970f8224c44dc8445124209d40d7802b05b60b7c098812f03a6057413f8366835f1f047cb85db0bce14bc186853d00560c2c180830f035e359c6828548841b24c43e081ef0226264c01f84231ade3e5c28589af088a163410686bf043a25ac72689e0843b26e42228e391241083601586cb135e26e422284371242021413a816b06ce0b040ee41ef85b60b7c0d9898f12b225ac4f0802d1c3a1afc36589c91b7a37943e889808193062c3dc40639346018c44b893080c7268c03182990056179c186853d0b2d018e4d18063036627c476789c880c70324498841700ea26e403185b3043a08f40f7820d028625c4120828912263e2477442898ad616cc03a83fd0f0610bc708803f09e6385448f424193b21e0c491423d896a07bc106421d939e24747158a00841b24244be8e2b131107be16d82df1f65018e4f08063109612bc4f240c98a7600ac4dc80c9122e27244f8841d0a6a168447940c9805616cc526884080c7245c4e48f0b13e100ae03189a31af200ac13889b880c7018c4ca802b137209d4498406380c600ac13389291219018e4d7802b04ce0c341858301061e00f410682371fc2167c76a89a8805726e403188630b8e19b4015886703de0aec16182c50a761f0426c81b31e6a2934120823d043a00f40648d3d0a3e00fc2bc8d171e0108f652682410a6a17a4187848b036606c416782db05b208f446d889311ce233446988d704f21844156835908fe30b211ec5db0bce14bc11e82410a6a23b210ec86700561f040f782c50576218c2e381b30bc60c2c79a8667058613642cf84170a1e0874352861b047a15e43c7874f0ac6090649d8dab122508f643f8dab1109087620b84d90b3e18e410e8f9083df00ac03188670f8213640f7890312763bfc3a38743125a347c064851f0af107be431853b10ce00ac3e084d903de08f4489841f1b5508f620c88ae83df218c2e3886703660fc40d8866d0a7600ac3e084d9054e0b6c16c84171b56244c29a88a7114222a41cf8359063e0f5c488873b072a1eb434d86291181018e4e4886700561f0448b84d90ad6167c77f87470e86267468f8d5b019100ae4d7802b047a13644dc856b10ce167c0318a1f03de147c2bc821d9a5e1de20f7c92d019300f443282c31e91018e4dc8445120e2242015c23d09b226e42b588670b3e07b40158891088900ae11e84d90b3e26e41678903124e240449d8e6b00563a343be894100ee0ff4031841b0a52148c3ab821d048207bc71d86bd1a3e3d9c00a828901923e44313845b042d08f64dc84d910ce167c11e84b9124e24ec29384df1a2e15e22c6c41912a912e60178075137215ac03e8d4b0d7e1b043ab8eb9135226d425c816c847b00dc4dc858d00ea241c11e86c70d7e1b0469787571f223ae44cf84b902da26622c6c1b3109a24b226fc04d1e01136643189bc8797009c6f043a589ee137a044c28708861c42025c4350ad61e2c3a68f8b0f2a0f2c36582870b1a334c04482b51dd60e9426584d9009618ac7594625886a15ac7c586cb050e16346698089056a3bac31283a5099613640258eb28f7b0b6416f87bc90cf1724431c9af111e218c6bc886713723bec4d44867937206cc16c82df0eae1b04754807f13b600940998cd512c5218e186830b06020c3c7f089b9135e167c431888f06020c341538263121a107c08380271db21b1c7a188671a5e38da36cc41f0db1225e4d78a4d0889224620f8e031215223e4d1893110c626bc4d4841908892216293892c90ff147c29388651215219e28f852710ca2542431c863135e268c0d985e70bc60c3418585c5053237ec334853d0b39219601e81cc90c728144dc890d12621e344d4484d84aa173a425c2db05be12d474d89808db3009c7a145e18db239c211ec1b305b20b7c71c823c81bf13941e080df0cd21784245466f875a032c38f45619092212c337884c8abb015c036455b8ab6219c43f855f1109156e2ae88630ab621922aec5610aba21f23f9c83f0fe62cf241fc14f02aa2c7a414caa7184209a45f847ff829e3f123fec27118411fe62dc85b718b9118601a84608f0b)) (q (ReplayFast.packedGroup 6 0x38746998e2b07a616043e18db111a6306c5c78b4b0b5e2922192c4191c6a094400087570d821d6435d803f1c560f4c3678325148a257c513818b011d1b3e08989928d5f0a9c0318e248b0f147c694458596fe385c59940ff854e018c07f435d829e19140c3871b06b9160e27f85b708fd12ee20d807508620ff42c386c100f612ec39085850b0632fc3678eaa88b31b2c3da42dd8a1e20f2050c501029e3cda00ac0cd01ca04cc03a80f10dc21b8c3578015012e11640508d4502862cc2033c64505ba34fa018c09b027e00c43b680670dda132405c80bb1afa339419180cb01ea0b8c68683468e2f347c3b686450e2e055c16e48a78862106c01385128f4705846a2477582b23f223b4c269005e170c27f847e8bc711dc6c34087809a1b2c3a0808711ae3792144c4ff1ce21d5c14485e30e37147c3d145678c7a11ec1ac84db08ce1a2c30d84a88a2709c446044519b8213ec22841e58a260792168c7050009045629385011df61d6c3588d350eae1c0468f85b3022a09ac11f8d770296226c4538567057200142b48f110c8618ec2b6860f079e0b442348f5d0c150b9e5b28b6b1e2a3cac5b34115886216ec226875b0d6234d43ab870104d60b9a014c0290a020452386c54d0899187e28081c08be701343ba432595d636e450842e78a4e170411f8eb1000a15a415c85f3064a0b9c1e8871a87470e8c15c41759c1e1d54365830f1c762d4477081750c3e0a34386876891873c5460a45e1818212942f084a890f33cbc78a43038b8a38b20a4c16902920c0c461887891e33b347f981a11b951ebe7998fc10f5d1d862f887ab1a0611b2263c453098e17d43b044e19eb61382461c8c3184a0f3460d48ef885a0d12476c5af11cf052c538412f8a3e04ba2d7c10d014a057c6a243ab885a15ea071c48901c5047e1fe84310a0239c43ab84af0eba1bec3aa874b0dda16bc09d8f1b02de047c7a883aa858b014c16248db8532185a207c60f0c22103a469cca71d9e2c52466c0191be5230e1e489d28da31b44339411581da0452454c1b301fa230a44bc0791bf92216211803711a50c76044855905f507065dc81c1112e22a454582a7119a013420c83d3110a236c2d98efb1c62177c3a387570506088c23d86110a621b045de8e4d0846262c58f874f08ee043418e8d29094a12a42cb852d0d42341246dc88508322f7c46d8e011e2a0b3c5f180c717cd236e2118bdf04aa1d5c3608e4d1dbe2c9a466c7c115cd22a65458419175a1f0c5df488587a62f023cec5b709fe3cda0e0cbb515161e744548a33038216ec16f8431110a00b420c88cc91a711dc0868d2900e2261410280c2919b15e40998b1f1193108c08689851a89070616f889913b601fc5e38b2703821fda454ca8b0f3a22a446985bb05be221401788cd021a2322442c5bb1109235e0b582831ac5234e44c8db1176522a6518802f083222a2461cdd511852336017802d1639232621884190af204cc6a08b6c910b106444248c78d8224aa461c1b31ba6024a460c5bb1e8522ee5f28be0917305ac73448af913201fa454c5c1110922663608898914f16cc65947758eea3642450c2370009227e6398f0e913716cc77d85271edd15c6535857091331d5c73c43698a4e08fc1b448978f3a28ca449c531198d1e765dc879d1c1a224a30bc6171f45224e3ce81ed17722a5467f8da6911f1974447479d97722eb45df841b1df61d6435d8bbd15161e0c6d3813302b2099c5db879d0fe50dae3aa87590e821aec1b58f24912313cc6e4488f808e1b2c3a08e8f1eca3c92443c65d0b29158e6e98562910b0b7c6ff487f82b2295a436c5ab1e11219e0b581a11afa2dba1b4c57f000a0da415c48659d9e2ee2303c6c10eae0832108c211041e07a430385ea90c7029401d802285af0b5416b86ac909705fc22081431b751e5e25a87968fa31d5c6b447a388ce3afa3d0c04d087a33cc0018dbc8f3f0ccc1028f3087470ca41d1879e8f1f107c75b45678a4e159c77d474788621d1c3c045fd8bfa11d475f47858c422faa3bec02d027a02023bccdd90b191d8e21e8ee11bca32fc0ba8b708e9f16cc17485df1c62033c1d68b708e9b053413b807e8c57053c315440d8816103436a47478e8a104a39dcef502c208f239bc6131fb91ca62f986e88e23307c1438af68dd30c944368628858b0b1404841f5884607d233bc02d0ced05ce02d81728d4f04dc6f740c7887a031a342c02d1f05001e0d880068cef09dc7ce467382a23d2a1fac4e30a210ec619883b106f20fd2338c6f30e1d17ee2fd86310c9519be0af83f51dee0ec46f4466782d636ea315c1771b750af619c82bc8a47140429146278b821e82104ce591b0107ee0fd8209004517fe5428a79027e2b222f4c6e901dd14ee6f38be887f310cc7d641498a760fe40a68151029229ea2cac23119ee16522afc4f51b0515462f485ff117619c445c454b8aa222242a588868aa3157c2a888be8bff19dc34288c88bd3230c4638673116d0a5e14b8d508113169c1388089050e000466f437f86fe34ca2f1cd1f0eda13fc31e8f9f1ae5089e19e82268097169c0258f908a772c841fc8a6f02ae2a4a1fcc3f90f4614ec55d43f996422a321dac055127d0ece1da83b301250e8e06583a30e3d0876229821d0ec611b215ec3b3057a0fe22f0c50f19f9176e3508cfc8b1b) (q (ReplayFast.packedGroup 6 0x81c0528a7e8013106427d85b3095e06443b6804f00121d1c2998537019d00263b683fd00120144731856d019d0646306861109b905be12383cf056e0ae41418777012605ac53f88ed0395033e25784fb02963c9c23584690166085a063c223032205bc20d8aab019e06d40e08aa90a16031c55785b71ddd088e0c880cf036a07045338dfb15510646111819114cd088e0b7804708362aac0da80cf054e160421883fd00ee09643b682f90e422a9c499892f064a15b42b784f31e2a2abc3ad87550b6e0d6431e87510d961d0471d89411bca21a4111818309b60a3434582ad0e110c960da80cf0b8a05bc20d8aa71e2a368c3aa419182de106c55580cf054e018c00a81b503821ee4456818b03222abc2db84f907f21d5c3b68935064a09e46fb4325954e29fc1458aa0832322b43dc85c507e2143c7ca887504a6064217cc2f9088e1d5436587411bca135c43442f989a2133c19242ab909a00520b7c0150382033c4268a0281e316f456b40c78b8a031a067c0f102de2a7c20d804d038200542188aab0b7638ec71e8941050a1d6c3aa87590c1e34d436587410d76379472580cf125e0aac4a5824902120a3c032877707450aae4a58a7082df2a7c5538aab01e210640b785bb03820054218844d0eae347c5018a71022611dc1478d291542147c7ba416f883216ec02681b5038210c471d844d05061d5c3ad87550ea21b2c3a08de510d239840b5847b0a62280c089842305f22a840b785cd155e166c27f863d05121944155868c82df143c7038f85155221dc53f40f182de2aac54f841b086238f43aa87411c961d6435d875b1a6a16ec4a081c1002a252c124853700ca039406680f114e20a3e23b8f7281e316ec0da85810eee0acc15c83a1065203c43708707051d05be0b78a6685f3347c38b812f825e3dd216ecdf504661632145c4b51ee106d60da8aac848705741a8812c836b07041e98a671a1638ac5014185807e09420bac01910d505be0e08d0b1405045628485cc81ef13ec3a584b702de1382018c63d0d161a342a181b511de15da00ac031002a2a5a018c0311c1a03da018c03101ef005455540ef8b0214d42e488f304ca2252018c01514060b741b582f9006216cc02684191c7604542938efb0eae0a2c3aa87411cc214dc17483ad051a1c2c3b387ad0bbe033c30880770d961d6c35887010eda10c41fe85010cca05d424085d309621d3c39084c3048618f42ba85690c520012018c5b305ba0dac17c804d083238ec08a85271df61d5c14587550e82398429b82e9075a0a3438786f30e161d9c37285df019e0704089839f090203dc0c284b1006203bc21187e0873f0ba40b58d67022616cc2ef8efb0eb61d443ab876d002a13cc2118567155d0a2e77d87550e821d6c3cd87571a3e16cc20c84310a6a3b8c2b5825104e63e942d188e50b12014431d83af0cae1efc145436b85ba045400a8a9e822b3bec3ad86b11a6a1d5c3808d1f0a4e16cc20c823f04d604541b485690566226c18f82b8864b25cc6f242f9802a280c00a87c114cd0b7600a8aa684e73bec3aa87410eb61e6c2d98419086214d42b582511b52162426a84ca84b310c436687430eae0962125c18b1ac1009614686710309005601282f912ba07043c181430bde009c1398419002a16cc1b585851185005601282f912ba1e0c2f78027008e09cc20c843107fa3ba476a89410eae1d543ac823b049614cc3a086bb1c96005403042c388ee00ec23e402584e628d41398bf3073e0be41928273004a0b743c087570d8239343aa842305861f0420c8b29021a11dc75f807315d616bc2ef8da316ea11ec2e287a109523bcc6b781c0873f0c9413987f10587009421182f904e60c9420c843105860b762de85b30b3e1f042118419182e2bc460c804d018e30542798b5105ba0702161cf1d038235bc40d82c310810be61398bf0804b137c01241218f021d5c37686c1083210c41fe8143096a225c4af800100061d1c73481210a6618bc1d48570804b0be4139841908620e7c51b85c11e8615e478e8025005a04cc0a181c11436351c513439f84e61064218839f17fa16cc7a18579005a05640a18b2b183616bc5bb439f884609cc20c84310b8239e47a185791e3a1d54000802d026607043a08411022611ec59484770bc10be6414832504e6304c51d8273083210c42118bfb0b8239e47a185790eaa000401681330e821d1c59884110a62043423b8d4508f612a406088cd094a14542ed859684e70c94139876308321f0c218839f1b721aec3ac82451daa167c2de8c230d6e1d04755853118923c546638c4d15f6223c6284273886210641cf802f0f860c94391804d04e607045a882f91c4e167c2de8c4b1946031c65442738e46013437184190862115c3e1802f18921b3c00e89b9084607c462689bb09e6212c07f8d27171232ec139476388321f0c62747238e46115e20c84568e4710643e186e30f822bea371c43108320e7c3e18c22873f00bc2e0839e8ba30f0433544578f86291a17cc419009a2d4401787c300ea10c41fe87811c62177c3a387550446184429986cb05ae1d8c77082f9051a1c2c38487670902174422b87230df90c9637184191c6a1d5c3608251000201ec19281c1026e053470e8e2b1f7628ec5ff85af16f91b8e20c8e350eae1b04128800100f60c940e08137029a) (ReplayFast.packedGroup 6 0xc2108c2551a8506d607d818500121f0456d815515f10616063818483671d3436087570d8a335c13b85011c1e105c1ae4185830a005442680fa830b07040c28029001216cc7f2803180523bec3ad87510eae347c3b6804d083216cc3a385311c620a0c2ef847b05d205ac3aa845107a603ec5a18b3f09de3964181865109e22d140188b3c830b03ec3e08029001216cc7f28ada81f7005444280fa829704cc08fc10d084611dc6a280f71a52081446640fb823e00a400480fb005a05540048431083216cc3fe8f4281f703ec59a4149869e18da07dc009005210c407d80291df62cf43aa811f0292052c3658de50226108c0b58009005209c4218814302b20a2459b8b451f7e2c5a0a5c009005210c407d801508463de456d4149823e00240e0814f028e2cf208fc11f005200240a485531695052608f8029118e0024097ce4d16690486138807f0d8a335c3638d2f025e019a08fc0290862002420c80ce81f700b420c8512819f16ec138857880e308d46ec4029801200544dc802901f6095408f8071019e07040c28c70823f03ec3e08029001201a41e9811481f7106401485810b92005401a8009086216ac12880011e86099c07d411595c2055458a40fb87ee03ea038c02900d3002420c82511c6a00047054029801200540148069023e04cc12a89b9019e07040828ae900e2101c75e8114819f06c40a78bc70fee27fc067411f801200a4034811f0556070208fc14f028e2d92034c015110a0054014825500d203be2e781c080d3106401487c100d20134004843116a22d040168d33114a389c35f84f11cb2328a034c00908622c5457085011a9d00a6014800900d203bc08acb930bc62f1a077cc49001200540a781430382041405e8b8880d300a40048b4102aa3122014c02900d2319420c80ef018e2d32077c0090862229472684f109e61afc72c8c6680d301a4063c885002901a60048b41005a226403d40299846313c4dc8009002a00a461780c7185e2f1c0ac8068818f002413688ae8053002400a8419018e04cc077802905e203de23b810d018103be4dc814702aa0704034cb1513fe01a2014c9b916ca2b844ba814f0051031e06380ef168103c60e784791e7503be00a82f106ae26e401a84230b5e11dc0868d2901863b2429588cd05ba03bc2cf8e831a0e0262077c009189204845c440c78012170474f402980d20702004c029001201341288aac80532a9c0638419001201345a884311bd6383c187875502d61d04434847b01de031c20c8009009a2d445548115018e106400484311c1e1d543a08e610a6221a423d86cb197e0a0c026830f02d60c0c27786510c2a198c06384190012013418784311c1e1d543a08e6101e21d6c3a887571a3e1db42808deb01ee005401e80c70a0206c40d98a7d150e2b5c0149001141630bc12a8279023e11bc22e8210823f36fc6944115818e106400484311c1e1d543a08e610a621b2c65f8283009a2d4408a88731569045600480c7083210c470787550e8221a423d8e610eb61d443ab8d1f0eda0134187850116a21704554816b09de194432e8aab01ef00c455740ef955229fc3d784ee819f3af479d81cf08e500260048a6680cb1bb43b688970ade033a004caa7001238ac55680c7001210c420c832b0eaa1d0475585310eae1db4014801500ca29c4077829915522aac23b8ead01ee2a8479d8a7e81df03bc2d985c1156d03be54f80c70012019400a8501065600a43ab8a7108ee347c3b68aab1a3a03bc53f811f155103be79d8aa080cb10c420c80c706561d543a08eab0a62392c3ab802900ca0a6418180ee81e316cc07840ef88f61db40638a7111e229fc5558fef155d033e09d84c5096a0b4c2634065818e0cac3ab86ed005206c400a88ad00ca24dc53988a908ee0bbc00e8097014a023c7728a8080cb017406381b1115a1064218832b0eaa1d04725847b0eb21aec3ab86ed0a0200a40d9801503da1704124894500ca000c07280cf0b9a339c703816b01de3abc23b8a6c81df142439b84a70c42374a067c841108e205424f826306720ccc4288835105a0f4439440099406299c55387c1153e031c0d884190862383c3ad879b00121f0402985c1019e172455580ef14e2052c211887d02c6068404a828311ca2ab2077c7c10b92031c20c84311c1e1d5c3b6850100a60054086842308ee163475f88e9046e081c28480ef014a2b647f78a88819f031c0d885c10862106470787550e821d6c3a887571a3e1db428087c1001200540f680cf1a3a24bc211811514e2052c0da8aaf0d1e0d14259861d029106d62848ce702c621ea0a4c40f1a3e10b425884b502de0524299852108260034200416f8c8614942bb41498b02133435a85d50ebe1c6439687bb05ca0d2c0a4866d0a12197432988ea829306c42e6814910fa23641be88d4822b108c0298be90216093c49a88a8819f170428081b103660454058814b019d04560d880530846251c53e8be90216093c45440cf8f8206c421180cf02c621ec08a887c819f251c21187c100a606c40d08ce7012619ac56b85cd05360f4446e8dd9057a1632004c0091551014612383cf0571002606384191e0e1d5c3ad87590eba34d437d8aab154e280c53387c1153e005406384fb0eda24bc2d9811f02de0144538814b001218ec2ee4051821a014c23b858d1a52))))) (q (q (q (ReplayFast.packedGroup 6 0x44381440197b232547908b60836b050c0da43f984e22a921fbc02106050fce135827115350f4e0048a55083e0f4a090c5bb02b204821e9c00915821f0c602439f873e3102134c269020d0f06138823f1c650ef673a8d008113169c2b5828708860bec04485470b150ebe0048ab087473324241439f801230da1cec4251b050e6e79f84b7173d0df60048a4086d70a8c415435d801230ea1adc2a310e10d667628b2c856f00245fb40d581aa0ada1aac15d02590d4661e8009188d0c5e0cb886682b7056c337430380320c0a186c30d062d08d62188234869f108c2fe434b8b4e18920f7c03903dd090602b8240835f01dc0d74317862a0c5a0a2c34102b20512128c8d1018209440b241ff8956152406d852881f7129476480fb018505160a28a82814f029c23881ff01850d0655c8b91028631a219cc1c117910cce0ba86091f02375a195c50f0cbd088e01a825703f2088c04c4325822612aa187c30f157e29dc09f8a82861f04f459c430388c60bfe070848a852b0a5417f83031fae2f52088c25705d60f84088834085cf0b9c18786810d0e215a187c8370cfa20e2181c4fd09ea2f4a17fc50517ca13e45ee4295852a311a17cc35b18510ba61568bcc85a721443f2882d05a6210a0abc15718510b9e42988510cfe20d2172c2ad19590b4e05a86e88593067c33542bd859234442728230853f08c414f8598856f0fcc42a4195832a30a2156c3c1077a16620abc2ad1592055c53c42ad82b2054c5ad41959f5e065456442ab8cba143435442a98866224214acca511750a3e1cd8399066233ba146c75508b23b6a139cd2306c1086e25a8145043509a6691878e84c70104315425982862e12005c00b1b7509460198d2a846b10cc21b8b0481c7064c071422397d602ac011421b8c82346410bc4ff0b7a1122108c4b5028639920edc02f005a2cba0dac5f30f4a000c6c64195828a2a120b9c02d1f3505065bd8d9118150456013884a81df257c70e8b6e817b33f425440698852165c63680951ec614a2032c26917dd00c66cb8a42805328a42cb4015862233dc6834009801200a46d3801500ca00c4014800904ee30ac3c185b30266045200ac02900ca06540348015001200a40188065017a229c0318e2b1b4e16cc13389410a62312c57c89b702e502f63fe8da680d300a400487f30f0501966248031801200a4013841b086238840e08065006206d41088e4d12be11342258f1509762b1c5b48cab1c2e2eaa018c0bd08620024014841b006205640a18e21038205040348029006204cc05e85b3022902f60048029083601a4018814302aa04cc032807515b62c5c5a1876f0ad621e459f406981de0024034815500ca00a47158b6880cb00a403280bd032b06d410b40bd88620024014841b00ca229c01881590286055471081c1017a050400a8065005200244538031028610c420d8e210382055406380bc82832bcc39c8b80822b0024014802708360054218844d1e861d641338ffa817b2cd456d80c9162d0196014841b0862002471081c1002a00c40ac80bd001200a420d843100ca06d4108844b09fe009c4af8e4d1c4207041738b1a80cb0194077c029083610c40048e21038200540348159017b031c6174069806200a2032c0650052106c21880091c420704018811502aa050c3dc818b1635019601480090bde00240148027128a2d32014c41901de3bec077801500ca002401487570eaa1b043658de502d602f410d8a4500d23f0451387a10382031e084828e817b3934522406581de3bec07780bd0052002400a83fd0eae1b040a08065120a285450b8e4d0ad6169444f8a0d1a7e283c0788a1280cb031c0a087550e821d5c36080ef0052002403280699f7a08d403f406580ca02f41f2801504f21b040048e4d01de00a40348161073a3f44319819506aa243c0784195852a065416581db0d3e171a034c02907fa289444f827300d2286451181330edd019636080091c9a10c420780ef017a00a400a83fd03823b3c2808e27124a289400080f10822104c517853300c905060148a11017a1d5c0778223002a1b0415380630052002412c81c10f7209440c58267028201fa12cc74d147d088e0148a45002a02f413c82a700c600a4128822303810946456890f1bed088e3ab86c10012393421887550e82103c07780bd005200541fe85011c4e000450e890f0822104c078853300ca289a078c0a5054e018c01e827905e203c47c0852b1c8502f605e86c10eae3bec05e86c10eae00a473c8a4a817b00a4004843101de02f411a82228283289c0a18140846b28fc0ac8a448447033c327807e817b03bc0148009002a088c11a89db043609440e08259142a050c05e4259805207040048a450e72050c51342518052002400a8137127a289a11ac029001209c451e422381de00a40048431019e28f210dc0291439085e1088ac682e705cc6fb41b58012011c20d8431036908460048d49004e011c20d807508620ff43aa87590d961d0416b86bb197e37942078d5900c20aa410d80cb075a0cb417f8e2b1b8906d635f86c30d821d0435d87571d561c346ac4185846e350a07dc463091503be0148a46817b289c08480bc818f00a452240318f060022014c0c70052061407d801504aa00247ed80ee805306d40c280fb0052002400a85b31c620a0c10881c1028e) (ReplayFast.packedGroup 6 0x311c32e829f055a13aa043c43d010d064e0c9850b13ba0af41ee862105550946019850b0226108c23b81f5081209441a788871a09095e2f4850684a300cc19b833f0a75093e017862c828b13cc0a28f368483252403f423d98c208ce0048c58805300a4115cc1f0447002460e42159aca15f20ebc3e903ae062c37b805302c222b413d825d01220bb476583930c8e33d2102c009086631545a384f30b663b12101c16104030414287842308ee35141fb84a483ff09d4203836283ef168468941eb883a392a0f4c79b0111078e13889da83c33a5c35f8e7e835b002457a40d187da1bc406881ac836b002461a414b8c9a214a06ec4ad0956117c17f40a388820372014c0a3005205260048c3881bb009c13140a3805202cc06e80290b760e7c21982710012028c0e084fb1e3a1114601410b9b621b1c3828d2f04e216ec11f89670a4e0da415c857f063e1592051c029001209c406e80a30b760e7c21981c109f63b0478e842f0eae00b4360807f02962d5207dc009157d03761cf80290146037405940f580122ce206ec00904e216ec2198d0b01ba1114738842f0eae1d54000802d0d821b2c03f813301ea2bb45968d9108ee361c5bc40f58012047c59c40dd801213cc61a40b380122a8a051c02901460e7a053c1611b29028e2dd84330012028c5298abf04e21b62051c00909e62a8c1348a4080df097c4074029988601bc0148a4280df2a943c68c32805316d4014404f82b2336443f4031831a0d341aa402987f2108c05380b300620e7c027846708ee028c2378475006e00a47a486eb117a095c03781e90a3a085417f82f501ba0c92037c0fb116100a621180a7016600c41cf804f08ce11dc051846f08ea00dc01485e703d2147417f832504fa044c05184b901ba01bc4b0805700aa33f41758385071e14fc195831a81bb2cec30d81ed0226028c25c862304ca08ac12b80f501ba2a9207ac11300aa0ba45f540dd805a0fa411b83570a6206c4011809705ca276c68486c70d8604cc69a86b10db60acc15c8565017602e41d083290a4a0f52014c0a7016600c41cf804f04fa108c08980dd0a82108c08980dd1a16119c23b80a3097211bc23a80370402093c0fb802905fe0c9431183e9135e095c11b847716760d5c237847508ce00dc02e8d890c921a8c32d8ced01322fac1cb83b5004604cc04b8aa5005a276c36386c31a6a1b6c15982b901721c440dc8f8681bb08cc1c38d4c814f0fe40188113016614ac16e8423009e11bc01b80a7116222fc2a581f905fe181445a40a7806202cc027839f022600dc211852b05ba342c23b820300de015c05340b3873e00c4027846708ee028c2378113084600dc1f980b304f622f445880dd0ab2151444480f5117d03ee2ac854511120e1c45f40f5872a3bc206ec48f091601540ff40b387e6013c01886030a2e14641cf846708ee028c2378113084600dc02e81b105fe0c9411e827b116a22c442e88a3117e0334191840b01ea10843a486e6814713c42878ad10822325a027c031073e013c4428d87084600dc0898d0b07e6028c28781f5094a03ec1fb873b017d028e5688c7d192e2c4c0da8ba6809f34a421180310226342c1cf804f0a560b7405184a507ee09041fc80a78a3e00a459d8c3f154a055422540a38a1e311a027cd290a3e108c01b803102260e7c1f9804f01461294256834f0a5e179428c82fe814713c42878ad11822325c5b1823f095e276c73386c7016a0b42027c03102261f92018c39f009e028c23384770062281c5488abd14f216d420e80ed108212743f2403184e200c419c805118e9028e0518a0715222af456485b5083a13dc4218841108e124c250849f108a1f94428845301da1d8419740a38b6a00c4138882314a20ce463a8249004e053c27b84af102a360c423825f0f22080432181ed1a5a128424f82d2806309c401840458ad60112027c04f08ce0e7c1fc8c3f154a2eec028c4af029e13dc680404f884600dc1cf8d29009e014400a8e830146165c72e8d3d00da332c1278fe6814733dc6fa855c80d301341bf40518a3e108c2da85390e6a21043e587c9109e0144442806880a30fcc22384af0dfe2f6463d840d1621013e21180371a520e7c5028053009e14b429580a300d200547418595187e01442cb829b1bb201bc12b820703f2088c18185eb09521964682405199ee14a46fa83fb062a0c1404981ab00a202b42f5865915a22f6c682814f0ab501a628f853900d1028e5f4810d0216093c103820503f2029c18180a301f6094425485110c261a7434a85eb02920c6a034c5b500d231141fc856b08921064662406995922f4c5ad8c9504e2051c7ec404f80a6281421180371a52176402780151d06165433480b30126165c1178cf70a52345406e8305060603640d584a300a21a6413d81e100d233ba0f0c39305f102ce029829b1bb207ac03780230a2a0c0c25440518a520fec0918092809f014c694851f0a72343c22384af0b6a0fcc2148acf17b2303c63d89ef13e62d842008eed09ee0f044bb846b08d21b1c36186c503c2078c31d875f1a6a013c37c805101661b5a214c3f30ad6331421484198f1610640aa87ee88973114224c56b198a1e2c3ca8caf0831111e6048ac905b23252214c3f30ad633143c587950d9210640ed808088332af429a87d51e19104678f8b62880f)) (q (ReplayFast.packedGroup 6 0x108c25c8bcf0332377c04e406580ca310405e8f2b161a2d6c09e817a817b019457b8f2b02f606bc126400580ce006c02585cd0b3e001405e8af7187e2e1443b8b3a817b006c025802b0a1e027e0ae83e9006e044c21184b91a1206240c68099013b39ec3108110800b13341ab806501aa0e6c0028b0f161a255c4ad8fa115de2b9456f8527049e1bbc41987890d8e1b241d4862f054a15b4697809d0e5615fc3218724800b13341cd81db00ca10e403a83fd009a02f436386bf0d9234bc69a87050d961bf416b809f1b22379465f823f173e2e8c4c18b190306060414282b9013a149c2b6856f0afe00143218db481ab143c0ae83e91a1205ac05e86bf0d96379457b40678036012c2e683e9020a058403380d5188214340ec816b023e038c5878b0d15de2b94293823f03fd038e032817b1bca363c12340dd820a108c23b81f50f46233469486211a2a0afc2ce40d583d23102033c01b02c2012c2e684cd040101560ac826d00fe1b1c3628d2f19ae015202bcd3f085a013a02ac1591eea10fc033401b80961734015801a806713cc7628b568037108c089850f097200dc367801b0066015c02a83dd179a077c0b3818f031a1e1406e40c188623a1204fc09f15dd02f60ed8db100f630240aa8b2e809702f411e80d50096030405e85c31a1600245618b0718fe10dc27f8ec5110a2d5a06ac04b018202f4685800915862c1c603876918fd030662180bd818202f40258d0b01aa00242db8ab118aa2bf427f84371d8a22145a340d5983e0306060804b01aa18f40da40d58b9e030402585b90cda214c67885b910a6002406a82711545035600484231a16044c06a850b046a0a2461a40c1809602f42118885187e0fe455280c11675035633684ad08ea192c31885510716035205ec0e3017a0adc07180bd075e342c02580e3017a09d4017800915fa160c62a40e3983e02f605e804b1a16108c07180f514ca2a7421b84d9051103d6135804b01c6108c68580bd01f60024144843714d1038e2118d0b017a012c13880e30012300c57684370511038e017845b036903062dc80bb1a62119c3638ebf1a5e147c6bb40bd817a30fa05fc423022600dc23b816101ee34a405f82e10a3e228446640bd809619b42dc83f30c7a03d431e83f30b7219b405e80c1165e2a6c4ed80bb0d0a076c0aa86c7085a34bc1148d82818304842938d770f2a1b240f18aa4817b108c089803708ee058405f80c101c60fdc05e412194f236c42938f550d8d03d6140864d118902ee0aa863d1a621a14362842d1f4d027e0a0804d1801022632681cf0c95012e025822302a5012e0a9814902a602cc0a9804b005200242dd8dad00ba044c044895516162c0c56e81211c9a2c0404f86bf03d20fa45848cb915c63c6c6be87cf03721f4a044c009187a002461a843704e200242dd805d024203d401681551c9a3b1436386bf0d861b146978d350f3632e436d8cd7045202e40448f2b12fa027a044c009032607a40448b9c817312d404d8d7d19ca132405c80bb068e0c8c39586e51c8908a623384bf178634a20c9c271001231bc4e1834b1349027e2858dad0cba3cac27582310cc2064c273404b82a6012c04f80cf8012315204fc1530052012c61280cf0012316428685b3013d033e02581530466012c01480cf02a500ce0828033084611dc0fa88c9110a261439d80c2819f306c00482511562316c2d982288097054c014804b019e0584071c50b03ea33f407b40cf8012033c63f800904ae2afa067c00902c21ef4071850d0b76027a005c14306c6000c005409f82c2031c23b827b09b222cc43784c1116d012e0148153013e30c402580091905012e0048c8d001209bc090804a813f054c0148009013e09644dc80cf15a5096604f815300122afc04f8153001200a412bcdad04a211dc581829f1901027e0a980090052027c4dc80e395860024067c50d020a00cc6d682510846038c0fa89d7160e322c2e086210cc2268473d8099180d027e0a980090052027c55c800904de012e3228dad04a224e4534804b1589027e0a98009005204842dd8e171b5a09441a08b01013e31bc18e80ce849b2e8c09f8b5e848f30240a18b7a83d314340c781131f0906be1388f2b04b205ee120816b1ae1054e0bd8c5d02f6097c014850b022636b426681b100ba2b240a983570546311c62283e90499054e64980291b5a30a464a850b022613340d88b0d04da054c099807f03d21b1a0a9c2870b4e06bc0a9835a835f169c02e8257035e1e9c63a41af850e169c13686cd0da6347c69a89a506da0ad20bdc25f0052142c0898dad099a06c402e82a3188e05ec6308ab318c61c440d7835707d2168412341af985205640d7417b805236b4623825f0a16044c26681b100ba05ec1ab83e905463114126c711048e169c6214247919e232c42f850706521dfc72386b305f905ee12f8029154a30a46d6824d02b205ec0b98263188906be6318c61185206bc5a4802d03ed06be7968c5307fa36b457f8e17171a12d465781ae82f709b46d6826504da36b426681b113de32744f98c7b16222d8470b807f04d22e9436386bf02fa05ec25a8d350d96013c65f8507050a1dec36f85b5078e091c15c429f8b0e0bea12bc88104ae216a134cc7b04822c42132c07f04c71afc36586c71a5e1a2458787a718f1097e014850b1b5a) (q (ReplayFast.packedGroup 6 0x245a9411f80122942088c0091801042e0048abc820b002463a40fb8012314a07cc009139903de0048c7c81eb002452e40e38012298a06ec009123103560048c0a819f00245fc40c18012304205fc009147102f60048bae816700245f740a98012302204fc009165d02160048a9a80e70024607405780122aca012caa50013002461c80250166015c00281c100e602fc0da407380e6015c0598009004a00140e085b311ee02a2039c0cf00af052401287c1035a16cc02b80b3086e002403981c1036a02f47fb852316722e0c4d580f080e702cc00485b3004a04a44268fa9036a01cc20b809f005e11fc27981f1186d01ce00485b3129a2fb202bc5b3001206d40598025010a01cc12a8c270166009413b80570b9e187a039c07304fe208c2e2864d131a209a056c34f0c4502160048c35001202b401280850f8200140e08c5b19162b1405fc5bb04e202a2056c009010a2a8c2d58435004a1f0400281c11e3a23dc61c4085836a002461d8009187202140e08025000a21342d2856b00122a8c7018bec810b002461d8009010a14040568c59160e0d7c3ab87550d821b2c66980011c3a2b0a056c0850b4a10d400480b311ee3c72042c08500122c246458ac50012009421b81b318de16cc0a784370012140422785231d8a250c5ce8ddb16b102162d58009015a2bd421a85010012009429180b31d8a30e44d58b83167206cc04240ad886a140422787570d82002405e80ad153102f67d48f1c815b30e471c8aa281533bb436087570a02113c2128427004a00dc776814f172d0096012837c814317240144025804a002405080b31db22bd2050c0250292092420f80b304e233846e88d9e80df0a9c26f827b049201ba04fc00917d9019e13b817280cb0f0c76e4033800e2ab2012c1b504460df4012806300660192025c3e503163ec404681011e8a007465d4033809600cc7678e2508362aa4279806680972a8c019c033000e070471280090096027c2798c36813f169400484351d8a2ce439c8b82806710d40198d75038100ce019820d0eae1b0447a8159185d00ce019804b013d00ce1f28fb1021200ca032c0b30292169421a8027014205240e08009004e01940548b0105b208345768757018e1b047268adc81530704004802700ca16942b5843510da02a405680c7083e083476d86bd0eae1d6c3aa86c10f361b2c7268f8b12ca1ed2056c009138a270c06040a98012265c4cd80c0806700240198b56809709cc10640258166009405481c100960522054c35d00c602a405687b9031605ac455801d1bf639044568a7f155216cc20f84f31c5e1d5c3b686ed051635f4550893514e203e43d140ad8f72062c45580591bf639040568ac3150e251c56a84310836382478b84f304f221d4617821b15ad02b620f87b9031605ac455801d1bf63904456829915862a1c4a38ad508622ec408084f307d602b456b85c50a1e18841f782cb1f6a1aaa056c21704361d5c61786ed0f4635f453e40a98f72062c4558059007e37ec7208299015202b405e85c510ea185c78b40bd8012009c20f85b3017a322405f8b98817b002401384331dae06140a240ad80123ea46a486c10eae107c78a83d2815300243dc818b1bf632146a98b9a804b06b41ae80b3004a02f2042c0f1184d009601280270012010420f8085190a13cc42582a91d2a2e6c5ab80e5058502160048437036227444ea8085191a3cac5cd83610d7e121c6a84085883e009c21b84ff0b7a0b3c74a8dc90519009600481b1083e16cc01284f3095e06444d380c0804b009c0208437083e2b1c2d98d930eae1d5435e8edb0d821b2c11d8361010a0eb406580248063090c056845d04f200c40548f22817f050c05f404f84ee013a05fc4ff0c7a0e743ce40bd817e02f40e084371aea002456140c1804e010421b841f158e16cc76b86bd0eae1d5436086cb1c9a1ed205fc0bf086e07046ba80b2817f2b9c0258a66817b0024583409f80122e0a04ec4af19b5019e77f87451e81012e0258e1e80cb1694689404b8d821f42019c6071c99006e2bf857b0a3e10b452d8408800b006c05980048037012c2e48d0b0096006c2e68065005602740258033000a0304033859f013e31945a682f718cd027e0338033000a00241028c568067342c033800500ca012c2e6801b001200ac2cf850f013a027c11a8b83017a31fc0198c84817b00241388c351ad61b043ab8ec3186d019e00d806502c2047a032cd0b00ce006c02585cd00ca00141ab859f00ba030405e8c5918aa2fdc5a3802f04ea38e40aa8ec50d8e1afc36186c509e634bc65c86db19ae315c1148f2b01722e2a05ec0090009019e00d8065000a002462c8bf704ea38e43638705017d01960028009130e012c2e6801b006e167c03280530496075c13d80911ac20c3c3f6828303a22f2c76940658096167c00d85cd000a019432e8f2b0a1a002406e830f036a30e40028009130e01fc36087570d8e34bc01b804b0b3e019c2278425084e0ef2033c0050012261c03f86c519ae1b0c36d86bf19721b1c3588d351a5e012c00d85cd0a1a197406e8f2b06ae167c0d8805d0452019c5bc8b2d005a02e2033c96702160a0c298887280cb08d40048203186e06d42798009088a0d62002cc33154a307c02585c91a16006c02585cd0056019c00280651882027628680370226) (ReplayFast.packedGroup 6 0x640c08083007e064400180f7052e06a2001c4b5029e140c31e8f8d1b061dac0018cb91c3500fe012801903021e840e0401984d6006416180250302053c13b8eed0d8e1b1439986f90086000401f86191f6e0a2a01fc0250302000400c82c30c8a00fc0a782a700c6013c0b480b10092038c1528214809f0a9c03188050092193201fc00100320b0c0128181029e0a9c031803f04da03e413b8eed0d8e1b1402487330df203dc021cfcd027e19ca01fc423006e01740008019058600940c0814f054e018c02182cf05ba0aac024864d04ca0f3432082d5007e05ac0b880b108ee029408687b31a52030c1a182e10f3e0ec41b8888d10c21cbc19686cb01e632fc29e86e08087053c13b86451dda090436386c502d61ccc66b87b306860dcc0de8186803300940c08001009e006413982cf0082010c12f8d99083a09b200cc0c501f2053c15380630086012411a8d3300321b142338cd700d1006615380630092031402780771a661b1c35f86c30d8a34bc35d8cd701a20d447c68425085603bc28f8019082e3f3c08f40ef829e0882068cd330d8a335c15380630092013c0a7816b01a23ee41a840d19af6047a062c04f029e10f406282d117a205ac6bd40c5808608d4026843d009e053c0168d331b761b140b58cd7179e03442338de301c603146cc40d19a661afc0a7804d087a00b46dd816b179e1b1466b86c71a5e0ff40278077064a105c00c851f0442031620e80e280331024696801905ea04c409583810706207441088270ae612f2027c26b02f616bc0a7843d009a013c1028bd1005a199a027c5af046a0a9c0318049029e34cc3628cd7009e119c034cde306a1013e1538063029e34cc3628cd70d8e34bc0248d290a3e08841a84043814a11dc01d82a700c63fc40af8fc10772010c6a280c5033a0a4c6e3837906f60894163404982f23eda01fc1690c9a2012007c0ed07a20bca000c173073e0094007817700020124027832b088200fa027c0a30311012623b803b014a012409982ed029e031416180f5049e0bc4789830d015101260528177088211dc01f80a3095e13dc139804f0586057c79d8d45017e039413a8290807f35ec07a4001801e009401f8049000204ec19540498372093c3d0826c800301740bb80b1009213dc3b980690d7e1bd43b580ef0392072c2ee80010652190c10e40698d963f2c191404982ee06b425b811d020900fe00784771a52108c08680250076020c05285af01a2030c16181330f3e2fa401f8dc10d9a1b0403f827704d5003e0b98181004a051c1cf800f04be01a4136400f86ba1dcc27b84af02ee110409082b5055200b4726837f08d611a46c186bf001e012431d874b05820e942b683a286bb01341bf8234843b087436a43418f6a155208ecde50d9a1bb46de813702390b563688de4842b387c3628cd70d861aec35f86cb0d8e1ccc697814f004e010413b8645042a109c2168d7b1d763b8402784c9037a06ec1bb805f0bf2330a110c345085a0d020bcc48902f10796110843d0e82103c36582d5197e37940308e81075a032c19681e483533edc0d48bce8463067477c40e99bca32fc6db80e91d0102ee13880ba82f319742e2859904620a4c1ed862102f10d6e125813503590d660b58bcf06a102ee2dc80ba86ab00140c4434d8b3e16e4014434b8c7e19141264031831e0a9c0318030868f191413b81951a761b142168cd710fd04560208114868318f42d88576842b009c32282151a7d0ce636d8dc2866f09c40124333901a2024157880a865704dc0d6432583123a6401243239bca064218fc7711bc50a4639e807e830f0a4438d8186863b0bd46a4429f8b9216b41b5413b8276053c14f42d985b202ca187c07f05ef32d477e4147828e0bda186ccbd1c71073633d8e1c827f05ac1a187b2817304fc05c41b7839a0cca025c1b700950c0e182830c85fb09c413540f183ae03c40e0403180623c8a0cac27701010026004819482af00240ab41db8012076a17dc0091e7d0be600485fe85ef00243f74139801204e217ac0091d410bb60048f4685d700244c142e9801225fa172c00912290b7600489ea85a7002464e42d18012246a167c00913d90b0e0048c28857f002456642bd8012278a15bc00913bd0ad600489ca855b00245ec42ab801227a2154c009138d0a9600489fa85470024548429f80122a12146c00915a10a2e00489fc851300244fa42858012279a140c009132109ce0048a6084df0024606426d801231e2135c009188509a60048c9884cb002464f426380122f5a12fc00916bd09660048c6284af002462e425580122702128c0091591093e0048c92849b002464b424b80123242123c00917a908fe0048a5e847700244b6423580122cea119c00916b908a60048b60844700245ad421b8012288210bc00914f108360048b62840b00244b7420380122c8a100c00912d107fe0048b4883eb002464d41f1801232520f4c0091941078e0048c5e83bf00245ed41d980122f4a0ebc009136507460048b18838300245c241b980122e8a0dac009174906ce0048b7a835f00245d041ad80122e7a0ccc009174d064e0048a2a832300245ca418d80122e320c4c0091485061600489ac8303002461f417b801230ca0b9c009177505660048af682a700246224149801226c20a2c00918f505060048c768243)))) (q (q (ReplayFast.packedGroup 6 0xb0c3ff814f02aa3cec101402f800200dc029804d00ca34a4211851f00e601dc2ce85990a2e37742cf86010046060405980010f82137c13d8025012e05ac1b1802f00fa1b1c697826b0a3e15fc32281c1058616bc0918127051d01ce00087c109be00140c0802500e600bc03e86c71a5e026c12c8efd047901ce05e826f00e6053c187409b84d634bc66281528107051c473407780a61f0414d8ccc80cb18540008a05006e108c162404d9ac20002001c003062a0c1c00087c100a6040c12e858c8007000450280530f82000c2e484230206163403b84a5095202b433685090051000e0008003034a0134032407781ae036c18c8313060e00dc20482071cf501962118103091212a2026c307069e12247038d048007040c0018307006e000402987c11a52108c1a7858d1a0a07e433680e100521a8425240038002281418c8313060e00dc69484230206000c2548e7b03f20bfa01fc5bf0b6208f2000c00102b100c6123800703e9004e127827104a1000e05584648003009404d80830002000c1438581053d000e1158001830200040c4826b00ca000c000804d0136009c03b8e1700261afc0e084b502da05ea009c95f0381000e0188235004e026c0fb82c3013615ac0b982d9002603c2000c00102a60194001817300ca09ac2b5818108ee34a428f803f00260b0c2d781c0807f09dc1b2803e813b0bf4115407f80fe09c412f404d873e01340c480270382164c0c0404d873e01340c04065806208d2026c189009a028c0b9404d8062338c11a403f8ad609dc668403184d6026c0c0803f006205ca01fc155005a34cc36386bf0d8a34bc3cd8cd70ad602741cf817b088615ac2d08f8b02de1b2c770809d0e8201dc1fe804d0a6a05b46f282d70b12105425884b302d6194423d848109da1d94284875f06a214841104031813600c403286bf0e8200fa032ce4d030100c604d826b031206040aa8031019a044c2b5802d05ea03442d081f700ca1a1416181b30182057472a409b8002054a043c2c304d609dc0124069805e019613a852705ee0202027c2d31d9e09b2019c2a300660afa021c865055901060aa814303a100fe77f817a801b0e04398816280170034690400981721312001c0e902c22322000c26b0016000400180b1004a00fc1618277006206c40c48d490d8e1ccc02083751a921b0c35d86bf0d96009c0a4800902f501066a486c30d761afc3658027057a0adc0828009887a10741a08cce8007009401f82c304ee000c0048001001600c42858167009e1b1c35f86c30e6632e436d804103b601a406e86450152010a020c0410049010e05f821b05c6026c6be8377016e05ac032403f8002002c018850b004a000c021808702120584053809705ea01a406e8189007e0d8c1f28f8e810f010c01282f50016000401280430062142c001804f01ba02a435f8357023e031c32e808680d300c403440dd806206cc0c982db0321031e3628cd70d7e32e4364807701ea0b9406e821b023e038c0a184b519ca35f41fe843d0c7a1d4c264817d0ada15bc23584691595010e0008025018e010602180ef004e06040a1895f0d7e1b0c35d8027008207b403b823502f6026c1fe841d0d5a07946bf40ef8002002c0188188808700040058031099a009400181b105d60ba40e881ad032600b472681910d7e1b0c36586bb008500c600281290615002e1cf802500160b0c0f0803081d3042423b803b0846173c69489850f3e030a005c0e9004a000406380a7003a1b3c17a800b047e035416d8140801700c40bf8441000203a4053801d0d9e031c012800b00d301a407a40e980620094074823501a30bd406840e9804a000c00080cd038203a4119821b022a088a074c001019a00940c4836f073d03466d7839e819b2134002404f8efa352410d404990020e4442940318382000e1358003004a00c401fc22b0f1a05ea018c00100060d5200cc107025d000e012800119c6000c285818f03462f4407f801904be093c139826d005a055420e82088033000c000850b0462068c0c78e57090a13ac331802519c600640138181007e00c411a84171c9a1afc72c817a807f0bd405440318302063c5e882a700c600f40188f1708ba10241a9823502ae119c04b81751c9a0b846aa4019800600040c7850b17a2068c07f8188800709ac0018423082e00940008ce3007e143c0c48181004e17141f8866d054e06c40bd839f046a06147688018807f06240138181046a0d44024839e800709ac012800305ea0004027850f07e217147ca803f018b0624054c17b05b602ca01fc2a700c600fa034c1051fda02a2027c00119c60094001818105ea0e7c11a88e106a1012625781550c7a157a001c2a700c600940008ce31f2e012413482cf04be093c1398441005a05546bd807b02d61b0402782650a1e1714001826c809f0554016807b0d8a335c257803d09ea1dd473382c308ce05741218409200a04aa024c02500023e5c671817b03020e7c11a8189005a055403d86c50d82335c1ec83510a1e17140014043883a03a201fc5cf19f60c8200cc04d087a1ae436687431d0201844a781eb1cc203340c184d3064e153446f40038d9a253c3a186b9087a107466781eb1cc208dc2698556800305ec0b9826b004a06040a780010032000c11540198a3609c41ac8240800705cc1358001004a) (q (ReplayFast.packedGroup 6 0x218c117859c80ab083411983d90445013e2d885a905a5012e00081d7009600ca021c265049e3f2413440318fae1f8c0e187de8017000401880430066339c135804f001600043e08189083a05ea005c05505ea002a02ac0010f8206240858085008e091402a400b80021f040c4800b1a921afc3a0824501aa044402384391126104a005c0010f82062417a8d490d861aec4fb81110a4e002a02ac0251ab21e4c18e404f800200c4021803301320a9c031805480870004153806303160fc4287808d1f2a026c0ee403382a60004767817a806300043e081890b8a00c401781a10a1200cc021804f000e051467487b1045100c600085c500620f9c6b68067000205cc003815280cf0004167804b009d00c600085c50b3e0b0c0338ce30066013c00082ed0f8200c40c4406780020b0c2e2859f0f8206240ab826b00ce00cc018c031004e06543628cd7013e344c75682ac813f00040ec800703e1019e00085c50b3e1f040c4818b07e2143c0ee809f044607c412881051fea019a04fc00103160094000808d054e018c3e08189004e344c144809b964a040204cc00101f23b3c46d8288809f013c0004095867a0cfc2534083838a1fd2010c1a101260a64010407f859a0b2c78b827e80f3190431e8c2e80ef000402c819b011d01ce3f287df055e1f62037c3b7000101a602e806e801709d40138e390e06002c361405f89620ffc013807500be1ab40e284551d4501960e68efe80af18f42d883ab068901060178133027637c4041402f800200bc0cb80410d5e1cfc3898f348083142c6fc402f9bf600546d6802f031100d617c813d0082088a00ac09d002900be012822b1b2e05ea010c731077619e200dc1a71649004e01081e705de0c6a004cf0b02f5001600287c10001000e00d81890002014c0018013001206847ff802f0f82014c2c6848d1ca2346a017c49b092213a2004c0250012062400087c1030208ac0c4800308ce25ec03c4013830200940c4813b0012006c001847703b601ec35f86c30d8a1b6c66b8013036a06cc03481b880270624001847700ea006c23384b5098a01dc114812102da097a004c02f004a06240d880010302000c23b808308ce1f040398035047a097c0dc802d00261afc36186c519721b6c66b8008806b062400087c1036200bc00d8181000611dc041802508ce00d412c8229036a09c401680130f2e01941084035831200043e0802f004a0604001847708ce15ac01a80fb031a07fc1fe843b096a1e5c01680570376399a01ac189004a000c0d88477030200bc04182710b4e08d40c4800103023bb43638d35084600d4001846700a600b404d8d3904220702017c1b10312000400d8181000611dc041802508ce1f040178289059e0954138807f00a20a2c142850903423dda017c025003606240d880010302000c23b808308ce1f0403982c3013a02540288099073e00d410580530f8206847ff86350542346c017822d11c6084c1bd812c813300043e0809d0a3e054c187826a812b062400087c1004a02740c0800308ce01440c4800100a6067c04a83bf0036060400187c1091a09a4050851b03c501fe18f8f60803700940c480030362000423b84670f82051c00d81ff047a095c0168e4d0d861b1436d8cd71b0a378c0f18c2519ce02640c640778f2e06ec6e1401b803606240d88001084600dc0018477028e119c02980730586088c12f807f0a3609c436386bf0d8a08340288d3519721be466b823319ce058c0e88e19096a132431c85b51a7201dc6af8363038e0d0c04b801107860e641e0839703f6027a03bc00102d606f46ae401b831206c40018477028e119c01680130d861b1436d8cd700ee006c12780990371006e0c085b5003502666e18e1903761e5a00dc51b04e206240d88423006e000c23b814700261b1c69a86bf19721b0c36d86c519ae01dc0518d2f005a119c00d8639013206240008423006e000c233805301ca34e42c68211046e066415c8fb70a1219741e18c86814700b400080370006119c02987c106b60bec6c28e67035e09a46e18271069a34e203bc189000606c423b814700261b1c69a80770312000c23381b108ee051c00986c519ae06046c2839e80ef06240008053059228143e081a11ffe339c04e8bd105060a6c6ec858d046e0acc15883d10c4d004e03b8e4d0025026e016800308ce00043e0809d01021b0c36d80999b860702039c18900e602641ab81b100e205a400087c106ae1e6204cc0010f823a44012407980a20e7a03bc0811dda00b411140739fd20002038c14d02a20942032c6c303760ce202bc079096a1b746e140558b8a0a644558093151e01640cf8300809b025c0528dcf031900be04c84611efe083a001c4230005005602b8337057d000e000804d005e000c50280370f82001402984090a5a14ac02a8e831b4a00540388099012a163408b80651a0a037c1fa84a280cb19b4443802880ab00dc2048001009a00bc0018a050f82001402985cd03ae019403880950b3a37d42948cf70b1a2fa4188807700e6125c34d8fb700a901de28484950d3e015606c81ab0c6e0152039c4a3015e339c1fb4071940a014c14e829b01321de2032c0530ba21a4c34b858f0b22026403884ac80ab3a9c22e404d82a600043e08423005e001401b8d290a3e0604115802504d616b41388055061e) (ReplayFast.packedGroup 6 0x1eac38f8d251a0608e410c805f08d90066006801b0052012401a80310d421a5c34f800d0072007c00183c5079e1f1c3e287d7043e201c40280ed0f5201a402b805b00c21edc00c80451c7d00d601c8003002606c401f401b8072000c00981b107861424003803502c6006c01fc00f013900c601c83c3006206fc00d403b8c76330201cc02502e60014010c015008201bc0bd400f81120cf402e400d801e093c00f825104e2024c006866d00b2208a007c26b00ca003c0b9801f0a360092007c63d002a025c27a84af12ee0092006c66d0092003401f8021007200940248181001a007c2cf804f0b7201c44dc82cf00d2003c131807b011a02641f0803a809300940c0815500c9003e281800e807f0164400400d83020084012803f00560e341c88389009601240388013001a04cc01c8267003e19b46a4883110721b141e88cd7010a31ac1348285048e02ec03d80b502021fa2025c66d00f2016401fc389026600fa024c66d0266012c0248079071200fe01d803e809319b4025804f02660124336804b009e052a01dc03b0c720e4402487f517521a1c03e88028077004c173803b001a20043fa8681100900ee00f866d0a22127c24c808b05760e34004803b00e5022e7798d2d00110036017800c807f00fc41a80490d06211a039c1ed0362007c0e981d5093e12646968ef3108601cc19980cb04b620b2003c08b000d028e00a87da8143207c3ed81c51031027602387ea8073001401c4097805e0e7a036c00301da0192020c26d00820afa021c02f0fae010c3fa406b80da089c035405d80ba0462035c06b031101b60368188812b108c0c44005800a062201bc0370311005e00b8188812322740db408580260212006c00d02d100660098018811f1c5400f4027804e007a03ec6910bf500d6009803480df1e3400f406b802e01aa036c01700d901a6009825e80cb004c11a4061802608ca02dc0130445015e009821680ab004c1014053802608ea026c0130401011e124801e80870254048403b8b3e00fc0144039800605ca013c2df0545004e0bd802500de05cc0018013004e01a2009c027002600e471c805a8073009c009806f02e626fc0014027807200ec03781730006009c6cd83cb03e100ee03781730006009c029806500a900e603781730006009c023801500fa1b1c35f86c30d8a34bc65c86bb19ae0274029805b029e11dc20e805700c2023c07280390086022c32e8509007607bc2758097117100e601c8ead009a039c161409d80de05cc00180151b2d01be012809d000a0624020cd97003d001e003806e80030104000409d800e027200ac00700290136003804c813f001c0504019800e0062006c00d000100a60038028807f001c01f409b862e000204cc3d7000102561d980008127001c3fc4091800e0cea047c007184902365d880008117339c000408981a60002043ccdd0001020e6ea800080ff20ec000407b9c820002038c8ad0001018e048800080b7001c11e4059800e173202ac00704b1014e00382568097001c2e54043800e078a01dc007031900ce04580008043001c13e401f800e08aa00bc0530001004e00380ce8023024c000400b811e0002004c27b000f000400880090f7205ac4558059002e007472082a700c622b414c802f004a001c3e0818903ae07041cf826b1762040425b83eb00161e1c11a80a708ee0604161807f05de030c05986450b8a09fc4bc82450c9a222a005c011054e018c004826b03ae0094133800b05e900260a98001000e004401780130f8206240128075001209aa009c2fb049612dc0d6401182e600841358033003e02cc0008025026e1f040c4802700f6004c75280110d8e1c1413a80010f820624012802703e5004e009839e803f00cc009839f00021f040c48025026e009c03d86bf197204d411a80010f820624012802708ee04dc03d86c519ae007c1618ead0301007e01e86c50df21afc65c82f10d4e13dc0c0401b8ff6020c3eb401383ae09ac01d817304d6007c2e282a700c6001c0218477002604e402581808027000407e801b04f20bc402a83a71ea6004a02ac00101fa006c33a404b800e0594326898d1009006e000801b1e2d010e0008089004900ee000802505ea1f040624021800e070200fc0010532026415380630606006c2b180011156007c00b829901260c0c3e08cc7004233dc27184e50076098413f83df059a025420183948077094c1b382cc8043000414c8598801738240004007800e009467180010f820624013800703161ee4017804b0016055c161808701021b1466b804300aa008433b8152804309340fb81e8800f0004025800b0c9a0b0c03887c10312008400382bf04c6099412783cd0c82201441c82f300b6056c19880e5014a00ec6f640218002002c27880210529001e000800b00960b0c3e08189011a001c04d85110342024c14c81528137002c02582c306963672046c07103be0a8c0ec85b1004e0d1a038c2ed00e20a8a02dc00102ae05a43b78511052a220a025c0250002012c064805a81131f0411a818919d205ea02dc0010f82062402d817302f633a411a408580aa097a033c0f719d2083202dc00100160a9c0318ecd0a220a54033801700b63f040008ecd039e067c334815f014a043c41d85d70c260a2c044856080cf00040e78ecd00960a6400582c90cd2))) (q (ReplayFast.packedGroup 4 0x160068009002a0014014859f011e0092002c00d002e00a40158063001600dc0018005012a0a040354009801a00e400180130012019c1464009801a006c04f800d002200c401c81b10006007c1e482c3002600640b1807700ba0cd41828309001e006c014801d024a048c00a80350722002401e802300c6227467b8405008e205c409854f1021008e1e18591006634dc31b84950936008c0fe8090806b00e40018047101d007601c81b10006004c00c80110062003c005801d002a00e40d8801f07920b0c0098163000604c41c08f5e8023003401c81b1002600640b18077003600a401586130c42027c038808300fe0042018c00d003200e400f83c90586006c01483c300620e4434f8015014100c600680190072007c00d80290b3e000c01d80ed01d601a402b805b00c209c401a81c500a21a5c424832f0be200c201ac039000603b402d80570032006c1e186a509e200d201dc00d007206c400f83c90586004c0b1811b078a0f3c3f387e90bda182c3d4872706921f741c080a2806b003401c80031c3e1b1466b86bf00ea007c1e482c30052167c02483c5079e03b4075806900c209c401d8051095e17742fa80310c1620943e68859071a3dac41786550e3a17da018c053009a00e40018e1f0d861aec3638d350d7e007c1e283cf0f52) (q (ReplayFast.packedGroup 1 0x1b401c4009800a00bc0098021002e000c0ec8055004e20fc01680810d7e32e404d800a800f001c0b180090fea0014043802f0026010c3eb83e300b9) (ReplayFast.packedGroup 0 0x1a004c002802f001200e4001800b04a20a3400080068017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20565 : (runProg 6 (evenMask 217) (s20565,get4 s20565 0) p20565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4764 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R Z6666 u110 110),Z920,Z920⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7531 u99 99) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z272 u38 38),Z5174,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z6920 u70 70),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R Z2193 u44 44),(R (R Z7785 u99 99) u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3279⟩,⟨⟨(R u108 Z598 108),(R Z5879 u70 70),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1378 91),(R Z7119 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2450,Z3489⟩,⟨⟨Z742,(R Z6262 u104 104),Z742,Z742⟩,⟨Z1534,(R (R Z7321 u21 21) u85 85),Z1534,Z1534⟩,Z2806,Z3767⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4807 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z951 27),(R Z6756 u104 104),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1840 u34 34) u44 44),(R (R (R Z7572 u21 21) u85 85) u110 110),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨Z429,Z5438,Z429,Z429⟩,⟨(R Z1196 u85 85),(R (R (R Z6960 u21 21) u70 70) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2267 108),(R Z7817 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3307⟩,⟨⟨Z643,(R Z6018 u118 118),Z643,Z643⟩,⟨(R u27 Z1396 27),Z7191,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2542 52),Z3574⟩,⟨⟨Z765,(R Z6390 u118 118),Z765,Z765⟩,⟨(R u27 Z1558 27),(R Z7372 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2860 52),Z3835⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4864 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R (R (R Z6809 u21 21) u85 85) u99 99),Z1003,Z1003⟩,⟨(R u37 Z1973 37),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3174⟩,⟨⟨Z508,Z5500,Z508,Z508⟩,⟨Z1238,(R (R Z7004 u70 70) u99 99),Z1238,Z1238⟩,Z2342,Z3373⟩,⟨⟨Z679,(R (R Z6078 u70 70) u110 110),Z679,Z679⟩,⟨Z1446,(R (R (R Z7224 u21 21) u85 85) u118 118),Z1446,Z1446⟩,(R u52 Z2648 52),Z3642⟩,⟨⟨Z790,(R Z6464 u104 104),Z790,Z790⟩,⟨(R u91 Z1598 91),(R (R Z7421 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2878 52),Z3886⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5010,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1039 u116 116),(R (R Z6860 u104 104) u118 118),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2100 121),(R (R Z7664 u104 104) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3247⟩,⟨⟨(R u91 Z558 91),Z5735,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,(R Z7050 u118 118),Z1307,Z1307⟩,Z2406,Z3432⟩,⟨⟨Z709,Z6178,Z709,Z709⟩,⟨Z1506,(R Z7270 u104 104),Z1506,Z1506⟩,(R u52 Z2667 52),Z3707⟩,⟨⟨(R u1 Z833 1),(R (R Z6606 u104 104) u110 110),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1644,(R Z7478 u110 110),Z1644,Z1644⟩,(R u121 Z2940 121),(R (R Z4741 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4768 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R (R Z6725 u70 70) u110 110),Z926,Z926⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7540 u104 104) u110 110),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2998⟩,⟨⟨(R Z324 u8 8),Z5323,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1168,(R Z6930 u70 70),Z1168,Z1168⟩,⟨(R u108 Z2203 108),(R Z7790 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3284⟩,⟨⟨(R u108 Z604 108),Z5966,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1382 91),(R Z7143 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2467 108),Z3538⟩,⟨⟨Z751,Z6286,Z751,Z751⟩,⟨Z1540,(R (R (R Z7329 u21 21) u85 85) u118 118),Z1540,Z1540⟩,Z2827,Z3809⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4814 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),(R Z6770 u99 99),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1881 37),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z443 65),Z5459,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,(R (R (R Z6966 u21 21) u70 70) u85 85),Z1202,Z1202⟩,⟨(R u108 Z2273 108),(R (R Z7841 u110 110) u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3315⟩,⟨⟨(R Z665 u69 69),(R Z6034 u70 70),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),(R (R Z7202 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2559,Z3591⟩,⟨⟨Z771,(R (R (R Z6414 u21 21) u85 85) u99 99),Z771,Z771⟩,⟨(R u27 Z1565 27),(R (R Z7385 u110 110) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2864 52),Z3858⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4886 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u52 Z1008 52),(R Z6823 u110 110),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z2032 u38 38),(R (R (R (R Z7620 u21 21) u85 85) u110 110) u118 118),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3197⟩,⟨⟨(R u27 Z515 27),Z5507,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1250 u72 72),(R (R (R Z7010 u70 70) u104 104) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2354 u38 38),Z3380⟩,⟨⟨Z683,(R Z6094 u70 70),Z683,Z683⟩,⟨Z1470,(R Z7230 u104 104),Z1470,Z1470⟩,(R u52 Z2652 52),Z3656⟩,⟨⟨(R Z799 u8 8),(R (R Z6570 u99 99) u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1620,(R (R Z7453 u99 99) u104 104),Z1620,Z1620⟩,(R (R (R Z2908 u104 104) u116 116) u118 118),(R (R Z4033 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5089,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,(R (R Z6892 u70 70) u99 99),Z1107,Z1107⟩,⟨Z2124,(R (R Z7699 u99 99) u110 110),Z2124,Z2124⟩,Z3260⟩,⟨⟨Z567,Z5770,Z567,Z567⟩,⟨Z1331,(R Z7073 u99 99),Z1331,Z1331⟩,(R (R Z2430 u103 103) u109 109),Z3439⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z6201 u104 104),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1513,(R Z7290 u118 118),Z1513,Z1513⟩,(R u52 Z2673 52),Z3721⟩,⟨⟨(R u65 Z866 65),(R (R Z6617 u104 104) u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1648,(R (R Z7489 u21 21) u85 85),Z1648,Z1648⟩,(R u121 Z2944 121),(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4789 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z6735 u21 21) u85 85),Z932,Z932⟩,⟨Z1787,(R Z7545 u104 104),Z1787,Z1787⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5376,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1180,(R (R Z6938 u70 70) u104 104),Z1180,Z1180⟩,⟨(R u108 Z2253 108),(R (R Z7803 u104 104) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3291⟩,⟨⟨Z608,Z5986,Z608,Z608⟩,⟨(R u91 Z1387 91),(R Z7150 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2485 u104 104) u110 110),Z3545⟩,⟨⟨Z755,(R Z6320 u104 104),Z755,Z755⟩,⟨Z1546,(R Z7344 u99 99),Z1546,Z1546⟩,Z2841,Z3814⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4836 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z6779,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R (R Z7587 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z459,Z5469,Z459,Z459⟩,⟨(R Z1222 u8 8),(R (R Z6973 u70 70) u99 99),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u37 Z2281 37),Z3326⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z6050 u21 21) u70 70) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),(R Z7209 u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2594,Z3602⟩,⟨⟨Z777,(R (R (R Z6419 u21 21) u85 85) u104 104),Z777,Z777⟩,⟨(R u91 Z1580 91),(R Z7405 u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2870 52),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4898 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1021,(R (R Z6848 u99 99) u104 104),Z1021,Z1021⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R (R Z7631 u21 21) u85 85) u118 118),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3211⟩,⟨⟨Z534,Z5587,Z534,Z534⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7015 u70 70) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2386,Z3386⟩,⟨⟨Z687,Z6114,Z687,Z687⟩,⟨Z1483,(R Z7242 u110 110),Z1483,Z1483⟩,(R u52 Z2657 52),Z3668⟩,⟨⟨Z804,(R (R Z6589 u99 99) u118 118),Z804,Z804⟩,⟨Z1626,(R Z7460 u99 99),Z1626,Z1626⟩,(R u57 Z2924 57),Z4163⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5111,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,(R (R (R Z6904 u21 21) u70 70) u85 85),Z1111,Z1111⟩,⟨(R u108 Z2147 108),(R Z7704 u99 99),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3269⟩,⟨⟨(R Z588 u44 44),Z5776,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1350,(R Z7092 u118 118),Z1350,Z1350⟩,Z2435,Z3463⟩,⟨⟨Z729,(R Z6210 u110 110),Z729,Z729⟩,⟨Z1523,(R Z7299 u104 104),Z1523,Z1523⟩,(R Z2722 u21 21),Z3747⟩,⟨⟨Z905,(R Z6622 u104 104),Z905,Z905⟩,⟨Z1652,(R (R (R Z7495 u21 21) u85 85) u110 110),Z1652,Z1652⟩,(R u57 Z2949 57),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4802 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z938 27),Z6748,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u52 Z1824 52),(R Z7565 u118 118),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u1 Z408 1),Z5404,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1184,(R (R Z6950 u70 70) u99 99),Z1184,Z1184⟩,⟨(R u108 Z2261 108),(R (R Z7809 u104 104) u118 118),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3300⟩,⟨⟨Z612,(R Z5999 u104 104),Z612,Z612⟩,⟨(R u91 Z1392 91),(R Z7180 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2523 121),Z3563⟩,⟨⟨Z760,(R Z6366 u99 99),Z760,Z760⟩,⟨Z1550,(R Z7365 u99 99),Z1550,Z1550⟩,(R (R Z2856 u103 103) u117 117),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4857 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R Z6798 u104 104),Z995,Z995⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7602 u21 21) u85 85) u99 99) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3158⟩,⟨⟨Z481,Z5491,Z481,Z481⟩,⟨(R Z1227 u8 8),(R (R Z6983 u70 70) u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2332,Z3352⟩,⟨⟨Z674,(R (R Z6065 u70 70) u99 99),Z674,Z674⟩,⟨(R u91 Z1425 91),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2641 u99 99) u116 116),Z3615⟩,⟨⟨Z783,(R (R (R Z6438 u21 21) u85 85) u118 118),Z783,Z783⟩,⟨(R u91 Z1591 91),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2874,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4902 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,(R Z6854 u99 99),Z1032,Z1032⟩,⟨(R u57 Z2080 57),(R (R Z7657 u99 99) u118 118),(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3239⟩,⟨⟨(R u91 Z550 91),Z5668,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7036 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2398,Z3413⟩,⟨⟨Z691,(R Z6138 u104 104),Z691,Z691⟩,⟨Z1501,(R Z7263 u99 99),Z1501,Z1501⟩,(R u52 Z2663 52),Z3691⟩,⟨⟨Z826,(R Z6594 u99 99),Z826,Z826⟩,⟨Z1640,(R Z7466 u104 104),Z1640,Z1640⟩,(R u121 Z2931 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5138,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1132,(R (R Z6909 u70 70) u104 104),Z1132,Z1132⟩,⟨(R u98 Z2163 98),(R (R (R Z7773 u99 99) u104 104) u118 118),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3273⟩,⟨⟨Z592,Z5853,Z592,Z592⟩,⟨(R u27 Z1363 27),(R (R (R Z7101 u21 21) u85 85) u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2443,Z3472⟩,⟨⟨Z734,(R (R Z6242 u21 21) u85 85),Z734,Z734⟩,⟨Z1527,(R Z7311 u99 99),Z1527,Z1527⟩,(R Z2776 u38 38),Z3757⟩,⟨⟨Z913,(R Z6626 u104 104),Z913,Z913⟩,⟨Z1657,(R Z7504 u104 104),Z1657,Z1657⟩,(R u57 Z2956 57),(R (R Z4759 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4765 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R (R Z6718 u21 21) u70 70) u85 85),Z922,Z922⟩,⟨(R u102 (R u98 Z1749 98) 102),(R (R Z7533 u99 99) u110 110),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,(R u121 Z2980 121)⟩,⟨⟨Z300,Z5176,Z300,Z300⟩,⟨Z1148,(R (R Z6923 u70 70) u99 99),Z1148,Z1148⟩,⟨(R Z2194 u44 44),(R (R Z7786 u99 99) u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3280⟩,⟨⟨(R u108 Z600 108),(R Z5954 u70 70),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),(R (R Z7139 u99 99) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2451,Z3491⟩,⟨⟨Z744,(R Z6263 u104 104),Z744,Z744⟩,⟨Z1536,(R (R (R Z7323 u21 21) u85 85) u99 99),Z1536,Z1536⟩,Z2807,Z3795⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4809 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),Z6759,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R (R (R Z7575 u21 21) u85 85) u118 118),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u65 Z434 65),Z5439,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1197 u85 85),(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2270 108),(R (R Z7834 u110 110) u118 118),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3312⟩,⟨⟨Z645,Z6022,Z645,Z645⟩,⟨(R u27 Z1397 27),(R Z7194 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2548,Z3575⟩,⟨⟨Z766,(R (R Z6402 u21 21) u85 85),Z766,Z766⟩,⟨(R u27 Z1559 27),(R (R Z7374 u104 104) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2861,Z3837⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4872 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1004 52),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1974 37),(R (R (R (R Z7609 u21 21) u85 85) u104 104) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3175⟩,⟨⟨Z509,Z5503,Z509,Z509⟩,⟨Z1240,(R (R (R Z7006 u70 70) u99 99) u118 118),Z1240,Z1240⟩,(R Z2350 u38 38),Z3375⟩,⟨⟨Z680,(R Z6082 u70 70),Z680,Z680⟩,⟨Z1447,(R (R Z7225 u21 21) u85 85),Z1447,Z1447⟩,(R u52 Z2649 52),Z3644⟩,⟨⟨Z793,(R Z6497 u99 99),Z793,Z793⟩,⟨Z1606,(R Z7435 u99 99),Z1606,Z1606⟩,Z2879,Z3891⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5078,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1040 u116 116),(R Z6862 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2106 121),(R Z7665 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3251⟩,⟨⟨Z560,Z5737,Z560,Z560⟩,⟨Z1324,(R Z7059 u99 99),Z1324,Z1324⟩,Z2418,Z3433⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z6182 u21 21) u85 85),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1508,(R Z7271 u104 104),Z1508,Z1508⟩,(R u52 Z2668 52),Z3708⟩,⟨⟨(R u1 Z840 1),(R (R Z6607 u104 104) u110 110),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1645,(R Z7480 u118 118),Z1645,Z1645⟩,(R u121 Z2941 121),(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4773 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R (R Z6728 u70 70) u118 118),Z929,Z929⟩,⟨Z1773,(R Z7541 u104 104),Z1773,Z1773⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z343,Z5325,Z343,Z343⟩,⟨(R Z1169 u21 21),(R (R (R Z6933 u21 21) u70 70) u85 85),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2222 u99 99),(R (R Z7794 u99 99) u118 118),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3285⟩,⟨⟨Z605,Z5974,Z605,Z605⟩,⟨(R u91 Z1383 91),(R Z7144 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2468 108),Z3539⟩,⟨⟨Z752,(R (R Z6297 u21 21) u85 85),Z752,Z752⟩,⟨Z1541,(R Z7334 u99 99),Z1541,Z1541⟩,Z2829,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4822 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),(R Z6771 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1882 37),(R (R (R Z7582 u21 21) u85 85) u110 110),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z447 65),Z5460,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1203,(R (R (R (R Z6968 u21 21) u70 70) u85 85) u118 118),Z1203,Z1203⟩,⟨(R u108 Z2274 108),(R Z7846 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3316⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6038 u70 70),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1401 27),Z7203,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u98 Z2577 98),Z3593⟩,⟨⟨Z773,(R (R (R Z6416 u21 21) u85 85) u99 99),Z773,Z773⟩,⟨(R u27 Z1566 27),(R Z7395 u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2865 52),Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4887 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u52 Z1009 52),(R Z6826 u118 118),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z7621 u21 21) u85 85) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u27 Z518 27),Z5538,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u72 72),(R (R Z7011 u70 70) u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2355 u38 38),Z3382⟩,⟨⟨Z684,(R Z6098 u70 70),Z684,Z684⟩,⟨(R Z1472 u21 21),(R Z7232 u110 110),(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u52 Z2653 52),Z3661⟩,⟨⟨(R Z801 u8 8),(R (R Z6571 u99 99) u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1621,(R (R Z7455 u99 99) u110 110),Z1621,Z1621⟩,(R (R Z2909 u104 104) u118 118),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5090,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,(R (R Z6893 u70 70) u104 104),Z1108,Z1108⟩,⟨Z2136,(R Z7700 u99 99),Z2136,Z2136⟩,Z3263⟩,⟨⟨Z570,Z5773,Z570,Z570⟩,⟨Z1344,(R (R Z7082 u21 21) u85 85),Z1344,Z1344⟩,(R (R Z2432 u103 103) u109 109),Z3441⟩,⟨⟨Z724,(R Z6202 u104 104),Z724,Z724⟩,⟨Z1514,(R Z7291 u118 118),Z1514,Z1514⟩,(R u37 Z2703 37),Z3742⟩,⟨⟨(R Z878 u85 85),(R (R Z6619 u104 104) u118 118),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1649,(R (R Z7490 u21 21) u85 85),Z1649,Z1649⟩,(R u121 Z2945 121),(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4794 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,Z6737,Z933,Z933⟩,⟨Z1788,(R Z7555 u110 110),Z1788,Z1788⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5377,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1181,(R (R Z6940 u70 70) u110 110),Z1181,Z1181⟩,⟨(R u108 Z2254 108),(R (R (R Z7805 u104 104) u110 110) u118 118),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3295⟩,⟨⟨(R u108 Z609 108),(R Z5994 u99 99),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1388 91),(R Z7151 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2503 57),Z3546⟩,⟨⟨Z757,(R Z6338 u118 118),Z757,Z757⟩,⟨Z1547,(R Z7350 u118 118),Z1547,Z1547⟩,Z2850,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4852 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),(R (R Z6780 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z472,Z5477,Z472,Z472⟩,⟨(R Z1224 u8 8),(R (R Z6974 u70 70) u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u37 Z2284 37),Z3339⟩,⟨⟨Z671,(R (R (R Z6051 u21 21) u70 70) u85 85),Z671,Z671⟩,⟨(R u91 Z1422 91),(R Z7212 u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2597 52),Z3603⟩,⟨⟨Z778,(R (R (R Z6420 u21 21) u85 85) u104 104),Z778,Z778⟩,⟨(R u91 Z1584 91),(R Z7408 u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2871 52),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4899 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R (R Z6850 u99 99) u110 110),Z1026,Z1026⟩,⟨(R u57 Z2067 57),(R (R Z7652 u99 99) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3232⟩,⟨⟨(R u91 Z544 91),Z5612,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2389,Z3388⟩,⟨⟨Z688,(R (R Z6118 u21 21) u85 85),Z688,Z688⟩,⟨(R Z1495 u85 85),(R (R Z7257 u99 99) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u52 Z2659 52),Z3670⟩,⟨⟨Z807,(R (R Z6590 u99 99) u118 118),Z807,Z807⟩,⟨Z1628,(R (R Z7462 u104 104) u110 110),Z1628,Z1628⟩,(R u57 Z2928 57),Z4539⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5115,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,(R Z6905 u70 70),Z1112,Z1112⟩,⟨(R u98 Z2152 98),(R (R Z7720 u110 110) u118 118),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3270⟩,⟨⟨(R Z589 u44 44),Z5779,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1355,(R (R Z7096 u21 21) u85 85),Z1355,Z1355⟩,Z2437,Z3465⟩,⟨⟨Z731,(R Z6222 u118 118),Z731,Z731⟩,⟨Z1524,(R Z7304 u118 118),Z1524,Z1524⟩,Z2758,Z3749⟩,⟨⟨Z906,(R Z6623 u104 104),Z906,Z906⟩,⟨Z1653,(R (R (R Z7498 u21 21) u85 85) u118 118),Z1653,Z1653⟩,(R u57 Z2950 57),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4803 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z6750,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,(R (R Z7567 u21 21) u85 85),Z1825,Z1825⟩,Z3052⟩,⟨⟨(R u1 Z411 1),Z5408,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1193,(R (R Z6951 u70 70) u104 104),Z1193,Z1193⟩,⟨(R u108 Z2262 108),(R Z7810 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3301⟩,⟨⟨Z618,(R Z6000 u104 104),Z618,Z618⟩,⟨(R u91 Z1393 91),(R Z7185 u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2529 121),Z3564⟩,⟨⟨Z761,(R Z6367 u99 99),Z761,Z761⟩,⟨Z1551,(R (R Z7367 u99 99) u118 118),Z1551,Z1551⟩,(R Z2857 u103 103),Z3824⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4858 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u52 Z999 52),(R Z6800 u110 110),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1970 37),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3166⟩,⟨⟨Z484,Z5493,Z484,Z484⟩,⟨Z1231,(R (R Z6986 u70 70) u110 110),Z1231,Z1231⟩,Z2333,Z3353⟩,⟨⟨Z675,(R (R Z6066 u70 70) u99 99),Z675,Z675⟩,⟨(R u91 Z1426 91),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2642 u116 116),Z3616⟩,⟨⟨Z784,(R (R (R Z6440 u21 21) u85 85) u118 118),Z784,Z784⟩,⟨(R u91 Z1592 91),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2875,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4917,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,(R Z6855 u99 99),Z1036,Z1036⟩,⟨(R u57 Z2083 57),(R Z7658 u99 99),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3241⟩,⟨⟨(R u91 Z554 91),Z5712,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7040 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2401,Z3415⟩,⟨⟨Z698,(R Z6139 u104 104),Z698,Z698⟩,⟨Z1502,(R (R Z7266 u104 104) u110 110),Z1502,Z1502⟩,(R u52 Z2664 52),Z3694⟩,⟨⟨(R Z827 u72 72),(R Z6598 u99 99),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1641,(R Z7467 u104 104),Z1641,Z1641⟩,(R u121 Z2934 121),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5150,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R Z6911 u70 70) u110 110),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2170,(R (R Z7774 u99 99) u104 104),Z2170,Z2170⟩,Z3274⟩,⟨⟨Z593,Z5854,Z593,Z593⟩,⟨(R u27 Z1365 27),(R (R (R Z7104 u21 21) u85 85) u118 118),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2444,Z3475⟩,⟨⟨Z735,Z6250,Z735,Z735⟩,⟨Z1531,(R Z7312 u104 104),Z1531,Z1531⟩,(R Z2777 u38 38),Z3760⟩,⟨⟨Z914,(R Z6627 u104 104),Z914,Z914⟩,⟨Z1658,(R Z7506 u110 110),Z1658,Z1658⟩,(R u121 Z2973 121),(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4766 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z6722 u70 70) u99 99),Z924,Z924⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z7534 u99 99),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z322 u8 8),Z5187,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1154,(R (R Z6924 u70 70) u104 104),Z1154,Z1154⟩,⟨(R u108 Z2197 108),(R (R Z7788 u99 99) u118 118),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3281⟩,⟨⟨Z602,Z5960,Z602,Z602⟩,⟨(R u91 Z1380 91),(R Z7140 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2455,Z3495⟩,⟨⟨Z747,(R Z6270 u110 110),Z747,Z747⟩,⟨Z1537,(R (R (R Z7324 u21 21) u85 85) u104 104),Z1537,Z1537⟩,Z2810,Z3799⟩⟩,⟨⟨⟨Z35,(R (R Z4810 u8 8) u72 72),Z35,Z35⟩,⟨(R u91 Z964 91),Z6762,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),(R (R Z7577 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z437 65),Z5443,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1198 u85 85),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2271 108),(R Z7836 u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3313⟩,⟨⟨Z647,Z6024,Z647,Z647⟩,⟨(R u27 Z1398 27),(R Z7196 u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u52 Z2552 52),Z3577⟩,⟨⟨Z768,(R (R Z6406 u21 21) u85 85),Z768,Z768⟩,⟨(R u27 Z1560 27),(R Z7375 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2862,Z3841⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4879 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),(R (R (R Z6812 u21 21) u85 85) u110 110),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2019,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2019,Z2019⟩,Z3178⟩,⟨⟨Z510,Z5504,Z510,Z510⟩,⟨Z1242,(R (R Z7007 u70 70) u99 99),Z1242,Z1242⟩,(R Z2351 u38 38),Z3376⟩,⟨⟨Z681,(R (R Z6090 u70 70) u118 118),Z681,Z681⟩,⟨Z1450,(R (R Z7226 u21 21) u85 85),Z1450,Z1450⟩,(R u52 Z2650 52),Z3645⟩,⟨⟨Z796,(R Z6499 u99 99),Z796,Z796⟩,⟨Z1614,(R Z7438 u110 110),Z1614,Z1614⟩,Z2894,(R (R Z3977 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5084,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1041 u116 116),(R Z6887 u70 70),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7675 u110 110) u118 118),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3257⟩,⟨⟨Z565,Z5751,Z565,Z565⟩,⟨Z1329,(R Z7060 u104 104),Z1329,Z1329⟩,Z2427,Z3434⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6197 u99 99),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1511,(R (R Z7280 u110 110) u118 118),Z1511,Z1511⟩,(R u52 Z2669 52),Z3718⟩,⟨⟨(R Z852 u21 21),(R Z6610 u104 104),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1646,Z7482,Z1646,Z1646⟩,(R u121 Z2942 121),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4780 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,Z6731,Z930,Z930⟩,⟨Z1775,(R (R Z7543 u104 104) u118 118),Z1775,Z1775⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5371,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1170 u21 21),(R Z6935 u70 70),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2250 108),(R (R Z7795 u99 99) u118 118),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3288⟩,⟨⟨(R u108 Z606 108),(R (R Z5978 u21 21) u85 85),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1384 91),(R (R Z7146 u104 104) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2471,Z3540⟩,⟨⟨Z753,(R (R Z6298 u21 21) u85 85),Z753,Z753⟩,⟨Z1543,(R Z7335 u104 104),Z1543,Z1543⟩,Z2830,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4834 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),(R Z6773 u110 110),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),(R (R Z7583 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z450 65),Z5462,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,(R (R (R Z6969 u21 21) u70 70) u85 85),Z1206,Z1206⟩,(R u108 Z2275 108),Z3317⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6046 u70 70),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1402 27),(R Z7206 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u98 Z2587 98),Z3596⟩,⟨⟨Z775,(R (R (R Z6417 u21 21) u85 85) u104 104),Z775,Z775⟩,⟨(R u27 Z1570 27),(R (R Z7398 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2866 52),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4888 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,(R Z6830 u99 99),Z1016,Z1016⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R Z7624 u21 21) u85 85) u118 118),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R u27 Z522 27),Z5546,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1252 u72 72),(R (R (R Z7013 u70 70) u104 104) u118 118),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2382,Z3384⟩,⟨⟨Z685,Z6106,Z685,Z685⟩,⟨Z1476,(R Z7235 u118 118),Z1476,Z1476⟩,(R u52 Z2654 52),Z3663⟩,⟨⟨(R Z802 u8 8),(R (R Z6572 u99 99) u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1622,(R Z7456 u99 99),Z1622,Z1622⟩,(R (R (R Z2911 u104 104) u116 116) u118 118),(R (R Z4039 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5091,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,(R Z6901 u70 70),Z1109,Z1109⟩,⟨(R (R Z2141 u34 34) u44 44),(R (R Z7702 u99 99) u118 118),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,Z3264⟩,⟨⟨Z576,Z5774,Z576,Z576⟩,⟨Z1345,(R Z7086 u99 99),Z1345,Z1345⟩,(R Z2433 u103 103),Z3443⟩,⟨⟨Z726,(R Z6203 u104 104),Z726,Z726⟩,⟨Z1516,Z7293,Z1516,Z1516⟩,(R u37 Z2706 37),Z3743⟩,⟨⟨Z883,(R (R Z6620 u104 104) u118 118),Z883,Z883⟩,⟨Z1650,(R (R (R Z7492 u21 21) u85 85) u99 99),Z1650,Z1650⟩,(R u57 Z2947 57),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4795 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R Z6742 u110 110),Z934,Z934⟩,⟨Z1791,(R Z7558 u118 118),Z1791,Z1791⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5378,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1182,(R (R Z6943 u70 70) u118 118),Z1182,Z1182⟩,⟨(R u108 Z2256 108),(R (R Z7806 u104 104) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3296⟩,⟨⟨(R u108 Z610 108),(R Z5997 u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1390 91),(R (R Z7160 u110 110) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2511,Z3550⟩,⟨⟨Z758,(R (R Z6350 u21 21) u85 85),Z758,Z758⟩,⟨Z1548,(R (R Z7362 u99 99) u104 104),Z1548,Z1548⟩,(R (R Z2853 u103 103) u117 117),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4855 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,(R (R Z6793 u21 21) u85 85),Z985,Z985⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7599 u21 21) u85 85) u99 99) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z475,Z5484,Z475,Z475⟩,⟨(R Z1225 u8 8),(R Z6977 u70 70),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u37 Z2285 37),Z3341⟩,⟨⟨Z672,(R (R (R Z6052 u21 21) u70 70) u85 85),Z672,Z672⟩,⟨(R u91 Z1423 91),(R (R Z7215 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2600 52),Z3613⟩,⟨⟨Z780,(R (R (R Z6426 u21 21) u85 85) u110 110),Z780,Z780⟩,⟨(R u91 Z1585 91),(R (R Z7411 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2872 52),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4900 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R Z6851 u99 99),Z1027,Z1027⟩,⟨(R u57 Z2074 57),(R (R Z7654 u99 99) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3233⟩,⟨⟨(R u91 Z546 91),Z5613,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7028 u70 70) u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2394,Z3390⟩,⟨⟨Z689,(R Z6134 u99 99),Z689,Z689⟩,⟨(R Z1499 u85 85),(R (R Z7259 u99 99) u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 Z2660 52),Z3689⟩,⟨⟨Z816,(R (R Z6591 u99 99) u118 118),Z816,Z816⟩,⟨Z1629,(R Z7463 u104 104),Z1629,Z1629⟩,(R u57 Z2929 57),Z4693⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5116,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,(R Z6906 u70 70),Z1114,Z1114⟩,⟨(R u108 (R u98 Z2157 98) 108),(R (R (R Z7770 u99 99) u104 104) u110 110),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,Z3271⟩,⟨⟨(R Z590 u44 44),Z5783,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1356,(R (R (R Z7098 u21 21) u85 85) u99 99),Z1356,Z1356⟩,Z2438,Z3469⟩,⟨⟨Z732,(R Z6224 u118 118),Z732,Z732⟩,⟨Z1525,(R (R Z7307 u21 21) u85 85),Z1525,Z1525⟩,Z2762,Z3750⟩,⟨⟨Z909,(R Z6624 u104 104),Z909,Z909⟩,⟨Z1655,(R (R Z7499 u21 21) u85 85),Z1655,Z1655⟩,(R u57 Z2952 57),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4804 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R (R Z6751 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1828 52),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z3070 52)⟩,⟨⟨(R u1 Z415 1),Z5431,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1194,(R (R Z6953 u70 70) u110 110),Z1194,Z1194⟩,⟨(R u108 Z2264 108),(R (R Z7815 u104 104) u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3302⟩,⟨⟨Z640,(R Z6006 u110 110),Z640,Z640⟩,⟨Z1394,Z7188,Z1394,Z1394⟩,(R (R Z2537 u97 97) u117 117),Z3566⟩,⟨⟨Z763,(R Z6370 u104 104),Z763,Z763⟩,⟨Z1552,(R Z7368 u99 99),Z1552,Z1552⟩,(R (R Z2858 u103 103) u117 117),Z3830⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4861 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1001,(R (R Z6806 u21 21) u85 85),Z1001,Z1001⟩,⟨(R u37 Z1971 37),(R (R (R Z7604 u21 21) u85 85) u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3172⟩,⟨⟨Z506,Z5495,Z506,Z506⟩,⟨Z1232,(R (R (R Z7001 u70 70) u99 99) u104 104),Z1232,Z1232⟩,Z2335,Z3359⟩,⟨⟨Z676,(R (R Z6067 u70 70) u99 99),Z676,Z676⟩,⟨(R u91 Z1428 91),(R (R (R Z7221 u21 21) u85 85) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2644 u99 99) u116 116),Z3619⟩,⟨⟨Z787,(R (R Z6442 u21 21) u85 85),Z787,Z787⟩,⟨(R u91 Z1596 91),(R (R (R Z7417 u21 21) u85 85) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2876 52),Z3883⟩⟩,⟨⟨⟨Z141,Z4962,Z141,Z141⟩,⟨(R Z1037 u116 116),(R (R Z6857 u104 104) u110 110),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2086,(R (R Z7661 u104 104) u110 110),Z2086,Z2086⟩,Z3245⟩,⟨⟨(R u91 Z555 91),Z5713,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7044 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2403,Z3420⟩,⟨⟨Z700,(R Z6146 u110 110),Z700,Z700⟩,⟨Z1503,(R Z7267 u104 104),Z1503,Z1503⟩,(R u52 Z2665 52),Z3696⟩,⟨⟨(R Z828 u72 72),(R Z6600 u99 99),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1642,(R Z7474 u110 110),Z1642,Z1642⟩,(R u121 Z2938 121),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5153,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z6914 u70 70) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2181,(R (R Z7775 u99 99) u104 104),Z2181,Z2181⟩,Z3275⟩,⟨⟨(R u108 Z595 108),Z5857,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1372 27),(R Z7109 u99 99),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2445,Z3477⟩,⟨⟨Z738,(R Z6258 u99 99),Z738,Z738⟩,⟨Z1532,(R Z7314 u110 110),Z1532,Z1532⟩,(R Z2778 u38 38),Z3763⟩,⟨⟨Z916,(R Z6628 u104 104),Z916,Z916⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7509 u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2974 121),(R (R Z4762 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4767 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,(R (R Z6723 u70 70) u104 104),Z925,Z925⟩,⟨(R u98 Z1752 98),(R (R Z7536 u99 99) u118 118),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z323 u8 8),Z5322,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1158,(R (R Z6929 u70 70) u118 118),Z1158,Z1158⟩,⟨(R u108 Z2200 108),(R Z7789 u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3282⟩,⟨⟨Z603,Z5962,Z603,Z603⟩,⟨(R u91 Z1381 91),(R (R Z7142 u99 99) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2460 u44 44),Z3536⟩,⟨⟨Z750,(R Z6282 u118 118),Z750,Z750⟩,⟨Z1539,(R (R (R Z7326 u21 21) u85 85) u110 110),Z1539,Z1539⟩,Z2813,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4811 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),(R (R Z6766 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z441 65),Z5449,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,(R (R (R (R Z6965 u21 21) u70 70) u85 85) u110 110),Z1201,Z1201⟩,⟨(R u108 Z2272 108),(R (R Z7840 u110 110) u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3314⟩,⟨⟨Z656,(R Z6030 u70 70),Z656,Z656⟩,⟨(R u27 Z1399 27),(R Z7199 u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u52 Z2554 52),Z3589⟩,⟨⟨Z770,(R (R (R Z6413 u21 21) u85 85) u99 99),Z770,Z770⟩,⟨(R u27 Z1564 27),(R Z7376 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2863,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4885 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u52 Z1007 52),(R (R (R Z6815 u21 21) u85 85) u118 118),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z2028,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2028,Z2028⟩,Z3188⟩,⟨⟨Z511,Z5505,Z511,Z511⟩,⟨(R Z1248 u72 72),(R (R Z7008 u70 70) u99 99),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R Z2353 u38 38),Z3378⟩,⟨⟨Z682,(R (R Z6092 u70 70) u118 118),Z682,Z682⟩,⟨(R Z1469 u21 21),(R Z7229 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u52 Z2651 52),Z3649⟩,⟨⟨(R Z798 u8 8),(R (R Z6569 u99 99) u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1617,(R Z7441 u118 118),Z1617,Z1617⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5085,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,(R (R (R Z6888 u21 21) u70 70) u85 85),Z1095,Z1095⟩,⟨Z2117,(R Z7679 u118 118),Z2117,Z2117⟩,Z3259⟩,⟨⟨Z566,Z5763,Z566,Z566⟩,⟨Z1330,(R (R Z7069 u21 21) u85 85),Z1330,Z1330⟩,(R (R Z2429 u103 103) u109 109),Z3436⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6198 u99 99),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1512,(R Z7284 u118 118),Z1512,Z1512⟩,(R u52 Z2670 52),Z3719⟩,⟨⟨(R u65 Z859 65),(R Z6612 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1647,(R Z7487 u118 118),Z1647,Z1647⟩,(R u121 Z2943 121),(R (R Z4748 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4784 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,Z6732,Z931,Z931⟩,⟨Z1786,(R Z7544 u104 104),Z1786,Z1786⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5375,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1174 u21 21),(R (R Z6937 u70 70) u99 99),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2252 108),(R Z7796 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3290⟩,⟨⟨(R u108 Z607 108),(R (R Z5980 u21 21) u85 85),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1385 91),(R (R Z7149 u104 104) u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u108 Z2480 108),Z3542⟩,⟨⟨Z754,(R Z6318 u104 104),Z754,Z754⟩,⟨Z1544,(R Z7337 u110 110),Z1544,Z1544⟩,Z2837,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4835 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z6777,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z7585 u21 21) u85 85) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z3123 57)⟩,⟨⟨Z455,Z5468,Z455,Z455⟩,⟨Z1219,(R (R (R Z6970 u21 21) u70 70) u85 85),Z1219,Z1219⟩,(R u37 Z2278 37),Z3319⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z6049 u21 21) u70 70) u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1404 27),(R Z7207 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2589 u116 116) u118 118),Z3598⟩,⟨⟨Z776,(R (R (R Z6418 u21 21) u85 85) u104 104),Z776,Z776⟩,⟨(R u27 Z1571 27),(R Z7403 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2869,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4894 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1018,(R Z6833 u110 110),Z1018,Z1018⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R Z7630 u21 21) u85 85) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨(R u27 Z531 27),Z5568,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1254,(R (R Z7014 u70 70) u104 104),Z1254,Z1254⟩,Z2383,Z3385⟩,⟨⟨Z686,Z6110,Z686,Z686⟩,⟨Z1477,(R Z7239 u99 99),Z1477,Z1477⟩,(R u52 Z2655 52),Z3665⟩,⟨⟨(R Z803 u8 8),(R (R Z6578 u99 99) u110 110),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1623,(R (R Z7458 u99 99) u118 118),Z1623,Z1623⟩,(R u57 Z2915 57),Z4107⟩⟩,⟨⟨⟨Z191,Z5098,Z191,Z191⟩,⟨Z1110,(R Z6902 u70 70),Z1110,Z1110⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z7703 u99 99),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,Z3265⟩,⟨⟨(R Z587 u44 44),Z5775,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1347,(R Z7087 u104 104),Z1347,Z1347⟩,(R (R Z2434 u103 103) u109 109),Z3446⟩,⟨⟨Z728,(R Z6204 u104 104),Z728,Z728⟩,⟨Z1517,(R (R Z7294 u21 21) u85 85),Z1517,Z1517⟩,(R u37 Z2708 37),Z3746⟩,⟨⟨Z887,(R Z6621 u104 104),Z887,Z887⟩,⟨Z1651,(R (R (R Z7493 u21 21) u85 85) u104 104),Z1651,Z1651⟩,(R u57 Z2948 57),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4796 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z6746,Z935,Z935⟩,⟨Z1818,(R Z7564 u118 118),Z1818,Z1818⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z406,Z5403,Z406,Z406⟩,⟨Z1183,(R (R (R Z6946 u21 21) u70 70) u85 85),Z1183,Z1183⟩,⟨(R u108 Z2259 108),(R (R Z7807 u104 104) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3298⟩,⟨⟨(R u108 Z611 108),(R Z5998 u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1391 91),(R (R Z7175 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2516 121),Z3551⟩,⟨⟨Z759,(R Z6365 u99 99),Z759,Z759⟩,⟨Z1549,(R (R Z7364 u99 99) u110 110),Z1549,Z1549⟩,(R (R Z2855 u103 103) u117 117),Z3818⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4856 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z989,Z6794,Z989,Z989⟩,⟨(R u37 Z1962 37),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z480,Z5490,Z480,Z480⟩,⟨(R Z1226 u8 8),(R (R Z6979 u70 70) u118 118),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u37 Z2291 37),Z3351⟩,⟨⟨Z673,(R Z6056 u70 70),Z673,Z673⟩,⟨(R u91 Z1424 91),(R (R Z7216 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2604 52),Z3614⟩,⟨⟨Z781,(R (R (R Z6428 u21 21) u85 85) u110 110),Z781,Z781⟩,⟨(R u91 Z1590 91),(R (R Z7412 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2873,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4901 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R (R Z6853 u99 99) u118 118),Z1029,Z1029⟩,⟨(R u57 Z2076 57),(R Z7655 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3234⟩,⟨⟨(R u91 Z548 91),Z5667,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7035 u70 70) u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2395,Z3403⟩,⟨⟨Z690,(R Z6137 u104 104),Z690,Z690⟩,⟨Z1500,(R (R Z7262 u99 99) u118 118),Z1500,Z1500⟩,(R u52 Z2661 52),Z3690⟩,⟨⟨(R Z824 u72 72),(R (R Z6592 u99 99) u118 118),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1631,(R (R Z7465 u104 104) u118 118),Z1631,Z1631⟩,(R u121 Z2930 121),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5127,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1115,(R (R Z6908 u70 70) u99 99),Z1115,Z1115⟩,⟨(R u108 (R u98 Z2158 98) 108),(R (R Z7771 u99 99) u104 104),(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,Z3272⟩,⟨⟨(R Z591 u44 44),Z5851,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1357,(R (R (R Z7099 u21 21) u85 85) u104 104),Z1357,Z1357⟩,Z2439,Z3470⟩,⟨⟨Z733,Z6238,Z733,Z733⟩,⟨Z1526,Z7308,Z1526,Z1526⟩,(R Z2774 u38 38),Z3756⟩,⟨⟨Z910,(R Z6625 u104 104),Z910,Z910⟩,⟨Z1656,(R Z7503 u99 99),Z1656,Z1656⟩,(R u57 Z2953 57),(R (R Z4758 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4806 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z947 27),(R Z6755 u99 99),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u52 Z1837 52),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u1 Z417 1),Z5432,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1195 u85 85),(R (R (R Z6959 u21 21) u70 70) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2266 108),(R (R Z7816 u104 104) u118 118),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3304⟩,⟨⟨Z642,Z6010,Z642,Z642⟩,⟨(R u27 Z1395 27),(R (R Z7189 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2541,Z3572⟩,⟨⟨Z764,(R Z6378 u110 110),Z764,Z764⟩,⟨(R u27 Z1554 27),(R (R Z7371 u104 104) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2859,Z3833⟩⟩,⟨⟨⟨Z88,(R (R Z4863 u8 8) u72 72),Z88,Z88⟩,⟨(R u52 Z1002 52),(R (R Z6807 u21 21) u85 85),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z7606 u21 21) u85 85) u104 104) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3173⟩,⟨⟨Z507,Z5499,Z507,Z507⟩,⟨Z1234,(R (R (R Z7003 u70 70) u99 99) u110 110),Z1234,Z1234⟩,Z2341,Z3372⟩,⟨⟨Z678,(R (R Z6071 u70 70) u104 104),Z678,Z678⟩,⟨(R u91 Z1429 91),(R (R Z7222 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2645 u99 99) u116 116),Z3620⟩,⟨⟨Z789,(R (R Z6444 u21 21) u85 85),Z789,Z789⟩,⟨(R u91 Z1597 91),(R (R (R Z7420 u21 21) u85 85) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2877 52),Z3884⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4975,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1038 u116 116),(R Z6858 u104 104),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2093 121),(R Z7662 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3246⟩,⟨⟨(R u91 Z557 91),Z5734,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7045 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2404,Z3425⟩,⟨⟨Z703,(R Z6158 u118 118),Z703,Z703⟩,⟨Z1505,(R (R Z7269 u104 104) u118 118),Z1505,Z1505⟩,(R u52 Z2666 52),Z3706⟩,⟨⟨(R Z829 u72 72),(R (R Z6605 u104 104) u110 110),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1643,(R (R Z7476 u110 110) u118 118),Z1643,Z1643⟩,(R u121 Z2939 121),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5154,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z6919 u21 21) u70 70) u85 85),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z2188,(R (R (R Z7784 u99 99) u110 110) u118 118),Z2188,Z2188⟩,Z3277⟩,⟨⟨Z596,Z5863,Z596,Z596⟩,⟨(R u27 Z1377 27),(R Z7110 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2449,Z3483⟩,⟨⟨Z739,(R Z6261 u104 104),Z739,Z739⟩,⟨Z1533,(R Z7317 u118 118),Z1533,Z1533⟩,(R Z2779 u38 38),Z3764⟩,⟨⟨Z918,(R (R Z6664 u110 110) u118 118),Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7516 u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2976 121),(R (R Z4763 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20565 ok20565)
