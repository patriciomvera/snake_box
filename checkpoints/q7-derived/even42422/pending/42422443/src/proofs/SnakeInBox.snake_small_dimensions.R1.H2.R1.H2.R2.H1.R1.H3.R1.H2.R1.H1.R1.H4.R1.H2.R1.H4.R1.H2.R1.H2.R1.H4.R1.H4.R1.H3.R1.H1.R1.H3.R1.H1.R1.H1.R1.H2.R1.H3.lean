import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9445872510601273245884) (lf 8707854082677108604960) (lf 90117)) (node (lf 57727649128485) (lf 1008913530189774888) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 12013797408) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7181492323) (lf 96766418878476) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288457229) (lf 3277077) (lf 15972810832) (lf 3288457229)) (node (lf 8781505959783715618958) (lf 1008916280780783688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448781) (lf 135804584968280) (lf 5436448781) (lf 5436448781)) (node (lf 13282196222757233557544) (lf 6936669404126758780942) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 828750302635278484) (lf 3162443) (lf 120952453791812) (lf 828750302635278484)) (node (lf 1564823) (lf 9298059825442386935848) (lf 1564823) (lf 1564823)) (node (lf 103367511405016791359471638) (lf 87965493886984) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040960233) (lf 720657308803399700) (lf 16040960233) (lf 16040960233))) (node (node (lf 6509830175) (lf 3408249) (lf 6509830175) (lf 6509830175)) (node (lf 139101174472877) (lf 9150593983432754987092) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353237) (lf 140746078945288) (lf 16980353237) (lf 16980353237)) (node (lf 2040055) (lf 792718202181648410) (lf 2040055) (lf 2040055)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 792723700276658212) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1035935128222482476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 1071955128611618852) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280612) (lf 8117360102938608271372) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219401) (lf 3309861) (lf 990888681219326000) (lf 5436219401)) (node (lf 106114751783081) (lf 1008923977362178134) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 990868890009567240) (lf 7449731143) (lf 7449731143)) (node (lf 9150634525732254580904) (lf 8560027918612425900046) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805797005) (lf 3408215) (lf 8191345269503022563398) (lf 10805797005)) (node (lf 8120639513) (lf 8412616112101741101100) (lf 8120639513) (lf 8120639513)) (node (lf 48934106505241) (lf 990882084149297160) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007733) (lf 129752305074196) (lf 1007733) (lf 1007733))) (node (node (lf 1008911880453079192) (lf 3441023) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341871) (lf 98418102239240) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862815) (lf 6051171644292049518604) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056315) (lf 90170691190816) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 141304359002305) (lf 103365904662576) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 878304193998700596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333810761) (lf 1112497971423395888) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099008067021611172) (lf 8560181039900245147660) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 14295441557) (lf 3522869) (lf 990888681219489840) (lf 14295441557)) (node (lf 33538661720085) (lf 1135033563021803622) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 78071231266824) (lf 14430150867) (lf 14430150867)) (node (lf 13429788191944845590572) (lf 8707655914397899292686) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14832607381) (lf 3440993) (lf 1062970465587003472) (lf 14832607381)) (node (lf 855787295844221082) (lf 9371846808334429126708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8255152219) (lf 891809487940616200) (lf 8255152219) (lf 8255152219)) (node (lf 2056403) (lf 8117459186528457113620) (lf 2056403) (lf 2056403))) (node (node (lf 88255274414894044227608580) (lf 900827138058944536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862534689) (lf 806234502648332300) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010329689) (lf 9445399575458545303564) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889607277) (lf 120957017227296) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1155211) (lf 3260675) (lf 13288128580) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1026927929907249210) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876635) (lf 5369266227) (lf 876635) (lf 876635)) (node (lf 9076870068535266394278) (lf 8191345237617185357836) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671546503) (lf 3440961) (lf 8781541995173441486908) (lf 10671546503)) (node (lf 466983) (lf 8265105198911463276568) (lf 466983) (lf 466983)) (node (lf 102762974726248130400632852) (lf 1153002877057400840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438324327) (lf 78071231807502) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 122606352326811) (lf 3244397) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658630518499585720364) (lf 8265105225299742343240) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 68725987057755) (lf 129749620391944) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852433461) (lf 9445453626350655242266) (lf 7852433461) (lf 7852433461))) (node (node (lf 3154452519) (lf 954870333990141982) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 1153019920293822476) (lf 141300197695649) (lf 141300197695649)) (node (lf 106390194929471084095537184) (lf 720652912099065868) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067049149) (lf 87966836359200) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747966) (lf 9445795903220870905888) (lf 77978150488493595035746308)) (node (lf 89462576903014139050622984) (lf 1135014319756378152) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 97926681115943859833552900) (lf 135800424103968) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772442787) (lf 9395896332) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435940873) (lf 3408153) (lf 122060555403356) (lf 5435940873)) (node (lf 35737416622125) (lf 1135017070347386952) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315628109) (lf 639588113840177160) (lf 7315628109) (lf 7315628109)) (node (lf 16712016103) (lf 87970459942926) (lf 16712016103) (lf 16712016103))) (node (node (lf 101165808427158) (lf 3342667) (lf 1044956066809086020) (lf 101165808427158)) (node (lf 2023575) (lf 9298185926231953539112) (lf 2023575) (lf 2023575)) (node (lf 1108007568553951382) (lf 990879885126008840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16040927409) (lf 6493992585651732906004) (lf 16040927409) (lf 16040927409))) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091061) (lf 9150621013826612281444) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 129749620555784) (lf 69825498701915) (lf 69825498701915)) (node (lf 2039929) (lf 84667764604954) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 70927023841345) (lf 846766894463025188) (lf 4630585349)) (node (lf 1044936280432255140) (lf 878300895061114926) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 48933703852103) (lf 1466436) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304034852) (lf 8781442889593360089100) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 10403094675) (lf 3457321) (lf 1071953475719954480) (lf 10403094675)) (node (lf 11879686313) (lf 1135024766928781398) (lf 11879686313) (lf 11879686313)) (node (lf 7449731087) (lf 1071933684510195720) (lf 7449731087) (lf 7449731087)) (node (lf 8255299691) (lf 9530114062) (lf 8255299691) (lf 8255299691))) (node (node (lf 14832328853) (lf 3539287) (lf 8707863110767084290118) (lf 14832328853)) (node (lf 16711622837) (lf 9298276000423524368428) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332377) (lf 12616957960) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007699) (lf 792714903646765076) (lf 1007699) (lf 1007699))) (node (node (lf 15235063971) (lf 107213658325003) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 108856349188104) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194702) (lf 7305550241306580729868) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833435) (lf 738678305187987488) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 11208351879) (lf 17249067201) (lf 11811881008) (lf 11208351879)) (node (lf 103915728511117) (lf 963877534721294388) (lf 103915728511117) (lf 103915728511117)) (node (lf 15570903238) (lf 103358656905267) (lf 15570903238) (lf 15570903238)) (node (lf 61029942616135) (lf 76971720179724) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283269) (lf 3473719) (lf 8191345257408394657840) (lf 117110136283269)) (node (lf 103916265447589) (lf 1144052856904466556) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 693635708220506120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788191944442740780) (lf 8560136005003482988558) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 990895282853200012) (lf 3391845) (lf 1071978764487606352) (lf 990895282853200012)) (node (lf 1126004372998078618) (lf 9298023806540972556346) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087579) (lf 1062946276330831880) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 1062930883168305172) (lf 1728691) (lf 1728691))) (node (node (lf 125905692598437) (lf 1026927927625547800) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 806241099718197260) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010329633) (lf 693631313797922828) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889361469) (lf 130852622024736) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 9887797121270128132100) (lf 3547567) (lf 15570108484) (lf 9887797121270128132100)) (node (lf 11142112670088899641358) (lf 1144021520219095098) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794253) (lf 135805256138820) (lf 1794253) (lf 1794253)) (node (lf 1908841) (lf 8560289126291302236172) (lf 1908841) (lf 1908841))) (node (node (lf 18143619751945) (lf 3547567) (lf 108857557303364) (lf 18143619751945)) (node (lf 516119) (lf 9372080980121890029592) (lf 516119) (lf 516119)) (node (lf 121510330785941) (lf 84666958954504) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584176538449985582) (lf 999877188910776334) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 122608365609119) (lf 3162479) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187757) (lf 9150593976835685220424) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839492374438441861204) (lf 990900775847247880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114357) (lf 738675007189975066) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745435815) (lf 1035935127282958366) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 792711603165724686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212065) (lf 8781370831999322030092) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653533) (lf 8117459193125526880288) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597573) (lf 141304358985951) (lf 11006509092) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 878304193461829676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 56629748359175) (lf 846775147242684452) (lf 56629748359175) (lf 56629748359175)) (node (lf 57731139264581) (lf 127552744914956) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 2214699017) (lf 3522841) (lf 129757271130206) (lf 2214699017)) (node (lf 4362477615) (lf 1144024269602144328) (lf 4362477615) (lf 4362477615)) (node (lf 14832738445) (lf 738667307118723080) (lf 14832738445) (lf 14832738445)) (node (lf 16712016101) (lf 720654011610693646) (lf 16712016101) (lf 16712016101))) (node (node (lf 50031738740763) (lf 3260753) (lf 999907975236288582) (lf 50031738740763)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 1071944679626637320) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248919729) (lf 96766955749396) (lf 17248919729) (lf 17248919729))) (node (node (lf 15100813471) (lf 3375485) (lf 15100813471) (lf 15100813471)) (node (lf 4362592315) (lf 98415820259336) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451415) (lf 1062970465587003400) (lf 69825364451415) (lf 69825364451415)) (node (lf 113643749955258445950812216) (lf 990876586591518746) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483200005) (lf 70926889590881) (lf 90165859614756) (lf 2483200005)) (node (lf 59926672416805) (lf 954870335063883822) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964745) (lf 2023504) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 76971183210508) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10182836929063844724740) (lf 3359023) (lf 8560181059691454447664) (lf 10182836929063844724740)) (node (lf 434227) (lf 1117015865977405536) (lf 434227) (lf 434227)) (node (lf 16040845519) (lf 720654007852449800) (lf 16040845519) (lf 16040845519)) (node (lf 16040943843) (lf 129751902421006) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805747853) (lf 3277149) (lf 120952453791824) (lf 10805747853)) (node (lf 12416524441) (lf 8412616113201252728878) (lf 12416524441) (lf 12416524441)) (node (lf 66526963769417) (lf 720904) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023669) (lf 8781442893991406600212) (lf 2023669) (lf 2023669))) (node (node (lf 55528894275619) (lf 878288798956634136) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 16576544776) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918370892693662) (lf 8781289767206029213708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599003) (lf 8707601881097975398432) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2751668233) (lf 141304224751809) (lf 12617023548) (lf 2751668233)) (node (lf 130304812884133) (lf 1116999922052169780) (lf 130304812884133) (lf 130304812884133)) (node (lf 1900745) (lf 1112497972228702268) (lf 1900745) (lf 1900745)) (node (lf 108203214782563847118798886) (lf 1062926485121794060) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5838675991) (lf 3391803) (lf 990895278289092668) (lf 5838675991)) (node (lf 134702859460773) (lf 7896107267041817853976) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 792714901499052040) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906676909) (lf 990869989521653774) (lf 15906676909) (lf 15906676909))) (node (node (lf 18144022454295) (lf 3359079) (lf 999920069864292440) (lf 18144022454295)) (node (lf 68723839311931) (lf 8265042170506912530496) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853147) (lf 990895278289027080) (lf 14832853147) (lf 14832853147)) (node (lf 8121131109) (lf 1062930883168370708) (lf 8121131109) (lf 8121131109))) (node (node (lf 125906229436549) (lf 1144021517937393688) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 891811141905858572) (lf 106115691421857) (lf 106115691421857)) (node (lf 70925010313297) (lf 8781343810401557757964) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672121417788) (lf 792721501253402656) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 3154370575) (lf 3178765) (lf 13288210502) (lf 3154370575)) (node (lf 105015240155279) (lf 1008913531800387648) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794243) (lf 990900781685899334) (lf 1794243) (lf 1794243)) (node (lf 66527500755017) (lf 8707908114877520871436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 48930482233353) (lf 3260741) (lf 1153030364848504900) (lf 48930482233353)) (node (lf 1564857) (lf 7379472340983537303592) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364884) (lf 990876586591076360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16040911055) (lf 84672327663636) (lf 16040911055) (lf 16040911055))) (node (node (lf 8191075032088930599054) (lf 3309935) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 9150611991234194735176) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218715) (lf 1071965570347876360) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443547861) (lf 10335420442) (lf 16443547861) (lf 16443547861))) (node (node (lf 15503515811) (lf 878296496611885096) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 806234503185203220) (lf 1597507) (lf 1597507)) (node (lf 123709958095008) (lf 6936714439023520940044) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527037) (lf 999887084515360800) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597579) (lf 9445881521099734106334) (lf 6936768495413189017636) (lf 1597579)) (node (lf 101716705222821) (lf 954870334929666092) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 891811143516471332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930430971941) (lf 6936768482219049484300) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5436088333) (lf 3359007) (lf 8707709976285125509168) (lf 5436088333)) (node (lf 4362477609) (lf 1035944475614822484) (lf 4362477609) (lf 4362477609)) (node (lf 6376005711) (lf 76970377445384) (lf 6376005711) (lf 6376005711)) (node (lf 16712016073) (lf 6493992582353198022670) (lf 16712016073) (lf 16712016073))) (node (node (lf 12550660251) (lf 3473749) (lf 1153030364848586822) (lf 12550660251)) (node (lf 4362543129) (lf 9150449846254446313516) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348809) (lf 90164517175304) (lf 53332287348809) (lf 53332287348809)) (node (lf 130857723297968) (lf 9932832788) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12953329817) (lf 3539325) (lf 12953329817) (lf 12953329817)) (node (lf 4228341807) (lf 98417296834568) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 1071978764487606280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445854497302812360888) (lf 1071941381092147226) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074117765) (lf 14167680482238421270592) (lf 999889283538616356) (lf 11074117765)) (node (lf 33538124849165) (lf 1035935128356700206) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 15973376110) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041039229092) (lf 891789697402585100) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117108257235091) (lf 3391797) (lf 990888681219424304) (lf 117108257235091)) (node (lf 1532083) (lf 1117018065000661092) (lf 1532083) (lf 1532083)) (node (lf 6510223433) (lf 846754799297871880) (lf 6510223433) (lf 6510223433)) (node (lf 68726792478821) (lf 792711605111881742) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14832377997) (lf 3211615) (lf 130849266401360) (lf 14832377997)) (node (lf 34638710399003) (lf 9297996781644673400884) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 15838576648) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007219) (lf 81369766592532) (lf 2007219) (lf 2007219))) (node (node (lf 55528894308389) (lf 878300893584719896) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 140749501890568) (lf 1581121) (lf 1581121)) (node (lf 53332690051153) (lf 7305577262904345001996) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 10737975328) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869319544422404) (lf 17249018049) (lf 120958896275516) (lf 79791760605869319544422404)) (node (lf 1062952877965025444) (lf 900827140340645946) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 630795) (lf 1044938479656304700) (lf 630795) (lf 630795)) (node (lf 131407143526599) (lf 1044912086343942156) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893319) (lf 3326269) (lf 891816085681651772) (lf 10268893319)) (node (lf 9002857885867424759956) (lf 9371846792941266337816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 990873288056143880) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590573) (lf 891790796914212878) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882915343) (lf 3539303) (lf 1153043558988234840) (lf 52228882915343)) (node (lf 35738221977645) (lf 9298167925027583557696) (lf 35738221977645) (lf 35738221977645)) (node (lf 14698569883) (lf 5906137096) (lf 14698569883) (lf 14698569883)) (node (lf 8389566549) (lf 87971265249306) (lf 8389566549) (lf 8389566549))) (node (node (lf 8412526037914533249156) (lf 878300893987373086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 135799081992204) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332287299617) (lf 6936696424625011425292) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224768221) (lf 846764695439769632) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 927837191354310794) (lf 3326221) (lf 14764703824) (lf 927837191354310794)) (node (lf 855780697969049742) (lf 1135014321366990912) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 127555362160720) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 6493920524759159963662) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 84628054252200188107210760) (lf 3211591) (lf 127550328799300) (lf 84628054252200188107210760)) (node (lf 1564851) (lf 8412580081105698816040) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 1153006175592333320) (lf 1761367) (lf 1761367)) (node (lf 16040714415) (lf 6051252713483388846100) (lf 16040714415) (lf 16040714415))) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 9372062992111659581512) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103322218709) (lf 122052099571720) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 129752707727386) (lf 991351) (lf 991351))) (node (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 135799618863124) (lf 1728707) (lf 1728707)) (node (lf 140752589652128) (lf 738667310608580620) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872513900345131196) (lf 999887084515426336) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 9445723845626832846880) (lf 155653)) (node (lf 31338833158153) (lf 1026927928699289640) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926090784102505085681668) (lf 16577200160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 103363488743436) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435940877) (lf 3293461) (lf 17180917840) (lf 5435940877)) (node (lf 1071961176664227982) (lf 1026930679290298440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241755205) (lf 135805524607064) (lf 6241755205) (lf 6241755205)) (node (lf 15638257893) (lf 693632413309550606) (lf 15638257893) (lf 15638257893))) (node (node (lf 87971199107220) (lf 3195211) (lf 127550328864836) (lf 87971199107220)) (node (lf 2023615) (lf 9371846801737359360040) (lf 2023615) (lf 2023615)) (node (lf 103367511432038939215052822) (lf 891800691847462920) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248936173) (lf 720657309608706068) (lf 17248936173) (lf 17248936173))) (node (node (lf 53330676293663) (lf 3424633) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980123837) (lf 9298185950421209350228) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 120952453791752) (lf 16980353229) (lf 16980353229)) (node (lf 2089207) (lf 8191147086930162090010) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1089541) (lf 2105473) (lf 8117360116132747804708) (lf 1089541)) (node (lf 1044931881915957412) (lf 1116999921515298860) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 1153019921904435236) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598382910851810972958756) (lf 8191147079233580695564) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5436219425) (lf 3375401) (lf 999895880608284720) (lf 5436219425)) (node (lf 11879702697) (lf 1026938375871692886) (lf 11879702697) (lf 11879702697)) (node (lf 5302181903) (lf 999876089398525960) (lf 5302181903) (lf 5302181903)) (node (lf 1925227) (lf 8707601871202370748430) (lf 1925227) (lf 1925227))) (node (node (lf 12684894363) (lf 3424599) (lf 8707854103567829532742) (lf 12684894363)) (node (lf 12953526453) (lf 8486403088396713525292) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882073) (lf 999889283538255880) (lf 66526426882073) (lf 66526426882073)) (node (lf 958563) (lf 130851816718356) (lf 958563) (lf 958563))) (node (node (lf 2617548835) (lf 3506559) (lf 2617548835) (lf 2617548835)) (node (lf 8523341855) (lf 135801497583624) (lf 8523341855) (lf 8523341855)) (node (lf 122610245099679) (lf 78074720927756) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523849851) (lf 6493992592248802672672) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4764803079) (lf 17249067257) (lf 11811717168) (lf 4764803079)) (node (lf 103915728511141) (lf 878307492533633076) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852041) (lf 98418102501424) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 8707754992490189996044) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3359031) (lf 999895880608448560) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 1144040762276560998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 990869989521211400) (lf 14295916691) (lf 14295916691)) (node (lf 13429720636300764741676) (lf 8781442890692871716878) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14832607373) (lf 3490145) (lf 1153042459476590672) (lf 14832607373)) (node (lf 1126004373065261234) (lf 9298167918430513791028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869851) (lf 96762392346632) (lf 6241869851) (lf 6241869851)) (node (lf 2056371) (lf 81369766690836) (lf 2056371) (lf 2056371))) (node (node (lf 99517413499043) (lf 954870333587488792) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862469153) (lf 1112479277309526028) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690018337) (lf 84671790792716) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889558125) (lf 122056528871456) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1171595) (lf 3318163) (lf 655428) (lf 1171595)) (node (lf 1433647) (lf 1035935129162006586) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385855844362) (lf 12013142084) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9076843046387410583718) (lf 8560280119092047478796) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429708439) (lf 3473729) (lf 9445624781828193304636) (lf 14429708439)) (node (lf 466967) (lf 9150548914451132366872) (lf 466967) (lf 466967)) (node (lf 102762974708232082422267924) (lf 738675003700232200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438291503) (lf 990869989521752078) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521357582479) (lf 3260781) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126696767532) (lf 9150548940839411433544) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 68725987057749) (lf 140746078846984) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980582645) (lf 6493992588950267789338) (lf 16980582645) (lf 16980582645))) (node (node (lf 6912548903) (lf 963877533244899358) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 806234502782550030) (lf 141300197630113) (lf 141300197630113)) (node (lf 106390194929471083827036192) (lf 8191075021639542636556) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224719085) (lf 990879885126303776) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 96768029491236) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 1144021519011135528) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630279) (lf 135800424169504) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 9395961868) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288604687) (lf 3424537) (lf 127558113624156) (lf 3288604687)) (node (lf 3288719405) (lf 1144024264971190283) (lf 3288719405) (lf 3288719405)) (node (lf 6241755149) (lf 666609712007053320) (lf 6241755149) (lf 6241755149)) (node (lf 15638257865) (lf 6493974567954688507918) (lf 15638257865) (lf 15638257865))) (node (node (lf 101165808427156) (lf 3178833) (lf 1062970465587003460) (lf 101165808427156)) (node (lf 9076653869361316282518) (lf 9150620980841263448104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108003719927611542) (lf 999887084514967560) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248936113) (lf 738671707312914452) (lf 17248936113) (lf 17248936113))) (node (node (lf 6510092321) (lf 3539321) (lf 6510092321) (lf 6510092321)) (node (lf 16980091053) (lf 98415686025224) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701911) (lf 130849266401288) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621024345) (lf 990876586591420442) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1409392645) (lf 70927023808609) (lf 8707709969688055742500) (lf 1409392645)) (node (lf 1417261) (lf 878304193596047406) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 2023492) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132963) (lf 846753700323491852) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 7748434236364146507923) (lf 3522857) (lf 891809488611885104) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 1144031966183538774) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 1152998479010824200) (lf 14966972615) (lf 14966972615)) (node (lf 16040960235) (lf 9530179598) (lf 16040960235) (lf 16040960235))) (node (node (lf 12684845197) (lf 3211609) (lf 8781650087062056714310) (lf 12684845197)) (node (lf 12953526441) (lf 9372062976718496792620) (lf 12953526441) (lf 12953526441)) (node (lf 66526426865737) (lf 557064) (lf 66526426865737) (lf 66526426865737)) (node (lf 811091) (lf 792714904183635988) (lf 811091) (lf 811091))) (node (node (lf 1017911383462019235) (lf 107214061027339) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 108863664209928) (lf 17114341567) (lf 17114341567)) (node (lf 8265145767599913156766) (lf 639588118269378572) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833403) (lf 738678305724858400) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 141304358772929) (lf 120958090969136) (lf 13355835527)) (node (lf 130304812916909) (lf 1008913530995081268) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646790) (lf 103366106054716) (lf 1646790) (lf 1646790)) (node (lf 61029808365639) (lf 990868890010124300) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230218758660702340) (lf 3506487) (lf 8781695110963702595632) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 7822194189957278826520) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 720657306387382280) (lf 1744981) (lf 1744981)) (node (lf 16980484331) (lf 8781496933888400261134) (lf 16980484331) (lf 16980484331))) (node (node (lf 990895282450497676) (lf 3424613) (lf 1153043558988234832) (lf 990895282450497676)) (node (lf 1548349) (lf 7822320309438543102010) (lf 1548349) (lf 1548349)) (node (lf 14967087323) (lf 1071953475719790600) (lf 14967087323) (lf 14967087323)) (node (lf 9224480056518695862450) (lf 1071938082557263892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 125906229469349) (lf 1035935126880305176) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288176160) (lf 1112485874379390988) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332555800657) (lf 693631314334793740) (lf 53332555800657) (lf 53332555800657)) (node (lf 68726792364093) (lf 140748226822176) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11610988677) (lf 3383707) (lf 15838576708) (lf 11610988677)) (node (lf 11142328850567662002214) (lf 900827140743299136) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925325) (lf 135805658841156) (lf 1925325) (lf 1925325)) (node (lf 66527500755045) (lf 8707863078881247084556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 31338296188949) (lf 3178821) (lf 990900775847247940) (lf 31338296188949)) (node (lf 319511) (lf 7822320294045380313118) (lf 319511) (lf 319511)) (node (lf 134705007206549) (lf 891797393312530440) (lf 134705007206549) (lf 134705007206549)) (node (lf 13503584176538181550126) (lf 8560280120191559106574) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 122606218076303) (lf 3211631) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559227) (lf 9298167929425630068808) (lf 12953559227) (lf 12953559227)) (node (lf 12839492374438441861196) (lf 999907975236206600) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980549861) (lf 96767358402586) (lf 16980549861) (lf 16980549861))) (node (node (lf 11342766215) (lf 1116999920575774750) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 806241099852414990) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490593) (lf 9445453618654073847820) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224653501) (lf 8707755003485306273824) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1204359) (lf 141304358887647) (lf 120957285662756) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 878307491996762156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 98531217821735768226848834) (lf 98417297096740) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930162520101) (lf 129751768203276) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 3288440841) (lf 3162395) (lf 130856782774366) (lf 3288440841)) (node (lf 35737416605737) (lf 963886881576763476) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480269) (lf 9395339272) (lf 15906480269) (lf 15906480269)) (node (lf 15638241481) (lf 8560009904213916385294) (lf 15638241481) (lf 15638241481))) (node (node (lf 10404368998033136959498) (lf 3293521) (lf 1044943972181082182) (lf 10404368998033136959498)) (node (lf 3825639449) (lf 7084387488397454164012) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 1153009474127265800) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248886961) (lf 9932668948) (lf 17248886961) (lf 17248886961))) (node (node (lf 106113677910169) (lf 3391869) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 78073311641608) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 1071977664975962120) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643491687329514818043960) (lf 999883785980477466) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630683653) (lf 70926889590849) (lf 990882084149559332) (lf 4630683653)) (node (lf 33538393350157) (lf 963877534318641198) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259986953) (lf 2023512) (lf 57729259986953) (lf 57729259986953)) (node (lf 134705812644005) (lf 76971720081420) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10182981044251920580612) (lf 3440943) (lf 8707755012281399296048) (lf 10182981044251920580612)) (node (lf 483379) (lf 1135030264486920288) (lf 483379) (lf 483379)) (node (lf 14966972559) (lf 738668406630367240) (lf 14966972559) (lf 14966972559)) (node (lf 16846282987) (lf 130851414065166) (lf 16846282987) (lf 16846282987))) (node (node (lf 12684894357) (lf 3293533) (lf 122052099637328) (lf 12684894357)) (node (lf 16711622825) (lf 9371846805035894243374) (lf 16711622825) (lf 16711622825)) (node (lf 53332287234073) (lf 14764703752) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056437) (lf 846758098370002964) (lf 2056437) (lf 2056437))) (node (node (lf 29140078370853) (lf 878294296514854936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 122057803939848) (lf 12819226783) (lf 12819226783)) (node (lf 9371950412022486253726) (lf 9445372553860781031436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980598971) (lf 9445471644047699640352) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4899151881) (lf 17249050849) (lf 108864268189756) (lf 4899151881)) (node (lf 130303739076749) (lf 1135014320561684532) (lf 130303739076749) (lf 130303739076749)) (node (lf 647245) (lf 135802303217724) (lf 647245) (lf 647245)) (node (lf 108203214755541699262988326) (lf 1152998479011381260) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5838725143) (lf 3440955) (lf 1044938474622844988) (lf 5838725143)) (node (lf 134702322458773) (lf 8265042148516679974936) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076869) (lf 891794094777597960) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980484301) (lf 1044913185855406094) (lf 16980484301) (lf 16980484301))) (node (node (lf 18144022454287) (lf 3408231) (lf 1062970465587003480) (lf 18144022454287)) (node (lf 33539064504365) (lf 8412616123096857378880) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070931) (lf 999902477677985800) (lf 14967070931) (lf 14967070931)) (node (lf 8121131093) (lf 8707854076080038838292) (lf 8121131093) (lf 8121131093))) (node (node (lf 6641602578041397330052) (lf 878294296917508126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 1112497969007476748) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332555735073) (lf 6051252709085342334988) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852565098911132447113276) (lf 8117360113933724549152) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 783713206178758790) (lf 3195149) (lf 120959567364166) (lf 783713206178758790)) (node (lf 131403519221903) (lf 1026927930309902400) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925315) (lf 1112510067527876678) (lf 1925315) (lf 1925315)) (node (lf 66527500754985) (lf 8781695091172493295628) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 84626873552489231146975240) (lf 3293509) (lf 5906235460) (lf 84626873552489231146975240)) (node (lf 1515687) (lf 7379481348182792060968) (lf 1515687) (lf 1515687)) (node (lf 134154714497172) (lf 999883785980035080) (lf 134154714497172) (lf 134154714497172)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107373) (lf 9371972920119112007752) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1153030364848504840) (lf 15101305051) (lf 15101305051)) (node (lf 16443547829) (lf 120956614574106) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745419399) (lf 878297596123529256) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 12013699092) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 738667309266403340) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664395965) (lf 1044923081460154400) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1335443) (lf 9445881521099734106302) (lf 792723698934480932) (lf 1335443)) (node (lf 128104984289445) (lf 963877534184423468) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 98417297195044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 792710504794947596) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219405) (lf 3440927) (lf 891809487940780080) (lf 5436219405)) (node (lf 11215908654132681343016) (lf 1117009268907638868) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747535) (lf 891789696731021320) (lf 7449747535) (lf 7449747535)) (node (lf 16712016041) (lf 738668408778031118) (lf 16712016041) (lf 16712016041))) (node (node (lf 120409073901723) (lf 3490133) (lf 1044943972181147718) (lf 120409073901723)) (node (lf 8120705081) (lf 9298023798844391161900) (lf 8120705081) (lf 8120705081)) (node (lf 66526963769431) (lf 891802890870751240) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753462198448) (lf 120956211920916) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 15100813465) (lf 3359103) (lf 15100813465) (lf 15100813465)) (node (lf 4228341791) (lf 417800) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424395685918) (lf 1153043558988234760) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153058410315284664) (lf 1153006175592775706) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11074183301) (lf 141304359002361) (lf 1044925280483409956) (lf 11074183301)) (node (lf 59927477723173) (lf 1116999921649516590) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333745221) (lf 17181335680) (lf 57730333745221) (lf 57730333745221)) (node (lf 1062977070778040484) (lf 891789697939456012) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14295408787) (lf 3424565) (lf 1044931877553176624) (lf 14295408787)) (node (lf 1466531) (lf 1135032463510175844) (lf 1466531) (lf 1466531)) (node (lf 12396644407632502292552) (lf 78069889089544) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68726792429645) (lf 792711605648752654) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14832607393) (lf 3277151) (lf 140746079010896) (lf 14832607393)) (node (lf 67624059232283) (lf 8265006135112823734324) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 15972810760) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 1044916484390289428) (lf 2056439) (lf 2056439))) (node (node (lf 55528894341157) (lf 878304192119652376) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 806222408020246540) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010329693) (lf 666609716033650700) (lf 70925010329693) (lf 70925010329693)) (node (lf 16846119099) (lf 108862389141536) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 106507) (lf 17248821441) (lf 122058407919676) (lf 106507)) (node (lf 1062946280693858444) (lf 954870335869190202) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745551) (lf 1071960077420576828) (lf 745551) (lf 745551)) (node (lf 131407143526567) (lf 1062926485121859596) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14429659287) (lf 3350935) (lf 8117459208518689669180) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 7896161310237346398232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 999880487445102600) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127393965) (lf 891790797451083790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86440483642843358226989070) (lf 3309929) (lf 1062977062656868440) (lf 86440483642843358226989070)) (node (lf 68723839311925) (lf 8265096218100487585864) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846119067) (lf 120952453627912) (lf 16846119067) (lf 16846119067)) (node (lf 8389566517) (lf 6936696432321592819738) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412526040113556504708) (lf 878304192522305566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 999897532962947084) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010280481) (lf 720652910756888588) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224768189) (lf 7305757417884556427296) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7600842271574514024582) (lf 3178773) (lf 14898937936) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 1144021520621748288) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448837) (lf 129754385449040) (lf 5436448837) (lf 5436448837)) (node (lf 57731139051561) (lf 8117234003248553295886) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 84628054252200188107194376) (lf 3227975) (lf 129749620490308) (lf 84628054252200188107194376)) (node (lf 1466535) (lf 8412616109902717845544) (lf 1466535) (lf 1466535)) (node (lf 52232775721031) (lf 738678302235164680) (lf 52232775721031) (lf 52232775721031)) (node (lf 131407411994799) (lf 87970862596116) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 35736342749209) (lf 3539315) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559221) (lf 9372081006510169096264) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 127550328799240) (lf 15101305045) (lf 15101305045)) (node (lf 1040503) (lf 130852219371546) (lf 1040503) (lf 1040503))) (node (node (lf 22542605918217) (lf 900827139132686376) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 12013748250) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 8117306059743079727116) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345000124) (lf 1062937480238137376) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 155655) (lf 70927023726687) (lf 9445732852826087604256) (lf 155655)) (node (lf 57727112224777) (lf 1035935127954047016) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 1112485875721568288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 9395798028) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214715401) (lf 3326229) (lf 14764703832) (lf 2214715401)) (node (lf 1450033) (lf 1035937878545055816) (lf 1450033) (lf 1450033)) (node (lf 7315497029) (lf 1044957171353976926) (lf 7315497029) (lf 7315497029)) (node (lf 136904835916005) (lf 693632413846421518) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 828750302635278484) (lf 3260747) (lf 129749620555844) (lf 828750302635278484)) (node (lf 1368215) (lf 8486529186987256873000) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 87966299193352) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040960177) (lf 8560009907512451268628) (lf 16040960177) (lf 16040960177))) (node (node (lf 4362346521) (lf 3449251) (lf 4362346521) (lf 4362346521)) (node (lf 12685058221) (lf 9150593984532266614870) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976811344076) (lf 122052099637256) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 8781442897289941483546) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409359877) (lf 70927023841401) (lf 8191147092427720228900) (lf 1409359877)) (node (lf 1044936279962468516) (lf 1135014320024813612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 12013928496) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678058756990325784612) (lf 8560081960708442816524) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812111379) (lf 3408169) (lf 1044931877553078320) (lf 1812111379)) (node (lf 12953460911) (lf 1035945575126450262) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 1044912086343319560) (lf 7449862223) (lf 7449862223)) (node (lf 7449976939) (lf 96766553096206) (lf 7449976939) (lf 7449976939))) (node (node (lf 14832378011) (lf 3473751) (lf 8781641079862801956934) (lf 14832378011)) (node (lf 12416622761) (lf 9150485875051465343020) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332425) (lf 1153011673150554120) (lf 53332287332425) (lf 53332287332425)) (node (lf 958547) (lf 792714902841458708) (lf 958547) (lf 958547))) (node (node (lf 6644080675) (lf 3539327) (lf 6644080675) (lf 6644080675)) (node (lf 12953575611) (lf 103366105989128) (lf 12953575611) (lf 12953575611)) (node (lf 122609976598687) (lf 6493893502061884063756) (lf 122609976598687) (lf 122609976598687)) (node (lf 8389615723) (lf 6936714450018637217824) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4764852231) (lf 141304358969537) (lf 108863462883376) (lf 4764852231)) (node (lf 97318390243469) (lf 900827139937992756) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 135801497845808) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616163) (lf 8781541968785162420236) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 117110136316053) (lf 3408183) (lf 1062946276331159600) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 1135043458626453624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 1062927584632881160) (lf 14698602707) (lf 14698602707)) (node (lf 13429788191944845393964) (lf 846754799835119630) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 846764701211852940) (lf 3514795) (lf 1044957166320730192) (lf 846764701211852940)) (node (lf 9224227824150620029082) (lf 9298185932829023305780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087635) (lf 990888681219162120) (lf 6376087635) (lf 6376087635)) (node (lf 1859795) (lf 990873288056635412) (lf 1859795) (lf 1859795))) (node (node (lf 125906229436579) (lf 963877532842246168) (lf 125906229436579) (lf 125906229436579)) (node (lf 96716463925156082222497824) (lf 12013633548) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010329681) (lf 6493947545257412608012) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889492573) (lf 127554087092256) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1269899) (lf 3326211) (lf 720964) (lf 1269899)) (node (lf 61026184060967) (lf 1116999922454822970) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695949) (lf 16576610372) (lf 1695949) (lf 1695949)) (node (lf 9076870068535266164902) (lf 8707854071681992327180) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253401) (lf 3506497) (lf 990895278289256508) (lf 1253401)) (node (lf 516147) (lf 9150593950447406153752) (lf 516147) (lf 516147)) (node (lf 102762974726246480931749908) (lf 10334978056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503584176538450182222) (lf 1044913185855504398) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 105014166282383) (lf 3309933) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696718380) (lf 9371909869724328706120) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 105181121531399715726983244) (lf 108857020432392) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16712114405) (lf 738675005847797786) (lf 16712114405) (lf 16712114405))) (node (node (lf 6912598055) (lf 1008913529518686238) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 1112479277443743758) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 106390194929469984315408416) (lf 8560009903114404757516) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 141304224719069) (lf 1044923081460056096) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204357) (lf 115457138711701987074490430) (lf 103365099356196) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 878297596391964716) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 56630151028807) (lf 1112511164489383968) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 120955675049996) (lf 1876069) (lf 1876069))) (node (node (lf 5436088335) (lf 3473689) (lf 129757136912476) (lf 5436088335)) (node (lf 35737416622121) (lf 1144024265844047944) (lf 35737416622121) (lf 35737416622121)) (node (lf 7315496973) (lf 693631310173929480) (lf 7315496973) (lf 7315496973)) (node (lf 15638257833) (lf 6936696425724523053070) (lf 15638257833) (lf 15638257833))) (node (node (lf 1269787) (lf 3211601) (lf 1044957166320730180) (lf 1269787)) (node (lf 1515577) (lf 6862999537914772619308) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1044923081459761160) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248919785) (lf 738671708118220820) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805829785) (lf 3187075) (lf 10805829785) (lf 10805829785)) (node (lf 9298023808194401697964) (lf 135799081369608) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690001951) (lf 140746079010824) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643749955258445950943320) (lf 891797393983979546) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2483134469) (lf 70927023808577) (lf 891802890871013412) (lf 2483134469)) (node (lf 33538393350181) (lf 878307492130979886) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453641) (lf 1466448) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497681061) (lf 7305757406889440149516) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1220629) (lf 3440941) (lf 891809489148756016) (lf 1220629)) (node (lf 12953460905) (lf 1026943873429831776) (lf 12953460905) (lf 12953460905)) (node (lf 16040714439) (lf 666610811518697480) (lf 16040714439) (lf 16040714439)) (node (lf 15906726115) (lf 120955809267726) (lf 15906726115) (lf 15906726115))) (node (node (lf 14832328845) (lf 3178845) (lf 8781713137456840015942) (lf 14832328845)) (node (lf 12953526425) (lf 9372080991117006307372) (lf 12953526425) (lf 12953526425)) (node (lf 48933972287513) (lf 13288128520) (lf 48933972287513) (lf 48933972287513)) (node (lf 679987) (lf 8117360107336654782484) (lf 679987) (lf 679987))) (node (node (lf 1351717) (lf 107215269134347) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 135802974158856) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194654) (lf 8117206980551277395980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833147) (lf 8117306070738196004896) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355901063) (lf 17249050873) (lf 129754184122416) (lf 13355901063)) (node (lf 130304007577741) (lf 1026927929504596020) (lf 130304007577741) (lf 130304007577741)) (node (lf 15570903238) (lf 103362079522876) (lf 15570903238) (lf 15570903238)) (node (lf 61029808136231) (lf 999876089399083020) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237015) (lf 3522871) (lf 891816085010546748) (lf 1237015)) (node (lf 101716973625493) (lf 9150395792063801491480) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076883) (lf 738671705165299720) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980484325) (lf 891790796243107854) (lf 16980484325) (lf 16980484325))) (node (node (lf 990895282853150860) (lf 3457381) (lf 1062977062656868432) (lf 990895282853150860)) (node (lf 35738222026805) (lf 9371846811632964010042) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853203) (lf 103358656905224) (lf 14832853203) (lf 14832853203)) (node (lf 2007157) (lf 1153002877057892372) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 1116999920173121560) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 846775145632071692) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313305) (lf 8559982881516640485388) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852675792889672658419772) (lf 792721499911225376) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 918828891447050372) (lf 3211529) (lf 15972810820) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 954870336271843392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695939) (lf 108863664291910) (lf 1695939) (lf 1695939)) (node (lf 57731273498697) (lf 8781650055176219508748) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 48930482233365) (lf 3195205) (lf 1044943972181000260) (lf 48930482233365)) (node (lf 93696104730989123072213014) (lf 9371846796239801221150) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134155184283858) (lf 84667764260872) (lf 134155184283858) (lf 134155184283858)) (node (lf 16040943791) (lf 9445723835731228196878) (lf 16040943791) (lf 16040943791))) (node (node (lf 122606218043535) (lf 3260783) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 9371954905720602493000) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839492372788973043788) (lf 1044943972181000200) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980549845) (lf 10335322138) (lf 16980549845) (lf 16980549845))) (node (node (lf 15503532199) (lf 1135014319085289502) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 98415820701710) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345474209) (lf 90169349013516) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224522429) (lf 87966836457504) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 127554355527716) (lf 1335431)) (node (lf 97318121824421) (lf 900814492802809900) (lf 97318121824421) (lf 97318121824421)) (node (lf 98530627489893313900199942) (lf 135800692441124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 55531981545509) (lf 130851279847436) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5435924489) (lf 3277083) (lf 140753327095916) (lf 5435924489)) (node (lf 3288703017) (lf 1008922877850550356) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 792710503452475400) (lf 1695823) (lf 1695823)) (node (lf 15638241449) (lf 8707583856803861233678) (lf 15638241449) (lf 15638241449))) (node (node (lf 10404369013426299748362) (lf 3375445) (lf 1062958370958999622) (lf 10404369013426299748362)) (node (lf 8120639541) (lf 9297996777246626889772) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 11006148616) (lf 66526426882133) (lf 66526426882133)) (node (lf 140753462198504) (lf 108861583835156) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 123705863954585) (lf 3416479) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592287) (lf 98416222961672) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 1153042459476590600) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 113643749955258445145505848) (lf 1044919782925271066) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630814725) (lf 70926889394241) (lf 1062939679261229092) (lf 4630814725)) (node (lf 59927477755949) (lf 1008913530592428078) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933703852101) (lf 14765416540) (lf 48933703852101) (lf 48933703852101)) (node (lf 134706081079461) (lf 990868890010025996) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10182981059645083369476) (lf 3211569) (lf 9445624775231123537968) (lf 10182981059645083369476)) (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 16040714383) (lf 9529573384) (lf 16040714383) (lf 16040714383)) (node (lf 1126030764565946594) (lf 792711604306575374) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14832378005) (lf 3342685) (lf 127550328864848) (lf 14832378005)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 14898937864) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007267) (lf 891794094777991188) (lf 2007267) (lf 2007267))) (node (node (lf 55528357437477) (lf 878296495538143256) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 127555362160648) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 96767761055776) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4899282953) (lf 17249050817) (lf 12617121852) (lf 4899282953)) (node (lf 130304812884109) (lf 1144021519816441908) (lf 130304812884109) (lf 130304812884109)) (node (lf 745549) (lf 990895284127760444) (lf 745549) (lf 745549)) (node (lf 108203214782563847118569510) (lf 990868890010189836) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10268893331) (lf 3277117) (lf 1071960072789721148) (lf 10268893331)) (node (lf 6936804533563976614036) (lf 8486403077401597247512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076821) (lf 81369229328392) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980484269) (lf 1062927584633323534) (lf 16980484269) (lf 16980484269))) (node (node (lf 52229017165851) (lf 3424615) (lf 1153042459476590680) (lf 52229017165851)) (node (lf 68723570860085) (lf 9298059838636526469184) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846151899) (lf 108856349327368) (lf 16846151899) (lf 16846151899)) (node (lf 8121131061) (lf 8781713109969049321492) (lf 8121131061) (lf 8121131061))) (node (node (lf 8412526040113757855906) (lf 878296495940796446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744801) (lf 98415686582284) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010313249) (lf 87970325725196) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792886373586534460) (lf 8560081971703559094304) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 927828394254614662) (lf 3244301) (lf 129755660517446) (lf 927828394254614662)) (node (lf 131403384938639) (lf 1035935129564659776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 1062958375723958342) (lf 1925259) (lf 1925259)) (node (lf 57731273269289) (lf 8781713105571002810380) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 84628054144109948558278664) (lf 3342661) (lf 120952453726276) (lf 84628054144109948558278664)) (node (lf 1515671) (lf 7379508369780556333096) (lf 1515671) (lf 1515671)) (node (lf 1098999269653364884) (lf 1062934181702746120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114718415) (lf 6936669407425293664276) (lf 17114718415) (lf 17114718415))) (node (node (lf 8191210140627843104910) (lf 3359091) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 9150620998433449492552) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353243) (lf 5906235400) (lf 16980353243) (lf 16980353243)) (node (lf 16443416757) (lf 122056126218266) (lf 16443416757) (lf 16443416757))) (node (node (lf 15503581351) (lf 878300894658461736) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 1112485874916261908) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 7305649320498383061004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104127525053) (lf 1062937480238071840) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 7305703376888051138596) (lf 1597587)) (node (lf 128105521160357) (lf 1008913530458210348) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 990890335318802468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 7305703363693911605260) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3288604681) (lf 3490079) (lf 96762392510512) (lf 3288604681)) (node (lf 106114751783085) (lf 1135023667417153620) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465167) (lf 76971182751752) (lf 5436465167) (lf 5436465167)) (node (lf 15638012073) (lf 738668409583337486) (lf 15638012073) (lf 15638012073))) (node (node (lf 8043618172539877081226) (lf 3539285) (lf 1071965570348023878) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 9371810775139363586092) (lf 3825541145) (lf 3825541145)) (node (lf 53332287348761) (lf 90165322481672) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753462165680) (lf 122055723565076) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 15101075617) (lf 3383707) (lf 15101075617) (lf 15101075617)) (node (lf 8523341883) (lf 1466376) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 1071986461069115400) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933496) (lf 999883785980543002) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 90169886736517) (lf 17249067261) (lf 1153011673150914596) (lf 90169886736517)) (node (lf 59926403915789) (lf 1135014320159031342) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 98418102403120) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099005867797004452) (lf 8117459182130410602508) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 117110136283283) (lf 3473717) (lf 1062946276331094064) (lf 117110136283283)) (node (lf 1466515) (lf 1144039662764933220) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 891790796242665480) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429613) (lf 8191147080333092323342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12684796045) (lf 3318163) (lf 999920069864292432) (lf 12684796045)) (node (lf 11585104751533025091634) (lf 9298023803242437673012) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 17180917768) (lf 6376104027) (lf 6376104027)) (node (lf 2023603) (lf 1062930883168206868) (lf 2023603) (lf 2023603))) (node (node (lf 55528894275589) (lf 878307490654584856) (lf 55528894275589) (lf 55528894275589)) (node (lf 70922862567473) (lf 806229005090111500) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332690051105) (lf 8191020978444014092300) (lf 53332690051105) (lf 53332690051105)) (node (lf 9372081034554964132026) (lf 10738073632) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 122891) (lf 9482770506747171569856) (lf 129754989428796) (lf 122891)) (node (lf 1062952877965025420) (lf 963877535123947578) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 108863664209988) (lf 876623) (lf 876623)) (node (lf 131407143297191) (lf 1071933684510818316) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671546515) (lf 3375425) (lf 8191246184813662093372) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 8265096191712208519192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1062930883167813640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298226494919463764140) (lf 8117459183229922230286) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86441664369572614550765582) (lf 3178861) (lf 8781650099156684619868) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 9298113886230101524552) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 122052099473416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564565) (lf 720660607338283034) (lf 7852564565) (lf 7852564565))) (node (node (lf 8412526040113757855876) (lf 878307491057238046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728417) (lf 1044933529236733964) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010214945) (lf 7305631306099873546252) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180253) (lf 8781496943784004911136) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1006739465) (lf 3195157) (lf 15570108496) (lf 1006739465)) (node (lf 1071953480082833550) (lf 954873085252239432) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241787981) (lf 135805524607056) (lf 6241787981) (lf 6241787981)) (node (lf 66527500509225) (lf 8559955861018387841038) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 88520954929301) (lf 3260743) (lf 130849266335812) (lf 88520954929301)) (node (lf 1466519) (lf 8486403086197690269736) (lf 1466519) (lf 1466519)) (node (lf 52232641470535) (lf 10737680392) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773452463) (lf 6493974571253223391252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472885) (lf 8265105231896812109908) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218701) (lf 129749620490248) (lf 139103322218701) (lf 139103322218701)) (node (lf 974951) (lf 792718201376342042) (lf 974951) (lf 974951))) (node (node (lf 26940786663433) (lf 954870334661230632) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 135800021516314) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 8560027917512914272268) (lf 7181475939) (lf 7181475939)) (node (lf 9445872513899808129212) (lf 1153009474127724576) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 286739) (lf 115457138711704186634747998) (lf 8707908125872637149216) (lf 286739)) (node (lf 57727649128457) (lf 1116999921246863400) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 98417028759584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 108861046964236) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288457225) (lf 3375385) (lf 15972810840) (lf 3288457225)) (node (lf 26941189365801) (lf 1117002671837872200) (lf 26941189365801) (lf 26941189365801)) (node (lf 5167947789) (lf 1153049059969204328) (lf 5167947789) (lf 5167947789)) (node (lf 128108608659657) (lf 9445426598155821203470) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 101165338640532) (lf 3293515) (lf 140746079010884) (lf 101165338640532)) (node (lf 2023591) (lf 9150611973642008690728) (lf 2023591) (lf 2023591)) (node (lf 1108007568553951430) (lf 87966836064264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248936169) (lf 8707583860102396117012) (lf 17248936169) (lf 17248936169))) (node (node (lf 6509830169) (lf 3473785) (lf 6509830169) (lf 6509830169)) (node (lf 139100905971885) (lf 9150621006130030886998) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826911) (lf 127550328864776) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 846761398247063578) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483101701) (lf 70927023841377) (lf 8707655926492527198244) (lf 2483101701)) (node (lf 1044936280432255142) (lf 1144021519279570988) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 40136939708425) (lf 12617932860) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 8707655913298387664908) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5570256915) (lf 3424553) (lf 1062946276330995760) (lf 5570256915)) (node (lf 106114751766697) (lf 1117010368419266646) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 1062926485121237000) (lf 6375989263) (lf 6375989263)) (node (lf 7315742819) (lf 9530015758) (lf 7315742819) (lf 7315742819))) (node (node (lf 10403094669) (lf 3490135) (lf 9445723866517553774662) (lf 10403094669)) (node (lf 12416622745) (lf 9371846803936382615596) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769429) (lf 11811553288) (lf 66526963769429) (lf 66526963769429)) (node (lf 958515) (lf 7305703368091958116372) (lf 958515) (lf 958515))) (node (node (lf 11208532131) (lf 3309953) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 12013043720) (lf 12953575599) (lf 12953575599)) (node (lf 140202699579551) (lf 639588117464072204) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615675) (lf 738678304382681120) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 17249067233) (lf 11811815472) (lf 10134610055)) (node (lf 130304007577765) (lf 954870335466537012) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 1112510066051481648) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273482279) (lf 9445624755439914237964) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14295670933) (lf 3424567) (lf 1071953475720118320) (lf 14295670933)) (node (lf 93091568007182266614972436) (lf 1144050657881211000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 1071934784021839880) (lf 14430134419) (lf 14430134419)) (node (lf 110016824868412175078228012) (lf 7305757407988951777294) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 990895282853200020) (lf 3375461) (lf 1062971565098647632) (lf 990895282853200020)) (node (lf 1126003273486450842) (lf 8265006138411358617658) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8255168603) (lf 1044931877552914440) (lf 8255168603) (lf 8255168603)) (node (lf 1859763) (lf 1044916484390387732) (lf 1859763) (lf 1859763))) (node (node (lf 99517413531813) (lf 1008913529116033048) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 16577036300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492541) (lf 129753110380576) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1155085) (lf 3514795) (lf 14764703812) (lf 1155085)) (node (lf 61026184060943) (lf 1135014320964337722) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 127555362160708) (lf 1679555) (lf 1679555)) (node (lf 9076870067985174806694) (lf 8781641047976964751372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 18143619768341) (lf 3522881) (lf 108857020432452) (lf 18143619768341)) (node (lf 516135) (lf 9298275989428408090648) (lf 516135) (lf 516135)) (node (lf 102762974726248130400518164) (lf 846761396367736840) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503516619794991923246) (lf 1062927584633421838) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 122606352326799) (lf 3342701) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 8412724213885960978504) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839366271999406669900) (lf 108857557303304) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 16712114389) (lf 738675006653104154) (lf 16712114389) (lf 16712114389))) (node (node (lf 11342766243) (lf 1026927928028200990) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 12013649934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490653) (lf 8707583855704349605900) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719037) (lf 1062937480237973536) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 11006410788) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 878300894926897196) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 56630687899719) (lf 12013830180) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430972003) (lf 122055186694156) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 5436219407) (lf 3490073) (lf 130856648556636) (lf 5436219407)) (node (lf 3288719401) (lf 1144024264971190339) (lf 3288719401) (lf 3288719401)) (node (lf 15906611405) (lf 720652908340805640) (lf 15906611405) (lf 15906611405)) (node (lf 136904835915945) (lf 720654011073822734) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 32437673615379) (lf 3244369) (lf 990900775847329862) (lf 32437673615379)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1062937480237678600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 15906709681) (lf 738671708655091732) (lf 15906709681) (lf 15906709681))) (node (node (lf 12953329823) (lf 3219847) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 78068748238856) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 999920069864292360) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 84668301574170) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630618117) (lf 70927023611969) (lf 90165322743844) (lf 4630618117)) (node (lf 26941055082509) (lf 900827139535339566) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745223) (lf 974928) (lf 57730333745223) (lf 57730333745223)) (node (lf 134706081112293) (lf 8560136003903971360780) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 46732801155093) (lf 3457325) (lf 8117459201921619902512) (lf 46732801155093)) (node (lf 864788446912544936) (lf 1035951072684589152) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 13893165199) (lf 693632409685573640) (lf 13893165199) (lf 13893165199)) (node (lf 16846266603) (lf 127552879132686) (lf 16846266603) (lf 16846266603))) (node (node (lf 14832607387) (lf 3195229) (lf 9445795924111591833670) (lf 14832607387)) (node (lf 16711688377) (lf 9150422825756193669166) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865689) (lf 655368) (lf 66526426865689) (lf 66526426865689)) (node (lf 111830139851395718072385586) (lf 8707655917696434176020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528088969251) (lf 138551552344075) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 12013142024) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161129118) (lf 8707502790911056789516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599019) (lf 8560027928508030550048) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 141304224751841) (lf 140749300564016) (lf 13356032135)) (node (lf 103915460010125) (lf 1035935128759353396) (lf 103915460010125) (lf 103915460010125)) (node (lf 15570903238) (lf 135802303053884) (lf 15570903238) (lf 15570903238)) (node (lf 108203214782563847118798918) (lf 1044912086343876620) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2080579607) (lf 3359035) (lf 103359999148092) (lf 2080579607)) (node (lf 103915996881045) (lf 7822320290746845429784) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 9932275720) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906676941) (lf 78070694838286) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 3539301) (lf 1153051255569743952) (lf 1302559)) (node (lf 35738222026797) (lf 9298167921729048674362) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846135515) (lf 891816085010481160) (lf 16846135515) (lf 16846135515)) (node (lf 8389599349) (lf 990873288056700948) (lf 8389599349) (lf 8389599349))) (node (node (lf 125906229502117) (lf 1135014318682636312) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228420168508112928) (lf 98415686483980) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332555800609) (lf 8707556834106585333772) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792889672658288700) (lf 792721500716531744) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1171471) (lf 3326217) (lf 17180917828) (lf 1171471)) (node (lf 97318524477583) (lf 963877535526600768) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 135802974240838) (lf 1794255) (lf 1794255)) (node (lf 57731273498665) (lf 9445732841830971326476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 48929945329673) (lf 3227973) (lf 1062958370958917700) (lf 48929945329673)) (node (lf 1515699) (lf 7084324435803647606824) (lf 1515699) (lf 1515699)) (node (lf 120960574963860) (lf 84668301131784) (lf 120960574963860) (lf 120960574963860)) (node (lf 17114718439) (lf 8707908115977032499214) (lf 17114718439) (lf 17114718439))) (node (node (lf 122608365592719) (lf 3285391) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107381) (lf 8486529204579442917448) (lf 12685107381) (lf 12685107381)) (node (lf 12839492374438441812044) (lf 1062958370958917640) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 16980549813) (lf 108861986488346) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745419427) (lf 1144021518340046878) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 98415820800014) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589668572) (lf 6493992581253686394892) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664527069) (lf 990879885126402080) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1597575) (lf 140204578824415) (lf 129753378816036) (lf 1597575)) (node (lf 128104447402149) (lf 900827139401121836) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 891802890870874148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 140746884644876) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288604685) (lf 3326235) (lf 846773491532791856) (lf 3288604685)) (node (lf 4362477613) (lf 1026937276360065108) (lf 4362477613) (lf 4362477613)) (node (lf 5436465223) (lf 846753699786227720) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899561) (lf 90169483231246) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671579283) (lf 3391829) (lf 1071965570347958342) (lf 10671579283)) (node (lf 4362543145) (lf 7379562415175108132908) (lf 4362543145) (lf 4362543145)) (node (lf 48934106603545) (lf 792723697592205320) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153052362330144944) (lf 9932767252) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 123708011454623) (lf 3441021) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 98416625664008) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 1062971565098647560) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153058410315284712) (lf 1062934181703188506) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000375941) (lf 70926620958785) (lf 8781541981979301953572) (lf 10000375941)) (node (lf 59926672416781) (lf 1026927929101942830) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 15839158380) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008067021611234) (lf 1044912086343778316) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10182981059645284720644) (lf 3375413) (lf 96762929479728) (lf 10182981059645284720644)) (node (lf 1482931) (lf 1035953271707844708) (lf 1482931) (lf 1482931)) (node (lf 6510223439) (lf 792711602964119560) (lf 6510223439) (lf 6510223439)) (node (lf 1941613) (lf 7305703364793423233038) (lf 1941613) (lf 1941613))) (node (node (lf 12684894349) (lf 3162463) (lf 129749620555856) (lf 12684894349)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 15570108424) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007251) (lf 81369229721620) (lf 2007251) (lf 2007251))) (node (node (lf 29139809902597) (lf 878297595049787416) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 135805256138760) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051161) (lf 666609715228344332) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114816731) (lf 103364830920736) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 40134926082057) (lf 17249018081) (lf 12617187388) (lf 40134926082057)) (node (lf 846773498580074636) (lf 878307492936286266) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876621) (lf 1112510066856788028) (lf 876621) (lf 876621)) (node (lf 131407277777095) (lf 999876089399148556) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10671562903) (lf 3309885) (lf 1153024867290349628) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 9150485864056349065240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 81369766199304) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906480301) (lf 1071934784022282254) (lf 15906480301) (lf 15906480301))) (node (node (lf 52229017165839) (lf 3457383) (lf 1071978764487606360) (lf 52229017165839)) (node (lf 68723570860077) (lf 9371846814931498893376) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070875) (lf 5369266184) (lf 14967070875) (lf 14967070875)) (node (lf 8389566565) (lf 6051252716781923729434) (lf 8389566565) (lf 8389566565))) (node (node (lf 8412490009117514285188) (lf 878297595452440606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 135799081926668) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010280529) (lf 6493974566855176880140) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224768237) (lf 8707655924293503942688) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 927837190347636870) (lf 3293453) (lf 720976) (lf 927837190347636870)) (node (lf 131404458745999) (lf 1116999922857476160) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634058124478226382986) (lf 1112518863621029958) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 66527500738633) (lf 9445795892225754628108) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84628054252200188107210772) (lf 3162439) (lf 122052099571780) (lf 84628054252200188107210772)) (node (lf 2023609) (lf 7379562412976084877352) (lf 2023609) (lf 2023609)) (node (lf 134155184283796) (lf 1071941381091704840) (lf 134155184283796) (lf 134155184283796)) (node (lf 17114718383) (lf 693635711844433940) (lf 17114718383) (lf 17114718383))) (node (node (lf 8191210140627843072142) (lf 3391859) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091067) (lf 9371981927318366765128) (lf 16980091067) (lf 16980091067)) (node (lf 123709890928845) (lf 120952453726216) (lf 123709890928845) (lf 123709890928845)) (node (lf 9298276040562678857908) (lf 127553684439066) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8486285992611741450374) (lf 878304193193394216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 846775146168942612) (lf 1630403) (lf 1630403)) (node (lf 140752589668512) (lf 738667310071709708) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445872513900345131228) (lf 1153009474127659040) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597603) (lf 9445881518900173848766) (lf 792723699739787300) (lf 1597603)) (node (lf 828759099802173604) (lf 1026927928967725100) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 999897534573559844) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 792710505600253964) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436088329) (lf 3522847) (lf 96762929381424) (lf 5436088329)) (node (lf 11879702701) (lf 1144030866671910996) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 76971719622664) (lf 6375989319) (lf 6375989319)) (node (lf 136904835670185) (lf 738668410120208398) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10805797013) (lf 3359063) (lf 1153030364848652358) (lf 10805797013)) (node (lf 8120639529) (lf 8265042159511796252716) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 90165859352584) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753327947952) (lf 127553281785876) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 123708011454617) (lf 3408255) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 974856) (lf 4228243487) (lf 4228243487)) (node (lf 123710025162911) (lf 1153051255569743880) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315186360) (lf 8781713113267584204826) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1105927) (lf 141304359002337) (lf 1062939679261392932) (lf 1105927)) (node (lf 59927477723149) (lf 1144021519413788718) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259970569) (lf 135801497747504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099008066820260004) (lf 8191246158425383026700) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 12147957909) (lf 3506485) (lf 1071953475720052784) (lf 12147957909)) (node (lf 1482805) (lf 1117019164512288870) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 78070694395912) (lf 6107603027) (lf 6107603027)) (node (lf 13429788191944845590604) (lf 8560081961807954444302) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14832279693) (lf 3342687) (lf 1044956066809086032) (lf 14832279693)) (node (lf 94905178124558541550665754) (lf 8265042163909842763828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 96761587040264) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 891794095449096212) (lf 2056419) (lf 2056419))) (node (node (lf 88255274414894044026257412) (lf 900803493189845003) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 1112477078286237708) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332690018385) (lf 8707529812508821061644) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072701) (lf 10738139168) (lf 2072701) (lf 2072701)))) (node (node (node (lf 221195) (lf 3162371) (lf 140750105870396) (lf 221195)) (node (lf 1062952877763625100) (lf 1008913531397734458) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 647179) (lf 135802974158916) (lf 647179) (lf 647179)) (node (lf 9076870068535266394310) (lf 1152998479011446796) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429642899) (lf 3408193) (lf 8707755018878469062716) (lf 14429642899)) (node (lf 516153) (lf 9150539907251877609496) (lf 516153) (lf 516153)) (node (lf 102762089264516544363790356) (lf 1071938082556772360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 8707754993589701623822) (lf 1957999) (lf 1957999))) (node (node (lf 88521357615247) (lf 3195245) (lf 9445732885811436437596) (lf 88521357615247)) (node (lf 68723570810925) (lf 9371900862525073948744) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 127550328700936) (lf 1810525) (lf 1810525)) (node (lf 7852564533) (lf 720660608680460314) (lf 7852564533) (lf 7852564533))) (node (node (lf 1368103) (lf 900827138461597726) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 1112518859728715788) (lf 106115288670369) (lf 106115288670369)) (node (lf 106390194929471084095537232) (lf 720652911562194956) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139105067180221) (lf 87966299488288) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2214715405) (lf 3227925) (lf 15838576720) (lf 2214715405)) (node (lf 1071961176731410574) (lf 963880284506996808) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315529805) (lf 135805658841168) (lf 7315529805) (lf 7315529805)) (node (lf 13282128667113555558440) (lf 9445399576558056931342) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 101715631349909) (lf 3293511) (lf 140746078945348) (lf 101715631349909)) (node (lf 1564839) (lf 9150485872852442087464) (lf 1564839) (lf 1564839)) (node (lf 103367511432038939215151126) (lf 792721498568917000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372022478413690945710) (lf 6936696429023057936404) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4362346527) (lf 3375481) (lf 4362346527) (lf 4362346527)) (node (lf 12953559213) (lf 9150548947436481200212) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 130849266335752) (lf 16980386013) (lf 16980386013)) (node (lf 974935) (lf 7305703371390492999706) (lf 974935) (lf 974935))) (node (node (lf 26940786647049) (lf 963877533915988008) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042086981) (lf 1112479278651703328) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 8707601870102859120652) (lf 6778806307) (lf 6778806307)) (node (lf 9335178535360133824700) (lf 8191345248612301635616) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p34226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c2950ce3901023b62940c5eb25011bb63768476a53f15d423b529d8f660d0a94dc3fb0e954a6619683e49a07340c8385297876a09ea94ace07012e3eea949c2350466390a71fc09b1c7d4a2e0518fba925f263c4974d03a516340a948c0470a154a3e4b191990ad54a362a585aea517414c11a90749a071174229928b0d8a258c4b78931096e026c05080a31a06116c2298c9b027215ac6b4528b814235ba944d0e310264382943c7870f0616a2942c2fb0e8e1982941c0290c3608144adc95b080922564b78894a503204c2d747db8fb61f9c3a5527f84860aba499c5ad12650f861ea83e1061549f615e82bb004121de43b86c4a4f7172c6c2527982ce16aa93bd27724f216fc2e5915ea4f349dc8a185b7229549de2e085d70b9a44f24b2c16302ca0c2a2d8c1e322c116b649e896488df16c423785aca4eb037c28451ef8f060ec48f7481d8f062072939c3750f661fe2938c333044d49be15b80bf064e0b621a0c2b9068124264848462a4db23b44864341875e0d02935c3ab07cd1e6e3c0879aa3571e048d552218f021a64495479f8f021e7a4cdd221133549a64c7895ea31b1e048c65267a3e20b12932c3352319498e0d9900aa4b71a6c92d5261875621241f6433f85660cfa92fc8dd24bb26744cd525b8f020ccc3cc525986020fb292bc19d07d523b64c788eca4ab044c8c28870a3571a7c8d552538982142a43cc87911b623d2928c937131a242a473c8e711d2266245dc9851175493e05782c4919f2674467524d83d209e41788220a4071a54901524b9c6e4926769808321f1491e3469240a48b0dc48dd5243a17642c421090a4a48307b4331523f91be0f1291dc3a7247518ae315874aa3d31e0419991e8a47b1e0c2ce881d0602143a8efd1df20c6109c838523b83d20a8413c52398f021a5c3cc52378f0247a291ac28b1c0148ce3b586cd0fed48163bc8315240948c61da86f703d20a0a917c78106661d8c34d8798a45b1a6c8fb52098ed64822915c32b07560ab41f351878ef21d4c8bf8793123f488448f48c185da461c451486990d22302162c2b1058948a64ca8916a44f392c6d6c0891b59489602a9210a4470adc1be83230ede0b62910c99d12fd484618f8779242122a64b988a8a43f0ae43dc8348a43b1b543fe521b91c2260e4c28982a4330d64903521790ce262216ec2b705b9485637b827ca4271eb43fc521184221e4c907c8a912e6261a906c2b706460b62905c6d504b9482636687f8a40f0c7c3bc82b10eaa06cc902c793058605d645c898082e305c41808174a4071dac366863724031cfc3fb51ff8ede1fea8fec86911cd47ee30186369117261444551f980a203e24abc97312ad47de3c0876906521e624bac995111121ae43589750e5d47d645c8888a3e702bc0dc8ccca3e3237c45cc995117147be3dc881c918721ac46182eca3db2384453c985114d25464ce89508ccb07d43798664a3d7222c4c288e0a3d31d8c3cc51e7863a084407c88a912e622328f2c4211755472e6a18d41084234fa447c06300c236ac8e5486790ce223a8f1cd1d084234628f0c2b90f061ee43a551df887210b483051dd9a5e34ac8edc4211a590b5e15b82d685b70adc16d51d9a016413411e8e00a3af08fc82051d58732474e3d3833d85660cf28e7c25b06f207628e5c06300c2472c8e9809b239d474e0318061196e47460418c949b5736ac03e8089010e387a8e7c08f191147362078d54a397018c0308cbf239332740408d42a38f345431dc63b00fa02246fb51c5933a247a8e1c7ad1035470625c8d5684ff327464c8421193509f613e82ff04fd46fe05991bd91e222064b788809003130427942d5856e0b523fec8010e661ff28ddc2b90f660d1a8d0c7810eca46828d1c2b9068136863b687fe8c830e4c1e682ed230e237231dcda1012a3a72303c78123450fbe3c281f10c0e1982085c63b0e6a1902081c10b05ea040a1f5c3ef05e20faa8dcc7710c6d212e42583ab103946de1988226a36b0424098810692b723cc33f886390c6256a6d5cdab014202546d24dab9d72024c6d551b380c2094c249803900d925864b088ef92fa23ba8d8c32b044e46be17f83e68a071dfc281492b865e1e7a459c8ed131e24aa136c26d05da22cc4c288c688370fdc20d51ad8f0246ae199879e89ef0cac19881a089df13bc39b84f6a3531ccc3a084ec84530914036422384460bcc11451a186661e7256fd1a115be2b8c2888ae4a34f031427951a5866a1e7a8d1c3350f39468656d8ae10a2a2b7256dc51b0a4e2b6a8cfc06300ed46760fa86030cc1466e1f984850c2e00a4202519992de24c28cbc3f3090a187401a8404a32b1aac23b5193806a0fcc20281bf232323cc450c93d1141463e2ab8476a31b1d8c3cd518b932a25da47bc98d11ed462617688b7230f2674461517d876e1eb48be5185931a224a43bc965127a21da8c1c2e305d20f224a1c945128546061c882b3069e0cf28bfc4bd09fd45f63c185a1107e20728bdc78503da0c2a8bcc3b10f720d128bbc4b500f545d6198917381b6041a8b8c32d033204128b7c39503060f3237ec7830dfa45b60fa8666a2d707b43305169861e0ac40dd83590585459e06d8508970f1df43bf8b86965f0e441c98b2ea2cb013420e5163861e0d341e351618bf619423c6c7790f192b3618783191599) (ReplayFast.packedGroup 6 0x25f63aa920492f714548c345b18efa16c24bcc775234d08a6030822892ef14d456d49758efa4582329c77d0ca519563be86548c9f1df432746518efa1942201c3f30805101e1f9840688130fcc204440187e61002202c3f3080913fe3bf84fe92e71dfc8bf47918ef21e423cac7790f291e3e3bc878e8f271de43c945018efe1402405c77b101520363bd880c900f1dec403480f8ef6203a404c77b1011045602f811488270fd4209441787ea105a089c05f02250b0e15882c2858f0ac4163441587ea10524a5c39122c501a602d8068928b0ae494e48e99fd6125c4ba48ab91d222aa44fc8e9113d224647488909207261448148c5930a231246dc9851295219646d886491b3236c46c489791b6225a442c8db110924064c78900924f2514493491b928a246a4a6c973129922be4b988ae92d326544bb4949932a264a49ec995129123464ca88d0916326744584899933a226249bc93d134d235e49e88d691f725f447d48c9931a232242fc98d10bd241e4c68968920b263449b472f92f61cba481c9790e5d118e48284629203240c23148cb920e118a464c90108c50bb646582ec918f232417648c5918e0bb2430c8c505d90026430800890cb2194004485f90be0022917c3f3087e185c01490d9890a4362915c78124c9488642c9220a3871e1492051a58f0a491a8d0c4c724e946763c191c2a3370ccc91c46658f0a19928c5c8492455212e3c1884a92571e0449551798f0a467208ec065023945de21f919a883b0fdc20e407380c601ca8b2c06322ed01ee031807a959b0fdc8b248198f062062410c31b15990d2615c8348868f0ae41a3481f8f06208240dc783103513261fc84c88f3b1e043ce47998f021e623cbc7810f2d0af63c1881e81570af405542d9856e0b62331c7850cc545b63c2916c8ccf1e14333465f8f0a197a8b4c75f22d145ae3c2916a8cc31e14330441987ee1062305c3fb0c1506ae15d81aa80eb018c03a406d80c201b28b3c78722cd141e3c385068a1f1e1c28745098f0e1422286c7870a1901de25a80768e7b1cf4942512f909a48ba5c3c697234125be3bc8b86927725bc49d512980b6029492a8068a1a312b423b454f8a9e4342893c26f061525c649e8970a247201437451218966152c2f49278a22f00ec0eb50df8d4a1ba286cc40510df2584361427591b621ba0eec7cb0ad50756176872f23162312007c1dd001e075203bc063009209d403b50d78ed61ffa868c54d0e953fae88b849f0942452262bcfeb1f79233617688e9119921ce4c7887298ab315462b830a98fb07241114c7787f211da574d0d10f8a435a573c2b922f1257e5388a7b105629da498c93112de23c23dbc7b7103923563e586c480f3018c03c434585720ebc1a2445388ba116c22987cb21b122d63c091a491271cfc35986630dfd1bb62ea856a80f301d403c80170dd9204e15c834486870ae41a1445f912602cc4c6887a8537117c24b905508be128c24b8ea918ee117c24f8497224e117c24f849720f634bc24a8c772242117c24b84a12102437c09c845d08a631f414d86c520fd0a6e22f849700c6125463b912100f2098c03a800b0942420486f9123027231f413b8015050a116c229895f12c6263c4b788b511aa24c414d836503f2014402a82bf20f215ac40987fd210644a41f3832d065e2b9c41586f715d144a658d8b5504b21c7c34981d898fb44a48a087c918f944a63e387cb1026450a891cc77092a117c24b83bd2106204e0318075008e17ac409912308de154c285c7870a1531f60318075008e31f48a785eb1026448c23785530a1525564c28954a24f059c83d512188be125c697845f092e024c70450e380163f6a86fc23520fd4376260874aa1b34a3c362497792ee1cba63bc45f21b231da86dc7cb20f1436624b8feb813a34ba7f4c01503ad3f6e00a81d298ef31dc22f489d928a2272681c0931a0931de24b8fbc98a3024c6a7487d8b9e159a22fc45f21be340c86c849921ba21f486d87c521c631442f58c769dbf24bc4864c5188be436424d849921ba437c681887d21b61f1494490e3093a3b1c03190e118a2125463b8167224601d4237855325213b764af898f121921f622f90d910fa04e463bc0a31fb521f622f90d9013638b2436c86d131e21f263ac1e904f531ce3c380e30a1525064c1894098e3224c4c688ea92470bcc13d487f930a248a22fd07108be340c24a849d0936126476e887f1fd631c40518fe898e33b7c03087bf02ce01e403a8049008e31c43e58c7718ea44b4890912e98e3059c6388c73224a449c890c3e104ee17ac409885d03420cd41854feba2421f2c8944fe99fd61f2c7f44edd88be04e494546b18d6211da43ac78724a51ac635986b10e95117e681845f10ea026c76e512382ce4a0276fc7c70f92448a76ed1150f96443a71fc06300f121fe76f87cb1db921d672187cb1c79117e6819295254a38fc94987bf08be116c229854b0bd2161409a8125099621fc71c8f3f1f1a00ac052887500d121fe04d80a1193521d64388875131a25f4449887f022a0d5405a52a5a54a38fe83884991c7d4a9694a92a51c72024c6b252a5a54a026c72152a5893a4a9404d8da8a54b340c3e3849b08d212540b3809b1c8e4a04722512b83b20b34185511792ea445c252911092eb126c24c912a922f25d448b52a3814a)) (q (ReplayFast.packedGroup 6 0x1de419080cf11894d1e34e844e9c4f14244bb4b15890a11ec7284b13984a30b40508b9c962308cc8eb904c961f2b947134b0d961a2c6c588834d16292c365868b1306aa2c3a586c35106b62c32962c427085a43ca8e8c58d25894726069897a970b03145c246c9887a10c4876426d881e446a06cc1e504d9035606c80d500411b0636084570d912fae050808917d546468c88437088a2e9a8c8cbb50872319a84ccb7d26e6355a815c4850c2e10dc2024da79c62023c6d35027880a07068c881c09b5736ac9a391d12391406632c841c931b11ec1f9898c9bfb1e143c186fe970b1dd416d4b6396c6389c6d7808f1ca12d8e5b190bd01063b025b1c09b01023b9a5b0c23f047a4062572cae5213208e48134ae5846608bc8154ae3845a37fa570cdfd0c3a39c256bcad71976028475a4ad7811e022469f4ad195c22b445718ad30a362b5a571c5230a3a2da2568cae116c22b4429a8b6295c32b945c28ae10a622b8a5c2c5370a662e12572c5190a3e14845724641851a07843205373887e10cc87351d1811e4742767c0811d9d4dc624c85bf09754ba6019935a970308dc11882351be12dfe3aa92e8885f10ac21784331ae92df621584450882359a56fc6170c32304a4bbcadf12ee2df428e851717012df65bf8529170925de29789770a462df29b7c6a5093623229b6c14f09f2166a9b5c53d093224029b4d1990add21de246887700d14d9e02284149fd73fac05a83550ad94d963e5856ca6c7150c9205361926215b249ac89712694d7e201935d9262159a9adc47b08054d660218414a6af00a421e929ca5c7124c971535583c619bc107535383a6075c34891f6a6a31d443c6534f8842109c6ba534d8de64d2e0fa8660a4fb015c33e85372421212e3d6859d109547b6010927d03de0c2a3d8d1ed07991ebe3d787b108ed4d263358974a68f36ac6448cb7013632fa9a2c00b002a076a9a1c27702ca38fa41fc7ad107e1fda9a0c7550f254cfe3d5833e90270e94409533d833a0dec1f452a780964a9a99dc7a310114ce63ac831906b6493a99bc83d076a1bdc8ce52178ea614bc07b92170f214cd64149333872e0f22998c7330e6e1674284830110394cbe37782bca65b0e541e4532b8a2a25ca994c38924dd4c9e293879096eb033c2978b71815e03da1a2c11906892bfe369857d0ff92bf65b88aff15fa19ac57d4b7196e219e43398b6e96e32dd43378b70a64b0e54991c83306361e4490d83c8a6431eb440e531f8a9612c423b531d8b7212ea33fc67f10c623fa98dc5d109754c664a88650a62f23244ae86c4845300e41145315915222f2987c20b261e1882989c3af12894c460b381a08e5b1cb427f53018a964c02987c93d11494c3623191990ac94c2e11e905ca5bf105496f851d01654c26259816700e94c1e464890aa60b1fa42c2530391f6243a980c4b30b554a0e0529282a5ff059c4ce52fd921e12ea97dc99d04e625941ef8219055d4be604a8d288d630fdc35852ed8956106a894c77325d9232e89488caa5ef1ecc40952f184621a9497892dca5eb00a424184d3087a21f44988402a5e7449c0b6c16d00e94bc62d688caa5df12cc03a4409806a187420452ed839e0b5a358c4ad0d614a0624184d9252624c494052eb8f8a17542b752e9862a1e3a86cc61721b14aee052803325764b4c43d8455230a044a973c48508054b2e05292caa5cb1ee41d8881aa52700cc94952e3849a01b2970d19908c54b7e2928511082921f6269887ca5bb187496d450d81c6143296dc6a50d8515062a0833e916713ec29cc403116614e296cc76b0c714b5e25288c8a24f01d4893919ea5ab0c9c16c52d389ae4aec8de8402a5a3221449a52cf875a0d0a274c4e9256d4b360b6816f0615449e1d99126a50316f494052cb82aa152408952c9896a01d2963c04700920c2a56dc4a115b524664a68918a58b12f427f84e124522482961c3b10f720d0a960c01503b14afe46188a304214ae61fb92b8a577135c95d52bd809e0c2a95dc0ed0165463e3558065231d264e2568992a5731aac86852ab8ed24aaa4c2c4b513094ade35786ad0e954ad63b982dca5671c443fd52b189f61052957c54f0e961abc23b4939920224e2956c6610e8a1422932c4a124c94aae194879a8037006c0eb5117a22e0b622acc5590e9531de3f787dd0a9e31dc3a552a9875a2512949c48325254a9e257919ea54b1364059529d89ae100a94ac61b08094a4e26c84028c5f0ec43dc881e8c5718bc31552918c061982947c96500ea38fc023827106154a2e03a804706154a26387863ca50b23c444080b4912b225423152838a92242444b8112a50314f42b351a78a7a469a932c61b084a499293cc8f711d549d630d843f08094996202864911d623dc20b52558b2e24ec47e5253818e0b6291cd2392481130e26180aaa48f1eec1a240e181ba03840105241814a044a91ccc7122c5481647585431191469e2db8566a31f12c48c7486590ca24228c3c7410a1545fe2698402a2c7136420451618c0618e2894c9710dcd3fae2a18115814a045256dc649082d269e373897111fd2616139919e81ff15244c240fd81fa03fc185499d84e612d471f4995895e012c03d46e98d4a099c37449938cae106a4c7c4af009601d24adc3f312b5224e39d8892931b10fc9414985805644a203cc4b500f1) (ReplayFast.packedGroup 6 0xec947800f268a076c10a821928ca0aec945528f856e0b34947830528d70124893546984e238faa33c04b131e058c89350878f0a1e1c025841c9f0f126c2eb84ba9deb3bd426b8f8690f3121c01790871e46135c034887908055196138816500e533ce2a1853d19e531c69498c7126c5457624d849922b9518e24d84971ae1366e2dc85d11b3551862e29088a8bf0f6c1f1905ea8bb125c24c8d6aa8b7344c2e88d08a00b16e42e89004a8b31e1420e52af891e4abaa2bc49b097551562509358a8a715244645451a8a210f421d8d7aa8a344d421f8d7495b7010c56d544f84325112892c49b092e44927c9c5430a7a3e4a8afc5c70bba457aa26c4b302d601d22adc01300e915662ad8558a89712cc0b38e3ea893004400f81d2a88f142c2d954458592003a054c0a9023925161d28944a8871dcc16b54418e661cfc31e528b92ca4a2aa1fc78701c60c2aa1ec11907194f2619193c8a877244c25d5439920e242a891c4a522454ba626b92e8a86f035c893543581ae0412167c2cf001d239e41488e68c830c5c3205239806648e2969c03325a54fce41993f2a4ab127c92a536f88fe4dba90bc321242d2dd61898b74a64b1d3c992531b89364c6a932c03524c9469e24191a6a8270c54a0954078eae501a0b4c5eb02d145fe014917ea58b10c4962534f88464d3a364c4470d912c461a58b1096c308dc5b051d7846e475a99ec32326794c9e3a99326a4eb009c93a52dd890a4b728b1c03322c525f6158897ca857124ca15540d8a2250329f7c31527dd4f5e1cb93d69f3b0e747ce539d8cde4e729d1c755274540662569018962b121c58a4aff90a62bfa204c48508114d0618a9340a67f0e7499f5343896a4d0a2d8c66f0b6121be242886f08093ba61bd8ee8a7db0df49f6484f909e48aa5c2c32717094ca63b79328a343036c43a519b8f0e468288bc7652335434688b800e8aa315448684adb884a2b6a2cbc53d0b2d50ce2698423272950c63b9863680132204004542f892e10b49c952dd84624b72a16d26d097550ae12a806ca8530ecc13d54278c62075aa12c3350f35508e324895a90fb120c43e542189aa159aa0fc421232d507625288caa34f134c8d345718ae211da4c8c86b13221f3aa0dc47725370fe494d541984a61b72a0bc7670f2d491e2d0881c8237046c92348b381de22ca96bc53d25ad43661f990d8a82b10cc56d52a986ea4aa2a09d3ef02ea2dfa958c49f25614cd606d810491cf1e8c4739334a8231e9c3e7540f8ebe0b12a02c75f06a65012a01c757280550362c680faa8171d4433c9409863e1e3aa03c35f280b06ec16154038d7a1e9c1ab87cc9ddf0c8477740f580a203d29e5c39d2795500602980f8a7ff05fc99653fd8e9e1e429fdc0d101ed4f4e3aa93d2a7f3015c10853f783c2082a9fac75b05894fce18d874f06a21e9c1e488e791ce1f329f8c69b23594fbe3aa82c2a7db0c8c9f5c76f05ad4fa6428832f23194f9e0388e88a7cb02447e3530ba01a4c2c70153e38552096a9f0c0ad02053a5e03f8e96a7bf14d495ec7552579497e92f933aa7bb32d40418d2ea7b71e9c19f53d9876a0af29ebc82927ab1e8c40551f1878a47c416153d3a4364af29e8d25d101147ae8f580f4a6471d3c9914f9d8f56202a0abc1571f394f3e3ba8800a79b0c943b981cb05b54f2e3d5858f10151e763b4879ca7930ea41f447b1862e1ec4105520d86520b623cec3290f393fe6194876905ad3ba63ba80c724193a463a0881a82a7054c74881551dd1054e0ac81531ff14f1e1fb83f926f52116197884524d520563b3860682d320540b485aea78b0c1413d53c386fe0faa41cc3bd0f9220e29bbd3770f1d1fce3f9874aa78300e4127806ca77f11cc37f53bd895e012c4c78419029e13e42cb53bb860a087a9dcc32705a91bae02589130dd625c423086e4a6d711f49b54045808a2b6a9dbcedf0ad54ed6349810aa76711cc01053b184e64a9a983d30709753fa60058fe8a75f00541f7841aa75b12849c949a78942269c9c953ab8c06197a436c05910da02c2072c0e50b6a06829d4c32505a9264e0258992a74f18d4316874a8dd712bc489890b12e224142cc8595029e13e403d841d04c6190c37553a58322263a9d1c315058d4e8624d847b252649b498d539f811a3312104c31d00a20822466c2b3073623329cec1e3273717ec3294659896a012c32c841aa2ff10f48bf52558862010c27d925508294e662a18112a72f00a421c935aa72b121c0178402a727010c20b5391874e09ea9c7c0750342011c02483e0a71b23cc2d686bea717038c28453058e6a13d25b8c68322f125ce0af898e8e4b059c4c744e78a96179c98244df89ce1c9426f42e386262dc207dc0d312e503d607d82e301e9201e3d18806a57b0c543c8404d809a4af29c4c98b0f254e1e1059385a41e1e4a9c1c4bd09c14e0698a82c6a6fb19e49085105a20a4e046be84351ac1441689b937d22094e0621e844321f543461fb90d083ab17ec0ea537f809612bc20c537d887210d46c4537b81b6142a9bcc30105e204229bbc93d13014b0600592c0a6cf05d416344a389464d9a42fc04310bd4dd63fa87f30c6d3bbe29787530f213b562bc876d0fed3a8e2d083b705793a8676a8e9b1d42185c7514ed59daa186c30e8eee9dab3b5430c8ed2a5db142c9768508a6e7))) (q (q (ReplayFast.packedGroup 6 0x40e404a8d2292031c244808ef5a102025469d4901aa262404699809520f12406352821b047e08ac41193dd005e121c97c8e9111d2240420288f311de25c448794df2246098c15783db20aa25ae2e284ba920308ac11f821b25f24f744118e9111d2112c352802f090e016c1f9860d0d7a003c7f492ab024a519435082bd0c865454a8b88050dca25ac476890125ce152409d81351de9545e89980951b095456a6f85c1100a2db42bf8b7aa9bf34d404a907a9d2317a474852f98d4a4f74017848707e61c9409292f90c1a413620288eb209a0254a6f52f9a10e12bc00782b728ce0b2497c90549d234c2489081670a9612cca2580470a1616bc1388e90aa2708f4a7dd011012a3452361c61d0d8548fe45c923e8877544ca7d843b084a359aa89c43f087a109c88d55119a3e108c68d44a7894e2322986c4a52619543e8fb81d8aa1b01f476c550b91e2220405b52d58ee64b52231c463233215b2986c7c50d4a121c02d83f30b7614f496b930d12ba0ff4a8255098e821fda902d36f12b92ede9029292976b2edc5da830aaa0f14bc3c955058d4a1afaa81c61d0c2e4052a80c6c308ba12eaa7fd2ab03b153de04194f6a9fb1f1c1219054859f090c16748778f8e21daa7dd47b086a108488d54f985824152a7bc07d1a5d53d6352922ea9e702546635433892e10d424385cb285a50caa78c08319693b8621a8cc09db73b6c77084231db13b6e21a84211db553b621a8d30a7bb53b49ee54efa0f2134c83b54ed812a53ae03e8ea8a9d3012c20c54e79b06108c6b446ed8f8a1bb2a72c77b0efa1b92826cd35209a339294ed26d28ad0006a728001012a4a7469354e5a08e4a76000929d22b7024c697503fa2b6186c81f54e38122350aa70c6172847121c01784252845537e83d904d1ee14d9626c853d26c9514e24f94529a07025c681503b9fe602446bd41a987f606a401046a98c3a185c81d45478d52151c46454298ed618fa373c49b0dcd507604a809919fd245e07b891727054d76191830aa53b026c0005239845e405a7c7cf8f087a33b28bfc5432471432602f8549283942d602584af083624d695381f52851000685a8001296224d40908f70a187134c86450b5a96242d449a8001026e415424290771a5e430c26985430f9643269b094baa18704e483c50b5800241fa826c4a528a53666019929c92c303bc0594935800238222b2c4b302ce01ea22dc6a52526258446a4001a962533c0008439086a108422d8565083e11ec1f98121220a359c6778d991b16361402584af254e106c02f85490d4a098c32188ca9267535449a93628dcf1a943734565884210dc21a8439083e361c4c98d6688b71c946b3429b92661b02000d4b1299e0a6c82680a108b61594824800129bd159609c812108f643248618f8322fe134c2e5854326b9116e09c847b0e4a112c82494df22fe134c2e588f111de4664487813108f613bc5ad85eb0976116c24b85650f8a42d2a6fc1392095537605291bea09b028482654dba52624c4a6a54d7829e263aa6ac54326b713642b3429ba9620a6ca674401a4da4d6a14dcd271a725354025829b0242535c23d83f31a6233942e584d300be150c25d890d08022402a6ccedd0975535e09c8d32a9ab04e4a6a8d33000234c2a6ad3091a69366624d849928c61c946cc429b826e0a6a97ec5b525f911be3c3878308dd534e03b9343096a0adc191928aa9a310e421a8c9ea99f38040508c928003134c2e5847b07e64dc448688ed08024d6c000936aa63b126498e484190824672a66c90f26e1532ea169292a99316fc70554c783d20882a62c3a707cd52c6a588c5798ae411a951c0e905824a8a363c485080a258436352b180864ac2a61c3bd1fed530607880e91e8552fe35284a1119152f635284a1120152ee241917ea37b4a4c8de92a4a973216c1f554b7846a1f2c4b354b587560af2a58d4b1295652ce04f8fb4a96352ac693453989f614e2a57d29309b24da69b488f08caf107432b8450a9570284a5554ad88a2106a305c1a90c1552ae0518cfca6df017c9b754a98b72342aa53c6a50d89100623088ed125e100435c8564a94b255c4c3495392d2254c2d854a387ee1122a50c64310061bfaa4fc16b131d14e60768538a5a702949695399870a0762001c003230a4e629b7c54326dd5216a4284baa93b13b406553c586024f12941c05f2505526e1d4837f07c93ebe30e86171f5d52661ad9412a92f1874a4654958f1e483c1075493856e0aec0ec5491838e0c941c282d482eb05d49d145398066135c29c512d8936125c8965295806a4a52a47c0d706155236352886ea9174dc493692e8a9130eb413d5487876a0e9c42e5087895e421a952c02901d2029495248d5846a23522adc4b302d6156c08e519ba336008298bd1df269e35924b3c6a5262d236646c8966a5e30fcc9785485a6de242a965c0a31a81117e07492cb014a117aa41c5ad0d8d52066bf843d2271225602f8549112a4b2aa3fcd79087a44caa3ec24f2889514e02f9452a853263ca1492a6a8f751ec212843f1ac951ee88984271af5154624885509a1b241c4ae401b886e3432006c00d003551e67de907b1e2e4a0483c547784320b3400754758b461072a39c239202102a60a680a9029105b6023816ca8e3150c2b5546f9ae617146b5546d8f061e1c0b385b2a51f) (ReplayFast.packedGroup 6 0x1652004c6c720c65194004803725c641fa004cfbd001234bc0218427016e124c126806d0016045409581af084e3c5c8de9078835f3e4424192650e1e3e5208ac427028e5134a3c40b7806a3d248a080e909b246f49498f9711e2220405b812b29f100267de814320aa04fc697947f08aa11640968f711e2e010c213803507ea03a416092a3014a06bc43d888110da00248c288f711e207ec10182b5034a04549209455080e30bc19d8151119a136c25e872ea8ff050c82a813f1a5e010c213803507ea04b47b8947f080a23c444092a31e2d51fe82a8f17035f017c07482c1014a21b40d78008a8e713e4a2a54659a5e436c7de4009801236da86dc0911c1126fe7fa80911ca11b1e80890630c3a00d44df86a508162404a32813f027a415411d90db0d8d51964c88e08a89f45dc93c8adaa75b1f14a82467f8c9210cc10286190cfe4eb21b2c36511b3236436049bf937e3ef2a1cc31f041550de3e5856e937f50dc83189bf20ed4d3e3e594ae937f3c5c205844b090a4b1408183f501da00cc6cc84d725a626fc47588f1159e23dca5f888109de14ec2d5814320aa02dc09682c11ecd16ae2058c9d0b863724a2a84b302d613e42bd85aaa58b4d3c9625437a86e26447ef5437932202446ab52c5a58a355a49fc48d08fe38c244bc897127d23ee47d94cca847403c11e8e04a70f283c0dc8a1e9b6f00c416080b0837f414411c900e805b0b040df402b805636dc0188df2805700b40158f0aa6bb3edc7e0812b26de3d620b6c4b302d94c5e01a9496978f2f1c5e2830aa61b377c6dd8e4d2502392a6f0c47b0906392a6dacdb51b3237822e1c5c31bbd4be66f48db525f237822e1cdbb1c72393472485c30a714be6a6f8dea83834a5430d81c0a5cf31c479045758aea1b72372c9710dc94b5e0dc867912f94a3e08e812306851fce2cf85088fc31f843f9515f8ba6457a89ec5d5227949fe12f82aea4db04740a551ed870a032a7a9c4d709a63d4a8abc4d909ae454a10ac219042a0c2a072d29311e2466444084d918e20294a6a814f01ca02ca895d47320a907ce8f681f30615436607784d7159d413686c8991209943664c88eb0a1931d8c3fd4d9b9b36363c2e28d948baf175c2e88d82a09b020c83f503d8bba3652815c7f5091e1b727c7d2ab0f361d940ec4ef5856e0aec0e94d259a4a01fc04c8ea89a4b3a240418fbc9a4750dc03a4c178baa52ba5a9c03b29260054023912a93270adc9ae4991932234bc0488991059e3ef24c8c099012a0b3c67e43658f8e0efc1b2495b812a02646894863810632ca167cb53059e1aa67c794508a8b0abc1f18714859f151438582ce8c8b02545ce45459dea2d4c2a286450d52218a474c6a521b1218e69790c920f91aa6352802f21b2025469b464596a61912340c55d08ed191682693dc859f0b3c3544547812a34f22a2cef527ba0b3c115823d047e455c9538d250a8a40ac8648d291a5a264c4394545a7ba455c953944b11d20b3c115823d047e349435286b7005e121c02d83f3202a185c2028d2311e623ac38a85ad12e2218c96b854711920f8ca8294e50a8a0abc0fc895b29c21a043228c170e9e2642692d45f055e1c4c10d8d25012a40f28abd3dd04c62d4c0178487209a40ac30b840511e625c48648d2d1a5e192437350c9805e121c30b840511d623dc04a8adb20e11ec61cb87b0a09b1a94017848707e61c944c7815f2056185c826502b9a6e025483e4b53859e1c4c354cd3d012a420a167c6a920560b3ca2846a9859e40ac864915727ba09cc953944b133a053c354907d1a5e185c03b917711e616b46188c2d0d8253f497d46a9889a00bc24386a9080a23cc47585ad120a1adc08586a9164221bc36082ab08ba11845a98829106a166483d5157a0564204167902b219200bca46861720f9432681593dd045608f486480771862404461692faa1930b3c864502b859e3e3c04a90c927ba09cca2592a728ba0b3c01784871a6e34d4815926d12d5432641186b70e293e3e21b84350872361a748c7c7294d264e30b81f9284525b636f871490f3090ca274877884e2eba2cdc31f270d0b3e2cd82cf27ba21dc9868901083e264c6a9487792021c9443c459b859e166c698809520ed166e3e2802f090e1734269936925cd0b3e167841f27ba166c4c989008b370b3c20f882327ba121c1f9887710f224046a98805095e263c953804b29d2106c35284a5029e057c13184f90c86448c864896d1f1e24ec2e2859a9aa7520421a84391b1524069a791df262e10d46b34879a8fe10d421c8d8490ef1c948ef8e9129cd0b3e384890110464f740178487059e1014a46886f11e623bc22e85ad121e21dc8ab896b210121de39292f8859f3bd49ee94650436240430694fb10f2112c947887311d200bc35282cf10ed21ce1ed927e859f183410d802f090e0254167896b121a21cc03442cf9b0a3e1c486926911da529c6cc87c719b60b3c6a9528f90460a7c13882a5001e0af458b92ab164e20b45924879a7ba00bc24384af210e263c953816504c60a7c137800f251e0adc945944f10f21a94a1c887790ee4152a1cc6a509360254a80896b2872448aa80c8771aa553ee10d930928960a7c7f454658e1251928abd14922ae175ca8054df9f0e49b46cc546592023bd4017948d0c3a53ea97cce91211d40e617f86669a47)) (q (ReplayFast.packedGroup 6 0x110e2228443220510ce02584af07ee018ca7493af23350b4e16980990866324a2f3c6050cc116ae8a185bd2295132604c8c9a85a7436c69741a9a62a0b0a0d3c485127d002622c800919f900362e584ba801323f4004803725c6116400688fb1f8d003647e8009006e4b8c22c8fc70b5610b447e8009027a04fc22c847f001a069c0d482d30f96529c11d8fa085a73f642f38fa4835304fc0d383f512ba4dbc0938f570bce3d720d3cfe30bce3eb2006c5ab08fe10b447e8009006e4b8c09e813f08b20fd436f8229048a049c232846908d63f04601800d0c1a069c7ec8f5b005226fc20241a788fe1a943e586bf240a3d62006c21b1dea018ca3b800f001a3fa40eb912705a6031c0d48075034e0c04a1f91a30e2613243fe85390e960af43de4ad58b96341a47ec45911fa33f24dfd36f11d523f622c85ab0dcb02546ea45ab9f7a116647e800908b21b9401b92e31a7212841fa85ab08fe26fc2e984bb12164dbc0938ce4937f04fc69948ff9dba3a4247ec4590dca1bb604c8c928dcb34bc22cc09f08b2418a363c6e511fd116604f8433001200dc971813f07ea41fc83c8485289e41f40938f7100be150ca5f892d0dda1c4c8414433813e436a08ac4871bc1002622c8cfd08b23ee40048459022a10cc7d0804308f649947e3870f1f89045622c8cfd001211642198115085a3e847dc85e787ea4c5c8cb823b11d63edc0a1935c8b8711f49b5890d2639116600488fd0b86333c2e18009084211ec22c81150bce174c94094db1a7234d46728493049a5134005806c8bcf179c2e18d3288b300242f388fd0d8e108423f84a1013e116469945e78012179c214842d084235622f3c0090bce11ec47ec09f1a55179e2e18ccf0b8634ac08a85c3025a33949698d308b87027c0044433801204548d98229092210cc2e188fd0bce10842168d0091fb3c047838ccb289e3c122f3c8fd20023f9c68785e7200d23f667e88fb9f72513c7e245c388663bec2198cfd022a10cc11484912366002421685c320023f9c9d087132011170e0048115086623ec7dc842d045211a423c846507ea4a4c9d088eb11de23dc9b7890f28aa4c7427c85c30e263d822e1c5c31f8523ee08a8433045212447e04433801210cc363c09f199d10ce08a8229092211e40048433013e1b1c210842b1abd1b1e04f84a11a66174c25d890d11da4a4c69544338012027c21985ab884234aa219c115001246cc1148491013e10cc6b08d9127421c4c6cf4433822a002411484790922027c25083f508661c4c2d584bb121a242c47686c7252634ca363cd5b26de33a22d5c5dd0ba63652219c229092211e409584331a9a354422cc5d3299510ce114849108f234ac69985d3269d00262198009202110ce08a91b304521194234849108b210cc36385ab1fbe34147f9944f1fe91b1e79b8cd51e8e513c7a44433881651ec6ab843321f116ae83185ab1afa45048a685e7a52649e410145ab9a5e513c89f9293237a4a044758f95228a23dca3985c288b30454114849108f246cc22c860d0bce16ac7ef8d051fde3fd4213929311e616b49d687131fed179e22c860d022a08a4248847923663cdc66a8f451e92109c014840511e616b49d687131e9916ae96284590c1a0454114849108f246cc2d58d7d1aae35dc019840511e616b49d687131b0116ae10d81150452124423c8245236600e401280e90d8e450487d85ab237a4a0415f8f97228e179c0e946c7a0c603a4012804308b21834334811504521244234847908ca06b42508285080a23cc47588f111ea16b447b888104ea4e4ca2a80590c9a13e4a3c85c3028e0d2c36383110416229445c82c30eb65412363c407016213640528f908b8704ac0b586c70ab5116678b8fbd022a086c1228713001e0afc96281150452124423c91b308b235f46ab8d771b021f1460b45aba28243ec26c840688b3045483180e9004a08a42488479080e136483c4407aa16100a08ac40708b2327408a8e4f086636ec6ef80e90c92102c36f8103089e392456a865f0e8a1cd471884f321b104562038459022a1c3c7188b15193a38c42138dbb1bbe102c08185c3089639242a592d31b32436447588f70b551b1e96185b2822b045410d840708b236ec64e8ddf1c9638c4213930d237a37242ab944d0ab60534005801506de0dcc0e94459880e34bc363840708b240ec56d88f911da02442438f0326ae3fb2363c4070d8e23ec4c8870f1af923ee363840713221c3c4df46c7880e11646ab45e7802a513222cc0911fbe101e20384590bce1b1c649487b88f6174c94e92928d8f027c210847b1bca2b6c47c88ed1b69179e22c84070bce323c645842108f61b1c48688ed25d2327a363c4a10976176464f45e7813e101c22c84210dbe11ec363453989664bca203c4071932027c6ed8407813202546804115880e002443d8459022a102c081844b013e108423d8c8b193e1764076853929be135c5698ca319562b3c2f384ee90f7116408a842108f61b7c647804324ca3794363c71325f1116604c809519f9101e2038fa91a3a02446fb4407880e33ec04c8c90880f025404f8dd286cb11f498d42b5885a23ec9584203808650520fdc2c104761f1c1b241af8132343a08ac115035e3f7c04a8dda835f0454048809f1c6104566ab8d010132326205bc4a109f64ac440288fd1276) (q (ReplayFast.packedGroup 6 0x8c68ec82311bd94a16207909a9a0726043c94941a6a225042f2472b930e26044a692290c4a1cac26e4bff80ce4a149f98d0329c52f9603f8e9a97872ffc5e1807f17c94ece04b8099188911d623a93b2a28b45148ec543f80ea36aaa10cbbf1796028c5eb541d860e51aaa0dc46708e61b72a0ac04900e95046086933ea7f7163c1d193d4a77f11b49df51b78cd246da9f9d3f31a064a147e753f39bae323c0508dde8d1b071c34682208f1b149c415878ca41f483c7f9c31f03c2083a775c28727253b9682a8d4d085a4332749d3f31d26022c0478ff29d273b940518e929d1b415482080a31d1939f673e84d91dd54fce7ea8ebf011a42ea9d6c6690cc62bf24cdc19f29711e363c6899b1f393a368209055011e3a329cccee31986023c6bb4ee3810e02847714157a08241540508156a2ab149c4189154a59309e4964827a822f0ea40b940dd822e03729cac4910451489e9138ca0a72707842cd538583c250e418f8753270937766f480091bb93abe7e28e1100fe3aba9c4cc9326d702246d140fb8b2603ea71bcae11c6d4d8e22186a921f12ba69b18ae920b94d8e3e487c722154d7611f906aa2e3483ca1c4d258d9a18da5c4c19f02112c2e05f9170960b34947048dd5011a368a57ecafd160a19b433d867716152c1658286710cea2c1a582cb050cfa2e229a7c3572615380e3e58e029cc7398c8269108a63f0e941a14073809209bc039448d891a369e6d38ecf81363b3a246ce1b213a020c75a41eb8912123471a41e783d6079a98ec47f2909258601284d512c1225e27c8896a5d71224975531b8dee09ea359c6b308ed4c3629e93bca60b13649af52f989060392701d0551c0638ac04a8d4c9c07264470152f3838e3d828cac52327f5440e198869d0546089a0f3c1e700413d7e0f482809d0b018c25a919482af023c65c415382a63d7c0ab8e84a00f15fc1c187fc9f63187430c910896b33ec47f24b4396860d345ac450d8b3e143239fc7450e7e15727d7cfaf1f62401a340c7332205182600f81ab0e8a1cfc3048680a5d31d1439a84ec90131eac4044fb1a5d23ec430d8fe6a5d3185c30c8fa6a2071cfc31f46c98876440c3648d5ea5b719ec958c1b92029430e17f82f1043d1f7624190c28d971f7436587ef2835225e9b188970b2d47960528543004a479276ecedd25614b660528033237e4e5293bc61d22fd459613b9164a4cf19e40dc8e4ea37b0784147805504213d8619293ea8fab07a47b047d18fa21c843ea46878d124d321e7c2b7064a0c2a1e5c68725210b7e1e782df0795454e42190daa1cb14c49914e49861e499c9994e199c3241743e290e49c331f1c3e49152966b0d7c1ab8b34822f161c93b811696730d3c1ae835916712e0682e8b8115ca3862103c1ff040e4052499c48312652c4658891bc91f70d5447d48fd86323922302c47b11f9110e221860488b305e422c44c3886a130a969c3f528a54b1624194d4a56311fc96d529d8906536a681c09b1a054a1604d941ca48311f498e4551831e526a032c0650aa1117e012845ea00b174c80240dfa10e037a91cc39127e545fe241917e8dd312a43744e91865e3a4215dd1b30575254e3b089528cc312043305205886a4ba2900c4b328d9458e2419162980f30046034c7b8c8a31ea375c4a50dd521b6012886c8f6b1ed423b487d88624ac2001c5cf09a6120c2a1887d26be000c49651e589aa47949688960a3cb11f42e59420a0b7163482d51d787ea52fa8ded1d720b9466e21c9316a2b30f0c82f51518e8a4c125b8c6f316e1452e36692d881cb00cc0725145846e48e24b2c2b7064a259289fc1e9251609e2899d39903ad436e37b83b5103540fe1888de496c31dac900863e95cb2d84572503b898e09ea7aecf5d20d54006a81903e9fdb0a8c63a4fe3874e0ecc0d04fad87660a027b0c3b3287d3cae84f90c109b23caa6ffc2a106565312570cdff15c13d7611e823720353d6e8358e1b046237ca6ffc6170c3637fa7abc2a3298d1bee37d81f50bcd3c1e273881a91ab1a9424488d49e0b0e2c3fe4f01891651c2273c48f09cd3bd60678537119a4e22748c8590d221e620f8c1f10041393e41994989c9305ec9964de585864c541074953862602bc16342398efa17ec4a9422f847208cc11790288473425c11c901a9bc3425c71580811d89130e23d948a822f045c8aa85b92275045e2dd85c52261037693b9159226617448a840bb81ba045c05d84c2898f467c1d9807481bf12bca3340ab898e037c0554ddb8ece1e6a61bcc0118c530d61d58c2f874a1ef25f9c46d233d19163228bf297f7012c257841a97e730bc6008131186e376c09b8c291b0e2e7421c8de117e646cc6078bfb184e30d405282c109b24a149494de1824230026edc139180136d65e480a11715361e014803317293606355848f263d33a633186fe985f0bec17c82ef05fa2f1a60bc6d90c7d0aee3a3873905760adc1228039006218dc0ed4c019802027c5ce4031848a00e460b402d806200b260bc21b1de92b6e10d81d8937f26fc5d3842d18b926fe21c91e4927f123c95c48fd886a4b4a2adc5570ab523ee3ad94108d7f0ae415b86bf11f62d3c1a68b4291f70ae415b835106b62cda35fc2b9056e2cec5a3835516b11986245848721e9110e21c84428c0b181421a84411abd18166ac84371b0d) (ReplayFast.packedGroup 6 0x2c765968b1d10662caa220c4410b96515a5f6c323065607625f5cbe304aa506a5f3c467002201b23ebc7d70fc64a6a5d5c2531ff24b0c5d58a7697c71f7c3f8929a97c3241c86f4bdd8ede0b625edc0a50a86136494988eb11e2461444091991fd52f5617f82f1044d2f462d1938a979f07943718974979b1d449be4bc7817e4ee23d2c1e1051a082a2fec7570f4a17f43974bc59046504a5e0c47d0b7214f49834961814a25825dec29f233d2eee24e849b092e3b2c95390e097730cac5dac1e9043d2ece9f98bff1c3e027c64a423d847a37525d7c2851fce2ebc0008e94975f023c7fa4ba78656519a5d2c09b1f7919762638172809f013c32e841a973b12143e594bb09a64da2002c4d701de009c6cc840711e223d40d9888104ea02cc00280589733010c9324b9589064c125c5c02f0a864d7a5c1c45126fd08f67e3823d1f41247ea169176894f0174253491785620e548c48b088afb145c06885f70bde05e42af89168ae315f42b840fb8ea6145407d891f0f212dd618d875302f62dd48fa924e8f330cbc3cc4b6f87561eda598c753097a25a2589c3b3291d2c263ad835b05852c1e194876921a23fe2271c4bd015e138a56fc767284926fe4a991f505c5268e1c491fe92771484484c0d101f123fe1bd93c891d3164c1d180fb27aa249c4d1487780ae03ca439c76924190d0608c8340903f1da419482da8b831d4429b879289f71d7c0dc9381041d13861bb92f688bb1d6416288bf10d2246c4cc84e10e521f3a22bc4fb08c2115c22e84290b7e170449d85950dc24dc498184128b8310a422b891126e102de2e080b68e8f1914631473d8af213b2373c6a509522422227c23b233502de21880b685fb057c4ce42bb8c861b9a0d3c19700e900c65898b09057600c40d382fd185a019c39c87470c7231ec3a18749180204dc09c8adf089e04c427a87ff0e7a08ec613473d98222fc460e87cb09b22e0a17ec2bb181e00c463d823d1789069e63d82bb006208ac38982fd103e069c6008c1b047a2f5217ec73d0e261c2463d82bb006208ac0338c2d1802069c09c844f026210e417e823b1842308c5f893a118390bf617d82f905de0bf462d905f18aa4e845fb473d985a1c4c63d8031045630040d3873c903f21cc11e823f18211cf660082bb00621cf4439881f04762e62439cbc104762f320d3c3db034d207e60081371749113e6098bcf0476113a39ec23d059e304a15dcb9d185a0bec17c82ef05fa0aec04a8bc68e2b012c25794ac806300c458346bf8c8a31b20d3c7430e720ae415b838d02761fda02dc4b30bd2059c946403180622ecc02d81a718521afc21088768d7f4c5c60741a798da317460c89bf262d016e58986bf0e2a1c4c35b806300b61d1c3a1873905720adc1fb84af254e0a9414f86b5034e0e343fb8583253d069e35b87430e720ae415b87f9176900c658986bf0e2a0adc018821b172a069c39e92a7053e003c5b8869317f51cf639e82cf17a1069e58987150062069c5d986bf172a086c38986a5056e102c250873d059e2f545c589bf005221bc306800f17c20a7c439944b17b62f3447f896a8e7b2e9c63147158d6e016c38a86bf16262ee414f92a70e7a2ecc3a387430e720be431b88e9137e11346008baf2896091440f8adf16e62dbc3718b3097731adc5898bb300b61d0c39c82b9056e1c544748baf180204dc09c83e30ffe2ed65868c26975f1a945d38991171648bc5ee4ba7979e02545d348e991d2318a5cac2d3180d2d1633792b08d7f1afc61648e997662c4c3888baf18f253d463d46bf97662c4c3a387391802191435f813105764a245a2871323222e546c3931711d240525a2cc01057604c409b8b45172b2e9c0448bec968b19143528b450c3a2ed25a2cd870c8a1adc39c87430ff20adc437843917322e945dc8b950f8e0b045a24bb597c602245cc4bb380b630e25d5c82514f52e860f18de4972f1b544128a78972306b412c4adfaa062b7c6334b098d6e2c1e3228c2c95f319c455c444f986e04dc625405b80b61c2c3818ba080b730b45f587470e860bec17c82ef05fa3004322847f0d6e1c7c22786bf25fe12d44c2899d04e62074025815f0cc61bfc3518af917722e2c5da8bb3175651745cb805b0b8a0fd42158db495f3191423f809517c22f745ed8bd1177a111424c896b25a6242a35fc6bf011202545dd46bf9722020c5c5444f97d6113c5ce808917cd113e32286b70e721d0c38f8c01026e1fe43a382bb0c720bec17782250f320be497f84b5130a2674139881d0016012c09c86630dfe11ac03682ab03222be435f844f15fa316257cc6450d6e1ce43a3863905f60bbc11287991b362fbc60f8619040a2be461d8b0910662c1a60fcc870b8a32125f7cc1f0b8a308a5f5c7090e022e865f78c4317422fac0008c3c97df51b45d7808717de0004631546d811e02845c88001174d36d62a49306979336d45e48c43012a2e826dad46d013636d2a36cbd501262eba2d3c5a7076e038c40e87410a1d50861cf80cf118530266049420846f410c11b8e04a12b385c8378991212951ae3de929aa5134a2431f5467874e0a941f65465863e14ac33e8792a44b19f4912545387320cf2a27c4b328294ece0008daaa3b3026c0508caa98134ecc602809b18114266364843b2131374e30e8dd29bf7399471a861d1bf5))))) (q (q (q (ReplayFast.packedGroup 6 0x71c5b98b4118f71d7c1614c678d361a545bc8b7310661d445bd8c7916820b0c0d6821e97772d5c14c8b0305222ccc14b8b2706da01e45f88b6d10462eec34d869516f220cc6338b7a98f30e1c9794c678cd22dcc36a8c6716be15e48d48ed498cf1d44a838c5583362b625ddcb5705322c0c1488b33052e2c9c1b6807910460a149f88b7910662dec36a871e86db0c3462a4079977623844c188bb16ae0a445998299160607a414b8b27050a01e456c836d05ea0bc4192833316822de49ef8eef257a2db45af852316ca130428593a504f10db65e281e9044206b40e38b4106da2c245a692a916f52f16334869b0d2a2de45b987510f1d01e61488b3305322c0c0f48297164e0a141988079169a2f141b6c34d06da2de4897869b16f608840d68b08978b2d0437cc1c7043d0db65bf93ef0cd206b41104079866200c40f483ad04f609e437c807925160db43c08b4116f246dc5bf4bbb96ae0a445998299160607a414b8b27050a05e45dd833118aa25145a683ad178a09ec03c827898ab0c3c18d8b4116f2071c34d8f56978b0a5c1b98b2697772d5c1488b3305322c0c0f48297164e0a140bc8ad9063225145a683ad04f609e41b98079a3460d0c0af81210f76097436b8078928b0e441e4834b069a0d445a092f316f518e61b9834089e32db45bc8b57106e05e429a832110ba18e45a093df131647f427883c905be0e4414b8b4d164e0dd498948b185220e4c1e64639906e0e243b79313169a0e4431c8b3305220f3447088dd1306233c993879116be1c843a880c723022dcc16e81cf164d18e61c49313169a0e4431c8b0305320f34470898328161e545b9867316e22dda31cc38925e60a8c59382970c7113c61a584f0914b1a6c3ce463987124bcc9899041164e0d3c5a644f1831e2d5c1a6835b169a4c4c5bd42a7838e4ea2135c2ab07d509a60cc929881e32c9c15f831f0f120a1407882ab16ae0a9c3398b7704d209ac419883716f613c45b6426b96e62c9c1558b57054e19a4368878904d61dac8fd44f196e61dac3df8b270da22a4454685b510a60a74939834d169909ae593829f16660aac5ab839316e61b441428b7b06b6417c82e80fd10ba1c2c46e85b520aa22c45dd847f09763b7413542698f120afc14280f116e60c7c59382ab16ae0a7c59982a70ce62ddc30186690da20ac43bc834b048618e48a587370ee22dec5af8833264e3bbc95e80fd16da2b6428a88dd16ca07d4284859f04d22bb2153cb73164e1b443aa8a91151a1e3c4118833106e2dec5b6876b24e62d341a6838b053b1fe457f905d0f5e1b0424a85ad20aa244c23f84ba84d322c41cf807104d107d606680d718aa230a0f8c32b054e0f920bac523018713c42608b6481730c545488a8d257a4c9c29a851b16be2b645b2933523421e1c06d84c1018602e4026830b03e24bb207ec393078d03a65a081b916f219e43a8831f02ea03f416180e9117a2c9c45487a516660a7c14c904082eb2de45a0926716f60d2c074838b164d03a65bc8679168206e49338c3d16ee0c7c3a882c3117a22a43d28b330de607d445c88df052603c4a1c821318ce05e40748ad926f209ea078c0f116ae2d040dc8b790cf21d44306831f03f205d41a582c3117a22e445488df2872084c3d28c67166605e4074829f15b2003c0818091013e04f46fb417581e22d5c5a081b916f219e43a8860d063e07e407e82c3117a22a43d28b33053e003c80640fda4ce2dec0dc8679063e0d341ac8b4d164e4aa459987a51156262ca058823106e2db42bf921c81e32d040dc8b790cf20c7c0788b3303c2082c45288ab1172262c9f7940b0696208c07e82ab164e5014a038b4d128a2dea07ec34b07d6321463c40f1968218340fc80f1001e0a740ba40f1874e06e45bc86790c1a07e480a86a100620a943c281f501fa2f147d180f115b103f60dc8c8515b20cb40cf80fd16da40848b9851b16c905d61d38b4103722de433c8175190a2b64196819f18f62db41a58381282620c45bd4c85837219e43a8831f00a2084c455898b182206745b64c7b837219e418f83e71046502c4c388a90426014463cc19915b131b6191837907c905d65bc8679053a0e9c5a081b9178a2b64078805119fd03c60dc86790ea20c7c0748213114a22ac45c898b274603b43c940e981e203a40ba8792978b0cb494c83ed06962f12633c1e116660b841739267078a2dec1a68359169a4aa45934c6385c20b9c1e6921b2815317634486870e6a181a62dc30f0f3a2d0262ccb4d25522cca62ac39f15d9312e14393f698871d947484c3d862e17ec0f181b90ebe0b0c45b88bd12a2253445485b10ca61894310820b0f4a1a9425084850526437c68686c49877078c33a820e9873013420e4c378efe0bb44938502984f4b1c03d4c2380ae307a5d0c1b900ae2e82610c31327e9307e3af81b91bc930763be81e52841306ea5286509833033c4664c118a6a1e4a607c32306f20f9a600c78503ea0c2a5fbc69308912fc641a883705322dec5bc912f16052fbe1c981e1062e4afa314d10b1f6240ca311c6230e4618a2596c26720d908c611891451c252cae0388ea096530c8477a4231a28a08c258ec6e321952c6658c8b1c8537150c11d829b0ad52c4e0f48b128d8f1924363820296370bd4178817696332ca458d882516312ca641688291651) (ReplayFast.packedGroup 6 0x2e45a080bd131647f44c48867106e0c9406481c7164e041c14b82de820f0c6c1a5835d18b62dec576876f019e041664a82d8819302e45a0832516da2d5c56c818916f214d405e898b23fa20dc18d80c506960b5416b93eb0eea2dec42e8b5f0ac6455409a8ffc818b0f2416f8393050a2ed459940bd96ae2db441b831b15222a349938b5f018a2b6429a81890f221e543a8866916e6041458193cd064a072c05e80c903ce0892082c31b0f221d445b9874f16f61e5433487270e421dd415b87790ce62ddc3c28b710c062ccc8a58393051a19040e783cd01a22c9c46e8b65119e13048c08c870e9503165ab831b16da20dc9938b5f15222a341938b85018a0414581940b020e2dca082cb57063620dc9938b5f018a4f345b987510f22146c061c0db16c902e65bc8b5716da20dc18d8c5501724c9c5af40b996f22db45ab883718aa4af428d8b65114a2b6406180b905722c0c06080db8662036c0ba810485732de45bf86690eaa0afc18d80e90ce62dcc5bb87710c062dc459980fd11c222ec16181ad0c7902e65bc8b5716da229456c883718aa4af428d8b6516fe030c3aa831b057222e446f818b01710ae616182c5040202b48ba8b0281732d5c061883706360f245ab8391169a0ae41c788a515b220dc03c829901720cc45814c5596ae2db44c591fd16f2030c41b8c5503160b7a62acb790636030c4c591fd106e062c99683c915da0e445a68639052e2c9a452c0c30eaa20dc18d853527be06244c08989131622e443391fd05860b7c99683c9230606b41428aed072203e45a681ff0c722c0c593822322d21a545b940c3906e0c6c1a5835906b60d345938b7b169a4aa49898b3315da060c061898b100347f445841d18b023682061d3df264e4af456c8b5f0a3603042c0876d018507165b68b5702ea2c0c18b807902f2071459381d1168220045bc80e9106e1d545b982df11c222ec4c182c3264e2dfc0d68b5f0cd219cc3b886d11149200619a81d116822db45ab8175160601e40bc836d05be238445d84f10d0b213491544f196ae0c5c5bd8b0903722dcc3b286910c0d0db6411883518a907460e28b2716da2d5c0ba8b03062e01e40bc81d105be23844c1836d16f202fc1c2887286db4c9ca058b5f16e6073c5c241c596da2d5c0e281d1904620d441b8b7b24562de20e2cb5702ea2c0c18b807902f20b7c47088bb114e07145a081b322d24fbc1618b7316f21d3430386690d0a082c0f18b76838b02fc0ba8b5716060c5c5b6807902f20b7c4708983038a2de43b488a7103e06b430386690f4a082c59981e318ba2dda0e2c32716062a44546932728162d7c5b98b85018a041e0e281d1020d05d603c8b5702f20db45938c5916f205d45b6880109e22d02400c83706361d541ac82df11c222ec4c19169058a4c9c3c88b73015a2d7c28d877110022d92278cc5916f22d5c0ba8b6d106e0db4593817909e24ca405f8b7b10ba4f341ae8b7320be1af41b79239169913c662c8b7916ae05d45b6883706360db4593807902f22b640d0853509e2316c16f905f11c20e244c193fd16f5316e1ae8c8516f505d662c8b7906da2c9c03c8b5702f2316c5b9819b03222b64576817506960d641a7835d16822d345bd83250ede0b6408f924482eb033c1ca831b078a238445d888b22d22d041928c9502ea4c945bd838917b905d62978b5f0eea15ec0ba4c95815a031c07b852f16bd316e5ab8c5916f20c6c1b68b2700f205e462d8c9511c222ec6868d9b16821d5416280ad0d2a066c0c88ad915da493c5af87710af645440ba932522962dea083c0d5020d366e62c8b7916ae0db45938c5b00f2325447088bb1a1a0c94a2181332799361e24d931c9a1b06b40e593ef1681325618d817905be0f14411883307262dec59986950d9a0a8c38f4c5b86ba316c5bd4c5998b2215c9f84c878f662d3262cc36d00f205e48978c58990b0d3c5a6811982320ebc2704c5b86960d645a081cb1ec131665b68333164e2d5c5bd883506ba0b7c47088df1176252462c8b8716e531661ae883522d2500c35e8b41169a1f443b4856316be0dbc9294c55a31a2dea5e2d33918a922968b08b7686db01e45ab817905520db45b688a516f20c6c41b904f10ba31e45a08c5911c222ec4c18bc5257a4c9c28d8b5f16ca1db426082a9044606b49d180ad09e53166458894518b12eee28d92bc914b0db45b682a900f22d5c0bc912f0d362dec41a8c5b114a2d041ad82df11c222ec58481ad04450db65ab836d061e0c6c5a08bbb16f10db603c8b5702f20db45a08325038e31e45bd8bbb16f232145af8c5510663bbc4c591fd128a0f345a683950c722bb2642c775070a0b5a5ddc85724590db61b6875b0eaa2dec8978b7886db0aa403c8b5702f208845bd835b06da208c42b85ed05be2de447088bb13060b140568bbb17e313bc5af4bbb9dde31521b6d04f10664fc45bc422190a61b541c5857f0ff901e65ab828505320a4414b8b0316662c9c1b6807910460ef45f88b6d04420c94198833316822b645bc88330eaa2dec36a8bbb1172260464387fd0af23212643cb57052e2c9c14c8b0305222ccc1b6807904420ccc5bc883307162dea642cb5f2a0e319e334871e9777493c5af85791e0908865ab829916060a445998297164e0db403c83bd03d20a145dd89811172319c11081ad0392)) (q (ReplayFast.packedGroup 6 0x34c5b240bd80f21d8c5bd876916820d6c1dc833501ae04240ca81c4809b01e419a804d015a02f4576818d286902f602680ad10461d8c5bd876916820d6c18783b900f21d9c5af8395017a2db40c183c911c222ec43f84f1281a030c58140bd809a02b403c819b02050136411876316f61da45a0835b061e1d3416288b911be03a43a6876316f61da45a0835b061e0b144348999117e246c45e88a9104601e419a876516e61d9c5af87390e6e1e0406b80bd08ba1f4447d87cf169a1ca41d784e510ae185c30e8b6d0a222d948b3937b0b4a013420d917b18022c0c3d28b32817b1d9c5af876316f6158c42b8b6c80f31da45a082b10eca2dcc3b38b5f0ec62dec3a6873715162a3c56c80af00f2208c0628b57267202f445b88bf10d206240bd91c512362db457680db16ca1dfc28b84bd01a2138c27f8501270617f41ff849f0a7a24e42cc40c590b201e205ec313015e0d6c99c88bf1172219c46f80f111fa460c5b28aed01ee036c2948b6c80f31da45a0876716be2b64057876316f61d3439b80bd16ae4ce445b88bf238a246c08280c500f104160bc818902f62db40838aec818b0ccc58182f50ed22d043b38b5f0ec62dec99c88bf1286219c45b89510eca2dcc39b80f116ca1424285858708164e745bb80c515da036c5b685290ac620d42f040c58ed22d043b38b5f0ec62dec99c88b911be0d6c1898735072a0f141468687166501e605e8b5715b21e7c03c810515da05ec06241058ed22d043b38b5f0ec62dec99c88bf123622dc8e280af0e9a1cdc082818916da041e06d8b650a2e12f406884ff2706161c2af85f2820b1da45a0876716be1d8c5bd9339117e219c39b80f116ca036c5b6852906da3ff2078c51701a20b8a06dc0e30fe501e63cf876916821d9c5af8ad90ec62dec05e8b57267222e446f835b02f20314576819100f22db41b682de818b1da45a0876716be1d8c5bd93391172237c45f886706b60c4c057876516e6033c1ca80f3078a4fc43448b0316ee06e40fe877d122d02f63b48b4115b20c4c3b38b5f015e1d945b9876316f61ccc49580bd184222f445493f10d122c0c5bb81b900a24d5205ec34b06aa4c7c5a640a78172029c1108b7a814f029c0628b41017a2de45ab831b10662dfc4c591fd01b62d341b9834101d34ffc57640db90662dfc4bf88cf03cd029e5bc80c516821d5405e80b916ae0c6c078837307162d345bd87a71066029c0748b7302b6238446f88bb12920b0c08287cc814f2d5c1c58b7b10660dcc5a687a7072219a43aa82b10b6a0c6c3bc8b0301b622dc45c8869119e237c4c0899927b6251495e88fb0f9a150c24486b7020e2dcc307886b099a029c2b3892d230a05fc08941078392042a082c6b70cd206b430c810b16e5036e1b98b4d07162dec581810516ae1d5418d82c5015a2fc43aa8b5706360b140568b03178a493c56c833116ae036ca1a8b6515da14540bf9324820b2d5c41987550636157c0a0857b11f62d7c4cb88bb1306493c95e8ad90a2a030a078cb79018a2d0405e80b916ae041c5bd883301e204145818b57020e2dec41980f103860a4459941c396ae041c5bd883301e20a1433481e903862dcc3358b770de62f5413d41c3850a31f2082cb7901d219cc1468b7316ee2dc459940f184560c6c82081cd05520a7c4708b031666260c0f080f0818b02f405c8b5716f203143348385063604145bd883320be07b482081cd05521c2c4708b03130619e433981c316e62ddc179929083db19a4148829916662c0c19281c71ead03161c280bd01722de45ab831b020a2dec3a788330f1e262c8fe81ed16060c9415381c7017e2b640c280c483db0c6c1c2810516f620cc14c81cda08203f414f8b328387070c8948b728387502c3358b0316ee0aa40f6868c82b70c6c3398b7716e22ccc14680fc820b1b5442987bf045616d418d877915222a343b78c79070e49cc3fc8b0315fe041414e905d169a1e843d785790ea219e41598391092a2d7c82a847f0976243493494a70d8a1a9c19e88d312aa260c48185b10f26133c5bb86f121a902f65bc8b57017202f45bd834b020f15fc082c8532439035636c90d68193061407a40bd86960c6c419835b06a22d045a680bd15b203245818325054e071c06382d716be1ccc777834513122bb443380d481930d2c18d80c916e61dcc0e782dd018e2d7c777898910ce18e457680d5819e05ec64a40c986960c6ca05897f131622648fe80c905e60bc406a8b330c722bb48d18395019e05ec08683cd02b60a14037827881ab0e4c14683cd02f60d0457640c9a816262c8fe898910ce261c454867906960c6c0648b3307260a343d283cd035a05ec16b8aed0e660d12064c34b063618e41d68aed0686033c0bd8733020902f65488a8d03360c9c05f8bc7039a070c06a810081732de45ab831b01722d0405e8987115203241938107164e08941a5912916e64ca45bd8351169a02fc9379491178e1ccc58181ad0cf21e949678b32844b02e45a080c92652041c5938b7901722d045ab8b6d106e21741c2905e820f03245bc80b9168202f44bf88cf16ae2db441b810726522dec42e905f06de2d340f3c39123a5041e1ae932916f503260648b0316da2d5c56c818916f214d405c8b41017a262c8fe898910ce20dc18d8299079a0ba48fc40c996da2d5c56c818916f2) (ReplayFast.packedGroup 6 0x2bc45f8f2510ce0f0c0788aa5151b16742834a8b8f061eb494d490394ee19ac53947f38fe619a41fb890308921f424ccca4512d70c3c584495b9bfe462c9df4945957619b4544493988e611b448dc1c50656519c37f47d18fa22be454147d18cda1f42481d3f11205245e53e866d152d240e3f9866907ee240c337883a920719a4501866d294627ea47ec35920511fce33481bf0412119c008801708da1b4436687f3054201b447e8a09140e2094505871d091a1bdc8cf48fd8cd20fdc2248876915b02bc78548778ce619d454347f390ee1fcc88b86cd0da206fc00b846d236621fc37b88ad213a23ee70d80951a7d22b6104801708da22b45628a23158e369c14b882700ea29dc5588197174d22b6334820907ee19c444cc44d10a121de0df87f3222e1b343688643041211cc233801108da21dc44c86ff1bfe2c64452c06d045f08bc7158e1b045a37ca44cc4670022005c23686f700da21fa43bc66907f618f43b99441037e1fcc36686d10c8621dc37b81bf0022005c236942b10ff467c24648778cd211cc00b846d0dfe49340f48f5704ee0cac1c68349287a4b22428ca871512209454847f38cd206fc38e4721830628b20dfc1bf0e1e1c1439047cf8d662822390d06907ee4184324906c837f06fc36686d107ee1c3c1fd87050cbe1f3c39090688f9f082488b82ad0d611c861fb8a0505422afc33e872885430fec00f801126a61d9431e41bf87ee1c3c1fd87050cbe41a43908ab7037e0fdc1548a050cf61ca20dfc0110e1e0a841fb83fb0e0a197c834872125c62adca0d81bf23d22afc33b8729889a2a120dfca21156e007c0088a0503ae06d40df8df28e431c1423984670f9e1ca436e85790e411ca638787cf05421b543f98728907719d42248a828fe7007c00883f703ae113484c91e915061f463358a868f9f004497147298e52287c0df8e048e530fdc336866b0cde1134543912f13f51c9e00f801123ee1a9e88b81d285431c3c10482a118d21a9c3828c6a8d4f0fdc62f87830f021e143248abf158620944168ac1070629d2150c24b0e1e0824239846707f6004400b846d07ee00c43828be30cbe1b74150863d0eca1a9c15182ad00da467c358924b0e430fdc70287210c92439c0418ecc8e4343f40418ed68d631ac456046a787ee4264125847308ce00c45f186dd07f618f43b2877307ee1c1432f84490d4d1bc65118a210ce627c2353ca1713f62a1c5228a850ce606cc80a42a1849611cc233870f00622f8c36e83f707f61c1432f834b050a1adc00f8011035a1a9c9a982a10db2113450b89fb150e2a1412081e30ce622b445394388db30fdc84c42a187ee0fec32f82a08d6727e44198a068d632afc4198a7485430fdc226909913f62a1c542867305411a9e10483f7222e0ab4346c44d21321a1e5358a8710662a22320c47308e20cbc61a83e88c1f11c400e818d24d9180e525882f14a90ffe23883fe8bfb11c423693c70b6516963b781d88af3005c2368bbc8aef256c6f5809f1955082610490828acf15ec06084ee841308247e5809f1a79151e2a3834f06a228922a3ca1306ae29e2284c4ff14260d4c52144ff869e0d3450744fb937a0d3c4da44e588ce00441bf806c899f023c7444209a0de420c27d84ff0262048409c8209026e417c2728089099d13fe841820909e74f746d98089195513c63ba84f28413082482784670022005c236919f09e20a7c036909489e30824827801125c6420c2a38e16841305e41fb84f10a12394c87f9119027204c48a18f4d041204dc7cd905f09fe1302284c0a11ac6028428491d902623382284c4f1014232ac05684fb014204e40908137099e417a280c5870a1d13fe211913a89f70fdc27d90f10852441a27dc421086a447a278c09b2105139673f8eed09823a1a271d2ab0195133e6708cf909823652266ca95092a2a6a260c483093f00cc5ed449587f20fdc29a851b13864dec549445d8966018c2aa86b2888f0bd492c441b896a4d0c03b8e3f2896057c3db873f19d10ffe00e837302390ebe0638584870f445c9a9436f893225aa1b6c483295d0cf6428879885d3172c5ad42e38aa64e9a16ec4d71e890b566ab844721e50ae65968ed6854343e404a8d5e853b0c648f583cc848f032c8f68ff8844b18f4123863684133fdc0908e5283fb1b5442687fc83eb0cc458941ed8f5a1d8c41d87f883530c743ad81b3035208220f3c3a9031e0f920e6c0af1841071619582ad24c1070e1be885506460a94a6241958f661ffa0c4c7650c6d060e51e8833147505d641e919c82b700c43b88bf709da15dc358412981ae0edc2d08173025217d2089c3130ebe06e433d82c709f622fc175886710ed0426028828f19fd041e1d483a71c7d04163a9950681ef0c743a88679182103a61d382a107d903163ad81b305864c5462540c390b20134197879a817b216492d4079830201c4747404d8e9a1da43b28b4116e601e419a804d16ae030c58180bd116a1a245bb877d03c60664a338b3327c206e418882b1058e22dc0fa810881874fc405ec04d10b22d5a026c0790eca2dcc3b48b410ec62dec1dc830f06b60134a078b09015a06e458181750205013603c804d116a02f434d8b02817b22dc4a880bd15da01e402688b50ec62dec3b48b41061e1d945b9873703721a245bb877d273a078c205891726f6))) (q (q (ReplayFast.packedGroup 6 0x2e5c27689f713fa032c1a686cb815e3cca117c747045e4cdc10486b708561fcc15c8bb90e8e1b541fd822f07ee1c048b68bdb140e1a745438abf037e00c45f88be3177a103c5538a2315720fe4365889b11b622ec31191690a1606b452882f527d52fc61fb878718be103c55346cb84121adc21587f305722ee43a386d507f608bc1fb870122da2f6c563882f1562281c34e8a87072e07a455f8031037e11c423383f9003211b43658be30bf217bc5de81790b0e103c553850b0b3e033418089eb05022fae037815c97b70fe418d882d14162af45138ac30d3a1d442fd8a910c3e253c49e8869130245a443f879314aa27442958979153d2ee6366874685731d1c15c87f3085627e434d8a770d6e0fec1fc83f70d9a1a748d28a7314d629d43a885fb0c3e24f44c0887f137a4dec537840f0a3e43a243fc3210b811cf63b6873c8e8f08bc15c87f308561adc10483fb07ee2ee45ab869b0e021a5434e91a50d0e1ac43a38a77168229cc53c8b7927b21d5c2fd883113ba161c30f8a71128e16748e28a6f081e034c28f85028e8f08243f98bb90d362d5c43f8747178b2b1c4148ac490ff06fc1178bb90fe61c0443f4bbd87ee426c1de90cc977308bc15c87f308561adc10483fb07ee27e450487cf11fa20d437e8a01140a1c0434c90db0d223a8c9ec89fb0e66280c4e985870b3a50943ab85fb13fe26cc30f840f01a614844a391c50a0508be15c87f3037e082400b846d045e27e44f98bb9141223f441a8a010e023a8c5d34bb9841206fc3f982b9045e27e45dc8781003e00c436a86cd17c627c4583905106b227d25dcc9f313f2005c23687cf140e20dc4168a01141645f43808ba780f62cb25cbc78108e6119c1fd801908da1ecc63b90c8968329dc5cb8a7a8e8f20cc41686d5159108be15c87f3041208bc3a38a2d16821a6c3904b4184122d0451f878300622f8a5a0c82d0d3628ea3a3c22f05721fcc0df8209174e1d1c5dc878116812ee61fd83f7177229ec0188701234a2f8c53a86e318d51d1e35b87830e8d2ee65de882d00621b545f18bb914452ef601886d517c6289c5dcc289187d2ed61db919c974f0ae43f981bf0412005c23687010d362cb403d8b7916f62b1441b882d15663a8c5644b7b84122ccc41988291d462b1a5bcc20914f229dc412883114f63a8c538422f85721fcc0df8209045e1c0434d872116262cb25a6c01708da28b48cf8b2d9d4e2cb4821422f969a08240df87f3057208bc233801116ef1b540364b7380e23ad2117c01708da095c117869b16ae284c5118f61106e20b450e8a27258645f4508807b0a1237825a6c1bf08ce00445a6825300d92d965ad909707863f625adc3bd077e3f325a6cb131b550ae63f981bf08e611c423383f905720cac5a68b5b07ce531418182f907560e9458987bd0c56430ca0c8daa96b706fc82187f305722d345ab825504a206fc7028bb916263b3a5abc69528352d3615c832b037e2d341f386b718561d1e3a38be2969b06fc00b846d074e0ea403d86d515db119c00888a580da36aa15cc7f3037e0fec00f801107ee2bb445280310e021b5436689f11406075c9f689f50376406c60a8be307ce0bfc33382b8968330a45f148a595da06fc17b82ef06462f8c23380110daa27c4a2488a495db1fcc21581bf04120fec1fb8a090e022d0450388251062282c50083ab10360af475187b90b3a274c4fb89ff05662bb4179830d065a0c8c33389b313ea2814291934112fe307413d89f296831fcc0df870108e6119c3448691065e281436e837f07ce531442282b913e6282c37190a8966720cc41a8ab0964f273441989bc9627005c5f94b09a13229aa44cca3d147e209451d487f876a31d215cca05002e11b41d383ab075227cc50593bf00f61b8c15c47f3a0d210ae0df86690fe621fc21586d50d9a22641fd801f00220fdc55f8ab91446197c8e186f3140e075c51d81b5050e406a44cc42b0d9a1b5401887f30cd206fc239846707f6007c008801908da0fdc44c867916121e0c3d68c7717c647fc0ed8b1316331bbc32f4b1388ce00444528a2096131b3436a803104122be44168a8f1612281458993bf0e392c4e195801f0022070c0ed8f5696130fec1fb87850cc62f8c57fc2f3235d2be61fd83f71586470c5054a8f87f60fdc53a91c313f12266366803104120fec1fb8ab70f0a197c33186ef17c60bcc17f8abd07ce20b4539442b90fe1fcc334820907f60fdc5478af90cbe1bbc21588990cf619f455c442b87ee19a41fd81bf0fe621fc5478af90cbe1bcc3688aff1476288c143909b213a10aca518a8695ff0fdc33483fb0fe621fc5478af90cbe1bbc104867d11312be61fb8abf0cf219f455b8bf715092a3e43f87f30cd206fc1048a8f157e1ac45608a05104a20c41958ac3155e2bb60ce9260951f0fec1fb8a8f0cbd2b661fd83f7156e470c5014a8f87f60fdc8e186ef140e28244128a0a90ff19a41fd83f710fe198c179879e91fb28244148a0a90ff19a48fb878100621fcc00f8011149e21fc36a86cd23d21d8c5f181d71442281419e81b311fa29d243fc6690fe60824560887f158620a44958a7490ff1fcc5608781006219a40df801708da2a3c53a884518861e645f5873322a621fa547d1f7149e1d6c104801107f200741fb830f106a0d6c55788b5282e272c0658a99249e) (ReplayFast.packedGroup 6 0x4dec8188aa90a261a645444c4387f222b461fc76709d922b64e78011003a2a7412388ac98570fec6154b41837e0fec5a08c358eca1a4431b4b41803e004400e92ab14a607641998ddb23562a745448b41139e032c057852d1e712d0634d88b4870f007c0088b41070e076c91681d6870f007c008838698571d9431f4b418d2e28940df8bf28d2f06fc3fe83890716007c00887630d2e076c5f9912f168227c25f9c46700222ee603688988d2f0fec31b863f0d2e51225d3c17f27cd2cb601887e103d92c4e0288d4c8b4b007c008876b0b492266a11906a8c47086ca2440dd81ba084c06e88992786037458981bf0c4622641f58209046e288c1c18a25104a289c58cc6f70e352c4e00b846d233e03742468899802e11b41528845a33e2c12311c0dd002e11b4197946707a7467c170cb050427119c00884e504d601b206ec213037e0374197868905c20aac1e984e5108a53149df871a87a70b840df80dd0556097400f82130d22004434d91ce85c3084c06e869b0d221a640df801f00224d4c5f383d3160e0b844f88a17182230ba1e9cbe707b608dc4f88a1717ce015469f8197974e326206ec1bf20d6082406e8be70c46065a11bc23720d5065e06e8be7037e08240cb8b13034e0a941d38dff298a0c8ca248899144628744158b2d0dee289a0cbc0dd17ce084c0df820916320a94156870907a60b845118a0d13e22cb450e8197033e27544da807100a232ea596c82b1062289c0ba8a24963303745f3848c81bb06fc155837f01ba1ff4315c13904b903761bf82ab0062084c0df8209003e00441fc871b033a18c43c183ab23160f9c60782f5065a0974098813904b20764319929b09ea205c71380dd1c322aca311c3db06fe0e0c0ce8237144628944188a1c842706fc835892b0c46139400f80110c560aac156821320d2075ca118a2313e219e450f4aff8b4247ba44ccf5d1eb5188e0df820908ce007c008906b0c4618ac155806d05c227c444c91f7065e310c91b9353182228943e39028913318ac2338011055601b4152801708da467c0df82e12496188c51186f11132289c491c3fb07ee2c6244cc1bf0c560aac233801100da0b841048825105628948038a1c8fe70fac104813924ae1ff4318462b837e1c7a311c3fb07ee470c4ad82ad0e2d0b86702935d20a108be5048a8915764b6c529421387f6007c008810b0c6e0b440e941bf8fe606fc117821317e613946d341bf85c2188c3808213037e18ac58983a71246519a3a3ca35050e2872315c2090c56069c318c6310e8e2ad44128ab28e8f20ac4188ac88c632b1456388271561069e00b846d034d18ae00b9309296908be17086230e02084c0df8209045e0c8c1f394c507562c4c5968898845f06fc1098aff05c21c040188bb90d2630ac3158281045e2cb4517462b88e611c41fc830307560e943de862a845f30ac5dc86d1045e07e431881bf04262bfc3808bf305022cb43a38c2f045a2832615c1bf04262bfc3808c2a985f0fdc816902f085a34625dcc22f03f218c438081bf04262bfc5f98bb918574e445894bb984fa2cb451b8a29037240bc0478e9a974f026c6ab42e1842608bc0fc86d50d9a0b849f68b408c4700c4109822f03f2007c3c08c430c461b545f182e1160e2d06608900e8c47084c197822f03f2004400f80310f02188c94d8f8f0ed2310c38081bf168253145898b2d146e094c5144b418426310c239846706fe1b72311c213188611cc23386dd065e1c045f981bf08e2005c311836904aa1ef493094b52612369a311c32f08e611c44228c2f07cd187e3b684f4885702bc26a87931399084e1178bb9042629dc18f8779041230ac5a08c35085606fc35b86d50da21c0453c8a7316f220c43a789dd14e22e9c5a690db27b229d43dc859d03c617ec52b8a6f0c3e0acc3114ba7802e11b45d38a2c842730d41098c2b04a20d2c5dc822f08561b5436886990d1229e45398a6b14ea078c61f8c55870a290a625c9dd0b4e29ba61fc3f706221d6c0dc902d205e10b46f24c358856084c6158251045e2fcc1038d5e98572fcc5dc822f18530a54509421397e62ee411781f90426284c3f982e120a208b480742e1803e0044a134213837e084c17082568c470e6c4a680d3118d0b865dc8bf3045e0b841478a2c85c310ac0d686b717720b840e78a730c46251c4a8822f037e2d3453a85b10dbe1c7417081cf045e07e41fb92ab1757112c3504b4d87f60fdc379916c85c308bc0fc801f00220b8436881d885c3084c0df825684a706e48074213977208bc21581bf04a6290c109906284a71b4453986d514f2094c23681b9202a40a43808b4d06aa09f452b948906825052109cbb90daa29e43688a730eae094c117842b037e08241fb8ff9175629dc5a08a5710620acc3d38a7104260edc2d08b790b4e4cbc36f870114de29d411c90ed09fa4432109c01708da01d456b420d84260b841064c11a70e06cc0da8a4c98031a4c348868697732ee45f9c1bf208510a6214909e97e32fc4564882f15652fc641a882915692f6e1d8921e977b20d441b8ac496672ccc562883715652ee614c822e972f14545504747a12e35340ff90288c63007c008863103b10ae6500882f266e282a117c747045e1d8c3c082b908e6119c1fd801107f20064236801d231a4aac91582ef066626cc5f18c7713ea)) (q (ReplayFast.packedGroup 6 0x41ac3e387c10d7a1ae435d90cd1892313450981b114ee20c4538857b14da0b1c0e389f90cf2434c1c38a750d1629ac295872b28c90e1e32185fb0d42189420f894720aa21ac24b84bf260d0b1e53981ad07f6007c00883f7148607649f791a5117a29d44a6866b037b17ec31241b1831204a4087847108ce007c00881b10b0a1d9c955925b03b106c610480dd031229e40df906b0f8e04a40878011003a15ec53681b123ee22d452189bd01961b2a0d8c01f00221a6ca7f41898252043c2af80dd0afe16045388a6d01ba29cc0d6801f002206240d88a7723d2543a0d8c75d01ba06fc104882b0a4e29ec3d689230ff229d43b7866b14861cac9a0418981ba29cc3ae81ad037e0824334818914ee20ac2938a7b0e561eb49a087f90ede290a0c4c66914e61d740d6801f002244bc344869903b229d453588730bf6149405686251232137a094c10f01ba06fc10483fb025206242bf876b0ff229c431b87ad14f620ac3488a768313037453c81bf04120fec1fc83f720d61f1c3e190cd189a0624334863318021a54348868313f229dc53a882510620c7c0f1840f14f629c453791e10b3a169c8b3869714ad062653c906b0f8e0fec86986370eca29dc3c590ce825306b408780dd037e08241a5812907160e1412181c914f2290c4fc875b06220b0c45c89810e3e29e460081eb14ee20c4a328a710af629b2094c10f028604bc06e81bf04120fec509812914f2062416881cb0c6e27e46008237050a19a40d6906b03d61a0c3e18a7714ea20c40f18a710b3615ec2958a6c831329e4104801f00220e340e9911714ee20945ed8a7a8253050c1fd93750712188c11b410f81ba06fc00f80110252043c53c87fd07120e2c0c4838703a5062606e810f14f206fc3fe838b17e6284a087c0dd037e08240c4810f021629cc31487c520d5043e10481bf0312150457480dd021e30ac539869b13f206e40da868c8223091c537410f841206fc0c48541058e2ba406e89ad07f60fc41fb8a77104a41ac53d87c50be6469434e869514ea29ac539840f081a104435e86b90d7629bc50985a7070a0dcc1ff89dd1486295c7c581bd0362043c08888648be703741048a77106229c44128a7b037e1efc83586b30f4a29cc60086830be629d23d2c6bd03721a3662a8a128be7107c06e81bf07f20fdc321840f0d4229bc340923c831308240df82c715d21efc06e83fb003e00441fc83f7031229dc3bc88250e9e20c48358a7b14e21f142f986690d1a44cc3598c010c661a0c18f91e114ea295c0f1840f14de16742d391670d2f277477a89bc8d1b1a745358d5b086244022f9c209037e1efc06e906b0f8a29dc4128a7b2212248c53a86730f9e1a3438f4189841206fc57483fb03d6062410481bf15d2007c00893f1226507ae00f80110d221a6c899412983d604a22a0d0350f8a40ca163c3f721de1f14875424787f20fdc54641eb841206fc83587c520cd04a60df801f0022091c09487fd07120e2c0f582c7070f480c0ed42c7837e1ff41c583890696082400b846d058e22645118a0f106e20b450e8a2722fa20fc99b89d500f61db45068a1916ea26d40cd8ba6858f06fc3fe838b17cd07ae09481bf0ffa0e2c00f83890696091c104801103a62d840f5801f0022074c5f941eb9446283c4f88a1f063620b43aa8c110cf2289c1619337117a283445487a48253091c06e81bf041211c400e8bbd158a2acc835882d159217cc62c82c7085607ac1218245070e05240a692c3139e04a408e41eb941208ac0d6801f00222d6c5b2838506e6093c8998a5314ce07ac30693ef07221b0445b8963119e466414c90a11c3615ac780854088572ef4559819b0d2e273a163c1ad158a0c6c5de8ab307f60fdc0e381c9234a0aa45298abb0d621d5433585fb0c4a253c49e886913020b0c1638b5b077a02b40cd90a109de10ac54e4c5984122b144168ac901ba28940a888a703060a24821868d87ee086c34648a7876a1bdc7f64151944a06b41048ac5105a2b243c1831b0ef203740188bbd156606fc1fd801f00220fe450481d703a60a4c3b986372536478433486830f42299c35882b30722151c0f1820b1146229c46788c311c20cfca2983c50e42054437b8ea313d917ce0df8467002217cc5dccbb91449310e1fd81b3036a294c55d8b738ee618fa2f9c209158a20b45648bbd1566005c236869f055217cc1da86f703d23a8c03a82808be7082434f82a9158a20b45648bbd1566005c23681830be606448cf89ed05222dca2f9c8ad174e27b42d085f28d3f0824562882d15922ef455981bf0d3e273c0cd88ad1682060c5d389ed076e035c2d0817696830a7c58c48ad802e11b403a919f0dee3a8a34fc20901ba1a5c1c3ca09030a0e1a34bca09177a2acc00b846d0d3d0a9e5de8ab3002e11b41c28bc7139e0a9c50481850d2e1a7e0c889ed00ea0a640288cbb00e234fc14f87208d2f28244e7838780a23402153c385178e273c15382a904c204c40c28b5b1fb1091e34b83871682091c1c28ff8848f2d045298c430666091c3cd468f815e103c79a4247837e30ac55d8011003a1d9c54e868f139e22b412380af1e7a186479d869f1e7214b4544468f8ece2a7419983f907ee1e7c9bd91ab0d1e2aa45448ac10a26103c8744c4394a606fc6158abb07f20fdc50481b918860cd456f8a9d0f3e) (q (ReplayFast.packedGroup 6 0xaa438f415189ba00ac03f810f01ba06fc104801f00220ffc83585410f9e0b440a888330f8e2f1449186b1085644cc55c866f21a510ae1fd943082a30b4410484dd01ba06fc087807f07fe15043e78b3300562b140a8882d070a073c2158ac915762d944568679048a492a168c541041201fc26e81bf021e0ffc06e802b003e004426f877305a2075c292842b16ca09142bc8b048a4b082403f84dd01ba06fc08783ff166600ac2a084df05a21ccc3e7906b10661f1c5e290db115a0a640c18ec5212e01c438485248a8306fc10484dd021e01fc1ff906b0056072c0e38c5910662ae435e8a2289bf19a40df820909ba0374087807f07fe41ac01581ad07f60fe43e7831709be073c34181510d6220cc3e081e3178a288c8f0829314ca082c45188cf230114965bd89ea89bf007c008913303ae0fdc22586871dca477c1df87c70856340226ec02b037e007c00893f1054f53fc0a0c3fb186904a600f80110d4e076a015c10f005604a47fc8141103d04a6015807f021e03740df820908ce0044094883307fe0a9c5dc43ff841215fc1c484dc825300ac03f810f037e08241ff81290afe13763b7921308210ffe0a183851132288a094c209037e03748358ac50f8e01fc015810f178e2c9c0948b130d6504a68358ac503f24ea41ff81350d7a2d941548a22805701fc08780dd037e0824094802b09ba2ccc83584df158a29445e286bd0f8e288c4568541205206e429287ce8a8304ec0a193e30d6606e47d38be51be5137e01581290c1a1374087820900fe2ccc2bd877701ba06fc1fd83f9106620b45298ac923c2299c1a684df02860e349f1869e89bf40a40dc81bb1412149451244dd841201fc015810f0afe10443c18581025206fc1fd83f900621f8426e883714a2137c0dc81bb05de288c292c2a904c204e45b244df882240a41df834d1f4e29940928ae689bb00c410484110f061eb494d874d266e292c54a8ab1146a137450081b90cf20a349c9852f0a2a271c9e38aa089bb4cdc51a80310f061eb494d874d037e0fec1fb91a5155e07941fd83f7234a2abc335830f09ba25fc4c0895111724d248b486df143a0aa438d44dd87ee1e4c2959347150110462088ab5105a2ac2208c837105e2b1a177ca01106e281a015c07f021e06fc104802b0afe1d8c20882ef03da496c25fca01105e282a177c781021e0fec1fc87e105de4632208c02b0ec6043c2bf81290c1a01fc0df820908221d0c60987f907163042208c7630f020fec1fc87e1253607b43d98603037240a41a68a5f031320bc534402b8252183403f82090056294c187875f04a62a249f88a09045e06e433d86891582078c2fd8625129e21a445582c3077a082a015c12900fe043c0df820908e2119c41a841120d61af435d87c703121614525802b0cd2505a0c4c209037e41ac3e381290d761af403f8829021e094c0c48a45152206e401588ad20523a6c68c8669027602145ac4189841206fc83587c702521aec35e807f1052043c33d802b00aa353452a88ad031100ae3ab83f107ee06e4816902912d604ec0a0812f028622f47d38f0b1eca00ac6f9894d11520f0c02f80a500d2189410688710bfe217a208c1290eae01fc1048835021e157c0df906b0f824fc44fa8a0111fa0ac42bd8253048e27f44fd89ff0a261dfc25e84dd122a247443588690c2625aa094c07f021e03740df820907f6004400e83f7058e04a41ff8c2b15762934501883510522ab455e91a50d3615ec1298247156e22d454b8a8315462724065868e87ff1f3c1c38abb10662ae21c3c69502150b1e1fd857f036250a412dcaad106e2ae20d8c3fb07f21e046158aad105e2cb455e412980fe043c1048129157620cc41a882915722ab455e857b048e094c0d88a8284a70fdc34c844883632a8c54b851300aa3562094c07f021e03740df820908e2119c1fd863f021630ac3b88585180241ac0948ac5178a1f1c45680551a9a062609d8143160904a610481bf0216037403f8c2b180219a41fd863f0ee207e44198a530d3e2a74512852b243101fe06e81bf04120fec094807f0c7e1a040858c2b0ed61dcc3b88669180229dc53c8a4314da14ac4128695062a4d0453d89f9130e436c45491bd145901fe094810f0abe037410483fb07f20fdc539803100fe29e42bf858114e229b43ae81b113f246948978a7514ee240c415852714f61e0c3f0818914864d044c0872b2452137c16090ce83630374539807f14f206fc83580310252043c1fd83f904a60e2c0d887e118223052129c12901ba01fc53c810f0afe29c40c482531485062606e81bf04121dbc7fc87f914ee1eb44158a7a80ff06fc8358129021e037410483f70eae1f1c3e086bd1426062453b8779104a20c453d8a710af629b412d89f9168219e418f8a2d03c201fc8148c490c2606e45218bc7137a541c4bf898128422cc4625425b8252043c0df82a9058e050c12d42c7855204a408781bf212e098445681391d8a022c7ec418981ba06fc83582090f8e04a4087818927e227e20c4c07f20523fe40dc8a4280ff41ac35e8a130276050c3d28fa71be601fc74d8579012e406a094c01f025200440c491330696037453981bf20d606c4521875f058e29dc0f591ac83630e241c28a790d7a284a0c4c0dd025229cc0d689ad021e157c0df820907e20fdc0c48a790eae) (ReplayFast.packedGroup 6 0x1d9c92d81d9045d08e6344892283d71a64a0b41d595be273c18c805703aa4aac52941d58cde078c1a68c1e82f71d9c0f591f681af08241fd83f7106a035c0bd81d517e21bf486d82a1155e1ccc3dc8aad24b6297c500828906a20c5c0f1866f0d322a041688adf138e015c60f8a4b03d70ca406382d903d60b6a0eac17b01ae00ac2a082a104a62d342ff8247076a1bdc86d8ea3057a1ccc3d087b90b0e509492d81d509be0e541b989fd1532270c5498a5b062e078c068852104710dce1fe8a03156e27245518a61062e078c06885170473103c1598c3683ab27ec53e8a83138229fc52c8a85062e078c3ac80d10efe12f4159839103a905ee06b802b02f60f042a086130472094c15085fe847300ac1238aff1d46104439987a1284a094c15086df06e627ec53e8a8314fe29643778759097a0acc11c8a8486e71bbc31183fd146e280c55b89c915462984146877d0cea0dca311ca3113fa2a644e189171526296c146877d06e7015c06883728c2700ac88b91ab0bfe1044399925a8bff2a4455e83fd153d0f06104883507ee2fc451a85a715424fc41048bf114020a2418b81e1051a19a434486910d322abc5568a8105a2103c56f939b138e256445593f882f7035c104883502f62fc451a89e527e228041e0828985122ab4150c5f305410f06146820917e20fec1fc86690d121a645578a810efa0b4456f8767138e4784067805714be0dce1598bee85131834500801f002247dc49181d914962d14557417b81ae4fc406b854106e608ac150835d04a600ac0bd86690d120a2451b8a03062e03149558a4c85131d5c35e828907fa0f02144c9fb145e0a2454243c1946227f454c828985120c5c0f081b50bf64c3a0bdc3730456035c150825300560fdc45a91f7282e05ec21d835d152227ec5178a4512460c5c062866f150905ee54b89e7150627245018a4d02f6033c29681b3137d0a8688b869105410dce06b825306e60f022f9c6d1028115061fc857b187d0f0601583f712020f02292ca3707fa28c226fc9e707fa27821e0c01708da01ec5178ba713bd0dce06b8253002e11b403d83b903360f041b989b513aa285c02993f1052201c41578cb68783094c0bc83fb07f228fc51789b713ae091c02993f106320e54519893b13e6219c14c88e5078a0d6c1a88a2914561da48f0437381ae094c00b819b02f211b403d802b07ee0e4c1b989ef13be26c4123805327e20c6414889e31276274c3bf80d10a42221c0f088c323ce10945d4437381ae094c0cd802b04120fdc148807106e6274454880cf00a62e4c65b8b8f197a0aa42128bef11f90dce03882910726094c0cd817900560fdc123817106e60acc1a883c1138a29fc18c80cf00a60f1465e88e10846222c07c43c182f2094c1fb877f01a60f044e0843b052219a434d89b300aa2fba1e0c0d30efe0a441c98319078a238446e888b118a30740f083b100a624ea1d8c3fb07ee2a148d289fa86e729644dd8a5d0a42014c6604177884232fa0b8c3732585035e1048833002e11b40a880d713d605c453287b921b601ec1dc872102a20ec43dc92c30692048c5d3417181ae082459983b910660d440b88b27033605dc1e08317061e1f3c52880bf279a524455c941b14461af47e341778412149415989eb09be05dc511829f002e11b4149c07504f905de104815116664f642ce8aa701a60ee41fb83fb0dfa1ac40bb8395114e1f3c0f18293118a23840bf83c489bf2ccc0cd89eb0772005c23684de8a4b2ccc0cd89eb02a20ee400b846d0dee137e390807b174d05c615983b9041220cc599815102ee035c4f583950632033c0b888c509bb0edc37786f70d62079439043b783be08241fd83f70cce1ac40f281e30e421f3c1da8fec82ef08241fd83f70efa1dfc3588aa70dde199c2ce82ff057905c6104883301ae27ac067817b06320d441ca8151113623841e2828502e21bdc9ec827d0b0e2faa0b8c3b905221c8206bc20902a22ccc1dc883307ee0edc0c88b7b15fe16842d3932f0dee299455386b112de1c8459782b306a2079406b89cd0632034446288d327b60434456817081af082459981510b420edc06b88ad02ed10461db924685a300ac54a869107fa2ab210dc44b0d0d07261fc81bf8eea13d20decbf114f629e44138a70830710444af4151978a20cc4168ac8821f1e0c3d680dd80624a6a03fc76d07f213b2015c0dd037e08241fd801f00220fe4087807f005613740a88183037a15fc20887830f5a00c43f0929b241216940ed821b09bd06f633481ad003e0044599906b0af606f43e781d9062e300434186b103c607244198a9d14a61d4c295859b077a25f20e4ca5115362b143ac87c700aa37920dec66907f60fdc34a869d234a1a1c35881bd129e24f44348981039229444b58ac4839320cc54e8a530a564d020dec1bd10662a7455d85fb0ea618920decab9158a1d5c0de418382a2137401581ad00fe043c0df820907f60b4431b87330ed641ac0e48a51158a2f143e387c112d6436c45b8183119e514c53292c3076204bc1a441c9837e082426e80dd05a20fec31b876b20d601fc59987330e9a46e4306802b035a0fdc419882d18b22a74564822b0392248c86d86c10f9e22b4358818312ba0a64339939311ee43b4769852b0a2a128a26fc62b16c90b46015801102a2007c0ec81db037e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc4e683131842493c16180ad153606b40c7807502ae11cc23383f909ca0dfc09d8a2309ea08c43b886dc82ef035c0cc8a7681e7035c53b80f303322732079c155158e0fdc07980cf01a227ac2d38aa681e722fc43380d714ee05545638a51033a2ac41d58177062605e41fb80f301f202b4057851d15362a9c277887502760bd41f3417780a2014c5038a870d3a528a0aac0d70412200c0cf863102ee209453b8289033a08244128a5106ce0a1c0aa43678eb60ac43bd828505560a941568a231476281c1af83a103c20c440d981a90586273445b832d118603345c4428786d60faa0aac209104a0d9c1f5837f041220945328367088e29441aa839d0eb60ac43d1877b07f20fdc511815514760e9c5a69467157e0bcc186832b065a0dcc13d8a07139a22dc36f81e324ba203c461858701a2143c5534155841220945118a6506ce29441aa839d0eb61e8c23883fb003a0fdc8ea88d311a222ec4cf837307da0ea44f5811d050e469449c8abf0dc63f2440781551ef50a1e5118a51003e004450381d3050e498a1b9c30d06560b0c0d98a0686cf294400f8011002e11b415582a5055a288c0e9919f0426281c0d98fa11d2e37b2144c19f01ae08240bb882514ee200c0188631003e00440ce81d514ca0dec99e9257039a0aac15687731446084ca0d81d7269d075619183a506ce0fa20bbc209033e200c31880d714f20674104819f100618c406b8a7902ee0c8c2338011002e11b4a33837b11fe495c03d82ab00da2c120e6c47308e20c0c1d2946a837b0fe44bc4177833e2b1406b8a790412200c31883fb07ee294c18a81bd153a075419591a51582073433486950d3a2aec428817712fe25445e78a3d033a03a20e6c209033e200c1fb802b294607320eac19f0412200c01581d529462144135c3f7087507560de8a9d033e294c104880307ee07542258a09157619a4562831510a21a840bb8b4d130e28f445491bc83ab06f454e819f0412200c31883f90ee215ec27641bd833e2b14104880300560fdc0de81d517ee1a0c0e641d587f60fdc8d28a0914a6007c0088abb03b20ff433c81b915121a2c80a41bd80560fdc0de81d515760ff49a38a8883ab067c104880300560fdc5fb8695039b10ec42841bd9582294c104819f10060fdc50481bd17ee214402a819f158a1d54a3289811172261c454852b03c619cc18a80d714f208244018631187648440d98285144a0734162834b24ad073606b8a79015e273c0cd93c2837b2b041fb8bab0511067e0de92210542067c55d81bd065e00ac54483fd1bb62a720cfc2a1037a0cbc401820908e611b41fb8827039a2ab42a0825325562a5c54181d5033e22d4a3393c70d1228dc37f8aa3156e1b8c289840f223907561508a4d04a62a0c2a08a97002200744e480cb0a5a02bc495869b1406015c66b41cd837a48841048827037a0cbc0e681d504d6376c54a426b837a0cbc401801f00220fdc2a092ab148e09ac0cf88b528ce4fc49e38f8f0d124efc51889fd15262a6437181b9081e40da135c541065e291c105c9c30056007c00883f727e23e3c4fe81b900ae54420eaca810a8229f20e6c209104e06f4197877b00560fe41fb83fd150224ac33486890d362a144fd81e32556291415883110372073453f850b278e143406689c113be254c1d19188839b06e418881e30412209c01583fd15021d5c3d184bd03aa21a445581cd0586082c4e0834b050a266a0eac5fb0ef625643978bcf05620acc5178a4514b20a941b394c4839b0c4c01583fd10d22244a0381cd01e2285c1a5817904d506f640180d7005608240de854114da0546150825314e604161fe8a6a81af00ac10483b901ae200c41481bd02a2094c2a082a115122a741fe8aba81af035c564820903aa2ccc1dc8ac50636041455d83730d0e108e1fb844a878308241fd83f703be09b433387cf0d621a740f2871d05461c821b9cac5005608241fc83f70cee0ff454e817712fe262c4a891c5045e3a8c4f692e514ce0dcc5468aa886e71de428f80d3119a0a3610483fb07ee077c33386b103ca103c39085030b0e4f62117c6df0dee1bbc39086b103ca25d20bbc6770ea20fdc2e08793139e147c8d08aa8820b05dc10483b903aa035c56482d10d622ccc562831b045e04143e7826d0d0e0ed437b90db057a3a8c3dc85870b3a27b45338aa9072a0acc28f840f01a630da0bbc2090772075406b8ac905a21ac45998ac5063608bc08287cf04da1a1c33e802b002e11b4390828d00aa08441b986df1d4627b403d817686e722ac4c588a312a2194432a872308461e4a0bbc02b07ee0154038817719790b46341892284db078c0f086b1169a1c82082c20907f60fdc8d286b1020a07944538720820b2b14104868707f60fdc8d286b10ce21a54082826d153a4684168851f155109b6338852b07ee4f1c1364105958a082434383fb07ee469435886710d2a1de44e7853705a22a74082898b06e609b61368aa886e70fdc2ce85a723de27b460c8a6685a31a541fd83f90ee246e48f0863d0da2299c0d681cb0a8e25f4529422f87ee2fda0eac2a101ae2b2411c8ac1157600ac1fd83f9045e1a6c34c8a0915120ff454e876723c20754533422f81ae2b2411c8ac123ee08bc54491ab0513294c55d801f002228240ec8b44845f47dc55d802b003e004420f83fd153a) (ReplayFast.packedGroup 6 0xaac0368844820b0c4c02b8c1f01e307840f18a38817f055406b802b07f60fe453d80bf148603c41508239022629cc53a89bd062604141fe866d14da1d9c8f0925b14ae27e41aa81e31845041606b80f1020a29c408989bd017e11c42338a6b03d616140c38110820b03c406b80f38a8229b40a8802a81e3082406b806914ee20c453885f701ae082453b883114e202fc52183150eb60ac40aa8a7b00d2161c2ce85a114de277406980f314ae1e9c1aa80f1137a148c082868702524cac536857b0bf104a606b8a77062a1de40aa8a7b0f0600ac23883f9003224844948927117223344c493ef249e0f049a0861b14da056c539410581ae29dc29182b1062a03cc52b80d30ef208240828929124e23344c4826d268219a43388a8e820b035c53b852301a61de40aa8a7b0056140c207842514ea3bd4377828c81e7034c06b8a770ef208240aa8a7b07f60fe43dc91e125ca436c36f86ef0e421ac41cf81e5118e0bb44ab892726924cac539877114d903c606b815514f6082453b883114e2167453785a113ba034c2c380bf14860c543bc82b10ace29b4995897b124224a43348b31119a248c32386b0817f035c0348209255629dc3a7883114e2035c104815514f60fdc0788a6d017e1a1c1238a6f01e61ccc3b9841114e62774069844901ae29dc28a820902aa29ec334869d0f9e0c7c3c9897b12fe161c4a8822f103103ce53b8687048e29bc28a8779056e1e0c1fd83f9253647843d08a570566528c3348c010d3a1a2c53987cf0d6217ec18f8b311a0502fe06b80f114da00ac05f826a81e30fe4063857b037d02fe33480d714ee082415b815514f61e0c01583fb07f20ff42958a730ee61a5494d91e10f9e295c1369465130e22a407889bd017e49bc193838505b6284c0d68eeb0b3628b414286f7278a0402078c2090d2a1f3c13680d714ee0c7c334877900ae3bd410789dd035a2de4380868081b347dc01582a10d3205ec0798a7280d3035c03480d9054229cc01580f123ee05ec34c80f3820a29b2078c0d701b201a40788a71022605e452180f30221044e1508a7300560cd456f8a6d07fa29ac34c879e8223290c008801d137a044453680cb0ac614a40578f4e82230a8453983f90ece07ac27a925b14d602b44fc8057022503ce06b806901b203c41508a730eae055453d823914ea11c423385850276049456f876703d62b9c4de925b14d6295c18989f90cea0d545d040f182aa035c0348a7b01b215041238a6d14de1d640cd89bd01e217a49558a43062602bc2be40f183361504008801d09c61504536819b137a145c3ac817904124aac521831301e202bc4448f4f11721f249274069833a03640aa847107f211b41fb806906020be41d583a9074a07341e88ab514d227bc2d787690a1e2954555835520b501a607980d9065e0f9c09d837f01b203cc5f382a1283600ac00b846d0332063c1bd813300ea04a41188a1d141e287c4da89d50eb6033c0888a19015e14a42b183fd07ee37ec243802f00d221c447b91d11cf6128c7a0411187f21d9c27a40f387b60364197815508e2119c00f8011003a0a8415582ad2836075c5f38b070332063c07992c3023a376c0658585029503ce5138a5506be4c2a06cc20901e620c406c8111033a06644e34111841203cc418811101b2063c1ed82ab054a0ab40ce801708da01d431889e5143a28d450092c300e2014452f83571971036610480f31062035c538819101b103e64ab934881b3035c0798209106229c40cf89bd0352295c159832102aa29ec08882850ef205e44ee80cf073603641db839b019e0acc19082850ef24dcc46382ed11a622a443380f913f20aa4151854723aa1c8207cc32100a208443c580f881b31b7c37b86ef0e421ac403880d88353055406b8a7b041205e43dc91ef25ca2bfc86d85870b3a1bbc4ee872114de06a435880cf073e07940e4419f841203cc41880d7033629c2088c20901e620c40bc815501ae067c53d8a7102221ee48f792e515fe436c2c3859d0dde27743908a6f0d620e7c06981e5035207240cd89bc83931de4190852301f2221c8e2872d118506a61fb91df0435044610480f31062035c0cf8a710322035c0cf8a5705660824079883114e2055453d877902f227741cd819b137a0c8406781a906aa151c5218111110e230c0ef826d13f20c9437c41118642044405694910f9e014407c852f14da15ec0e441a9819e0c841cd87a7041220c406b8a7102aa29ec3bc81a911a6265c19f8287110e25fc08882890d0e14dca004289864208244188a710e9e00ac20f8247253a29bc3e985230d6e319c3c94111864246540884287819e0e6c159815501ae29ec10488c3076e1bdc3778721183a1ac20d4c39b0566055406b8a7b041213749b9419f841203cc418801708da0674318818f13ca01d490a8a3500e23a94145828f143a28041bf918a81e7055406b8a77158e0eac0798323033e0dec1f3419f81ae29dc079847108ce005c236819d03323ba40c78ab1139a2a6c2c289eb00ea0a9415685631476281c0388051198503ce06b8a7714a203cc1428199139a0aac15282ad144628ec503835f02ef07840d440f394a2035c53b8155158e0eac10480f306961f241aa918b07ce2994503832d0f722b9c4e690db024a014451d828f1a8903ce06b8a7714a21d6c00b846d01e6)) (q (ReplayFast.packedGroup 6 0x4772146c3fb0e9a1d5c3a7863f1571033e028828d2422033c4f5428da4222ac44e689eb0302479a135c9db06aa2762121ca7f14fa23a44ef40f180a22722034c06900ae1c4c078822587ee426422689fa81e301a402b8711044a03c40d6810b00d2015c1fb857905560a7c84c844d150629ac51781f71d4201c44ef807b04920d048348a592a060d4482e407b87ee11340859099150601ec71b95032491089607881ad021606d61fb9099089a2a0c0da8a1681e3119c112822900d2015c1fd871101e210ac8dc9449048615e4135807b1c060a3471a90f501063b42146d04d244d01ee835904d1b5e01ec728426b88e2119c168858481e309ac1fb83fb00d2015c385865f044a208c142801f0022075c14f80f1051a2adc55c874f05610a360348057044a007c00881d70af2090c0ec871108ce08a423883f903ee41a41468e031cc60b442c283af09e10b462f68b0484d70fdc1fd806900ae1c2c32f871108ce08941148471003e004442b8859108605040ec81d706521da41218579053e0b641d7826b03ee41a47318e03051b4134738426b80ae208c5568a73157a2adc51b818b062e0e8445886e324bd0896034805707f60fdc80a81f70e161c4432f810b10762ada0fbc66f0cf60fec1fb870b0cbe1ca2034c3fb07ee28241128abb04d60a340fb90150cde2b0432f870b00d107de1468225157607dc5628a0903721e74529428d844a2aec0fb8ac514120a340dc8a530e264aaa146c1f7158a1a641358a0907ee2a2402a91e31a3509ae11281f7158a007c00881d906521da413587130f3509ae0fb8ac5003e0894008879d03b108960fb8ac507f61d94135828d044a18dc3888726851b07dc3488ac484d707dc562876507f64a220fbca0904d607dc1468a3d03c2208c14283fb07ee1c2c3888713275618dc0858ac10e9a06b4158c67322e25022146c1f704d6007c0088711053e1c4c21581d302150a262258a8883ef035c53c82a503ed0a1e0d68c4283ef035c53c815515920eac3c1826b14120c7c3bc828507f6007c00b8a3d00d20784972881b14ce1ccc159839925120aac16881ad289207dc56089930ce60334460943884d709ac01580d714f20aac5048abb08e6119c00f8011144a01b40eb86dd036a37b44c8901684d728241358a3d157619e418f83f71046502c4c388a9237a2a24389844c84d7282413581e304db2d34560426b9576282433c826b1046502c4c388a9050a50e40da829f144909ae06b82a514f1091e1da931a8473211c456422f8a4e125210dc47d08810846249941884170d7459a4129886a04a20f5c82727f507563a99464839b07a488141c98ec60cf20e2c4c517a1013e256804e83830eac42040578f7e015a0dfc483176d06f60198406835300d40e0419f89064d7a0cdc04916a505ee244936482ef122422d415b890a4bc20a9c489286d054621b887a825311eca6f4109887a436205fc027254502f61fa94bc80d3015c034407b8112329a034c3f70e1242642268a8880af02fc10480bd00ae18c43c1806902120cb4930803100f60b82084c0bf00d2005c23680e9017e01a41f5834b041202f402b863124c20c8c1798129038a0eac98d8151106227345038a3b030e04220a8ca011496271c50e8a350e8e05da094c0bf00d20aac9e140578846015a082c01708da03a615283d280f7005c236832d1a45015e05e80bf00d20554104847107f2005c236801d07ee015c19582ad038a03a422383ed158e21441d483a513de01ec08e94470a1e2aac28f815280af02fc034810500ad03161fb890080af015c05e80bf00d205541048ac710a2282c33e812914aa031451f82a528ce0fac196834b13a214dc903837f144d03160aa8057041202f44288a0b02522954563867d063e1d3c01880bf00d207840a8832d02b60fb41f482ab06960314513415b863e1de41fc83a9074a07344f785fd14d21dc48b38a9f1556519406988cd1315054650581e113a20a3c93e412982aa02f4563874f006202fc034847308e20c8c0ea877328ce1ef40e68a3f25360fb40f08309050a2c2c93e89d080af00c405e80bf00d20554015820902522b1c2ff8abd10a2282c3a7815128ce28fc0f0805714aa1dd40de81cd13a20fb4142927c80af06e402b856713a1015e33b887f00ae483a0a8cabd158e19dc505801f00220cb41918bed13a2295443f805725b606e44c386a111522d347f98a3e825302fc03481048223014402a89c0820b084c4568b048187304450189f5037627c205ec0bf00d2055405e81052442030a082c32f28ce119c008801708da044205ec0bf065e01a4a3384670022005c236841f017a044415080310f0202fc0348155005611cc23885ff14aa1d9c0ea946a817b107c05f832f00d2519c1508155005602f426583fd0bfe28dc1d59261038a08e41f482ab14062adc1a58a1f062219d406240bd883e02fc197806928ce0a840aa802b017a2b7c2ff8a9714620eac93081c504720fa415589fd15320d2c50c83110cde031205ec0bf065e01a4a3380310f0205540948799017a4a6c08286690c8227444db89b30696498418880c5055626d2094c2a1065e1d9c1058a96820b0c4c05f832f00d2519c15080310f0205543cc80bd253619a43448641069604a40828abd146e498406282ab143d04a62338011002e11b45058111a4c2) (ReplayFast.packedGroup 6 0x1a741958069002e11b40ef83e507520e9c2638e8d04b2071c13581f106aa29145148079149507c652c8a5f145601e625c807883bf014c1bf817083232b245638a9114d22af455a8531097206440ef837f03e1077e00b846d07520e9c26389ef00f228fa0c8c82302f20f744a090550ac60d5454f8ee914a90556029832b00d2005c02b8155159249848c583ab057a04dc63a85651b5505c60348b5715da029e00b846d233e131c63a8707000200aa029c6950d3619a403484670022005c23680d710461c34383817100a601b41188a1f1446284c3a8831b0f1e262c8fe80a703d203f681d827c814f0044233806d002e11b48cf8a0d091a2d8c30e821680a7035c3838069002e11b4029919f098e31d2029c0a7043a014c0b880d70e0e208c34d806907f20fdc14880fd03220c3c18d831914a22b1451d89cd170a07a49188281067a17f454d8ac7060227ac2878aa70a2623a20c8c0a7043a014c14880d70e0e1a6c03482db014e0874029829102e2035c383806903220be451e419180d205c410e8053014e0a4407e80d70e0e1c3441186950d3619a41fd83f7234a0a343c7897f12a24974168824f067a28e451b8a33065217ec207880327ae194c42e858703be087c0c88b1a867b07a47d643298e1a0fdc51c8a37147e28cc423840f146a056c25c861d22290b4633480d7104605c434d870d051a1e3c4c4894312fe4974034821d00a6029c14880fd0e0e0b441949231108e275c51a839502fe14c425c85e321ca161c1a8862f14550ca613e8a3e85a3029c10e8053052205c406b870700d20fe41fb93d70b0e09f44eb85931466143c17a93ba81fb035c383869d04fa28ba053c21d00a605c406b87070e1a208c34a869b0d3a19a40fc806901fa0ec45448a8715061df4146831b0bf61e3c4bf898b23fa0b440c5817f030a2a044ef89c1108e159c190824f014e29f40468a7f0f4612f45f4886a8643427430e90bc85a30c6c19a88b1071e3d7c51740fd80d20fdc07e909b04cb42ac21a90ac81fb0874029817101ae1c1c38688230d3619a41fd83f7234a01a41328ac1157e0a3418d878f131647f407e827d147103f655f831b1582035c41180fd11620d2c1ad8185149e2f1c4e5426580d2099420780d710461a5434d866905a20e4c1908071049e27ac194833586360f3447089830f1e1d3c3a88aba865305fc0c293c713610c861c98823154e2aa4551874f06361e3c4bf898b12a247f45e783cd1556062c4238aa085a3035c38388230d3619a40348321154e2aa4519874f063607a414083ad0f1e0e3c1688a5c864305c406b870710461a6c3348069049e430c7af8a3b147a275c3a7831b072a05fc3c782dfa4360f32029c17101ae1c1c38686950d3a0fec1fb91a500d229cc53a8a6b00a6090417582df145a0be60f490c305010bae1fb909b0c3a42ca16fc40f14de093c4ee807104cb3ad42108eb8849f0fe41fb8c7284830fdc000909b08524272029c69d14d60fec1fb91a514ea035c386806907f2005c2368053000201d40ad840f18e629ba0adc3f721ce02846aa40538d2a29cc1fd83f7234a29d42fd869d14d61a6c53b80d70e0e208c334806900a629bc28f840f26a225fc4a891c50c9e194c13281df05d628b4281923105020ecc53d859313b9014e34e8a6b07f60fdc8d28a750d3629dc4d6869514e629e40b880d70e0e1c34411866900d2430c9e389bd10fe25fc4a88f5f145a07945e7939b14f610344238a7100a614dc25c8187128215846ab8d7d02b635fa10ec17101ae1c3434e806904820874535824f185e0b7c68e80871d390b7e047843919650906000902f2036028468c421d843a05c406b87070e1a208c34d869d00d20904543824f05220b6e13e8a3a849f0fdc80f901d0842406a120c69b051a19a418d878f131647f44c3894d1c9e1a5434e83fb07ee469410b827d145228e451b8a2f064a17ec31283fd14621dd416d82d7027a36aa10ec17101ae1c1c38688230d2a1a6c33483fb07ee46940348ac1158a2aec2fd831b0ea21e3c4c3898b129a47f43128001042e09f451e4217852222c480f808d1d3105c606b870710461a5434d866907f60fdc8d28069035a085c10e81c704820b7c17c824f15822b14529941316fe0d344bf827d14ce254451e8171179e2b22127c7570642293c5288dab0636093c3c7827d02ae25fc514835112a22f3c520817114a90c86233835b0627055c9e08daa85f306b406b882300d229e453b8a751486504c5bf835512fe09f452b8951145a05c45e78a7a85bf01a400b846d2076467a120cabb14e62ae47278a4c843b08740d680d70e1a1a5434d869d0cd20fec1fb91a5006201a42338011002e11b40368dab0002467c03a906b0faa0b7c55b8a83143e29cc1208aa285bf035c41182df1442288c5128a130bf61d3c18d93770c490b7e1fb86bd14f22b045448aa904830a5c942406980d20ab406b871300d20ab406b87111046004423382a900da11b400b82a3233e07e414283f705f206b42269099160a0ec450b8a6b151205e41ae82df11c2238c46d88bb115e25ac522842b15061d5c35e85fb0c4e413412042f980d20ab406b87110022119c154806d054611b400b919f070e0b861fb844d2132285c5418899209a2b8206bc0d700ae29e216cc05702aa2b22168c98b06a247f41e342b1a3be))) (q (q (ReplayFast.packedGroup 6 0x99c03483f1002e0c4c1b9839902160bac19086b90c3a125c69f8ad7013e02547e68e1b02724c2409090a121463df402f8bc0821701a4085838f07320dcc143882304ce06b41d093b518560b6c3418a45074a2a1454381b316fe06dc0f1886f12fe1804352931887430e641fb844b15050d7e3248d4a862701a413381ad06262aec00b846d06e60c8430e8d3f15ae014404f80750746273a189d3b507322a22143c267035a014c03483f70056015c06b82d914120a1c1d58a25181e294c0dc8abb276a0d7c544426780a6099c02b8a0900d20c4a1afc05506ba3502189c05707ee0e64144426780a601a41fb8267084609064fd824112020d7a133c267021719a4034846707f600441fb83730732113454483a50002185c6d58a8300da17cc2158637021621dc522873306264f0454283550cc6296417f834284cf01a42338373071e1c1c211839915120e940008dab04ce0e8468b8155062604e43e58d4484cf42fc13e8267145d0e9600b846d1a7e427456b8111013e01d41d1c18d1f990e661fb8398874301a41cfc0891d490e6602a91ca871f42946a390bb0002022475f43858646079a0aac15519fd0dce85390bd1a9200040448ec0839f073c16d436ba4d60b621b3cab1272628d21afcad721390d762108d4286af406c7b19023253a3c221a0ca3b14ee2e9c4f5433d87f618f48d9863681e303c4501433586523b9c0438d7c8653023c0508cc48603410482a809b0142325a17cca0f2826288a07ec01708da03f20c8c3a703210b6e1fd8b7285a341745728ae3161d0af66878d911b2e35849408cdc852702747ef42679d52099c823428d884629aa140c09f02ab023465b4079811233fa029c15500f2014c1fd83f7234a01a45448281051a2aa4290851f0a26273c562881515390a361fc801705190a0603c8a8907f60fdc8d28ac100a601a41fc80170502103c554828d84d64bb2140ca8907ee446c4a28671170e2b12135c2f5060a089a134ca71146a2e9c4f2422f899a08bc2978529156108be4e3822f139905c613489c502e2270a134c26902e2147454a4269954214a454941df84d2077c5508535154d09a64e389cd0a362712123c47107f211b41fb85070a16038c2d74243862a4d9c95e421d87f20fdc071850e842f2b1c2c58ab083e31d6c3a78a5083bf148c28e8ab082e3145c28889c680f3014c1fb844900f2200c029806903be0bdc0b841df80a601e40ef806903e2085c1fb86c8842f0fec1fb91a5100607e41d88a6b042e07a4111817124e206b41928a871c9e291210bc80308e611b437f8a2f05222c720f8c03100a601e40ef81f900d2005c23681f1076229ac10b86df0dc61c6451786b703d208740fa8292843b200c4e0817124e2061418c8325150e29143a7835b11cd085e03c81df00d2014c0f88a6b072e200c02b88232676267c45c822302e206b4192899883e310bc1fb843b07ee2df487341df80d2014c03c8803065605c20e3c7d115b22a1433b8abe83231394134417187f60fdc8d28473002e11b4111822703d2467c37f8dab23661c6203cc05700a607e41fb807910b2216c4248ac7156a2be422481df152101e60c8805700a60fec1fb91a503f201a40b88179038e210c4239231014e528c03c8a8f14ee29ac3388e9280f3062c5578ab100f22a020e3c17903f20fdc53d8af903163a4c55a8857158e19c42268a9082e3064402983f7038e11240b841c780a60fdc224923100ae210c41181c683bf19c425c8531226901e61fb867124860a4451a93c700f228ca0e3c05303f201a4233801107ee42646d583b114d628bc543806d05220e4c63e87d1066906460298069002e11b48cf81e902aa091c0b8c3f721322a420aac0532945029e0538185030e29c2053c9bd0316271a03cc6710972103c889405380d2014c03c815500ae1c340b880a700ae208c34a8849157a19a434d8ac70d3a2a4442d8ab50a624d444bf895109720fec1fb91a515861c1c38683a506563d7c51f8aed03ca0da49cd83e520aa05e40c88941084e1f2c6be417180a6055403c869d06561a6c034817115da0da402b884910b61c341d283e5032236ac1d283e500ae208c23883f908da0fdc0988139024215440cc88130b5e1ccc27a850712022b441214191a0d6123409c815715ae1f2c87a417182aa015c3868069014d055602980790d3a1a5434d866907f60fdc8d2806915822a245628abb02aa208c383885b10922acc564853126a225fc4a88bcf147a07a4a44415580a601e41d2832b00d200ac0aa83e70e0205c203cc05307f60fdc8d2806900f21c1c380895b005605c627293b280f305c434e805306561a5434d866907f60fdc8d2803102aa208c42d8849032201e45608a89158a2aec5338ab30a624d444bf895124ba2f3c7ce93cb147a162c4f687d5155101e6334869d0d361a54029832b02e2055442d884903221c34411806900f2071c52c8a6114ca297c298935112fe49740f5855113b5071e1ea832b10b61dec0fc801708da071c1d88a831502154403a89df1ebe07ac51789a112aa2f3a0e3c3dd07aa0fec1fb91a50062005c23681c72082415404781df233e01d4000816303d2313c1f041df87ee3b142108ec6838f0cac00b846d06aa15440cc80751ebe36ac098949104d628a45288a4f137207943a78b2880f3014c42d870d02e2) (ReplayFast.packedGroup 6 0x8220abc1eb0b1e274a085caad1562292c3a8824281e30a640c58fd281af2ae43398ab680d3427c862861d2041015e0388ebc80a7014c034810b01ae03c402b82d914120a3c58c8a3c81e3042c02983f701e219a4112844d21320a641478a6b145e21645a68877150903c6411810b00a603c40ad8a05169a27cc14889f910b621640db8a01140e014c0858b4d13e60a444fc846d002e467c50480d700d236ac11284e50d161a0c0ab89fb14061f2c29884b9051202744a0415b80a603c450480d7021601a40ad81e71b560894383818702ae1f2c1448ee3013a0284043813904823f7a0c3c05300d213944fc827d052227ca0adc46d002e01d403480530216035c0788a09030e16d40f3822500021c1c0ad819713f2212450581eb03e24c2410782931aad083e050826683e3357405090f683d7161c2c5821d13fd065e50488230316065c0f5415b80a6210c34c824713f6056c20789fe83d7062c5048a07049e1d3c18d89ff0f1e146c4c489430bc6178404d80a10f96326468081371a99065e2c3821d13fe162c50588430c5e281c4fb851b07220d4499141879352208c1f883f907ee280442b885b108e281c4fc8a0b0e9e0a4418d87a3072e1e3c4f9897f24ba4f5c99d85870dbe09f49e2850f13fe1644000818703ce02848e68d86830f1df41fb90e718c2192c27e886a81e3042c14c828f01e2061c0cb8b4d14ea216c5574197946a216c516418782160a3c0788197052a0a6441183f1002e11b412c919f145a26ac4248859030e06dc51f8a3b063e1d3ca04897f130e497445481eb03e2275c10785870b160874519420f851e208c1fb93d5100e0b9c352820f010e01544d38ed884b3208c5a68a751442212442c8ac3157e1d3ca04897f24ba07ac4f482591f3a18e453142598b0e162c10e8aa483e31e8c14780a108fe12dc10782e72676202c35285891195065e1368a3c81e3042c14a82991046035c1f881e301e226bc53c884910b621640db8ac915662b1418f825905b61e540f8897f130e262405080a3097222a44a1820f0bc22a240d68197276a2aea16dcab30a36091c55441f181e2042c14c8a7910922b2442d8ab304b22164562831f036e26bc14a882307e21e544bf898924ba250c2ef81f1032e236212cc5870b1e162c4f6821d155107c65128a791f3a299c1b4836320a9065e244925d12a21df42fd8751273a16c425089670f52162429f880b05ca21aa078c10b0532208c06b806901e2211c424884314e229dc18f874f2812261c454828f053228b437b880307ee079c0cb844b14d5065e0f1828f07ee015425c820f1aae35946bf92dd081a2f844ae40f182160a64238846d01e229ec0c8819710ba29c434c824714d616a453780550a32162c6c2419787ee112c078810b0532215c53b874f104650244c388a9063e064406b81e30c86014c1fd86a114d6015410781ad0c7e1dc4536852b07ee24046ac419187ee113458440f183c6042c06b806910b2061c07881f1032206dc3e58259032e0a261448001273204e416d8d05011632fa16dc0a3099d0a266ad8d570272099e0518d0084b3042c06b8069013a024c0508087048238c487a81391fbd09069d980011d1e04e49cc41b781ae042c03481e6832321644118191207e294418f94948323042c034809d014206442729054832341541ee93f281e3061c42c885b03c6042c14782951046035c0298069003e00440c880f10482075c1bc81b683cf41ac0008334836f0c8c42d80d7021601a42388467002e11b477481e70b0a01d419a81570f964e620cbc0d7021601a49d981968323042c14a80d700d2119c008842b039e1a4c0368a1d1b56285c0008055238103c64118a37143e2af45568ab9290e0c7c3a7940918da25fc4c3925d115207ac10789e7032603c20c3c85910b6042c14a882301ae01a40d6818703220b6c0db8a1e8323216c08581ff035a0a5406b806908ce00440c8806d143a30449da8a171b5612e40008d5683230dfc0d680d700d209620c3c10b03fe06b4147829501ae014c034860d037209040618a2914aa292c528940b12fe49740f589d906fe09840c8818f1372061c680861d1a1d09060db8a1d1446289ca05897f24ba07ac4ea837b070906de1bc825881af042c029806907f60fdc35b80d710461c343818225089a426432f8299052a2a145448a6b142e212442d88590da22a445408a8715fa2a0c3d1874f281617ec4bf8987130249744a6894903d618843e689df03720d2c1c28a4481af1adc029806900ae035c16c8a0907560a541478a25147a303c3688b4d14a62aec560831103721d7c33785fb03c618844a7886911560b0c107834b00a20dac19689ce8217042c029806907ee06dc120805705110906029810b048201a40db83fb07ee1c34381844d0cbe2a1417582671a820d7c6a342eba17642ac32490be84cf04441fb83fb0cbe2a1400b846d013e0254044826700ea0c4c10282eb203a46cc70e4313831a3f52175c3f707f6197c542866f10ee19245418765067a38a2133cebf1d6e19247614241941208943868056836f0fdc84c83990e1a015c504410b80a601a41fb8267035a042c0db8a03276a0902143c42706b906de034805302160dcc4d48a0904ce0fc400b82eb06421ae430e84971a7e2b5c04f8095085a3f3470d8139261242845e090a28217)) (q (ReplayFast.packedGroup 6 0x6cc89780d1097e0a840a6814903e203c20a6c053155a05240a641b3854244bc00f801126a644cc90e414d9f4606e452583891ff105261488299057227ca068c2a100a644bc02b801f00220364521811313f229cc0ec80a7137a01440dc8cfa812f0344104814d00a600c442680970291053610480d100a600c442680970482482c511410b843a2a9a068c06900a607ac104810b180e052412080d1241628720a4c3fb07f2300c3ed40d180d207ac104810b180e014c545821f07f60fe4120826701a228443d98c090e9503465138397029a02b40a4810d0636014c23883370f5602a40d988d1267e13fc99480c7136a286490b932701a225fc50d925d043a161c4054267a416014a0d9c31b133e260499381b314d20e5c40585870b16096610e8a5c8367237c4cf805307220f241e6834d048e09647ce858b0366292212cca55018e2a7a10fc0530412015c10f82412416284a121c587043a06da120c241180a375c82087d7047e3f5a120cba5177e37643eb8235175d087e02983fb07f21f6c6028ba5177d07ae3c481c28217014c02b80a701821e2410793291046042c0c58a6d148606043a98315257a27744c081191172295c0f5814d015a090c16281ad04ae14220f5c05700a60d2c1c587eb27de284c0d682308217014c02b80a701821e24107932914e2292c0bf92bd13ca26044c58119117247f452f894b069a0a5c9f78a1d035a0e2c36a826080d3015c029874d0eda1dac3b1876f03d6029c04b820f00d2208c3f387e3029a02b410f818b155a292c08581ad0376098450e421f94e6290c12181ad03760984509409780ae29dc0c58ab080d308240f580530eda1d8c02b80a7041e01a42ea90c1012e3952034c0530ede1dac02b801f002229c455683bf078641041c587f103b601a20f5c0530ec61db40f5821f0482093e117820f899a4f1c107424180a61d8c0f5821f00ae08240c1824114e24cdc51a82911fa1090610480530ede1dac02b801708da20dc5398a43266e467c5168e8900e227745da86df0dde29d433581e5268252949a4421f80ae08240c1805314ee2ac499b8a3b05223f4c0f8c5cd1fa107ae029876f0ec61db4008801d0fce053406581f103d613349e3820f04272ac42888aa6841f149c5cb41f180a61f8c3f3876f0ed6015c00f80111486083c0ed8a0f052e2b946eb41eb9fc2014c3f3814d0fc61dbc3b1876b00ae007c00881f114ee2ae40f5820f03b6288c14b8fa2841f1f9c3f1825c83e302b402987e30fce208c3b5874d00ae4af41218315130206b445c8261058a07ac50f835914e507ae30e8ffa83c31d44335878e821f015c0298209021e48ac02941c380ae014c087c10f030507063c08783030506de537858b14f506ce14c829702ae31e450d858b144d055e0ab8a0a833b014c3fd87ff0e061f5c183827a8333014c082c3f90e7903a603f805280af015c0298383036e03a402b810481d3215402940c18182033e3b680f880af014c42a8209031e06640ce838301d2015c3a6876d0ed61d8c54a89c3152e08bc54d882b153e4cdc8c58a3113fa0a3c0f08679019d015e0298855041200c40ce80e91516015c07c8a95153e20ac9f48a9a81f30fe42c084f480af00c40298a8b10aa11b400b818f00ea06640ce838301d200441fc801d026a48743fe86cd293a11c423685af003e004406393ed03862a544f08a9f1432075c518858f055a0a2c02b40e980a6007c07c81f901d21dbc1be922327da0c8c0d9813510aa48743fe86cd21a106ce074805327da0df423381b3045206de42a83ea8367005c074805308da070c42240e980a621540298383002e11b40d980e907d506ce029838308ce00440c781b300da04e490e41b388da005c03a80f903f20044029801f1b560aac0e991c7034f07e400f801103a60fec0cbc0c30ed6064e366863e82b714bc0ad4163835a0fec52881b903662ae4511876b182d056e4e88515278e2aaa07cc05301f244bc15683fb07ee4694018832b02b6208c26583f9002e11b40cb8a8b036e256c49c93bf07a207a491d92c92612069c0b1928b0326389c61941b780a6056c07c8197055a0cac411801f002207ac0db81c106fa0e0418381db043d07ae34a86cd0e2d07060ad80f9032e208c02981b706fa07020dbc03100a62a2c89782ad0656208c2338011002e11b4a62919f036e22920f3ca35051628720dbc1eb00a5065e029912f055a208c00f80110e621dac3b78197036e07040f381db03d71b543f9825c83cf0ab4411832b21860f9a0e0c2ad006200ac029801f002213941c08be303b61c5c118869d143e0ff450b41b7855a0fec1fb91a500620cac236895b12724efc1e8913e832f014c1c1918a81f3014c1fd83f9032e282c3c187ad038203e450080310dde06dc3a58a0512a21dac3b1876f12fe280c50389f50cd6149c9a041b78dbe1eb43c183fb07f200c499b86ef0e9627cc502876b0ec607945019349140d03e6029819714160eac0ad88232642161c0e086df0f5a1e0c1fd83f922fa212c4e989ff01a600c40c393370dde1d2c50389f3140a1dac99581e5140603e4492419782b6208c0298197140206741098b05042600c40158053002e11b48cf82a507d630245f18000830f00ac1508253030e280a0cbc823005620ac50382a10392280c34c818787fa27ea0adc05310aa) (q (ReplayFast.packedGroup 6 0xfdc151912f234a467c0c182090e221c4c31b93bf07ee113484c81c715220ec451793dd0dc639ca067c0a900d2015c02983fb003e00441fb876d0ed61d8c3b780cf14ee29b453989f91486149c15491a51426076c53a81bb120625f480a834b0e261c3c3fe40cf80a61dbc3b1876d0e9a02a4034818b019e291c52889f5106e0c6c29387910546262c4008a28819f014c3b18069019e0bbc07ec2090e260892067c30f0152062c029876f0ec61dac034828505520a8c0678209106e096c5118097147645a41c9923e819f007c03482a9054611b400b919f00a61dac3b7801103b61c4438982e0815301a402b8053002e11b405480cf02f2029c08c93290182297c52580f114020a8c42240f180ae29c4142805301e21a1402b8a711562070c12793d3129503c654a87610ed61d8c5568ab10372093c07840cf80ae29c4034805301fa292c074874d0eda1dac3b18aad1562093c0678a01037203c2067c2a90546287451a8393019d03c655882850cf248641b3829f143903a602b8a71061e00c4142805307f60fe45458ab5072e03a43a587b314be0d341e288e1117604740788209030644bc1508a01155a06e463d411d8daa1b3450e9169155903f6018806900ae014c3b78a8b01fa1c44387820923ee060a07ec0530ede015c538806901e20e243fe40f180622a2c55a8397050a0fec1fb88230e161c4c42686370cbe2ac45568231155d03a6538828507f61e143c081c1155e2ac4104831b0e221c4c1e6863711c22ab44c181e08153015c538806900a6005c236807513ca05fc1ca80a90f6603a413492a9054603c43b7837125660652078ca01143a00c41fd801f00220fe452581d3034e033c5e1874d0e9503a602987b300ae29c44f2839502fe11b400b8075003e00440d0837701824ca454a8a4b0ec2033c50e82a9053e487436a80d503b228d43898b2b1559033e187828507f60d6407440a980ae29c44f2839502fe01a4142805307f602a41a580cf03420e2c1c480c1143a292c54a830f0ec203a61e288e1117645a41618aad035a1dac94440cf803a11c408e805714e227940bf846d002e01d40298e8904d23d6499b81590b5e3f0a054c4710152297c02b8a7113ca0e54034828500a6068430780c1265202b454a8a4b0ec20c3c1a6923f05890336123807f14ba144452d409794a20d645114069812e0824034805307f60fe41fb8031109a20f4078814d01d2469406680fd033a065c0e58a5114460d6482081330fd61f6c0678237188e2fd426c8a9a839705e418d83cd11c2260c0f8807f045e072a0f8c0c1041e072e95e87910ea6291a0cec05700a611c41fc846d02320ddc0d085af208203048b3824106b2294452a8a4713b2087c52440fd82f2015c029847107f211b407e8119034216bc0609167052e090207ec197052e0a445118a271422283427f87ab03d20c6c1e480fd11ba1b7c9e840cd82f2015c029876f07124ca41928f61018e06845ee81cb023202b40cb81f1019a0a5c14883030e76067450641f1a08207c45328a6114c608c618d82df03c107c61a784fb1446286418c82df1ddd065e1cb839114d103360bc82970522288c50c89b5141a485c0f48fe3019a0c2a074c14d01e2025c1048053109a01a40bc801f002203a43b783892652031c117819703ae1b349d9909f1c66026c879419780a61dbc104883d109a00c41fd83f905ae064c17b830d0fae1d2c11887a1144627c45138a1d143e07aca0540e9829a014c1fd801f0022074c0cb8097029a0824029884d006207c407442419446289c50c89d51436087e18d80fa83e3007c00881d304120fec1fc834b0fd61f6c11887850de20be2074c097029a03a40f8801f0022074c1048053109a005c236821f0f660d14a1f421f829601a4238801d0c1e0474117815f1a3e3a7c03e8df883e301a4008801d03e2032a0c9c3fb032505360a6805283e3005c236818d287d031e06380f883d70e5c4bf898b24ba47f44058157879a0a640ab41b388da0fe423885af22ce0c6c107879112fe262c92e91fd03ce06cc4588a3e83670c6c1cb858b0366203454c86e31461079e4588a328367162c07d880d13d21b8c4eb40f180a603c40a6c38b241503c602b80970412014c1fd814d03661b3431b86950d2627e4078839914d506ce02b8a13012e0824029801f002206cc1c487eb03b608c20d9c057012e08240d9870d032106ce04b8209029a015c509806900a6007c00887ff0e7608c458881d703b648d49948a2d03423f8c0f4896504f1053602b8a1300a6007c008876b0ede1f9c3f18a731486076c1688b8115ca06ec11a8dee812f015c029801f0022208c04b81830f5a268c06893372466076c0878a731426290c51681bb0516402a087c05300ae060c99b80311516053441b8a5114460a5c087414d80a628740f38a4b021f08c41ac87f12081025e029912f00a6208c04b814901a203c204bc0530ec6208c6128a8b0542025a078c057185227e2068c38b2439025e029876300ae07044118069012e27e4539810f137a06cc06c8051148606e468b40978ec60fec1fc8c250e961ecc411802b0366025c90e8ff92082180c1ac84ff1421025e612813307160e245f180cf018608c48118f0909b22862034c05700a601a404b882300622a2c0c180d12456029a068c0531046015c0188a8b0306) (ReplayFast.packedGroup 6 0x1ec15b876f2652031c63c8a8b014e01fc0578017019e06540cb80c1156a274454f8a0b06320a6402883cd053a2384056898310e64c9c56340c1802e01ec15b80530ede2a2c008846700d201b41c580af019e06540cb81cf265201fc02b80a718f203244e38a0114be2ab414c80510182318c5e640c980a60044233806900da0e2c03d876f015e005c06787ff0f420adc5458195032e073c994807f00ae029c63c80c7019a0c6406481eb14b62a5c4fe80f7018103364dd89b305320c5c1e688dd24ba4f2c7ce89b10b0e162c10e89c48193014c008846700d201b41c5807b0ede02bc00b80cf0ffe1e8415b8a8b032a065c994807f00ae029c63c831903d64c9c066829900a2030414e80c914c90336029807b08ce0044034806d18f20e2c0fe8a0681830c641fc83f7053201441e6829d11c22374056888b24ba2f7443989091f3a0bd42808aa6802f02bc029807b056e1dbc5458467002201a4994807f00ae029c0368c79018e0e2c5388017137a29b44fc8a7b14ae0c7406089a11306222c99380f514ee0326056887280f7015c03d801108ce01a403680530716032453d80cf107a1ff2064c01108ce01a403680530daa200c02b807b002e295c5218a7100a60044233806900da0e2c3fe8823018226844c1824714de03345dd8a7681831eac1ce88032796202c12189dc802f015c53880530022119c034806d0716005c23687b302324aa403a89dd145a06040388e8902420d1a03dc0530022119c034806d071601ec525830f015e033c0fe8ab10eaa03040e8824f0f2226044c588b923fa032452f81192552279451a817f11610326187834d12960b0c1428b90818301ec057820900a6292c41e8ab5072e0044233806900da0e2c0fe8ab10eaa0c3c39987a10f66297c1a680c1049e03244bf89811316233c45c91fd067e0b141e4810d015a05e40a340c180ae014c07c80c1015a029c72440af80a600442338069015e01b203dc0530022119c034806d00f602be41180d080f7014c104883d031601a4029807b015e1ccc3d087b3032e01fc0668821015203244bf898b24ba47f41e480d5069a295440593cb0b0e162c4ec821d14910356534880b0b0e163c2c5825913b50336029801108ce01a4036838b03f901fe123807f02e103263c892bd0f2a1d44334833d149902be03d80cf00a60044233806900da0e2c0e880d50ffe1d343b180cd104208bc0c580af2552065c1e688e113061e4405440af9042004400e80cb01fa238445d898301921e4406b8a9b14a22ae44e682a9015e254c792861d1e5d03f61e688b1072e28fa064c8211306222c3c88a9b14a2273405780c881af27cc4fa8a0727a622c2066c3fb07ee0a4414c80cd169a46944f940cd819e014c008846700d201b41c5828500f607443ff874d0ec60a4414c80cd01ae1c6436f808f104208bc00e80cb01aa062c239846d0dfe4aa40cb80fd021602a652880a914c9042e3c8897f24ba042c3358ac31012298a085cabd1012298207ec0fd0002042c7648a5b069a291a07ed1090b7203f2085c0011cf903f600b8fe5221a4c2476940d7814212e4142822f00220074065846700d201b40298669051216e406b869d138229f452280af19ad035e07e89f2819b01ec10480cf08ce0044034805300da0e2c0e887ff0ec608bc00e80cb20aa44dc066870701ad03f65058a0713fa4aa43c689f681af0fdc7a191391aea44c487991df02ed033603480cf00a60044233806d071601ec0e887ff0ec608bc14c80d507f60fdc1129099089a469454287d1226901ee06780cd00f5033e029801108ce2ddc03440cd8316014c008846700d201b41c581fd019a033c0548a50819f1ecc0cb87430e76062c18d81f112fe262c92e91fd11620f341e48299019d0336029801108ce01a4036838b03fa1ecc0cb87a107f2299452080cd14d24af44bf925d1016161c2c5916714b901ee0c580530022119c034806d0716015c00b846d0ffe03543b1807b14a202a45328119255201d41a08121237502a61878ac7069a4ccc46e925d1f3a4f2c2c38217021627aa03dc0530ec61d3439c87310182062c18d824f0f2225fc4c5925d23fa22c403d8197079a0f2414c80d70152296a06bc7390e62033e1a689f514aa28a49e581f513b102a6238846d145627dc5308a69039a07d452c89db0b5e12e41fe858f21ed01ee18d818b00a6119c00880690182093c3c8898b23fa22c403683fb07ee046495481b313ae46948b7829913e501a6034805307f60fdc05480cf01ae1d343b6876b0ec61dbc07e82090e161c4c41e807a81fb07e4142805700a6208c0c19337055e48741a5837501fa062c18b8837165e29440b191f081fb29dc5398a43049e4b5a06bc0cf015200c4034805700a62a2c06b820903060a8407e814d0cd21c3c34486990ffa0d2c1c4805702b220bc53a8a4314d6078c1888055183d056602b80530f7e29ec5618c3d14a9053602b82090f2e060a07eca73105e2af206bc03100a62a2c1fd83f70e161c44389884d0c6e01ee32f807b03ee035a03dc3f707f61c2c389865f01fa01ec0f1844d21322a1207ec1f9003e00442bc81d7036a405203dc7130e22208c142805707ee3abc0bc8191089a426403d8a91035a1ec2067c03100d2015c02980cf151604744fc84bf01f9047601880531516015c1fd801708da))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee3b890dc80e31f2c14d40699e5601a485084d71e5901a626984d51e49015e21a84ba80ab0a1c132405380220ed40f9402b80221edc3da881c803f020c75b401d80964a9c25782630576107200cd1571ea63d4200bd39f1a1d00461fd83f907ee014c0088017005600c400f8019003a1e041298763109e44bc150918d0e962a2c03482f5061a1e843d985ff030e0154285877b053204440c2807114fe2a0c28b805680e3005c062802a803b014c008857f0846005c015801d018a2a1a00ec0190846007c00b802b041220b403885ff153e056c00e4071803e0c6c00c84230062005c00880530f5a45f499b823915164cc4919807b0cd217bc2c380970032005c01583f709be01fc0388eda80ff006400b8525005501ee03d81f900fe108c00b80530f5a48cc0188a8b00224cc48be81c70bde006400f831b0b0e1b6404bca7d14fe47244ef407b80fe005c02987ad246600c454584230b4a1a8457e807b202901fe02983fb07ee1bbc81c817480f7005c02987ad246600c4545876f0022088406140698032005c01580c514f9007601880530ed62a2c00b82a11522014c3b5801d0d061a540188a8b003e2b1c5058ac30ea60a640f1922480af0ff43ae8a5914fe0acc25e8909110e223443588a90c221854106405593820ff44e4401f80ae014c00f876d14da005c015876b14e60ff4146401f87ee112c03d8057002e0044015805314d6007c4fc869500d1007e02b807b14d601fc53a8017002203cc53b805303f20c7c02a86a1032606b461d88ab1316075400f407f80ae005c008802b00a61a0c034c06914e501eea518057003a29cc00b802b0022014c535806987fa007e0828a6c803b014c1fd8d2480330664008401780a6214c008c05700a601a40088209109a29dc02b80690022082402980170fb21f94538847107f60fe42368031107a1d2c3c3928714de06dc03d40118032015c034801700a60fec1fc8823038200ac01887e10022060c53b87ad15164cdc904876d0ede28b45398a6d049e290c1fe8a6b003a007c4fc867903724e1200fc06900ae208c0158053006200440c18a8b0eda29b41fd801703820fe43f087ad241229cc1fe8a6b0ede290c53b824f266e28b400c83f7234a1a7453a890303ca4d044bf895112da4d2200eca7314ee0fec1fb8285051e27e48d2869d14ea1c5c48185fb03ca1b7c60d93408023208c02b806900a644bc4fc8113137a01440088019028229cc00b801f003a160406c8a6d1486076406591f28033005c02b805308e6119c1fd801908da1fa410481c1006231da034c01907f611cc00b805700d20704236846700a601fc1df803118ee0d2c411802b0022025c0368139014e08a414f8579058e02a47d780ad0e12060c5da80c0814f0efc1de8fb4812f00641fd8473002e015c03481c108da119c029807f077a00c463b834b1046007c0088097014e02bc1ff81830f5a482412e81da81830d0441b8268815f005c029801f002244bc0a081d910e604d45d940a7812e00641fd8473002e015c03481c108da119c029807f006231dc1a5882307f20984054810f0a121d8c0f6874b0c061ecc1ac8a10812f00641fd8473002e015c03481c108da119c029807f006231dc1a58823014e02a40568183015e0aa404b8509258620dc52f40af80a64cdc02b927e815b00641fd8473002e015c03481c108da119c029807f077e00c463b834b07f21d8c0f6874b0c061ecc1a6818901d102a67fc83fe814f00641fd8473002e015c03481c108da119c029803118ee208c00f8011014e169454582a70305029e00c83fb08e6005c02b8069038211b42338053006231dc411801f002207e4154912f023a0ffc3b581da80ff01a402b81c1002e014c239846707f6007c00883f9003211b42c0807f014e0f0c0c5817f265200c452589e50fc231dc08c904114be02a40788a010552047450e876b03b64c2a054d05d104600ac029846704520b1c30e900c80ff01a4411802b00ae070400b805308e6119c1fd83f9003211b401887e118ee417403f9041015226446ec82291f4a187416340a9a0ba005c02988230056007c0088139026a0b3c0548873225e05040f684bf03b2180c0d881b91be102a682e882300560b3c00b80530272015c00f801107fe060c3d6920904b6185c30e8e2f15b637c203fc06900ae014c0a48291225e060c99b8a35106e28ea034c01700a60fec1fc82090fca1f64018874b0b0201a203dc51b190101a6104807b00d2014c238846d0f0e0c2418187810f064a1c03f80a914962a5455a8aa115620c3c95e80fb12fe27944678119031a297c0b9834d282102a610487830f021e1c03d8069002e157c029818b01520c6c0f889891316250c8fe85e10bca12e40568aab03ce29fc1cb81cd02ad02b60c588b10b16163451f8a9113de073408c8a0b032e0a641e640a988e211b494387830f020c0c3c38ac7154e02a42c584e1024a303203fc7810f0e083c10984cc80f701ec03f87870f0225dc03d847108da4a1c008801d00d2032c02b80a7002e014c3f487ed1816314c5fc8c81190631940d08139024a12140a78bd917fa08fc07f407f80a6005c3ec87e501b901ee00b858100a501a602980170fb21f943f6805707f60fe415b874b05ee2f7499480a70f021e1c0ef81351815005e02b805308ce0044034806d0716) (ReplayFast.packedGroup 6 0x32cc04787051a2d034638080d08153028404f80a881a3015438280d10142408a0aac0a101123a62068c10d00aa1c1480a84450d6e028404f9025015216e4098812106ad015608684930322015409e870302aa034438081e302b635a46698d7319d617440f6d099253a35520f1c10d00aa055424986ab00c212c4064815b026e1c140e580c48373174ca2d415b80aa0554086870109261aac03084b1019214ec381813d0142027c09b84430e0a413c7e98fcd1dfa17440c9415580aa04340c8813702b60144382815482b7043402a812b2856002c12a81370926018435584ad25721c14380815b0dba1f7c2ae84c5083a190c37992a715ae03144c68e9282ab027c965405582aa0644696810d0e0a05540c881b90142027c857909b20823dfc02880550262130479341838b462e0a0aac1df0e0a060a062c155014603120efc10d00c2124c95c84ad0096263c0e2865726fd076e82082c11cf1075e379871481b3124c0308131006e03620e5c04b095a4a9c4c786f328e9036602584ad00ee263c0f0860901b106e6050809f02423ed20d8c5d3295102c623e80b0821b04340f1810d1c12043469781b9021a06c20dcc10d276253aa086c1910372043464d870503e104360dc8c930e024f74086804b00c612b495381db131d06e60dc8191012a381a0dcc09526d602549d881ca8367024c858410d832204340d98d1b192206e464893b110c506ce086863b021a064404a8df5276202846f7410d821a020c0ef8cb5021a075c0ef93b10365077e04a810d821a32846d6810d1942075c9d880a11c41071e27c8594821b077c0eb9389009626140868701038d0436050809f27e61c9471185b90932263c0af8dc50a8619a447d810d11d6241422893bc83bf077c3808ca483bf075c9c4804b130a066439281df1931075e0f681d683e3026c6a041ed812a064469641eb9936028470e41e7813e01420f2c1e50106025465e41e59b52022464d41e3832241c20f0c65d00e9076e49f81c503b5077e21b847b252a07764778e0f121e49020edd019269a10720ebc1911c0d0656241819483ab2df421d90ec83a3023402840ad886a02b20cad16312624d6a00fc01f254242aa00fc01f1b52023c70e401f8136007a0c8c191032a1c1462b41958322102c02880a3013e1c14693408b81163aa20c8c1950e0a06440e7c1b11a5d06560ca819183221c140e6c095036506460c891b30e0a533a0e5c0a11c01071e71280a11949070e3828daa832f16ec29e8192832b06448d98e0883271364019819e832305e4380840b0d6e06dc25a934300ee1c140c8834b026e088c84c844d17920704945830d07b2064c0a68af7208e0a5c1488af115e61b4436a86f715f62c04581875711cd064e0c88137031a1c140c881370329064638287010816088c84c844d032e0484098819320aa0534831819103863d9a0c8cf17027206420e1d0551f2a3bdc30d82c115f64ad457a41938326028469480a1026234540d4c0a1045a333c6958d37058206a20c9d0410262048409c8192832f1c04205844d2132088c12b819720aa0534578912b02ae387a0d4c20108f606a20e0c1c7038607045d141c797ae31140498bb08387028404d8b8c838302545e541b98136345a0dbc7050306061e75487050302060e0c18186833b02240ce41b58a86067a0c9c1931e2106ce04d8d268363024c82341ad84a251120d3c4c11959032e06591fe833b02546d1419ba7ba32220cccbff27e62ecc04e80a3193906260c48197831a065669380951c01064e7b5904b0982410a0c8c4c120f10636050818b8136324a0c4d04722b638220c3cea5014232d20c1c08f0112349a045d04701163ef20c0cd2f010e411a0bfd4bb24f221f20bac4d109b625a20b8d0631ee2130478b415ba882056a0b1d07b20f2418c7de92811e2d056e39f855d0e6e18f20acc215033503a60749054829b05340ac8d7a81d303a4a618fce82b305346a182011a39055e1169010829b081c85d8205203d052606a801105c5035e06b8c26828313ac274411d84a240aa08cc8171125044e2a181dc822311ec23e8e3481f71abc07d410f9cae04a46de410d88f649d2085c47f08fa3992082c5d300a103fe260945f01c903f69498ef081f7155406440f9995a002466840e981d2413c1df904081ef362c0048cc081eb1244030854b09660322079c77d0efe104a078ccc500123672074c3bb22b10386017800c8023004422e40dd802215c206cc01101c1035e00881f281ab004474240d18022463a067c0111b01033600892ae819700443d740c9802211da010c0110041031e8029002801b134c200800c818b32c40478cfe8187108494e40c1a5a202d2058c53d0b7215aa006c47d001902b626985cb033d01fe29e85b91729014667e86e50186031c0608fbb015a01fc7e4898500160314248813f028604b40368f5904563edc013847f085a3ee477d941f0c3a0b0405288f1204e220402880b0818f0304062849104523e82062c0c11f7602b403f8fc9092e10b423f8fb91f821c243858fc51f96174448f40c1815a1adc05080011f9902b604a80ad27e62c146f387051bb902b60448e89018202b44c2800b25c63f1a061c0891d11030605680af80fe3f22056c0a11f6902a67eb91b31f45029e2c69358812f1f2c23f86c508a6536203fc0091f75)) (q (ReplayFast.packedGroup 6 0x39e0aa8d16816b24b4065402d814a1874160802d1b6e0d840d181a501d6039c19d8339016a21820a5c5bf0b724212062c0a1018901962dc8064829316fc2dc8d828163490476f80b081db03b4a608d74805700ac0a54111a82a4a2a041c111010653ca08dc11b029237a20abc0e125a24a920a4c09f19510476257804b100a12642e2890b022a1bac48282630c8626549b6841c8237026404a8d108233535c4994115895e012c2e284a5100a244c48586eb12e224143219123083a11840e34113812a34aa05ac035058202940ba80b4822336c40448ca8821b36b4650410b886e329203ac661022a01d471840118e020042083c55f03710386241935a81bb12c408c40d5886a038202bc47b00ad033e25086c6801b10d400640b988f602e2055c05f0155032e244811280f71e1c03d404d85f60132063c481021501c62448070817310fc48f4005887a0012055c3f3037d022e02e86e6809f122c5c5404d860a5072015c09503e100463818010803f07940a44011809e46cc35b819101961afc015801f039200443fa870501161b3436a9099089a46c408d8b25164219e45784011809e1adc0c880cb0d7e00ac0e1806301561b3400f8705096a07243559099089a058c36a86d3009a0354008811d04d62f5408881810aa60432055c0cb0d6e064435f802b03861b34027801f0e0a12d403186ab0da603545b78157009b1b54007837d0155007e02791b301721adc0c880cb0d7e00ac00f87f5019e1c140458449009a1b5450a401f8e0a02e425881070d6e064406586bf0056013c3559099089a007c03180c702c61b5436980fb0192154c06e826b17aa04740c0874b0c16196c33283cf268a467a0c0c6d50e6a1fc48d2808b16422c943358b22823b0bdc1838226821b1d2c305865b0cca0f3c9a2856481bb113457e8fe9033219942b240c7a3ee48dc8f48763035a003c3fd86db002102e602791b30d6e064406586bf005604748f480b90e0a070c06386d50322032c35b86bf00561fd4382808b00c61aac25a80dc81731adc0c880cb0d7e00ac38280c7023a47a45ea93210bde113484c810d16d22d4441680b8829338e4a868d64823b013c8d981c3020e047206ec0dd2132113458f8b25106e2c5a08ec04f096a1adc0c880cb0d7e00ac36a800f23ee3fa4226811b15fa19948cf41078d6e064406586bf0d9a00ae382802b030503a60b394468057013c01581b70196064438286cf02922eb462080a118dd00ae381802a8117414c82282331c0d01360ea843b21cd00ae382808b091e063c02686f50196064400f888f03324d0c015404d8322032c0458705213211340c7848f018e013400f80d5029615cc0e78181012a51ba026c19101961c14027808b031e1aac0c380c7023a47dc02683eb065e0f9c9a18daa809b123c35586dd009e032c0c8801f111e12d406a810701d215342b992c1009a467a08dd1131c8202546b640c7a232391c04d904e809b1e0408e844d2132199408d860b018e03340268827105e2d520c7d1b3009d061e02780cb01161c140c8801f0c6a18b424780d50a9e2f4c5d680931881022e04587050307013c3558211019606440a58171839a073a0a5c1eb1c7103a619980e8823738b46289040820f094436b80d50f76046c1a18bd525824592045c04f23661c1436786d102e2013c06586350c5a0644355801f0382066425a80d5020e01dc04594d30836156419583d9031e052c964803b1fb505c636886cf0322032c382804f0c6a18b4355801f0382066425a80d526861564045817103060c0403582cd0295060e164838c83032db45b5882516d105c625a91ef0f760d2417f827719d1058e72081b31ad9032e38080ca829b16141d793ce8223111c5ea832b22f6246a086c10d20f616ec83c405580aa04440a6913d1fe1056e0148033005e322a0abc32b01d1015602a85ab1fed05362e485bb1fdd04462ee90050b8a3ffa086c5d128c103a65ea826b044e45ec0f486fe81b3110ca2882d526c5032e02791b301b102ae36a86d30196003a010c0ab004103663828dab095a012c0eb919e81a31e1ca2c40c7818e2d0c5a740c7818e0d6c1aa8b46818f2cdc1a88b3a811701dc945407589020442035c06b161a082c59e8353169101ae1dc8b39161901962e38d0880ab457c063404f80aa06448388701021a01d40a180550e0a056c086807500aa4154382814d0446013c381806502ae411a032c13901d20fac577404f8116043403a86ab00ca11440258061009e19649bf81ab015601ac010408b80ea04fc08640758e020154697810d01b201543828075026e022a03ac10d01b204dc843804b01a212b402a8c2d02c6131c8cf807503c21bcc17a80e31871058e08680610926072c95c40d982c6012c068805520aa12b48cf80d902e2107c3798bfa82e305c483c40d9895a012c03a810d00c2124c95c818301b1058e02a818682b7060475440d1821a018424992b900aa1c140908557024e058c06882932139034621f907c815304e40f340558e02015468a80550e0a02848054055821a01540a1810d00aa02a43828d371a4e034421b8d2a81a304fc0d48d288153043402a87050142027c09c8fb480ab064402a80a91a361c14050901c8153015468a80a90e0a01540aa40a980aa3454068810d0e4a1adc382805501510346068805503be) (ReplayFast.packedGroup 6 0x3fa0a0c4d711650456074813500a102e624c847b0b7e0ad405c8e4081ff385407f805f0a9253246c340ff9b960ad46e340fd9322383a074c0fd01d203cc04a8de681fb03a421c847b012a39ac9d88713254e396c73a8e7704c604549b840e9932203a46ea80f3a762078a074d2a704c64ec407989911c2a10e407440f3932204d46ea40e98e2611ec0d2810f017b04541b74073813e02ec00c8031017a02540398dd481a74a9c43c8b7117f61a4c38a407382da12cc2a592ff2242059c392805b0bd24804a2593090a1601cc138800b002a1cdc3a087452516085440d938f064e07643898636817b02ec25980190a9601ec018809502da02f497f912102ce1c9402d85e92402512c2858073089609c439b87410e8a0c2c31f881b09ee4e3c3898607275a384205ec029087201446f393b1017a37a411e948c817b26446e940bb8112067400c809f02723a22053c403232e3be426b8faa80a7135c07781bc803301ec01880bb01d2027c00c80d300a2014c05380bd024210e423d8145002226747bc9091029e16e449981311e4102f604f8051024210e40798131017a3dbc0aa8ef0817b10e407981310b724a7478a817f1e31029e04f8051024203f421c847b014e12642dc80b9026203fc4ce8709029e3c7c6388f76814f048407e84391eea424c4ce814f18e204c478e4053813e034c028801900a6029c8468011211d029e04f801901a60144029847b02824234839901317321c3c845405380a6422424c908f0e12422c0a580b880a7048409890890d4a126c21c847b07e641cc7b9805f0a92361c05e88f9014e014a069c09f01a64ec47e081591f91034e9d8809f003210e423d812101a605240a28149087203cc2dc853d032604c49d881111e4103ce090813101e505269d8908d02231c3c0f140d382424ec404f8019087211ec0698111028b04c407fd0931e463dec0cb80fe8223034c09080fd88721a9409883f301e649042e1890d00be23b407e40f388f63c740a28f7481a74ec4847812102621a949d8915d131e053c23d83f300a742247b992831e35006600c93b125fe014200cc16d0b0e01bc0308439029a0144090816728964c240988271089613bc009800b25c604dc8d18111003244b482e939716962bac83a88eb11de0e6c47b890f26b250bc07980d302ba227c44e89a5211a014c7cf84c11ea9014e15983650c9a3e741768b5f061a1e0c0294111824204dc0988111029210e47918f7b23ca130482b4149a61204dca258271026204840b680290872126c352800d20ae1f2c2278149045209142349201042a3fa4306818f1e310446892908f289609c4984800b026e0054098816702da12cc014843908f60594114824508d24804088821507be3fa40e9860d25aa10140d088ef25f90596809844f20b10536392814d1f921c940acc029093600347df414d8e4a3f020a0d1b3211903a605d807b028200440448eb10112027c74480e90112048409b8eab0b9600a45ce81830159052678780ab1ed1050603d80e9011205047594145a74203fa0a0c089093600a40068eaa81d3022475640bb812a01ec0748011005210e423d803126d609cc25a809f130a4ec471f8051029e05940af816701761c240a08bdf1c8639ac6e784970b7214f46388dbf028a101447588f7120a4b4ca1785990d4652820a2c0470c1a05645704141896a09cc71f8167087205040ee917682831c2425a82731c7e059c0af814f276206b2074c07b006205040ce80951c26051408d8e6701d239b40a48e670e1e03a40f141499c8a05fc72e40e9805210e4392944b1cba09c42e584d301d206d46e84145813e0254706870f1baa05140f181b71c0d0516392944b04e203a46e180290a8602b470540df88a238ec39280de828301ec4c88e15093626440148e0d001a382a03dc07b1a55003e38a845107de003c9bf41139a12023466140cd8292363a063c13900a101ee03d811320ce027c09c8fb88177004406393b125fe38f40eb8e6080f70254702400f891e12bc02580630a96141407d80c90d5a1bec95b916b132a1fbc0b5859f019a053405d814100f6051423a803d0496003a0f1c45101bf037c5fd937f05ea0bcc95641df9cba0ad473641d7856a3952066c54b0a0a167c06687ef0b09075605282c110d9073e72d85bf1cd503a609180e8839b431c79891e51f09072e37680508393512c13880e8816b3394694936f0169071e1698c8e8387328c04c8d0a8383023467e41bf8ba62b520dcc5b924f506ce92881b2836f10b423e8e111c1e16e40ca40e982ce4bbc009816d0966155c2ad928f25861d0407441b3893216e42cb41ad9c82373473485430b72495472c41139a56044c0d681211eda04c478991e520c9051e9718037028d06b604f8fb8832b080c98194568227044c702417d814a00cc2a1819522c645fc0be91be83571f2c241861d081206a44798461290506a624193610811025e3e585cb012d06967378dc10986397a0d1c43509a60ba20c8c41f18e102ce05992c4812f11fc04b845308c24edc25d418f890a4e348b1418183020b7489841878c3e1db4a8441838a863a02010c419275e0082059c533016506060c084d509b243ca0c0cf4309a63cda0bac3f309a6118a0b1c033001905562dc853d0842064a016cdb7030a00b203cc28100f23a2a075c8eb0811))) (q (q (ReplayFast.packedGroup 6 0x18c843804b02da449ca2680d3007a1c3c2288020809f03d40df8b0504960044255908700964a9c4c7816d224e034c165870f08a21c5420c91792696141406d92e9163e2d9c59f81a30376347a017c007026e007e003807b003201cc017813b003d011622b9306803f048c00f80cd12020f6c23d813301d201146c78d8309863362022c90101ee134c0278ce4803f048c02b80bb00ae007c480847b00221c3c041807f0172242c47b80450335015e48083db08f64c2497f803f28c604cc0ad80e9059e02a404a80d51b0633646788d69014a015a06ac0d501ef359c66b80c319dd0256388809481d7017c67240cd83720332072cd9519f203946704095896e175c6ca800d1b1900be03d8019000e01cc0188137005e534435482cf0e1e4412017c0eb017611ec39293b1254e078c04a82630e2600bc1678ca9017a32aa075c13b024603dc1ed847b01d6004408840f78e4a0f6c23d80eb82664f74074cca1191a039464540b98022020c05c871109e502e67c383651b0500b621a83f3220a354c6778d8319ae00b468f40a999ea364497c8cdc805f367405e8d9e805b13649b780ea800f01cc00c807b005e02a405c8007025a072a003c051011a32d469481cb092208a409f805101d200444c2800b00da08ac68a847b1a72333c8ed82c10c3a465c8c98b9b19ca2e7c47988f1000e228446b8881005903a60e5813f021a0144046810f19ee35c430280f68173006401780a9017204b407440b9803234a4018807b003201cc01780a901d204fc07d808d01724ec405a80e6817303a42488229027e02e46718ccd0c0a347a05cc08d196a03a405c8d39047653b498b8d3a817312bc02584c7131e02e4079c70f01e503ee00c8cfc8197023405accad0c0a3302054c019015234ca058d2051b0502a607d80b5005e01cc00c807b019602a40088d292762267407e810502d6108407f87cb06da049c0588cda81ff05ac09382bc815303fc06581b11a5202a43e581271a76126c0048ccf09b20db40a9841f125a2414696930d1a6902a60938d39015233f2087c0091a59043666f800919a502a66678d3b02a202a207fc0cb0aae12cc0b5855b02da4b0c71f898f0b6609c48c3834281e303c46b740fda76234b205ac0191a6603ec00c802f00e601ec0a380b50197070465a40b59a5202d49d8810519ca4ec423d8d391a5a032c24b84212332244425d40b587e633f42e98d3b016a34e207dc019005e03a207acd0901323282074c6ed19f9039e7ac808d195d02ee8268c92812b328c1678d96805f02540178019017601ea06fc0111a7502ee09a8d35199e130c69840a98e1e34da053c23b0d850256017813900f601cc04a82cf0032324a02bc47b1b3223ac47888ef11ee220448792df00ad02560178139005e006469c8011012a53c46494095891e018c392912100b6512c259816d076a03ec43a8f06805f0064694802f0242006403d802f1a6653b40988ce50982333a044c1a7195d00be00c8c93005e006403d8073059e34e2017c073005e4b8c011807b0242006404480951aa10226039801900f634cca7692e3004604840988088813f33ac2608cd2811300443888089015a150c6648cf9274233da044ccef0982335a017c07b003201cca768089005e047c0ad8d331a6202b429e8d34811300bc008811f0112020c9ee810d19164a4c477890f0e1e01fc10d8c9e81131c940e4402f992634cc044802f19e602b46984089992634cc0178011011233dc2a180ad1b15022601793dd0112025682b8ce70a8602b2044c7251a5a1c4469e85d106ca1f244869433125e3c04677407fa7ba329203cd36f125a4b12039c0191a4d01a6984805b2896012494b401980f60064034809f00fe01cc044807900a20004257804b131e4a9c00884c7278a04b40b9408980e604e4034407f813e00647da80690272022404f809500d2006403d8dd71b4a4ecc259816700b6512c0089415252d01a600c94b300d20064825406980e6006403d8029087201a409b81310242029c779807f1f05029e820847b093e3c42034c01900f601a4000839e80d300640398137026246cc008807b087213bc034939711de243c05381210e4a07342258365209e17ac0d19048814f0064044807b087211ec07381db1cf2014c75d4073812a380400cc03100f6006405d80730152124403193b1009612bc953898f098e04b413780a7049a04e405c817301c62b349bf83cb0e1e1bec2ba80c881734a9c07a870f01bd029e04f84910452050c09f93b101d200a421c847b027202e47e480a7121a03f47c38ffb089e3eaa07ed009089e3eca053c8ed014e3f1a074c4af025a012c263898f276203a438980f383c611440b980e326fd03a695380f50e26037e37d871480e702ec00c807b006201cc04f809501d20044079847b01be077c72240df802203a407980510e1e1c4409a843908f6069408785c501fa065406f84c31b7103f672082b51cb103ce04a80e908721c3c008847b0e2203cc6f18de91bd604741b740e9813e152c247801101d20144890805b0bd2512c0b688750b0a09c4273919c81d31c9437240b99dfe415c7ee812920bd01ce05d801900f600c4039809f01d2045405c80951c8636fc7358029087211ec72d81cf028102e6074805101fe03f44c880b91c1503fe07e8709132210e423d83f3024a) (ReplayFast.packedGroup 6 0x1c7c840b1800e3e6a056c00719d902a60038f8c814f001c7c040a3800e41da050c0071a5d027e00390468137001c83c4099800e41c204bc00720f50256003907c811f001c841408d800e3aa2044c0072101020e003911080ff001c79f407b800e38e203cc007221d01de0038c6e80e7001c6bb406d800e3412034c0071a850196003902e80c3001c7d44057800e4042028c0071e19013e0038e1e808b1214053403f800e006c09c8fbc806b001c7de402f800e392a016c0ef03a900ae00390f48043001c831401f800e439a00ec0071c61006e0038e08803308ec26c81aa802f13640be400f89aa50da006c6fb0191001e00c8d2b001a023c006802f03a2001c00b8143001d005e006806f0032006c0898017086a006c00680190039005e006808f00320034046801b000e005c09e8ccb252623bc487849d08f606fc25d401b801a023c0174017801a01bc00f8b04801b006c0068017050a000400c8021198604e40624021802e0a140068001018a006c09b8019001a005c1428001007e32e4660800d0032005c1428001198a08d404b401b801a006c00bc007005a050c00b8021005a00bc0038073003200ac65a93b1130a26743848051027a011c84c844d025605cc08b82f102021c2c2fa8b51030a2b4a00bc019002e34ea010c00700e600b4018802f003200d40228cb50962050c09e8249003200340958273130a26743848077001605bc84c844d01ba01b41a4846b1bfa1c2c966802107ae0abc10c8387064a0cc4199838d030e1fdc39a86630dfe169c208897720022d9a022c03500e600649d88cb4806b001c0168143027a00bc00c8017006a337c6c9812b081604140618cf6807f006477040359ae2331c6a9804b02564bbc09e814319ee053c66f8c711b2500b600c802f001e072a011c0ef25b1005e0068017050a000406280230272005c047800d002e0a1400080190936330c0168caf023e01fa016c00d002e0a140008019198600b4011849b08f60fcc02f8543296e04dc65c402d802e003414280010651005e01180070256005a00ec08d1a0d005e0118007028604f4017801909361b7c00683f3003a01bc04680170226039c0278ccb0d4a150c055892d0972038200ec02300e6001c0a1813d005e006424d86df08f60fcc01a86a5007e0024016802b003a0144675810d112a35aa00ec49b131e12bc02581e101c600749bf8971083e50ea01fc0350046001c0a1813d005e00641f9811301ce32c465685d300f100b601a8007004604f40178019005a039c05a8cb0805b008c0398007028604f401880190dbe003401f802d008a240201fc073005e00243528023000e050c09e80310032126c36f847b00f6015c25d890d11da465c01f80451ad233ac055810c808b4a9c4c7908701a609bc966403f9a42338c0558ccc806b008c0398007028604f401780190dbe00346878cc501e233746c88cf50ba60462015c0650362363a011c00d003e00649d98083050a003a00fc00d003e006e14293b2801b004400c8d3b001a006c0968022803700ac0068143000e006c05180c68057003400880190036518c041801f050a026c6d5802b00d209fc6468ca300be152464f847b07e616fc022400d8036008c006803500a2028c0958006806b00340908022801b008c00d8019001a014404680a300e6001c09e80350012108407c8cc301ce041494e40358032006c6b48ceb19a6041438781ec801b008c8d98019005e04dc098808f012a1084699800d011232e2006c023236604dc09880950842004400c801b28c611ec01f80cd0976243447680610022006400d946308f612ec48688ed01ee4a4c0068035199900fe01191b3026e04c404a8421005e0a1400880190036518c23d83f30966059c984944b02da513c01f80eb04f60bc41d383b5236a06842da85eb09760394489890b126e23dc20b841509f216cc29d93070dc234cc41c8d28812b006c00c8d6919d6353c68d8cd3013e150c01a82c109b2029425c80c101c1008e00c801b0046020e0288199160a116426440238032062c00f401b8036006406f401b8036008c0a180832956001a041c0230272006a011c0191a66020c0118019011e32d41428011095e012c4c7814f216a24d420f841d09f234d40d992408107020ca5580228107006c3928023093600640479399026201fe6608163195901860588cd8804701cc011870f0d51008e011801b000e04f4017807300321adc322812b00f6018406580e680c34b8c005812b002212bc4c784c701e5008e039801b25c6008c0058007025604f4017849300c2006435b864500fe039c08980cb0a8602b4683407f895603440088539131e0bcc38784510e2a179c9bf85a3019101ee6848ccb1eb206fc94e40578bb206fc6c14021a8b6041c81e401b831a003a00cc0a10031003e0178073003201ec00781c700ae2c14008801b1952328c23d92a70e22098c2bb80bd0e1e042a00dcb05002211ec04c81c302364a9c13187111a2602f4387801a801f00bc039801900f600c4010800f038e015e4c881ae801f2c1400890870e1e003a027cd111eb24dbc6874021805e006403d804f006201ec00c8073000e00bc010807f00ae527c582407f994226446c84057960a263c0e3814f1322343c6c4800319e90086010804f886a534404c8d0680430044255804f160a)) (q (ReplayFast.packedGroup 6 0x1a02cc00f0119014e0078006806f129401b4043801e004400340418d4a033a01bc53d09060fcc35292e102f5009e26c916312620552011c43d0045001e04680038136009c0518053000600dc0208121000e02ba020c0a3004e014c01b8003008205e4003c0ed020613bc003844b05622b3a020c0a3004e014c01b8003015e0ac402c4037800604c4002c09900120222001c03702f2000c08180ed09de001c02187130081000e09e8147024e00dc4c7814f000a173c001805d0041000e07a80bd220a000a01bc98f029e00dc030810300da037426a80ef00d2527c27785f101f616dc56e406981ba3d64034819101d501864c7814f00960014090930900c201d407080ad01ee03e42db893280eb053405987cb0fba0082030c0f5017a44149734037826200d2002d2e3006e13bc003800508960ac4030810300d203b45674061a5c600dc0908059826e0162002d2e3006e001c277800502f203b408180410e1a010a002c24d25c600dc8d9806112e600140364061931e053c971803700c2038405680f700ea31c2030d2e3049a00dc8d98085000b040c06e806101d6120c0024085a5c600dc09b807500b301640a3408385a604ca029c0270146006c050805300f101f603c80a080f703ec0698459010501e6048803480eb1c3c06c405380a601ce0a4801a80a702243878021014252ec47588f111ee46648d38097012a1c9410180988087014c2fc8adc804f009ca58404181b211445674007800e010201fc035005f0274050402d8242006a015c001004100a603180d6804f009c09b8188804f028c013814702e2000401580d5003a043407a812111aa12243e580c712ba258c02f85432332475c2b5801f0b6e1c940794027804e05c401440278112028c0b8805700ea051c013802f020e01cc03c8121026207fc2188043016a00b4071402780ea009c0508147056200fc09080598042039c26080c2804f01d40988141009e01ec01381ff003a010c21894bb09a623ac47a88f704ea047ca2a8059025214740da4075813601f400d84af0096048439289350186025c4c7841d01ce12942db814f112d00fe0a380df003a01d401f407d8262006a00cc4850032100a037c99101a100962ea836c803324c4975400f8146003c008811700fa01bc098802500de01f400c806f026e01f2012c0a1010e0284037807d026204e409b8147004a1f2c042810d02a2036c2608121014d021609c870909de114406c870b0ffa2d740038020804b009408340198272026c0a380570042006407340818f8e1f2c07f4065aa0603c430c806480df01bc6d5801b029201f6080803480d301b407584ef01ba040c084405d973a0282007c00f0111014e2ed85cf01fd010626a80e8800b03bc0028aca807f0b04029400f81420214007803480734e5404d400fa9ee003a014d1b30035003e0508029001e006c09b813102420084a5d804111e2220401c402982f253dc01f400f80d205e4033803f0042134c0078121026e05340a3805d022a046488285b70052067a02ec4830952017435287cb02e901a603e806902b501f6037807d1b562c541f9817900de003c040904d01fa00fc0a2853d29761a9425388ea8103054c0a0407d821a052400e400f82b204dc0bc815900ce00fc010800f014252ec09888f1110200e40908041a97623c444081470906031402991b3058201f201cc96101cd003e0ac80210072021c08c80b302f20564033803f010e0fcc254805d11aa022c4ae89630a86241c8cc80ad0dd2049c40180e1001e05dc25582b08073045c0ac813702b204c40ac8121028e01bc0bc815900ce00fc0108483095201741f986a5010252ec47588c90a8614ec47a82750052010421e86df014e03140298b9d015603bc15f85cd007208a41228059016211940fc871302d2074c2a281ef050502ce09b814681030564040813101c102060bc815900ce00fc0198081024202b2007c7cb09121354007856d0b6a14ec2a185af02c202b203ec05112c202e2034c28500fa01a2055c4d30156014405c80330101003e244800e80a710f402940ab847606aa052c54302ad0136179804c81171224a5b40818d4a134c24183f3095201742a180ab014a02044648885125a02ca040c489011501a6040806882b7021c0a04159a9ee006a0aac56f08aa15a20a9c119059e03da0a4c117059e0082076c14901da0382080c085014100fe01f809a804b040407180ef004a08a40908479005602d49ab800729b90546085843d0219001e003818081db001c076414d800e3e4a0a5c00729dd052600394c0828f001c82a4145800e39420a0c007193904ce0038dde8253001c6e44123800e3d1a08ec00718fd046e003914c8233001c6be4117800e41fa08ac007228d044e003914e8223001c7fa410f800e3d22086c0072139042e00390b6820f001c85c4105800e4502080c007226103fe003914281fb001c72640fb800e3fc207cc0071af103de0038d5681eb001c87d40f3800e43da078c00721f103ae0038fde81d3001c79b40e7800e3c5a072c0071e95038e0038f4481c3001c66a40df800e36ea06ec0071e05036e0038f2881ab001c87e40d3800e4522068c0071f9d03360038f948197001c61840c7800e3e22062c0071ded030e0038f708183001c74140bd800e3e5a05dc0071f3102e60038f66816b) (q (ReplayFast.packedGroup 5 0x45c001805700b2000c00d8139003a002404c898f029e04c401140098036002c00e80c3012e0024044870b0e12023c04a8619027204dc04d81470b7601c2004c00b012e00740618549014219fc04a8713011e02dc0514003803e006c9ca809b00b200940138003027a008400e801901523d64004800e80330164114846508d60064001813d00424e54050802b005a02bc01780a5005100b602c870b133a01540a7893301cd006602c87850f06006413986fe80570164114846500c205b409e8021009a09140188215061651f4164860d21c62614057801700530394004807e804f0094010801d014200e401380bd0222150c97a80a2804f051c01080a1006a00cc051402580b208a4232804d048a4e54018801d001604dc098814701964bec08b809b0186017c04b80e7004200dc04440238186015c073802124ee026a001c05927624e54001401f800e006a00ec0230242010c014801d005602840968021024e009c088811b02260414087843f003e0092013c12702420084014802b025a051c0168617004d00b600e8094804f020404d808f006a039c2ea8026805304ac0168029010500b6016802980b2010417e804101420244008806700520082020c12f00a5007600e870f024201ca00ec041025a1c3c00e80208033006402c40418e12014a015c02b0e16014a015c12d0047008c02c815f133a04940014029850a04cc03781108047028403c801a80330064004811c803f1f243e2905c803b0284041899127c9005626b80228027018c02c400b80b21c94015805300264484005802b096605b48c3805c802700ac02d8052801700c400584b30056014c2a581690056059c259941500d1002e2f58167096600ac029928d102204e42a5806d001611bc031872507c604ec092816d271e142c8d0814715ce2f1c3a284e70d6a097c064858300d5002e018800b00da1c948d081670bd611bc259938e801701b40b385eb08de00ac25993090026002c00a804b0092011c029850b0a96139c09c928d0e9205a440183e100520074000944b042a4c44193829f03a5007601580f7003e03d406a801d0082024c0788713021901b62f58167260200ac029406984f6512a015c01125fe00aa030c16f28d1017640d816f00b900be03d85bd015d001e0178011000d00be0178035002204e4029402f81ce05e401080a10022028c21e8059005e027c971800b09ae018495d845f029e263c977807a80c3030c021c12d008501761da8e3e8067173c5ce4019a10e01da007c00f018a02ec01984d9002202f400080a100ba02a421380190e1602c202ec00f00224ec4000400f801e0302003c00f027e) (ReplayFast.packedGroup 4 0x60284003801b0126004c000801100a6004c0008007000a005c00680a10016002400a800e801702840098001000e001404881250015005e00c8017000a001c0014017802e00fa00cc07d002f04d4029801100070084000c05900060002009c0030219003e001810a801b000c06d400b80060342004c003014d001602780038006002c0044003801e1c3c0108451001e0044029848f001a001402c84510006121c009800f0022028c03380a1007a10cc00b801501ca01440918b9900fd005e0018487001e004400e80a10176033405c8b990151004e04b800f0022014c24780a300060074050801908a2036400b8013018e03142438d9911d623dc43e800d0151004e05180030142008400a80e6801b016400984af26fe2fec953898f038a003200cc70f001d005e04a80590076003c008866908a210cc002c005001e004409a8052800b016400780110009003e001811713220082004c07d0007007c001801b0012045c00780570042005c09e814701361f2c00e80c30a86052c0d44017803a008430e80350186026c00b80e6801f015c00e80c30286051c09f81170142003c01a80e7011202fc35288830b5a0114010400f8286051c08b813f0e161c240478065006a07ec0734009803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34226 : (runProg 6 (evenMask 217) (s34226,get4 s34226 0) p34226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h68 h78 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3210,Z7476,(R u1 Z4 1)⟩,⟨Z1002,Z4288,Z1002,Z1002⟩,⟨Z1733,(R (R Z6298 u21 21) u85 85),Z1733,Z1733⟩,⟨(R u57 Z2499 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u8 Z356 8),Z3417,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u8 Z356 8)⟩,⟨Z1199,Z4564,Z1199,Z1199⟩,⟨(R u37 Z1909 37),(R Z6636 u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2673 u56 56),Z7057,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z612 u68 68),Z3661,(R (R Z7748 u98 98) u108 108),(R Z612 u68 68)⟩,⟨(R u91 Z1388 91),Z5380,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2194,(R (R Z6783 u68 68) u98 98),Z2194,Z2194⟩,⟨(R u120 Z2886 120),(R Z7192 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u8 Z786 8),Z3859,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1541,Z5799,Z1541,Z1541⟩,⟨(R u78 Z2374 78),(R (R Z6862 u68 68) u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7335 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,(R Z7505 u108 108),(R u65 Z34 65)⟩,⟨Z1037,Z4352,Z1037,Z1037⟩,⟨Z1819,Z6394,Z1819,Z1819⟩,⟨Z2563,Z6976,Z2563,Z2563⟩⟩,⟨⟨(R u8 Z372 8),Z3495,(R Z7646 u98 98),(R u8 Z372 8)⟩,⟨Z1232,Z4624,Z1232,Z1232⟩,⟨(R u37 Z1970 37),(R Z6725 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2697,Z7091,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z699 78),Z3718,Z7782,(R u78 Z699 78)⟩,⟨(R u27 Z1404 27),Z5467,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2232,(R Z6800 u68 68),Z2232,Z2232⟩,⟨(R u57 Z2915 57),(R (R Z7224 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z828 u72 72),Z3883,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1571 27),(R Z5982 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2418,Z6887,Z2418,Z2418⟩,⟨Z3105,(R (R Z7398 u21 21) u85 85),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3294,(R (R Z7567 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1121,Z4424,Z1121,Z1121⟩,⟨Z1835,Z6460,Z1835,Z1835⟩,⟨(R Z2593 u98 98),Z7005,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u78 Z498 78),Z3570,(R Z7667 u108 108),(R u78 Z498 78)⟩,⟨Z1324,Z4704,Z1324,Z1324⟩,⟨(R u121 Z2093 121),(R (R Z6741 u68 68) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2775 u56 56),Z7115,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u78 Z716 78),Z3760,(R Z7805 u104 104),(R u78 Z716 78)⟩,⟨(R Z1494 u85 85),Z5616,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2284 37),(R Z6820 u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2940 121),Z7259,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z909,Z4084,Z909,Z909⟩,⟨Z1625,Z6046,Z1625,Z1625⟩,⟨Z2441,Z6916,Z2441,Z2441⟩,⟨Z3160,(R (R Z7417 u21 21) u85 85),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3323,(R (R (R Z7588 u21 21) u85 85) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1147,Z4492,Z1147,Z1147⟩,⟨(R u37 Z1885 37),(R (R Z6537 u98 98) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2642,Z7022,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z555 91),Z3616,Z7703,(R u91 Z555 91)⟩,⟨(R u27 Z1364 27),Z5029,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2140,(R Z6763 u68 68),Z2140,Z2140⟩,⟨Z2817,(R (R Z7145 u104 104) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z754,Z3813,Z754,Z754⟩,⟨(R Z1521 u14 14),Z5761,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2332,(R (R Z6845 u68 68) u98 98),Z2332,Z2332⟩,⟨(R u57 Z2956 57),Z7306,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4220,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z6098,Z1651,Z1651⟩,⟨Z2458,(R Z6939 u108 108),Z2458,Z2458⟩,⟨Z3194,(R (R Z7446 u98 98) u108 108),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3233,Z7487,(R u1 Z18 1)⟩,⟨Z1010,Z4308,Z1010,Z1010⟩,⟨Z1737,(R Z6320 u104 104),Z1737,Z1737⟩,⟨(R u121 Z2532 121),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u8 Z360 8),Z3433,(R (R Z7618 u21 21) u85 85),(R u8 Z360 8)⟩,⟨Z1203,Z4584,Z1203,Z1203⟩,⟨(R u37 Z1913 37),(R Z6713 u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2678 120),(R (R Z7069 u21 21) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3670,(R Z7755 u98 98),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1392 91),Z5406,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2219 u108 108),(R Z6787 u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u120 Z2892 120),Z7203,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z796,Z3863,Z796,Z796⟩,⟨(R u78 Z1545 78),Z5854,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2385,(R (R Z6866 u68 68) u108 108),Z2385,Z2385⟩,⟨Z3052,(R (R Z7354 u98 98) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3268,(R Z7512 u98 98),(R u1 Z39 1)⟩,⟨(R Z1041 u68 68),Z4372,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1823,(R (R (R Z6410 u21 21) u85 85) u98 98),Z1823,Z1823⟩,⟨Z2567,Z6980,Z2567,Z2567⟩⟩,⟨⟨(R u65 Z437 65),Z3512,(R Z7650 u98 98),(R u65 Z437 65)⟩,⟨(R u120 Z1240 120),Z4644,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z1974 37),(R Z6729 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2714 37),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u78 Z704 78),Z3724,Z7788,(R u78 Z704 78)⟩,⟨(R u91 Z1424 91),Z5506,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2236,(R (R (R Z6807 u21 21) u68 68) u85 85),Z2236,Z2236⟩,⟨(R u57 Z2924 57),(R Z7230 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z866 65),Z3910,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R Z5993 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,Z6892,Z2429,Z2429⟩,⟨(R u57 Z3117 57),(R Z7403 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3299 120),(R (R (R Z7571 u21 21) u85 85) u108 108),(R u65 Z126 65)⟩,⟨Z1135,Z4440,Z1135,Z1135⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6493 u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2600,(R (R Z7009 u104 104) u108 108),Z2600,Z2600⟩⟩,⟨⟨Z505,Z3577,Z7673,Z505⟩,⟨Z1344,Z4732,Z1344,Z1344⟩,⟨Z2112,(R Z6748 u68 68),Z2112,Z2112⟩,⟨(R Z2779 u56 56),Z7124,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u78 Z721 78),Z3776,(R Z7810 u104 104),(R u78 Z721 78)⟩,⟨(R Z1499 u85 85),Z5661,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2291 37),(R Z6826 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),(R Z7269 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z922,Z4100,Z922,Z922⟩,⟨Z1629,Z6054,Z1629,Z1629⟩,⟨Z2445,(R Z6924 u104 104),Z2445,Z2445⟩,⟨Z3174,(R (R Z7421 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3339,(R (R (R Z7593 u21 21) u85 85) u98 98),(R Z272 u14 14)⟩,⟨(R Z1169 u21 21),Z4512,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1891 101),(R Z6556 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2647,Z7027,Z2647,Z2647⟩⟩,⟨⟨Z576,Z3620,(R (R Z7734 u98 98) u108 108),Z576⟩,⟨(R u27 Z1372 27),Z5056,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2150,(R (R Z6769 u68 68) u98 98),Z2150,Z2150⟩,⟨(R Z2830 u56 56),(R Z7153 u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z760,Z3818,Z760,Z760⟩,⟨Z1528,Z5771,Z1528,Z1528⟩,⟨(R Z2352 u14 14),(R Z6850 u68 68),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u121 Z2976 121),(R Z7313 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4236,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,Z6121,Z1655,Z1655⟩,⟨Z2465,Z6944,Z2465,Z2465⟩,⟨Z3198,Z7455,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3240,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u65 Z23 65)⟩,⟨Z1014,Z4324,Z1014,Z1014⟩,⟨Z1775,Z6358,Z1775,Z1775⟩,⟨Z2544,(R (R Z6967 u21 21) u85 85),Z2544,Z2544⟩⟩,⟨⟨(R u8 Z364 8),Z3439,(R (R Z7624 u21 21) u85 85),(R u8 Z364 8)⟩,⟨(R u8 Z1209 8),Z4588,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1940 101),(R Z6717 u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2684 120),(R Z7075 u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z634,Z3692,(R Z7771 u104 104),Z634⟩,⟨(R u27 Z1396 27),Z5441,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2224,(R Z6791 u68 68),Z2224,Z2224⟩,⟨(R u120 Z2900 120),(R (R Z7215 u21 21) u85 85),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u78 Z807 78),Z3873,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u27 Z1554 27),(R Z5958 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2394,(R Z6871 u68 68),Z2394,Z2394⟩,⟨Z3075,(R Z7371 u104 104),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3276,(R (R Z7524 u98 98) u108 108),(R u1 Z43 1)⟩,⟨Z1108,Z4388,Z1108,Z1108⟩,⟨Z1827,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1827,Z1827⟩,⟨Z2580,(R (R Z6993 u98 98) u104 104),Z2580,Z2580⟩⟩,⟨⟨(R Z480 u14 14),Z3536,Z7656,(R Z480 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4664,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1998 101),(R Z6733 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2738 101),(R (R Z7104 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u78 Z708 78),Z3746,(R (R Z7797 u104 104) u108 108),(R u78 Z708 78)⟩,⟨(R u91 Z1428 91),Z5545,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2240,(R (R (R (R Z6811 u21 21) u68 68) u85 85) u108 108),Z2240,Z2240⟩,⟨(R u121 Z2930 121),Z7236,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z892,Z4056,Z892,Z892⟩,⟨(R u91 Z1592 91),(R (R Z6000 u68 68) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,Z6899,Z2433,Z2433⟩,⟨(R u121 Z3137 121),Z7408,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3303,(R (R (R Z7578 u21 21) u85 85) u98 98),(R u8 Z158 8)⟩,⟨Z1139,Z4460,Z1139,Z1139⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z6500,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2616,(R Z7013 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u27 Z522 27),Z3591,(R Z7691 u98 98),(R u27 Z522 27)⟩,⟨Z1351,Z5013,Z1351,Z1351⟩,⟨Z2126,(R Z6752 u68 68),Z2126,Z2126⟩,⟨(R u120 Z2792 120),(R Z7131 u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z725,Z3784,(R Z7818 u108 108),Z725⟩,⟨Z1504,Z5710,Z1504,Z1504⟩,⟨(R u101 Z2311 101),(R Z6833 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2948 57),(R Z7275 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z929,Z4120,Z929,Z929⟩,⟨Z1635,Z6066,Z1635,Z1635⟩,⟨Z2449,Z6930,Z2449,Z2449⟩,⟨Z3182,(R Z7427 u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3372,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u8 Z308 8)⟩,⟨Z1182,Z4528,Z1182,Z1182⟩,⟨(R u101 Z1898 101),Z6578,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2655,Z7031,Z2655,Z2655⟩⟩,⟨⟨Z583,Z3637,(R Z7740 u98 98),Z583⟩,⟨(R u91 Z1379 91),Z5317,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2166 u108 108),(R Z6773 u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 Z2838 120),(R (R Z7175 u21 21) u85 85),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z772,Z3824,Z772,Z772⟩,⟨Z1533,Z5776,Z1533,Z1533⟩,⟨Z2358,(R Z6854 u68 68),Z2358,Z2358⟩,⟨(R u121 Z2980 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4256,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨(R (R Z2483 u104 104) u108 108),Z6948,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3202,(R Z7463 u104 104),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3258,Z7501,(R u65 Z30 65)⟩,⟨Z1026,Z4336,Z1026,Z1026⟩,⟨Z1813,Z6366,Z1813,Z1813⟩,⟨Z2554,Z6971,Z2554,Z2554⟩⟩,⟨⟨(R u8 Z368 8),Z3460,Z7640,(R u8 Z368 8)⟩,⟨(R u8 Z1218 8),Z4604,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1960 37),(R (R Z6721 u68 68) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2690 120),Z7083,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u78 Z647 78),Z3712,(R Z7775 u104 104),(R u78 Z647 78)⟩,⟨(R u27 Z1400 27),Z5461,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2228,(R (R Z6796 u68 68) u98 98),Z2228,Z2228⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R (R Z7220 u21 21) u85 85) u108 108),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u78 Z815 78),Z3879,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u27 Z1564 27),(R Z5974 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,(R Z6876 u68 68),Z2406,Z2406⟩,⟨Z3100,(R Z7375 u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3288 u56 56),(R Z7541 u104 104),(R u65 Z67 65)⟩,⟨Z1112,Z4404,Z1112,Z1112⟩,⟨Z1831,(R (R Z6442 u21 21) u85 85),Z1831,Z1831⟩,⟨Z2589,(R Z7001 u104 104),Z2589,Z2589⟩⟩,⟨⟨Z489,Z3564,(R Z7661 u104 104),Z489⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4684,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u8 Z2029 8),(R Z6737 u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2758,(R Z7110 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u78 Z712 78),Z3752,(R (R Z7801 u104 104) u108 108),(R u78 Z712 78)⟩,⟨Z1450,Z5596,Z1450,Z1450⟩,⟨Z2245,(R (R (R Z6815 u21 21) u68 68) u85 85),Z2245,Z2245⟩,⟨(R u121 Z2934 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z898,Z4072,Z898,Z898⟩,⟨Z1606,(R Z6026 u68 68),Z1606,Z1606⟩,⟨Z2437,Z6908,Z2437,Z2437⟩,⟨(R u121 Z3144 121),(R (R (R Z7413 u21 21) u85 85) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z165,(R u120 Z3308 120),(R (R Z7582 u21 21) u85 85),Z165⟩,⟨(R Z1143 u85 85),Z4476,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1877 37),Z6518,(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z2632,(R Z7018 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z546 91),Z3604,(R Z7697 u104 104),(R u91 Z546 91)⟩,⟨Z1356,Z5020,Z1356,Z1356⟩,⟨Z2135,(R Z6758 u68 68),Z2135,Z2135⟩,⟨Z2797,(R Z7137 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z739,Z3792,(R Z7826 u108 108),Z739⟩,⟨Z1511,Z5736,Z1511,Z1511⟩,⟨(R u101 Z2320 101),(R (R (R Z6841 u68 68) u98 98) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2952 57),(R (R Z7294 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z933,Z4204,Z933,Z933⟩,⟨Z1644,(R Z6076 u108 108),Z1644,Z1644⟩,⟨Z2453,Z6935,Z2453,Z2453⟩,⟨Z3187,(R Z7434 u98 98),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3380,(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z350 u72 72)⟩,⟨(R Z1195 u85 85),Z4548,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1905,(R Z6614 u104 104),Z1905,Z1905⟩,⟨Z2662,Z7041,Z2662,Z2662⟩⟩,⟨⟨Z590,Z3644,(R (R Z7744 u98 98) u104 104),Z590⟩,⟨(R u91 Z1383 91),Z5367,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,(R Z6778 u68 68),Z2170,Z2170⟩,⟨(R u120 Z2842 120),Z7188,(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z777,Z3837,Z777,Z777⟩,⟨Z1537,Z5787,Z1537,Z1537⟩,⟨Z2367,(R (R Z6858 u68 68) u104 104),Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7329 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z989,Z4272,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6208 u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6952 u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3206,(R Z7469 u108 108),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z7478,(R u1 Z5 1)⟩,⟨Z1003,Z4292,Z1003,Z1003⟩,⟨Z1734,(R (R Z6300 u21 21) u85 85),Z1734,Z1734⟩,⟨(R u121 Z2516 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z357 8),Z3418,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u8 Z357 8)⟩,⟨(R Z1200 u85 85),Z4568,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1910 37),(R Z6644 u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2674 120),(R Z7060 u104 104),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3663,(R (R Z7750 u98 98) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1389 91),Z5381,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2195,(R Z6784 u68 68),Z2195,Z2195⟩,⟨(R u120 Z2887 120),(R Z7194 u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z787,Z3860,Z787,Z787⟩,⟨(R u78 Z1542 78),Z5805,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u78 Z2375 78),(R (R Z6863 u68 68) u108 108),(R u78 Z2375 78),(R u78 Z2375 78)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7338,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3264,Z7506,Z35⟩,⟨(R Z1038 u68 68),Z4360,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1820,Z6398,Z1820,Z1820⟩,⟨Z2564,Z6977,Z2564,Z2564⟩⟩,⟨⟨(R u8 Z373 8),Z3508,(R Z7647 u98 98),(R u8 Z373 8)⟩,⟨(R u120 Z1234 120),Z4628,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1971 37),(R Z6726 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2700,Z7092,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z700 78),Z3719,Z7784,(R u78 Z700 78)⟩,⟨(R u91 Z1421 91),Z5468,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2233,(R Z6801 u68 68),Z2233,Z2233⟩,⟨(R u57 Z2916 57),(R (R Z7225 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z833 1),Z3885,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1572 27),(R Z5984 u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2421,(R (R Z6888 u21 21) u85 85),Z2421,Z2421⟩,⟨(R u57 Z3106 57),Z7399,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u120 Z3295 120),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u1 Z92 1)⟩,⟨Z1132,Z4428,Z1132,Z1132⟩,⟨Z1836,(R Z6462 u104 104),Z1836,Z1836⟩,⟨Z2594,Z7006,Z2594,Z2594⟩⟩,⟨⟨Z500,Z3572,(R Z7668 u108 108),Z500⟩,⟨Z1329,Z4708,Z1329,Z1329⟩,⟨(R u121 Z2100 121),(R Z6742 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2776 u56 56),Z7116,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u78 Z717 78),Z3762,(R Z7807 u104 104),(R u78 Z717 78)⟩,⟨(R Z1495 u85 85),Z5636,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2285 37),(R (R Z6821 u68 68) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2941 121),(R (R Z7265 u104 104) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z914,Z4088,Z914,Z914⟩,⟨Z1626,Z6048,Z1626,Z1626⟩,⟨Z2442,(R (R Z6919 u21 21) u85 85),Z2442,Z2442⟩,⟨Z3169,(R (R Z7418 u21 21) u85 85),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3326,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z4496,Z1148,Z1148⟩,⟨(R u37 Z1888 37),(R (R Z6538 u98 98) u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2644,Z7023,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z557 91),Z3617,Z7704,(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),Z5033,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2141,(R Z6765 u68 68),Z2141,Z2141⟩,⟨Z2824,(R Z7146 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z755,Z3814,Z755,Z755⟩,⟨(R Z1524 u14 14),Z5765,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2341,(R (R Z6847 u68 68) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2973 121),Z7308,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4224,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z6114,Z1652,Z1652⟩,⟨Z2460,Z6941,Z2460,Z2460⟩,⟨Z3195,(R Z7447 u98 98),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3234,(R (R Z7489 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z1011,Z4312,Z1011,Z1011⟩,⟨Z1765,(R Z6324 u108 108),Z1765,Z1765⟩,⟨Z2537,(R (R (R Z6964 u21 21) u85 85) u108 108),Z2537,Z2537⟩⟩,⟨⟨(R u8 Z361 8),Z3434,(R (R Z7619 u21 21) u85 85),(R u8 Z361 8)⟩,⟨(R u8 Z1204 8),Z4585,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1914 37),(R Z6714 u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2679 120),Z7070,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3689,(R Z7756 u98 98),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1393 91),Z5409,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2220 u108 108),(R Z6788 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u120 Z2894 120),(R Z7205 u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u8 Z797 8),Z3864,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u78 Z1546 78),(R Z5954 u68 68),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2388,(R (R Z6867 u68 68) u108 108),Z2388,Z2388⟩,⟨Z3069,(R Z7356 u98 98),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3270,Z7519,(R u1 Z40 1)⟩,⟨Z1095,Z4376,Z1095,Z1095⟩,⟨Z1824,(R (R (R Z6412 u21 21) u85 85) u98 98),Z1824,Z1824⟩,⟨Z2568,(R Z6982 u98 98),Z2568,Z2568⟩⟩,⟨⟨Z455,Z3515,(R Z7652 u104 104),Z455⟩,⟨(R u120 Z1242 120),Z4648,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z1995 101),(R Z6730 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2729 101),(R (R (R Z7100 u21 21) u85 85) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u78 Z705 78),Z3726,Z7789,(R u78 Z705 78)⟩,⟨(R u91 Z1425 91),Z5507,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2237,(R (R (R (R Z6808 u21 21) u68 68) u85 85) u98 98),Z2237,Z2237⟩,⟨(R u57 Z2926 57),(R Z7231 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z878 u85 85),Z3918,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),(R Z5994 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R Z6893 u104 104),Z2430,Z2430⟩,⟨(R u57 Z3118 57),(R Z7404 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3300,(R (R Z7572 u21 21) u85 85),(R u65 Z127 65)⟩,⟨Z1136,Z4444,Z1136,Z1136⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z6494 u98 98),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2606,(R Z7010 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z509,Z3578,Z7683,Z509⟩,⟨Z1345,Z4957,Z1345,Z1345⟩,⟨Z2117,(R Z6749 u68 68),Z2117,Z2117⟩,⟨(R u120 Z2781 120),Z7126,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u78 Z722 78),Z3778,(R Z7811 u104 104),(R u78 Z722 78)⟩,⟨Z1500,Z5663,Z1500,Z1500⟩,⟨(R u101 Z2304 101),(R Z6827 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2945 121),(R Z7270 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z924,Z4104,Z924,Z924⟩,⟨Z1630,Z6056,Z1630,Z1630⟩,⟨Z2446,(R Z6925 u108 108),Z2446,Z2446⟩,⟨Z3178,(R (R Z7422 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3341,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u78 Z290 78)⟩,⟨(R Z1170 u21 21),Z4516,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1892 101),(R Z6564 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2649,Z7028,Z2649,Z2649⟩⟩,⟨⟨Z577,Z3632,(R Z7735 u98 98),Z577⟩,⟨(R u27 Z1374 27),Z5268,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2162,(R Z6770 u68 68),Z2162,Z2162⟩,⟨(R Z2831 u56 56),Z7159,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z765,Z3820,Z765,Z765⟩,⟨(R u78 Z1529 78),Z5772,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2353 u14 14),(R Z6851 u68 68),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u121 Z2977 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z970 91),Z4244,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,Z6122,Z1656,Z1656⟩,⟨Z2471,Z6945,Z2471,Z2471⟩,⟨Z3199,Z7458,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3245,(R (R Z7495 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1015,Z4328,Z1015,Z1015⟩,⟨Z1786,(R Z6362 u98 98),Z1786,Z1786⟩,⟨Z2548,(R (R Z6968 u21 21) u85 85),Z2548,Z2548⟩⟩,⟨⟨(R u8 Z365 8),Z3441,(R (R Z7625 u21 21) u85 85),(R u8 Z365 8)⟩,⟨Z1212,Z4592,Z1212,Z1212⟩,⟨(R u101 Z1941 101),(R (R (R Z6718 u21 21) u68 68) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2685 120),Z7078,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z640 u14 14),Z3694,(R Z7772 u104 104),(R Z640 u14 14)⟩,⟨(R u27 Z1397 27),Z5443,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2225,(R Z6792 u68 68),Z2225,Z2225⟩,⟨(R u120 Z2903 120),(R (R (R Z7217 u21 21) u85 85) u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z809,Z3874,Z809,Z809⟩,⟨(R u27 Z1558 27),(R Z5959 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,(R Z6872 u68 68),Z2401,Z2401⟩,⟨Z3076,(R Z7372 u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3277,(R Z7525 u98 98),(R u1 Z44 1)⟩,⟨Z1109,Z4392,Z1109,Z1109⟩,⟨Z1828,(R (R (R Z6424 u21 21) u85 85) u108 108),Z1828,Z1828⟩,⟨Z2582,(R (R Z6994 u98 98) u108 108),Z2582,Z2582⟩⟩,⟨⟨(R Z481 u14 14),Z3539,Z7657,(R Z481 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4668,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1999 101),(R Z6734 u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2740 101),(R (R Z7105 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u78 Z709 78),Z3747,(R (R Z7798 u104 104) u108 108),(R u78 Z709 78)⟩,⟨(R u91 Z1429 91),Z5550,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2241,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2241,Z2241⟩,⟨(R u121 Z2931 121),(R Z7238 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,⟨(R u91 Z1596 91),(R Z6010 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2434,Z6900,Z2434,Z2434⟩,⟨(R u121 Z3138 121),Z7410,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u120 Z3304 120),(R (R Z7579 u21 21) u85 85),(R u8 Z159 8)⟩,⟨Z1140,Z4464,Z1140,Z1140⟩,⟨(R u37 Z1873 37),(R Z6508 u108 108),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2618,(R Z7015 u104 104),Z2618,Z2618⟩⟩,⟨⟨(R u27 Z531 27),Z3593,(R Z7693 u98 98),(R u27 Z531 27)⟩,⟨Z1353,Z5014,Z1353,Z1353⟩,⟨Z2128,(R Z6755 u68 68),Z2128,Z2128⟩,⟨(R u120 Z2793 120),(R Z7133 u98 98),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z726,Z3786,(R Z7820 u108 108),Z726⟩,⟨Z1505,Z5711,Z1505,Z1505⟩,⟨(R u101 Z2313 101),(R Z6834 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2949 57),Z7280,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z930,Z4192,Z930,Z930⟩,⟨Z1640,Z6068,Z1640,Z1640⟩,⟨Z2450,Z6932,Z2450,Z2450⟩,⟨Z3183,Z7428,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3373,(R (R Z7599 u21 21) u85 85),(R Z347 u72 72)⟩,⟨Z1184,Z4532,Z1184,Z1184⟩,⟨(R u101 Z1899 101),Z6580,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2656,Z7032,Z2656,Z2656⟩⟩,⟨⟨Z586,Z3639,(R (R (R Z7741 u98 98) u104 104) u108 108),Z586⟩,⟨(R u91 Z1380 91),Z5330,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6774 u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 Z2839 120),Z7176,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z773,Z3830,Z773,Z773⟩,⟨(R u78 Z1534 78),Z5778,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2359 78),(R Z6855 u68 68),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z2981 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4260,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6182 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2484 u108 108),(R Z6949 u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3203,(R Z7464 u104 104),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3259,(R Z7502 u98 98),(R u65 Z31 65)⟩,⟨Z1028,Z4340,Z1028,Z1028⟩,⟨Z1814,(R Z6370 u104 104),Z1814,Z1814⟩,⟨Z2557,(R Z6972 u98 98),Z2557,Z2557⟩⟩,⟨⟨(R u8 Z369 8),Z3463,(R Z7643 u98 98),(R u8 Z369 8)⟩,⟨(R Z1223 u56 56),Z4612,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1961 37),(R Z6722 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2691 120),(R Z7085 u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z660,Z3713,(R Z7778 u108 108),Z660⟩,⟨(R u27 Z1401 27),Z5462,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2229,(R Z6797 u68 68),Z2229,Z2229⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7221 u21 21) u85 85),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u78 Z816 78),Z3880,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u27 Z1565 27),(R (R (R Z5977 u21 21) u68 68) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,(R Z6877 u68 68),Z2407,Z2407⟩,⟨(R Z3101 u108 108),(R Z7376 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3291,(R Z7542 u104 104),(R u65 Z69 65)⟩,⟨Z1113,Z4412,Z1113,Z1113⟩,⟨Z1832,(R (R Z6446 u21 21) u85 85),Z1832,Z1832⟩,⟨(R Z2590 u98 98),(R Z7002 u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u78 Z492 78),Z3566,(R Z7663 u104 104),(R u78 Z492 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4688,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2032 u56 56),(R (R Z6738 u68 68) u98 98),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2770,(R Z7111 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z713 78),Z3754,(R (R Z7802 u104 104) u108 108),(R u78 Z713 78)⟩,⟨Z1457,Z5601,Z1457,Z1457⟩,⟨Z2276,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2276,Z2276⟩,⟨(R u121 Z2935 121),(R Z7253 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z901,Z4076,Z901,Z901⟩,⟨Z1620,Z6030,Z1620,Z1620⟩,⟨Z2438,(R Z6909 u104 104),Z2438,Z2438⟩,⟨(R u121 Z3150 121),(R (R Z7414 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u120 Z3310 120),(R (R Z7583 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1144 u85 85),Z4480,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1879 37),Z6526,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2633,(R Z7019 u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u91 Z548 91),Z3613,Z7699,(R u91 Z548 91)⟩,⟨Z1357,Z5021,Z1357,Z1357⟩,⟨Z2137,(R Z6759 u68 68),Z2137,Z2137⟩,⟨Z2799,(R Z7138 u108 108),Z2799,Z2799⟩⟩,⟨⟨Z745,Z3799,(R Z7827 u108 108),Z745⟩,⟨Z1513,Z5754,Z1513,Z1513⟩,⟨(R u101 Z2322 101),(R (R Z6842 u68 68) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2953 57),Z7296,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z934,Z4208,Z934,Z934⟩,⟨Z1646,Z6082,Z1646,Z1646⟩,⟨Z2454,(R Z6936 u98 98),Z2454,Z2454⟩,⟨Z3188,Z7435,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z352,Z3412,(R (R (R Z7607 u21 21) u85 85) u104 104),Z352⟩,⟨(R Z1196 u85 85),Z4552,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1906 37),(R Z6618 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2663,Z7047,Z2663,Z2663⟩⟩,⟨⟨Z591,Z3645,(R (R Z7745 u98 98) u104 104),Z591⟩,⟨(R u91 Z1384 91),Z5376,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2175,(R Z6779 u68 68),Z2175,Z2175⟩,⟨Z2845,(R (R Z7189 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨Z783,Z3841,Z783,Z783⟩,⟨(R u78 Z1538 78),Z5788,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u78 Z2368 78),(R (R Z6859 u68 68) u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7330 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z992,Z4276,Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6242 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2490 57),Z6953,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3207,(R Z7471 u108 108),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3219,Z7482,(R u1 Z9 1)⟩,⟨Z1005,Z4296,Z1005,Z1005⟩,⟨Z1735,Z6304,Z1735,Z1735⟩,⟨(R u121 Z2525 121),(R (R (R Z6961 u21 21) u85 85) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 Z358 8),Z3420,(R (R (R Z7612 u21 21) u85 85) u108 108),(R u8 Z358 8)⟩,⟨Z1201,Z4572,Z1201,Z1201⟩,⟨(R u37 Z1911 37),Z6674,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2675,(R Z7061 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R Z614 u108 108),Z3666,(R (R Z7751 u98 98) u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1390 91),Z5403,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,(R (R Z6785 u68 68) u104 104),Z2207,Z2207⟩,⟨(R u120 Z2889 120),Z7198,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u8 Z794 8),Z3861,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u78 Z1543 78),Z5820,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2376,(R (R Z6864 u68 68) u108 108),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7341,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3265,Z7507,(R u1 Z37 1)⟩,⟨(R Z1039 u68 68),Z4364,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,(R (R Z6402 u21 21) u85 85),Z1821,Z1821⟩,⟨Z2565,Z6978,Z2565,Z2565⟩⟩,⟨⟨(R u1 Z411 1),Z3509,(R Z7648 u98 98),(R u1 Z411 1)⟩,⟨(R u120 Z1236 120),Z4632,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1972 37),(R Z6727 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2703 37),(R (R Z7095 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u78 Z701 78),Z3721,Z7785,(R u78 Z701 78)⟩,⟨(R u91 Z1422 91),Z5470,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2234,(R Z6805 u68 68),Z2234,Z2234⟩,⟨(R u57 Z2917 57),(R Z7228 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z840 1),Z3886,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1580 91),(R Z5986 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2426,Z6889,Z2426,Z2426⟩,⟨(R u57 Z3110 57),Z7400,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3297,(R (R Z7569 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1133,Z4432,Z1133,Z1133⟩,⟨Z1837,(R Z6464 u104 104),Z1837,Z1837⟩,⟨Z2595,Z7007,Z2595,Z2595⟩⟩,⟨⟨Z501,Z3574,(R Z7670 u108 108),Z501⟩,⟨Z1330,Z4724,Z1330,Z1330⟩,⟨(R u121 Z2102 121),(R Z6745 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2777 u56 56),(R Z7118 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u78 Z718 78),Z3763,(R Z7808 u104 104),(R u78 Z718 78)⟩,⟨Z1496,Z5641,Z1496,Z1496⟩,⟨(R u37 Z2287 37),(R Z6823 u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2942 121),(R Z7266 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z918,Z4092,Z918,Z918⟩,⟨Z1627,(R (R Z6050 u21 21) u85 85),Z1627,Z1627⟩,⟨Z2443,Z6920,Z2443,Z2443⟩,⟨Z3172,(R (R Z7419 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3327,(R (R (R (R Z7590 u21 21) u85 85) u98 98) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1155,Z4504,Z1155,Z1155⟩,⟨(R u101 Z1889 101),(R (R Z6544 u98 98) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2645,Z7024,Z2645,Z2645⟩⟩,⟨⟨Z565,Z3618,(R Z7712 u108 108),Z565⟩,⟨(R u27 Z1367 27),Z5039,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2142,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2142,Z2142⟩,⟨(R Z2827 u56 56),(R Z7148 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z758,Z3816,Z758,Z758⟩,⟨(R Z1526 u14 14),Z5767,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2350,(R (R Z6848 u68 68) u104 104),Z2350,Z2350⟩,⟨(R u121 Z2974 121),(R Z7310 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4228,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z6116,Z1653,Z1653⟩,⟨Z2461,Z6942,Z2461,Z2461⟩,⟨Z3196,(R Z7449 u98 98),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3236,(R (R Z7490 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1012,Z4316,Z1012,Z1012⟩,⟨Z1771,Z6332,Z1771,Z1771⟩,⟨Z2541,(R (R Z6965 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R u8 Z362 8),Z3436,(R (R Z7620 u21 21) u85 85),(R u8 Z362 8)⟩,⟨Z1206,Z4586,Z1206,Z1206⟩,⟨(R u37 Z1915 37),(R Z6715 u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2680 120),Z7071,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z618,Z3690,(R Z7759 u98 98),Z618⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨(R Z2221 u108 108),(R Z6789 u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u120 Z2896 120),(R Z7207 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z804 78),Z3866,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1548,(R Z5956 u68 68),Z1548,Z1548⟩,⟨Z2389,(R (R Z6868 u68 68) u108 108),Z2389,Z2389⟩,⟨Z3073,(R Z7362 u104 104),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3271,(R Z7522 u98 98),(R u1 Z41 1)⟩,⟨Z1106,Z4380,Z1106,Z1106⟩,⟨Z1825,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1825,Z1825⟩,⟨Z2574,Z6983,Z2574,Z2574⟩⟩,⟨⟨Z459,Z3530,(R Z7653 u108 108),Z459⟩,⟨(R u120 Z1245 120),Z4652,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z1996 101),(R Z6731 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2732 101),(R (R Z7101 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u78 Z706 78),Z3742,Z7794,(R u78 Z706 78)⟩,⟨(R u91 Z1426 91),Z5508,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2238,(R (R (R Z6809 u21 21) u68 68) u85 85),Z2238,Z2238⟩,⟨(R u57 Z2928 57),Z7232,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z883,Z3930,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z5996 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,⟨(R u121 Z3132 121),Z7405,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u120 Z3301 120),(R (R Z7575 u21 21) u85 85),(R u65 Z129 65)⟩,⟨Z1137,Z4448,Z1137,Z1137⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z6495 u98 98),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2613,(R Z7011 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z512,Z3579,(R Z7688 u98 98),Z512⟩,⟨Z1347,Z4988,Z1347,Z1347⟩,⟨Z2118,(R Z6750 u68 68),Z2118,Z2118⟩,⟨(R u120 Z2790 120),(R Z7128 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u78 Z723 78),Z3780,(R Z7812 u104 104),(R u78 Z723 78)⟩,⟨Z1501,Z5671,Z1501,Z1501⟩,⟨(R u101 Z2307 101),(R (R Z6829 u68 68) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2946,(R Z7271 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z926,Z4112,Z926,Z926⟩,⟨Z1631,Z6058,Z1631,Z1631⟩,⟨Z2447,Z6928,Z2447,Z2447⟩,⟨Z3180,(R Z7424 u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3352,(R (R (R Z7595 u21 21) u85 85) u98 98),(R Z296 u72 72)⟩,⟨Z1173,Z4520,Z1173,Z1173⟩,⟨(R u101 Z1894 101),(R Z6570 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2650,Z7029,Z2650,Z2650⟩⟩,⟨⟨Z578,Z3633,(R Z7737 u98 98),Z578⟩,⟨(R u27 Z1377 27),Z5276,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6771 u68 68) u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2836 120),Z7162,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z768,Z3822,Z768,Z768⟩,⟨Z1531,Z5773,Z1531,Z1531⟩,⟨(R Z2354 u14 14),(R Z6852 u68 68),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u121 Z2978 121),(R (R (R Z7322 u21 21) u85 85) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4248,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,(R Z6130 u98 98),Z1657,Z1657⟩,⟨Z2477,(R (R Z6946 u21 21) u85 85),Z2477,Z2477⟩,⟨Z3200,(R (R Z7461 u104 104) u108 108),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,(R (R Z7497 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1016,Z4330,Z1016,Z1016⟩,⟨Z1787,(R Z6364 u98 98),Z1787,Z1787⟩,⟨Z2551,(R (R Z6969 u21 21) u85 85),Z2551,Z2551⟩⟩,⟨⟨(R u8 Z366 8),Z3446,(R (R Z7631 u21 21) u85 85),(R u8 Z366 8)⟩,⟨(R u8 Z1213 8),Z4596,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1958,(R Z6719 u68 68),Z1958,Z1958⟩,⟨(R u120 Z2686 120),Z7079,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z643 u14 14),Z3707,(R Z7773 u104 104),(R Z643 u14 14)⟩,⟨(R u27 Z1398 27),Z5452,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2226,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2226,Z2226⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7218 u21 21) u85 85),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z810,Z3875,Z810,Z810⟩,⟨(R u27 Z1559 27),(R Z5962 u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,(R Z6873 u68 68),Z2403,Z2403⟩,⟨Z3077,(R Z7373 u104 104),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3280,(R Z7528 u98 98),(R u1 Z45 1)⟩,⟨Z1110,Z4396,Z1110,Z1110⟩,⟨Z1829,(R (R Z6426 u21 21) u85 85),Z1829,Z1829⟩,⟨Z2585,(R Z6995 u98 98),Z2585,Z2585⟩⟩,⟨⟨(R Z484 u14 14),Z3546,Z7659,(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4672,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2000 101),(R (R (R Z6735 u21 21) u68 68) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2748 u85 85),(R Z7108 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u78 Z710 78),Z3749,(R (R Z7799 u104 104) u108 108),(R u78 Z710 78)⟩,⟨(R u91 Z1430 91),Z5587,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2242,(R (R (R Z6813 u21 21) u68 68) u85 85),Z2242,Z2242⟩,⟨(R u121 Z2932 121),(R Z7248 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z896,Z4064,Z896,Z896⟩,⟨(R u91 Z1597 91),(R Z6014 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,Z6902,Z2435,Z2435⟩,⟨(R u121 Z3142 121),(R (R Z7411 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R u120 Z3305 120),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u8 Z160 8)⟩,⟨Z1141,Z4468,Z1141,Z1141⟩,⟨(R u37 Z1875 37),Z6510,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2619,(R Z7016 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z541 91),Z3602,(R Z7695 u98 98),(R u91 Z541 91)⟩,⟨Z1354,Z5016,Z1354,Z1354⟩,⟨Z2130,(R (R Z6756 u68 68) u104 104),Z2130,Z2130⟩,⟨(R u120 Z2794 120),(R Z7134 u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z728,Z3787,(R Z7822 u108 108),Z728⟩,⟨Z1507,Z5715,Z1507,Z1507⟩,⟨(R u101 Z2316 101),(R (R Z6839 u68 68) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2950 57),Z7290,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z931,Z4196,Z931,Z931⟩,⟨Z1642,(R Z6070 u104 104),Z1642,Z1642⟩,⟨Z2451,(R (R Z6933 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3184,Z7430,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3375,(R (R Z7602 u21 21) u85 85),(R Z348 u72 72)⟩,⟨Z1193,Z4536,Z1193,Z1193⟩,⟨(R u101 Z1903 101),Z6590,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2657,Z7034,Z2657,Z2657⟩⟩,⟨⟨Z587,Z3641,(R (R Z7742 u98 98) u104 104),Z587⟩,⟨(R u91 Z1381 91),Z5342,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2168 u98 98),(R Z6776 u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2840 120),Z7177,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z774,Z3833,Z774,Z774⟩,⟨Z1535,Z5780,Z1535,Z1535⟩,⟨(R u78 Z2365 78),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z2982 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4264,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6188,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2485 u104 104),Z6950,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3204,(R Z7465 u104 104),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3260,Z7503,(R u65 Z32 65)⟩,⟨Z1030,Z4344,Z1030,Z1030⟩,⟨Z1817,Z6378,Z1817,Z1817⟩,⟨Z2560,Z6973,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z370 8),Z3465,(R (R Z7644 u98 98) u104 104),(R u8 Z370 8)⟩,⟨Z1229,Z4616,Z1229,Z1229⟩,⟨(R u37 Z1962 37),(R (R Z6723 u68 68) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2692 120),(R Z7087 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z670,Z3715,(R Z7780 u108 108),Z670⟩,⟨(R u27 Z1402 27),Z5463,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2230,(R (R Z6798 u68 68) u104 104),Z2230,Z2230⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7222 u21 21) u85 85),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u78 Z819 78),Z3881,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u27 Z1566 27),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2414,(R Z6881 u68 68),Z2414,Z2414⟩,⟨(R Z3102 u108 108),(R Z7378 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R u120 Z3292 120),(R Z7545 u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z1114,Z4416,Z1114,Z1114⟩,⟨Z1833,(R Z6454 u98 98),Z1833,Z1833⟩,⟨(R Z2591 u98 98),Z7003,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z495,Z3568,(R Z7664 u104 104),Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4692,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2067 57),(R Z6739 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2771,Z7113,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z714 78),Z3756,(R Z7803 u104 104),(R u78 Z714 78)⟩,⟨(R Z1469 u21 21),Z5606,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2278 37),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2938 121),(R Z7254 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z903,Z4080,Z903,Z903⟩,⟨Z1621,Z6038,Z1621,Z1621⟩,⟨Z2439,Z6912,Z2439,Z2439⟩,⟨Z3155,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3313,(R (R Z7585 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1145 u85 85),Z4484,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),(R Z6534 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2639,(R Z7020 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z550 91),Z3614,Z7700,(R u91 Z550 91)⟩,⟨Z1358,Z5022,Z1358,Z1358⟩,⟨Z2138,(R Z6761 u68 68),Z2138,Z2138⟩,⟨Z2804,Z7139,Z2804,Z2804⟩⟩,⟨⟨Z749,Z3810,Z7835,Z749⟩,⟨Z1515,Z5759,Z1515,Z1515⟩,⟨Z2325,(R (R Z6843 u68 68) u98 98),Z2325,Z2325⟩,⟨(R u57 Z2954 57),(R Z7297 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z935,Z4212,Z935,Z935⟩,⟨Z1648,Z6086,Z1648,Z1648⟩,⟨Z2455,Z6937,Z2455,Z2455⟩,⟨Z3192,Z7442,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u8 Z354 8),Z3413,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u8 Z354 8)⟩,⟨(R Z1197 u85 85),Z4556,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1907 37),(R Z6620 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2667,Z7049,Z2667,Z2667⟩⟩,⟨⟨Z592,Z3647,(R (R Z7746 u98 98) u104 104),Z592⟩,⟨(R u91 Z1385 91),Z5377,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2181,(R (R (R Z6780 u21 21) u68 68) u85 85),Z2181,Z2181⟩,⟨Z2850,Z7190,Z2850,Z2850⟩⟩,⟨⟨Z784,Z3854,Z784,Z784⟩,⟨Z1539,Z5789,Z1539,Z1539⟩,⟨Z2369,(R (R Z6860 u68 68) u104 104),Z2369,Z2369⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7333 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z995,Z4280,Z995,Z995⟩,⟨Z1726,(R Z6268 u108 108),Z1726,Z1726⟩,⟨(R u57 Z2493 57),Z6955,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3208,(R Z7473 u108 108),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3232,Z7483,(R u1 Z15 1)⟩,⟨Z1008,Z4304,Z1008,Z1008⟩,⟨Z1736,(R Z6318 u104 104),Z1736,Z1736⟩,⟨(R u121 Z2529 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z359 8),Z3432,(R (R (R Z7616 u21 21) u85 85) u108 108),(R u8 Z359 8)⟩,⟨Z1202,Z4580,Z1202,Z1202⟩,⟨(R u37 Z1912 37),Z6698,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2676,Z7067,Z2676,Z2676⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3668,(R (R Z7753 u98 98) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1391 91),Z5405,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2217 u108 108),(R (R Z6786 u68 68) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u120 Z2890 120),Z7199,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u8 Z795 8),Z3862,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1544,Z5829,Z1544,Z1544⟩,⟨Z2382,(R (R Z6865 u68 68) u108 108),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7346 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3267,Z7509,(R u1 Z38 1)⟩,⟨(R Z1040 u68 68),Z4368,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1822,(R (R Z6406 u21 21) u85 85),Z1822,Z1822⟩,⟨Z2566,Z6979,Z2566,Z2566⟩⟩,⟨⟨(R u1 Z424 1),Z3510,(R Z7649 u98 98),(R u1 Z424 1)⟩,⟨Z1238,Z4640,Z1238,Z1238⟩,⟨(R u37 Z1973 37),(R Z6728 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2706 37),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u78 Z702 78),Z3722,Z7786,(R u78 Z702 78)⟩,⟨(R u91 Z1423 91),Z5472,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2235,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2235,Z2235⟩,⟨(R u57 Z2918 57),Z7229,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z859 65),Z3891,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R (R Z5990 u68 68) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2427,(R Z6891 u98 98),Z2427,Z2427⟩,⟨(R u57 Z3112 57),(R Z7401 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 Z3298 120),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u65 Z125 65)⟩,⟨Z1134,Z4436,Z1134,Z1134⟩,⟨Z1838,Z6472,Z1838,Z1838⟩,⟨Z2598,Z7008,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z504 78),Z3575,(R Z7671 u108 108),(R u78 Z504 78)⟩,⟨Z1331,Z4728,Z1331,Z1331⟩,⟨(R u121 Z2106 121),(R Z6746 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2778,Z7119,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z720 78),Z3775,(R Z7809 u104 104),(R u78 Z720 78)⟩,⟨(R Z1498 u85 85),Z5656,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2290 37),(R Z6825 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2943 121),(R Z7268 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z920,Z4096,Z920,Z920⟩,⟨Z1628,(R (R Z6052 u21 21) u85 85),Z1628,Z1628⟩,⟨Z2444,Z6923,Z2444,Z2444⟩,⟨Z3173,(R (R Z7420 u21 21) u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z247,Z3337,(R (R (R Z7591 u21 21) u85 85) u98 98),Z247⟩,⟨Z1158,Z4508,Z1158,Z1158⟩,⟨(R u101 Z1890 101),(R Z6554 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2646,Z7025,Z2646,Z2646⟩⟩,⟨⟨Z566,Z3619,(R (R Z7733 u98 98) u104 104),Z566⟩,⟨(R u27 Z1371 27),Z5054,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2143,(R Z6768 u68 68),Z2143,Z2143⟩,⟨(R Z2829 u56 56),(R Z7149 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z759,Z3817,Z759,Z759⟩,⟨Z1527,Z5768,Z1527,Z1527⟩,⟨(R Z2351 u14 14),(R (R Z6849 u68 68) u108 108),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u121 Z2975 121),(R Z7312 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4232,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,(R (R Z6118 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2464,Z6943,Z2464,Z2464⟩,⟨Z3197,(R Z7450 u98 98),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R (R (R Z7491 u21 21) u85 85) u98 98),(R u65 Z22 65)⟩,⟨Z1013,Z4320,Z1013,Z1013⟩,⟨Z1773,(R (R Z6350 u21 21) u85 85),Z1773,Z1773⟩,⟨Z2542,(R (R Z6966 u21 21) u85 85),Z2542,Z2542⟩⟩,⟨⟨(R u8 Z363 8),Z3437,(R (R Z7621 u21 21) u85 85),(R u8 Z363 8)⟩,⟨(R u8 Z1207 8),Z4587,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1939 101),(R Z6716 u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2682,(R Z7074 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z630,Z3691,(R Z7770 u104 104),Z630⟩,⟨(R u27 Z1395 27),Z5432,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,(R Z6790 u68 68),Z2222,Z2222⟩,⟨(R u120 Z2898 120),(R Z7208 u108 108),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u78 Z806 78),Z3868,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1553,(R Z5957 u68 68),Z1553,Z1553⟩,⟨Z2392,(R Z6869 u68 68),Z2392,Z2392⟩,⟨Z3074,(R (R Z7370 u104 104) u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3274,(R (R Z7523 u98 98) u104 104),(R u1 Z42 1)⟩,⟨Z1107,Z4384,Z1107,Z1107⟩,⟨Z1826,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1826,Z1826⟩,⟨Z2578,Z6988,Z2578,Z2578⟩⟩,⟨⟨Z475,Z3531,Z7654,Z475⟩,⟨(R Z1248 u72 72),Z4656,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1997 101),(R Z6732 u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2734 101),(R (R Z7103 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u78 Z707 78),Z3743,Z7795,(R u78 Z707 78)⟩,⟨(R u91 Z1427 91),Z5529,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2239,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z2239,Z2239⟩,⟨(R u57 Z2929 57),Z7235,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z887,Z3966,Z887,Z887⟩,⟨(R u91 Z1591 91),(R (R Z5998 u68 68) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2432,Z6898,Z2432,Z2432⟩,⟨(R u121 Z3136 121),Z7407,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3302,(R (R Z7577 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z1138,Z4452,Z1138,Z1138⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6496 u98 98),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2615,(R Z7012 u104 104),Z2615,Z2615⟩⟩,⟨⟨(R u27 Z518 27),Z3589,(R (R Z7690 u98 98) u108 108),(R u27 Z518 27)⟩,⟨Z1350,Z5012,Z1350,Z1350⟩,⟨Z2119,(R (R (R Z6751 u21 21) u68 68) u85 85),Z2119,Z2119⟩,⟨(R u120 Z2791 120),(R (R Z7129 u98 98) u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z724,Z3783,(R Z7816 u104 104),Z724⟩,⟨Z1502,Z5691,Z1502,Z1502⟩,⟨(R u101 Z2310 101),(R Z6830 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2947 57),(R Z7272 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z927,Z4116,Z927,Z927⟩,⟨Z1632,(R Z6062 u98 98),Z1632,Z1632⟩,⟨Z2448,Z6929,Z2448,Z2448⟩,⟨Z3181,(R Z7426 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z300,Z3359,(R (R (R Z7596 u21 21) u85 85) u98 98),Z300⟩,⟨Z1180,Z4524,Z1180,Z1180⟩,⟨(R u101 Z1895 101),(R Z6572 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2651,Z7030,Z2651,Z2651⟩⟩,⟨⟨Z580,Z3635,(R Z7738 u98 98),Z580⟩,⟨(R u91 Z1378 91),Z5316,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6772 u68 68) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 Z2837 120),Z7167,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z770,Z3823,Z770,Z770⟩,⟨(R u78 Z1532 78),Z5774,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2355 u14 14),(R Z6853 u68 68),(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u121 Z2979 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4252,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,(R Z6138 u104 104),Z1658,Z1658⟩,⟨(R (R Z2482 u104 104) u108 108),Z6947,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3201,(R Z7462 u104 104),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3251,(R (R Z7498 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z1019,Z4332,Z1019,Z1019⟩,⟨Z1788,Z6365,Z1788,Z1788⟩,⟨Z2553,(R (R Z6970 u21 21) u85 85),Z2553,Z2553⟩⟩,⟨⟨(R u8 Z367 8),Z3449,(R Z7633 u98 98),(R u8 Z367 8)⟩,⟨(R u8 Z1215 8),Z4600,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1959 37),(R Z6720 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2688,(R (R Z7082 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨(R u78 Z645 78),Z3708,(R Z7774 u104 104),(R u78 Z645 78)⟩,⟨(R u27 Z1399 27),Z5454,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2227,(R Z6794 u68 68),Z2227,Z2227⟩,⟨(R u120 Z2907 120),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z813,Z3876,Z813,Z813⟩,⟨(R u27 Z1560 27),(R Z5966 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R Z6875 u68 68),Z2404,Z2404⟩,⟨(R Z3099 u108 108),(R Z7374 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3283,Z7537,(R u65 Z66 65)⟩,⟨Z1111,Z4400,Z1111,Z1111⟩,⟨Z1830,(R (R Z6438 u21 21) u85 85),Z1830,Z1830⟩,⟨(R Z2588 u98 98),(R Z6997 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z485 u14 14),Z3563,(R (R Z7660 u104 104) u108 108),(R Z485 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4676,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u8 Z2020 8),(R Z6736 u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2753,Z7109,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z711 78),Z3750,(R (R Z7800 u104 104) u108 108),(R u78 Z711 78)⟩,⟨Z1447,Z5591,Z1447,Z1447⟩,⟨Z2243,(R (R (R Z6814 u21 21) u68 68) u85 85),Z2243,Z2243⟩,⟨(R u121 Z2933 121),(R (R Z7249 u98 98) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z897,Z4068,Z897,Z897⟩,⟨(R u91 Z1598 91),(R Z6016 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2436,(R Z6907 u98 98),Z2436,Z2436⟩,⟨(R u121 Z3143 121),(R (R Z7412 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z161,(R u120 Z3307 120),(R (R (R Z7581 u21 21) u85 85) u108 108),Z161⟩,⟨(R Z1142 u85 85),Z4472,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1876 37),Z6512,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2626,(R Z7017 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u91 Z544 91),Z3603,(R Z7696 u98 98),(R u91 Z544 91)⟩,⟨Z1355,Z5018,Z1355,Z1355⟩,⟨Z2132,(R (R Z6757 u68 68) u108 108),Z2132,Z2132⟩,⟨(R u120 Z2795 120),(R Z7135 u98 98),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z733,Z3789,(R Z7825 u108 108),Z733⟩,⟨Z1509,Z5716,Z1509,Z1509⟩,⟨(R u101 Z2317 101),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2951 57),Z7293,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z932,Z4200,Z932,Z932⟩,⟨Z1643,(R Z6072 u104 104),Z1643,Z1643⟩,⟨Z2452,Z6934,Z2452,Z2452⟩,⟨Z3186,Z7431,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3378,(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),(R Z349 u72 72)⟩,⟨Z1194,Z4544,Z1194,Z1194⟩,⟨(R u101 Z1904 101),Z6592,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2661,Z7035,Z2661,Z2661⟩⟩,⟨⟨Z588,Z3642,(R (R Z7743 u98 98) u104 104),Z588⟩,⟨(R u91 Z1382 91),Z5363,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6777 u68 68),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 Z2841 120),(R Z7180 u104 104),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z775,Z3835,Z775,Z775⟩,⟨(R u78 Z1536 78),Z5782,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2366,(R (R Z6857 u68 68) u104 104),Z2366,Z2366⟩,⟨Z2998,(R (R Z7328 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z985,Z4268,Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6190,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6951 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3205,(R Z7467 u104 104),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3262,(R Z7504 u104 104),(R u65 Z33 65)⟩,⟨(R Z1036 u68 68),Z4348,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨Z2562,(R Z6974 u104 104),Z2562,Z2562⟩⟩,⟨⟨(R u8 Z371 8),Z3467,(R (R Z7645 u98 98) u108 108),(R u8 Z371 8)⟩,⟨(R u120 Z1231 120),Z4620,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z1969 37),(R (R Z6724 u68 68) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2693,(R Z7088 u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z698 78),Z3716,(R Z7781 u108 108),(R u78 Z698 78)⟩,⟨(R u27 Z1403 27),Z5466,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2231,(R (R Z6799 u68 68) u108 108),Z2231,Z2231⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7223 u21 21) u85 85),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z822,Z3882,Z822,Z822⟩,⟨(R u27 Z1570 27),(R (R (R Z5979 u21 21) u68 68) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2415,(R Z6882 u68 68),Z2415,Z2415⟩,⟨(R Z3103 u108 108),Z7395,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3293,(R Z7549 u108 108),Z88⟩,⟨Z1115,Z4420,Z1115,Z1115⟩,⟨Z1834,(R Z6456 u98 98),Z1834,Z1834⟩,⟨(R Z2592 u98 98),Z7004,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u78 Z497 78),Z3569,(R Z7665 u104 104),(R u78 Z497 78)⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨(R u57 Z2070 57),(R (R Z6740 u68 68) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2774 u56 56),Z7114,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u78 Z715 78),Z3757,(R Z7804 u104 104),(R u78 Z715 78)⟩,⟨Z1470,Z5610,Z1470,Z1470⟩,⟨(R u37 Z2281 37),(R (R Z6819 u68 68) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),(R Z7257 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z908,Z4081,Z908,Z908⟩,⟨Z1622,Z6044,Z1622,Z1622⟩,⟨Z2440,Z6914,Z2440,Z2440⟩,⟨Z3158,(R (R (R Z7416 u21 21) u85 85) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3317,(R (R Z7587 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1146 u85 85),Z4488,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1881 37),(R Z6536 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2641,(R Z7021 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u91 Z554 91),Z3615,Z7702,(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),Z5026,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2139,(R Z6762 u68 68),Z2139,Z2139⟩,⟨Z2806,Z7142,Z2806,Z2806⟩⟩,⟨⟨Z752,Z3811,Z7836,Z752⟩,⟨Z1518,Z5760,Z1518,Z1518⟩,⟨Z2329,(R (R Z6844 u68 68) u98 98),Z2329,Z2329⟩,⟨(R u57 Z2955 57),(R Z7300 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z936,Z4216,Z936,Z936⟩,⟨Z1649,Z6092,Z1649,Z1649⟩,⟨Z2456,(R Z6938 u104 104),Z2456,Z2456⟩,⟨Z3193,(R (R Z7445 u98 98) u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3415,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u8 Z355 8)⟩,⟨(R Z1198 u85 85),Z4560,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1908 37),(R Z6624 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2670 u56 56),Z7052,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z603,Z3649,(R (R Z7747 u98 98) u104 104),Z603⟩,⟨(R u91 Z1387 91),Z5379,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2193,(R Z6781 u68 68),Z2193,Z2193⟩,⟨Z2858,Z7191,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z785 8),Z3858,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u78 Z1540 78),Z5793,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u78 Z2371 78),(R (R Z6861 u68 68) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7334,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z1001,Z4284,Z1001,Z1001⟩,⟨Z1729,Z6296,Z1729,Z1729⟩,⟨(R u57 Z2497 57),Z6956,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3209,Z7474,Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34226 ok34226)
