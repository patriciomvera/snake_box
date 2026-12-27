import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 936857579513495594) (lf 57349)) (node (lf 88521357631641) (lf 1117010364661170262) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222010401) (lf 9298194966416557129828) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099008067021611234) (lf 103363488743436) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 92369178402950) (lf 3342685) (lf 140752253354076) (lf 92369178402950)) (node (lf 101716705222821) (lf 123156577386536) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794187) (lf 990890334647713818) (lf 1794187) (lf 1794187)) (node (lf 13503516619794991923246) (lf 130851414065166) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 14362894422) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 7822176175558769311768) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510256153) (lf 999907980940656710) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 792718200034115610) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386186389) (lf 864783496760524840) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 9150539910550412492830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 127552476479496) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 8117504229121800667168) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335431) (lf 3277083) (lf 1153051255569743914) (lf 1335431)) (node (lf 1335331) (lf 1135033563021803622) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 1112516660436992008) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076843046387410583718) (lf 9445624755439914237964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3162479) (lf 9445732879214366670928) (lf 1171471)) (node (lf 3959775267) (lf 105565599039546) (lf 3959775267) (lf 3959775267)) (node (lf 5302181903) (lf 891811143516471332) (lf 5302181903) (lf 5302181903)) (node (lf 16040960177) (lf 6493974571253223391252) (lf 16040960177) (lf 16040960177))) (node (node (lf 6789122479188201341064) (lf 864774700667502616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93091568007182266614972436) (lf 8265105198911463276568) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853147) (lf 7305541231908302716936) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 120956614574106) (lf 1040503) (lf 1040503))) (node (node (lf 8117288054694580748428) (lf 1116999921649516590) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 9298194933431208296488) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 6493920523659648335884) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 1071946878649974820) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 8560280138883256778800) (lf 9463472261)) (node (lf 810740302977712260) (lf 123155503644696) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728707) (lf 12013633548) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 81373390077966) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 4094042125) (lf 126458065109076) (lf 4094042125) (lf 4094042125)) (node (lf 7852499029) (lf 127555362160682) (lf 7852499029) (lf 7852499029)) (node (lf 1153052362330144976) (lf 8117360107336654782484) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 8043618172539944263818) (lf 810733699330375708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515687) (lf 6862972507520915324956) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 693629112224530440) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523833403) (lf 9445777885523826507802) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326811) (lf 1008908580441292858) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665309) (lf 8486457139288823463994) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490593) (lf 8559982881516640485388) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 130852890460196) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 120959567364166) (lf 13355786375)) (node (lf 11745419399) (lf 92369580261406) (lf 11745419399) (lf 11745419399)) (node (lf 860241) (lf 806229005626982420) (lf 860241) (lf 860241)) (node (lf 16846282987) (lf 990869989521440782) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 13087522846) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015240155279) (lf 138555109113976) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 13288128563) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 9445723839029763080212) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521685) (lf 878300893987373086) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 990866690986557448) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 96767761055776) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 9298122900026426048596) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 90169349013516) (lf 15772442787) (lf 15772442787)) (node (lf 17249050817) (lf 1044931877552914474) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 990906273405468714) (lf 155655)) (node (lf 123705863954585) (lf 1026943873429831776) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 9298276032309361573990) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820260004) (lf 108861046964236) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 221195) (lf 3293535) (lf 140752387571806) (lf 221195)) (node (lf 128105521160357) (lf 138549740404776) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906513101) (lf 10737836064) (lf 15906513101) (lf 15906513101)) (node (lf 16040943847) (lf 9445723835731228196878) (lf 16040943847) (lf 16040943847))) (node (node (lf 1253401) (lf 15301959780) (lf 1253401) (lf 1253401)) (node (lf 105564995961000) (lf 9371702677753190219800) (lf 105564995961000) (lf 105564995961000)) (node (lf 991329) (lf 1071971072536854608) (lf 991329) (lf 991329)) (node (lf 16980582645) (lf 1071941381091835930) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 963877533915988008) (lf 121508719730843) (lf 121508719730843)) (node (lf 855787295844221082) (lf 9297996775047603634216) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621446814) (lf 7674737322161552801800) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131196) (lf 8560280130087163756576) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3522845) (lf 8707709976285125509168) (lf 1597579)) (node (lf 15235080355) (lf 1144050654123114616) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 806225706555179020) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 8707854071681992327180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105864873598986) (lf 3309935) (lf 9445777921807710224476) (lf 9961593105864873598986)) (node (lf 4094042155) (lf 136351925076026) (lf 4094042155) (lf 4094042155)) (node (lf 1712209) (lf 1153019921904435236) (lf 1712209) (lf 1712209)) (node (lf 17248936145) (lf 8560009907512451268628) (lf 17248936145) (lf 17248936145))) (node (node (lf 828750302635278472) (lf 1008889888743620632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103915996881045) (lf 9371954879332323426328) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569883) (lf 8707493781512778776584) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 130852219371546) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 878304193998700596) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 9372080988917983051816) (lf 4362575925) (lf 4362575925)) (node (lf 70925010313297) (lf 8559955859918876213260) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099733975230) (lf 7674638258362913259556) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 8707908134668730171440) (lf 11074117765)) (node (lf 1026919682161262724) (lf 92369446043676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044231) (lf 1112510063635562508) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 5903651735997144842254) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365925) (lf 123159664394326) (lf 7315365925) (lf 7315365925)) (node (lf 134155184283858) (lf 12013928496) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153052362061512880) (lf 114359142055956) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 18143888236565) (lf 954848892238331932) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466519) (lf 8264979100320919928860) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 8781343808202534502408) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599003) (lf 6493992592248802672672) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326799) (lf 1144016569262653498) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 9298194943326812946490) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345375905) (lf 6051252709085342334988) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249067261) (lf 8707800041680603316260) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 130855172161606) (lf 13355901063)) (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 1112492471986126868) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 8117360104038119899150) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822122132367603810436) (lf 11677491246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855780697969049742) (lf 6420169582758764707864) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510272597) (lf 13960110160) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 720660605593452570) (lf 2056403) (lf 2056403))) (node (node (lf 33537050976269) (lf 954870333990141982) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622745) (lf 9298167905236374257692) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 96766150443016) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 103364830920736) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 35736342749213) (lf 1008922874092453972) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 9150593983432754987092) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418583777378) (lf 846753699786473484) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141303956119745) (lf 990895278289027114) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 999920069864292394) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 1135030264486920288) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 98415417835528) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798886) (lf 127552744914956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3391845) (lf 130857722298476) (lf 1269899)) (node (lf 128105521160329) (lf 123156980039726) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480269) (lf 1112510064977739808) (lf 15906480269) (lf 15906480269)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797321) (lf 16644137080) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 9371783742546483036184) (lf 1482931) (lf 1482931)) (node (lf 12691900407449786155032) (lf 1044956071842349148) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980549861) (lf 8191147086930162090010) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 1116985075893731368) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004372998078618) (lf 7896161319033439420456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051153) (lf 8781641045777941495816) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872510601273245884) (lf 9445732852826087604256) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 122057602613296) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 85772107743256) (lf 6778331173) (lf 6778331173)) (node (lf 9445602264933595545760) (lf 1112477078286237708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500754985) (lf 8707863078881247084556) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95668115988618) (lf 3252619) (lf 8781713150650979549278) (lf 95668115988618)) (node (lf 2885984269) (lf 123158187999296) (lf 2885984269) (lf 2885984269)) (node (lf 14430150867) (lf 1466410) (lf 14430150867) (lf 14430150867)) (node (lf 15906709681) (lf 90169885884436) (lf 15906709681) (lf 15906709681))) (node (node (lf 85231410240267290920763402) (lf 1116999920173121560) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6936804533563976614036) (lf 8264852999531353325596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057749) (lf 78074452492296) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950943288) (lf 8707800036183045177370) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18144022421519) (lf 1008913530995081268) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140541) (lf 9371900848231422787630) (lf 8389140541) (lf 8389140541)) (node (lf 6510223393) (lf 6051225687487578062860) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841401) (lf 8117414159328276348964) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 120958896275516) (lf 1006706695)) (node (lf 6912548903) (lf 105563585773596) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 1062947927746248716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 720654008523685902) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189349391) (lf 136354475212896) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269653364884) (lf 1112511165563125808) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007715) (lf 129752305074196) (lf 1007715) (lf 1007715))) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 1368215) (lf 8265006121918684200988) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 8707583853505326350344) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 792721498568998944) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014032031887) (lf 963877535526600768) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671898730676) (lf 9298167925027583557696) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9445746397716005126304) (lf 87970325725196) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358969537) (lf 8707863092075386617892) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2751668233) (lf 3293521) (lf 127557308317776) (lf 2751668233)) (node (lf 57727649128457) (lf 125354929586206) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328519692063621130) (lf 990890334245060628) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980484325) (lf 103363622961166) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957885309060) (lf 12483387450) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715618958) (lf 7895909108658213191704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794711) (lf 14899634270) (lf 794711) (lf 794711)) (node (lf 1728691) (lf 7674566195271317061658) (lf 1728691) (lf 1728691))) (node (node (lf 85835946946058649289785356) (lf 1116999920575774750) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711688377) (lf 9298185919634883772444) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 103363220307976) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792886373586534460) (lf 108862389141536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 35736342732825) (lf 1117009265149542484) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 9298185950421209350228) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418583777316) (lf 1071933684510441484) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3260675) (lf 13288128554) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1153042459476590634) (lf 1335429)) (node (lf 8265006124671624773784) (lf 1117018065000661092) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 936847137911209992) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 7674737324360576057356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095354028164) (lf 3359079) (lf 8191345275000580702288) (lf 918820095354028164)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449747535) (lf 806241101328810020) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983726) (lf 8117261028144852451348) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954912905) (lf 17046790270) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1062977067421630568) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 8117414153830718210074) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572181645) (lf 878304193596047406) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026781) (lf 9298167911833444024360) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838175) (lf 78074720927756) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634616894) (lf 11006197796) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 140749300564016) (lf 2483101701)) (node (lf 125905424130211) (lf 102264782405656) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 806241099718197260) (lf 581699) (lf 581699)) (node (lf 7047258153) (lf 9445777877827245113356) (lf 7047258153) (lf 7047258153))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 7315218445) (lf 139650862661696) (lf 7315218445) (lf 7315218445)) (node (lf 14698569875) (lf 114357195898922) (lf 14698569875) (lf 14698569875)) (node (lf 17248886993) (lf 936830091722571796) (lf 17248886993) (lf 17248886993))) (node (node (lf 85232590957989897410068490) (lf 1144021517937393688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857884217955877012) (lf 8412471988117571960860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441861204) (lf 81372987424776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1121531563521933496) (lf 9445723842328297963546) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572614550765582) (lf 1144021519816441908) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570810909) (lf 8265096207105371308084) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 84671790792716) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 120957285662756) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 130854501072956) (lf 4764852231)) (node (lf 11342766215) (lf 125354795368476) (lf 11342766215) (lf 11342766215)) (node (lf 5436399625) (lf 12013649934) (lf 5436399625) (lf 5436399625)) (node (lf 7449960491) (lf 8707583856803861233678) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 61026049777679) (lf 136354743648356) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470535) (lf 16577429564) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 8191345242015231868948) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069837) (lf 1134992877333479452) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543157) (lf 8265096193911231774748) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 792708304429465608) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2072701) (lf 1044923081459843104) (lf 2072701) (lf 2072701))) (node (node (lf 7010483411371519295630) (lf 1035935129564659776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135012671898681500) (lf 9372081002112122585152) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15504023779) (lf 8560009903114404757516) (lf 15504023779) (lf 15504023779)) (node (lf 17249050873) (lf 11811553322) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 756688309476966532) (lf 3195229) (lf 122060555403356) (lf 756688309476966532)) (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679499) (lf 1112485875318915098) (lf 1679499) (lf 1679499)) (node (lf 1135037413930598604) (lf 120955809267726) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893319) (lf 14228217940) (lf 10268893319) (lf 10268893319)) (node (lf 4362477615) (lf 6420178589958019465240) (lf 4362477615) (lf 4362477615)) (node (lf 712729) (lf 16577822828) (lf 712729) (lf 712729)) (node (lf 8121131109) (lf 8707583863400931000346) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223397517) (lf 783718703467708456) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 7822176178857304195102) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 108860778528776) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653533) (lf 127554087092256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10625756950164884652056) (lf 1008923973604081750) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 9298276029010826690656) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 8117360102938608271372) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227913) (lf 15570108458) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 990900775847247914) (lf 155653)) (node (lf 106113677910173) (lf 1117010368419266646) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 9371981942711529554020) (lf 35738221944865) (lf 35738221944865)) (node (lf 9003074085041039229092) (lf 8117414146134136815628) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 92369178402948) (lf 3162463) (lf 127558247841886) (lf 92369178402948)) (node (lf 97318121808009) (lf 125355600674856) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925259) (lf 1112511164086730778) (lf 1925259) (lf 1925259)) (node (lf 13503584176538449985582) (lf 140747018862606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 15033524320) (lf 14429708439) (lf 14429708439)) (node (lf 11879702697) (lf 8264898033328603856920) (lf 11879702697) (lf 11879702697)) (node (lf 991317) (lf 1112516664597741638) (lf 991317) (lf 991317)) (node (lf 8389566517) (lf 846761396367867930) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572230805) (lf 878307491728326696) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 8412724190796216795166) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621479638) (lf 129751499767816) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139104664395965) (lf 8191291205416773091360) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597575) (lf 3326235) (lf 103365904662576) (lf 1597575)) (node (lf 2885984291) (lf 1144040762276560998) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728417) (lf 1062947927477813256) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266164902) (lf 8117504218126684389388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3211631) (lf 8781713142954398154832) (lf 9961448981879698046982)) (node (lf 58827831861283) (lf 116560715481146) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 936847139790258212) (lf 7449862223) (lf 7449862223)) (node (lf 17248936169) (lf 87970862596116) (lf 17248936169) (lf 17248936169))) (node (node (lf 720660063086346376) (lf 878307490654584856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916265447589) (lf 9150548914451132366872) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 8117197971152999383048) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 122056126218266) (lf 974951) (lf 974951))) (node (node (lf 8117414157133615939732) (lf 1135014320159031342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 9371981909726180720680) (lf 4094124061) (lf 4094124061)) (node (lf 6510321745) (lf 6936642381429482881036) (lf 6510321745) (lf 6510321745)) (node (lf 140203773386943) (lf 6936768495413189017636) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 8707854091473201627184) (lf 10000343173)) (node (lf 1026919682362613922) (lf 125354526933016) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1859779) (lf 16577036300) (lf 1859779) (lf 1859779)) (node (lf 15638257833) (lf 8117234003248553295886) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365937) (lf 136353669906516) (lf 7315365937) (lf 7315365937)) (node (lf 6241820693) (lf 129754385449002) (lf 6241820693) (lf 6241820693)) (node (lf 1153052362330144944) (lf 103364025614356) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 8043618171440365453450) (lf 837755301926486044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515671) (lf 7822203199355556839452) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 6493947543058389352456) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266875) (lf 8781713113267584204826) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357582479) (lf 1008913531397734458) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 9150539925943575281722) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474257) (lf 8707556834106585333772) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926620958785) (lf 140748495257636) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134610055) (lf 3162443) (lf 122059079008326) (lf 10134610055)) (node (lf 15503581351) (lf 95668115193886) (lf 15503581351) (lf 15503581351)) (node (lf 663561) (lf 806234503185203220) (lf 663561) (lf 663561)) (node (lf 1126030764565946594) (lf 1062927584633110542) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117110136316053) (lf 11275427880) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221903) (lf 139654620758136) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108003719927611542) (lf 13289021510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 8781650059574266019860) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477261) (lf 837756401438113822) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 9371909845535072895004) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 999873890375516168) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 7674638256163890004000) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191210140077751713934) (lf 1144019867797536832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 9371909876321398472788) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 7674584201973245181964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224555201) (lf 1062946276330831914) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286727) (lf 3260687) (lf 999913472794427434) (lf 286727)) (node (lf 123708011454623) (lf 1117015862219309152) (lf 123708011454623) (lf 123708011454623)) (node (lf 96716463925156082222497824) (lf 806221308240166920) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1099008067021611172) (lf 114358605185036) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 352267) (lf 3318163) (lf 129757942218856) (lf 352267)) (node (lf 128104447385737) (lf 139649252048936) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 12013797408) (lf 14027432077) (lf 14027432077)) (node (lf 17114718443) (lf 8781713106670514438158) (lf 17114718443) (lf 17114718443))) (node (node (lf 18143619751945) (lf 15302418532) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 7084333434206809341976) (lf 434227) (lf 434227)) (node (lf 794649) (lf 1153035865829670992) (lf 794649) (lf 794649)) (node (lf 16712114405) (lf 6936768489915630878746) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223348365) (lf 1008898684836642856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004373065261234) (lf 8265006128515753967656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 8117504215927661133832) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872513900345000124) (lf 8707854082677108604960) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3440927) (lf 108863462883376) (lf 1335443)) (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197630113) (lf 806229005090111500) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274597) (lf 8781641047976964751372) (lf 7047274597) (lf 7047274597))) (node (node (lf 81605370723245044522893318) (lf 3482023) (lf 8781713149551467921500) (lf 81605370723245044522893318)) (node (lf 3288686605) (lf 138550948364346) (lf 3288686605) (lf 3288686605)) (node (lf 184724396580942) (lf 98418102239274) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040730801) (lf 8707583860102396117012) (lf 16040730801) (lf 16040730801))) (node (node (lf 828750302635262088) (lf 1008913529116033048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 134702859460773) (lf 9372062965723380514840) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 8781280757807751200776) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 140747824168986) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 878307492533633076) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977629) (lf 8265096203806836424750) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 8781316788803793485836) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881518900173848766) (lf 8117360116132747804708) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 8781695110963702595632) (lf 11074183301)) (node (lf 1026919682362613892) (lf 95667980976156) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 126458200121538) (lf 999897532962947084) (lf 126458200121538) (lf 126458200121538)) (node (lf 16712016041) (lf 6493947546356924235790) (lf 16712016041) (lf 16712016041))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315169293) (lf 136353804124246) (lf 7315169293) (lf 7315169293)) (node (lf 120960574963860) (lf 16577331248) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153051262549885104) (lf 120956211920916) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 18143888236557) (lf 954848888547205148) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 8412553052910864777244) (lf 1564839) (lf 1564839)) (node (lf 139103322218701) (lf 720650709988802568) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 90170691190816) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365609119) (lf 1144021520219095098) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 8265096213702441074752) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 720652909012058124) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002337) (lf 8781587017975575740452) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 140750776959046) (lf 13356032135)) (node (lf 26940786647049) (lf 116558836432926) (lf 26940786647049) (lf 26940786647049)) (node (lf 647179) (lf 12013699092) (lf 647179) (lf 647179)) (node (lf 15906726117) (lf 8191147080333092323342) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957885309074) (lf 13087653934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1071961176731410598) (lf 6641530511643681980440) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 712789) (lf 16577593424) (lf 712789) (lf 712789)) (node (lf 2056371) (lf 6493974574551758274586) (lf 2056371) (lf 2056371))) (node (node (lf 51129237020685) (lf 963857191004717086) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622837) (lf 9371954881531346681884) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 7674638242969750470664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 8117414157129253093408) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 35736342749209) (lf 1008922871206674499) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 9298167936022699835476) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 9395585036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17248821441) (lf 1044938474622779434) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1044956066809085994) (lf 1106053)) (node (lf 123708011454617) (lf 1144037459983581280) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 846775145363636232) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608643271) (lf 129751768203276) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 3424613) (lf 140753327095916) (lf 1155085)) (node (lf 6789194545579406164104) (lf 125356003328046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1062970472298815628) (lf 1062947929088426016) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114718383) (lf 6936669407425293664276) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929301) (lf 16644595832) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 9298023787849274884120) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 1071977669606621276) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 8707655920994969059354) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 1116999921246863400) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 8265096200508301541416) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 8781650052977196253192) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8781713116566119088160) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3293473) (lf 127555160834096) (lf 1089541)) (node (lf 55528894308389) (lf 86871619387416) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 806234502648332300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274537) (lf 8781650055176219508748) (lf 7047274537) (lf 7047274537))) (node (node (lf 783713206178758790) (lf 3375481) (lf 9445804952201567518828) (lf 783713206178758790)) (node (lf 7315218469) (lf 126456722931776) (lf 7315218469) (lf 7315218469)) (node (lf 14698586323) (lf 974890) (lf 14698586323) (lf 14698586323)) (node (lf 17248919761) (lf 792714901499232276) (lf 17248919761) (lf 17248919761))) (node (node (lf 85232590831888008332066826) (lf 1134990678310223896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424759972) (lf 9371657643955939688476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 6051198663690790535176) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284712) (lf 8191345245313766752282) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165839) (lf 1026927929504596020) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838113) (lf 693631311247785996) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841377) (lf 8707709969688055742500) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 122058407919676) (lf 4764803079)) (node (lf 6912598055) (lf 116558702215196) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575395639430) (lf 1112518859728715788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 6493974567954688507918) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840616371656237074) (lf 3539327) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026184060971) (lf 138553498501216) (lf 61026184060971) (lf 61026184060971)) (node (lf 134155184283796) (lf 1044933531652653104) (lf 134155184283796) (lf 134155184283796)) (node (lf 111830139851395718072385586) (lf 130851816718356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025429) (lf 1116978478823964700) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023591) (lf 9150449837458353291292) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 6936714436824497684488) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846250171) (lf 846764694902751264) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076303) (lf 1008911878976176192) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 9371954901322555981888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564843680) (lf 7305631306099873546252) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249067233) (lf 9445732855025110859812) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 129756331606096) (lf 9740061028098481635332)) (node (lf 89464347826477860678582308) (lf 136350046027806) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1679555) (lf 999897533499818004) (lf 1679555) (lf 1679555)) (node (lf 15906676941) (lf 8781496933888400261134) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (node (lf 1071961176664227982) (lf 8264843990133075312664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 15570722920) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 8117288053041151606810) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85837127663781805736280084) (lf 1134993976845107230) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416524441) (lf 9150620974244193681436) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195679) (lf 8117414143935113560072) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180253) (lf 114359947362336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53330676293661) (lf 1117009268907638868) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 9150593984532266614870) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 1152998479011069964) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326211) (lf 13959299114) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1062971565098647594) (lf 1597573)) (node (lf 1008911880453079196) (lf 1135032463510175844) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171377) (lf 990890333439754248) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 8117459182130410602508) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112159649513604) (lf 3408231) (lf 8707854109065387671632) (lf 112159649513604)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465167) (lf 846775147242684452) (lf 5436465167) (lf 5436465167)) (node (lf 16040960233) (lf 8781343814799604269076) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715631349909) (lf 17047249022) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661720085) (lf 8412670144302153367576) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087323) (lf 1153051258992459884) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 8707709964190497603610) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730837) (lf 864786795295408174) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 8486529186987256873000) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 8117206980551277395980) (lf 6510338081) (lf 6510338081)) (node (lf 115457101795695841518534718) (lf 936838887815594020) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 8117504237917893689392) (lf 1409392645)) (node (lf 125906229436579) (lf 105563317338136) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 1112485874379390988) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 8781713105571002810380) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 4094042149) (lf 117661971955796) (lf 4094042149) (lf 4094042149)) (node (lf 8043744303020015894674) (lf 120958292295722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248886961) (lf 1044916484390076436) (lf 17248886961) (lf 17248886961))) (node (node (lf 102815008792731) (lf 711654512359882780) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 8486258964412544385052) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 7674512142180183867400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315186360) (lf 8560289133987883630618) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357615255) (lf 878307492936286266) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389107741) (lf 8412670159695316156468) (lf 8389107741) (lf 8389107741)) (node (lf 123710025212065) (lf 7305604284502109274124) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023611969) (lf 122056797306916) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 140750105870396) (lf 9597689991)) (node (lf 15503532199) (lf 136349911810076) (lf 15503532199) (lf 15503532199)) (node (lf 860231) (lf 9530433550) (lf 860231) (lf 860231)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 10470121500) (lf 99516339626131) (lf 99516339626131)) (node (lf 61027123585039) (lf 138553766936676) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609976631495) (lf 990895284127760444) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 8560280123490093989908) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569883) (lf 1134992876326379548) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639465) (lf 8412670146501176623132) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 846751500763217928) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889607277) (lf 1062937480237760544) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8191075032088930599054) (lf 1116998270033264704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 8265105231896812109908) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 8707583855704349605900) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751841) (lf 936845484885409834) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 83572078723204) (lf 3244381) (lf 127558113624156) (lf 83572078723204)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 12013748250) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 122055320911886) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 14227767363) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 7822131139562495524888) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 16577839214) (lf 8120885273) (lf 8120885273)) (node (lf 8121131093) (lf 738675004102967322) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638235) (lf 878297596123529256) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 8264898036627138740254) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 114358336749576) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 129753110380576) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756967207516225564) (lf 1008923977362178134) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 9372063005305799114848) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 8191147079233580695564) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 15838576682) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 999907975236206634) (lf 286725)) (node (lf 123705863954589) (lf 1135024766928781398) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567473) (lf 9298276031209849946212) (lf 70922862567473) (lf 70922862567473)) (node (lf 1062977070778040484) (lf 8560136003903971360780) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 106507) (lf 3211615) (lf 129757271130206) (lf 106507)) (node (lf 128104984289445) (lf 126455112319016) (lf 128104984289445) (lf 128104984289445)) (node (lf 1053962173263921290) (lf 98417028448288) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 13503584176538181550126) (lf 8117504219226196017166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (node (lf 12953460911) (lf 8486258962213521129496) (lf 12953460911) (lf 12953460911)) (node (lf 696345) (lf 1044949474772582480) (lf 696345) (lf 696345)) (node (lf 7852564533) (lf 10335109146) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186381) (lf 954855489308098600) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001528627387) (lf 9150368779262130241576) (lf 138001528627387) (lf 138001528627387)) (node (lf 1008928926708973726) (lf 130851011411976) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139104127525053) (lf 9445669802431304302624) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3375389) (lf 8117414165925346115632) (lf 1204363)) (node (lf 11208532131) (lf 1135043454868357240) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 1153019920025387016) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 8191345237617185357836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593097067773902854) (lf 3260783) (lf 8781650099156684619868) (lf 9961593097067773902854)) (node (lf 90068884532267569981440010) (lf 123157785346106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989263) (lf 1062947929356861476) (lf 6375989263) (lf 6375989263)) (node (lf 16040927441) (lf 7305631310497920057364) (lf 16040927441) (lf 16040927441))) (node (node (lf 828750302635278484) (lf 954846689523949592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447573) (lf 9150593950447406153752) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846151899) (lf 8190984947447971807240) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 127553684439066) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615939724) (lf 1144009972192886830) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 9298275998224501112872) (lf 8389107771) (lf 8389107771)) (node (lf 8657838173) (lf 81373255860236) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099734106334) (lf 96768029491236) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 8707863098672456384560) (lf 11074084997)) (node (lf 1026913085091496068) (lf 139648178307096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 936847138179645452) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8707529813608332689422) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 7315267597) (lf 138552693194836) (lf 7315267597) (lf 7315267597)) (node (lf 121510330785941) (lf 140749501890602) (lf 121510330785941) (lf 121510330785941)) (node (lf 1071986469257216176) (lf 8117414150532183326740) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 8043618172539877081226) (lf 864776899690758172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 84671522357256) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 9445804907121590779930) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606352326807) (lf 1116999922454822970) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021021) (lf 8486529196882861523002) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890896033) (lf 8781343810401557757964) (lf 123709890896033) (lf 123709890896033)) (node (lf 14167680482238152835136) (lf 8191246171619522560036) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 127556637229126) (lf 11208351879)) (node (lf 15503515783) (lf 98966650126366) (lf 15503515783) (lf 15503515783)) (node (lf 7047094281) (lf 98416223141908) (lf 7047094281) (lf 7047094281)) (node (lf 1941613) (lf 6936768483318561112078) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 139654889193596) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 13288529990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023603) (lf 8781713109969049321492) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521677) (lf 864777999202385950) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 8412724189696705167388) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 1044909887320309768) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727329366109) (lf 8191147090228696973344) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 1144021520621748288) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 8412724220483030745172) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8117306059743079727116) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 12616957994) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 1062963868517138474) (lf 548871)) (node (lf 106113677893785) (lf 1117015865977405536) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241712) (lf 806225706286743560) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 120955675049996) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3342687) (lf 130857453863016) (lf 1155211)) (node (lf 101716705222793) (lf 105564793733166) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906611405) (lf 10738393120) (lf 15906611405) (lf 15906611405)) (node (lf 16040943791) (lf 9445795893325266255886) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214797333) (lf 15436177510) (lf 2214797333) (lf 2214797333)) (node (lf 483379) (lf 7822203197156533583896) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 999920075568562268) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914654638229) (lf 1008913530189774888) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 9150449844055423057960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 8191291192222633558024) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 9445723845626832846880) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3178785) (lf 114361021104176) (lf 1597587)) (node (lf 1351717) (lf 1144052853146370172) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 1112473779751305228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273498665) (lf 9445723834631716569100) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 86871016292486) (lf 3391859) (lf 9445795936206219739228) (lf 86871016292486)) (node (lf 7315267627) (lf 116561118134336) (lf 7315267627) (lf 7315267627)) (node (lf 15101206733) (lf 103366105989162) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 8781370836397368541204) (lf 17248919785) (lf 17248919785))) (node (node (lf 1269787) (lf 1035935126880305176) (lf 1269787) (lf 1269787)) (node (lf 134702859460757) (lf 9372080980121890029592) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675162) (lf 9445363544462503018504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034793) (lf 8117504225823265783834) (lf 8658034793) (lf 8658034793))) (node (node (lf 34636831121435) (lf 963877534721294388) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311925) (lf 9150539919346505515054) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 9445399575458545303564) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 8707655926492527198244) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 738671712145571973) (lf 3522869) (lf 108864268189756) (lf 738671712145571973)) (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 117661100425350) (lf 1112511163147206668) (lf 117661100425350) (lf 117661100425350)) (node (lf 1117020816129425576) (lf 84671925010446) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365901) (lf 139652339056726) (lf 7315365901) (lf 7315365901)) (node (lf 1098999269653364884) (lf 1112497971423395888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007733) (lf 122055723565076) (lf 1007733) (lf 1007733))) (node (node (lf 33537319477275) (lf 1008892087766876188) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 6936696422425988169736) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816747) (lf 8117306070738196004896) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421577519247) (lf 954870336271843392) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 9150539929242110165056) (lf 139100905971869) (lf 139100905971869)) (node (lf 1013431976714698912) (lf 6493974566855176880140) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304359002305) (lf 8707854084876131860516) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 120960238452816) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 117658348077086) (lf 57727649128485) (lf 57727649128485)) (node (lf 745539) (lf 16577101844) (lf 745539) (lf 745539)) (node (lf 16980484331) (lf 8560081961807954444302) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822230218758660702340) (lf 12080734260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071953480082833550) (lf 7084252369413516525592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120885333) (lf 14765416540) (lf 8120885333) (lf 8120885333)) (node (lf 1859795) (lf 6936696432321592819738) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569877) (lf 1008893187278503966) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526441) (lf 8486529180390187106332) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 8117360100739585015816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672121417788) (lf 8191201133424225517600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 53328528793625) (lf 1008922877850550356) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 9371954912317672259668) (lf 12953575599) (lf 12953575599)) (node (lf 13134568226422340206628) (lf 990868890009813004) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 9482770506747171569856) (lf 1062952873400696874) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 1062970465587003434) (lf 1138821)) (node (lf 864779649745649816) (lf 1144037463741677664) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 12013600776) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 130851279847436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1206980094170578948) (lf 3457381) (lf 140753461313646) (lf 1206980094170578948)) (node (lf 8560118009301034123428) (lf 126455514972206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465223) (lf 1112518861070893088) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 84672327663636) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84122774184073) (lf 16912572540) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 9371810764144247308312) (lf 1466531) (lf 1466531)) (node (lf 6376104027) (lf 1062971569863491678) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 8781442897289941483546) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719763613) (lf 1135014319756378152) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 8412670153098246389800) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 5903597691702104670220) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 792723697592254500) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 872488965) (lf 3326241) (lf 129754184122416) (lf 872488965)) (node (lf 6778429477) (lf 92369177608216) (lf 6778429477) (lf 6778429477)) (node (lf 9445602264933327044768) (lf 98415686270988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032805) (lf 9445732841830971326476) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 4093992973) (lf 136352327729216) (lf 4093992973) (lf 4093992973)) (node (lf 14698602707) (lf 2023466) (lf 14698602707) (lf 14698602707)) (node (lf 17248919729) (lf 9932455956) (lf 17248919729) (lf 17248919729))) (node (node (lf 85232590957989897477251082) (lf 1134990677303123992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759956) (lf 6862945485923151052828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 666607514460258312) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 8560280126788628873242) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915343) (lf 1116999922052169780) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074909) (lf 9297996781644673400884) (lf 4094074909) (lf 4094074909)) (node (lf 70925010214945) (lf 6493947545257412608012) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841345) (lf 108862657576996) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 127555966140476) (lf 1543626759)) (node (lf 11342766243) (lf 117658213859356) (lf 11342766243) (lf 11342766243)) (node (lf 663623) (lf 1071955127001006092) (lf 663623) (lf 663623)) (node (lf 7315742763) (lf 6936696425724523053070) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371454885892) (lf 3309953) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61026184060943) (lf 139653010145376) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 1062947930162167856) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 140747421515796) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069845) (lf 1116978477548462108) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023575) (lf 9298023790048298139676) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344028) (lf 90169080578056) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 10737762336) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671898730652) (lf 9298276011418640646208) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214430625952) (lf 8117288045344570212364) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 17249067201) (lf 9445795905419894161444) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 92919001325703) (lf 3227993) (lf 130855843250256) (lf 92919001325703)) (node (lf 89464347826474012186542088) (lf 138549069316126) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794253) (lf 1062947928283119636) (lf 1794253) (lf 1794253)) (node (lf 16980484301) (lf 108861181181966) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893331) (lf 12886040640) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 9150287705672744402968) (lf 1450033) (lf 1450033)) (node (lf 6510272537) (lf 16577790056) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 8191075029336124031002) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 1144001176099864606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622825) (lf 9298275991627431346204) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 8560136001704948105224) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 120957017227296) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 9371954913417183887446) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 6936768482219049484300) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 14764703786) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 1071978764487606314) (lf 1138823)) (node (lf 1008911880453079192) (lf 1144039662764933220) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 999897532694511624) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394310) (lf 8560181039900245147660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112160656171146) (lf 3195245) (lf 9445723872015111913552) (lf 112160656171146)) (node (lf 8560118009301034107016) (lf 126455917625396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6375989319) (lf 12013830180) (lf 6375989319) (lf 6375989319)) (node (lf 17248936173) (lf 9445426601454356086804) (lf 17248936173) (lf 17248936173))) (node (node (lf 101715094446217) (lf 711652313336627224) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337380) (lf 9150539907251877609496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 6493884492663606050824) (lf 14832853203) (lf 14832853203)) (node (lf 9298276040562678857908) (lf 108861986488346) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730829) (lf 878307492130979886) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094124085) (lf 9150611973642008690728) (lf 4094124085) (lf 4094124085)) (node (lf 70925010329681) (lf 5682263784414951669772) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887647) (lf 990882084149346340) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 8191291214212866113584) (lf 2483134469)) (node (lf 125906229469349) (lf 116558433779736) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 846775145632071692) (lf 811075) (lf 811075)) (node (lf 15638257893) (lf 9445804899425009385484) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 3288637453) (lf 123159530176596) (lf 3288637453) (lf 3288637453)) (node (lf 1744981) (lf 122057803939882) (lf 1744981) (lf 1744981)) (node (lf 15638077617) (lf 1071938082556952596) (lf 15638077617) (lf 15638077617))) (node (node (lf 6862900449933387776138) (lf 756690508633669660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515699) (lf 9150341751067296202780) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 8707529810309797806088) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 8781650062872800903194) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615247) (lf 954865384912748602) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 8265096210403906191418) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490641) (lf 8117261023746805940236) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889590881) (lf 127554355527716) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 8560280145480326545468) (lf 10134560903)) (node (lf 11745419427) (lf 138548935098396) (lf 11745419427) (lf 11745419427)) (node (lf 581641) (lf 990890333842407438) (lf 581641) (lf 581641)) (node (lf 15906726115) (lf 792711602964348942) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 139653278580836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976533143) (lf 1112510066856788028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 8707854076080038838292) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 1144000076588236828) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 9150539909450900865052) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 9127149576) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 1071944679626719264) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843104918) (lf 1116999922857476160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 8412679184486756958292) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 6493992581253686394892) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751809) (lf 990888681219162154) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92368171745412) (lf 3277149) (lf 129757136912476) (lf 92368171745412)) (node (lf 97318121824393) (lf 105564391079976) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 16577151002) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 127552879132686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 4362477609) (lf 6420223625954293252120) (lf 4362477609) (lf 4362477609)) (node (lf 794709) (lf 17181892736) (lf 794709) (lf 794709)) (node (lf 8121131061) (lf 6493992588950267789338) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682651) (lf 878300894658461736) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064422427) (lf 7896161313535881281566) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245099679) (lf 120955406614536) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224522429) (lf 130852622024736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625756967207516225560) (lf 1026938375871692886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 9372081019704308629600) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 8707655913298387664908) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 15972810794) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 1071965570347876394) (lf 548869)) (node (lf 106113677910169) (lf 1144031961552699403) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 9372063007504822370404) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099005867797004452) (lf 8707709956493916209164) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 122891) (lf 3277151) (lf 130856782774366) (lf 122891)) (node (lf 101716168319113) (lf 136350717116456) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832771277) (lf 1112492472791433248) (lf 14832771277) (lf 14832771277)) (node (lf 110621361574202983892762670) (lf 8707854072781503954958) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460905) (lf 9150341748868272947224) (lf 12953460905) (lf 12953460905)) (node (lf 8120868889) (lf 1062963873282097232) (lf 8120868889) (lf 8120868889)) (node (lf 7852433461) (lf 936833390257455130) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230797) (lf 954870334661230632) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 7822257249148155150376) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621479582) (lf 140746616209416) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513900345131228) (lf 8191345248612301635616) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3490077) (lf 8191201142220318539824) (lf 1335435)) (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 806222408020246540) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 8560280119092047478796) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3285391) (lf 9445732885811436437596) (lf 9961593105863866925062)) (node (lf 3288686629) (lf 125356808634426) (lf 3288686629) (lf 3288686629)) (node (lf 7449731087) (lf 1071955128611618852) (lf 7449731087) (lf 7449731087)) (node (lf 16040927409) (lf 8117288049742616723476) (lf 16040927409) (lf 16040927409))) (node (node (lf 828746454143238280) (lf 963853892469833752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 9298167903037351002136) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070875) (lf 8559919828922833928200) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 129752707727386) (lf 2089207) (lf 2089207))) (node (node (lf 8117414155484147122316) (lf 1144021519413788718) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 9372062974519473537064) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 8117234002149041668108) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099734106302) (lf 7305703376888051138596) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 8781650074967428808752) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 86871887822876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912925767) (lf 990890333708189708) (lf 6912925767) (lf 6912925767)) (node (lf 15638241449) (lf 8781316789903305113614) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 4093943821) (lf 139652204838996) (lf 4093943821) (lf 4093943821)) (node (lf 134705007206549) (lf 846775148047990832) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153052362329948336) (lf 108861583835156) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 7822257242551085383708) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 8117261021547782684680) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 738678302637850656) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282383) (lf 1135009370007896122) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 9298185936127558189114) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474209) (lf 9445426597056309575692) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002361) (lf 8117504231320823922724) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 129755660517446) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 102265185058846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 860169) (lf 846775146168942612) (lf 860169) (lf 860169)) (node (lf 8389501029) (lf 96766553096206) (lf 8389501029) (lf 8389501029))) (node (node (lf 6641530511650192507012) (lf 11678081070) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 5829873772398985314328) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 16577511494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 6051252716781923729434) (lf 2056419) (lf 2056419))) (node (node (lf 51131384602653) (lf 878307491057238046) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 9150593952646429409308) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 1071931485487185928) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 8781442900588476366880) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022470681) (lf 963886881576763476) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 8486511196778003169364) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 792710503452721164) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249018049) (lf 891816085010481194) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548883) (lf 3326223) (lf 1071971067906097194) (lf 548883)) (node (lf 123705863938201) (lf 1135030260728823904) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 806234502379896840) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 122055186694156) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171595) (lf 3514795) (lf 140753058660456) (lf 1171595)) (node (lf 128104984289417) (lf 116559910174766) (lf 128104984289417) (lf 128104984289417)) (node (lf 14832738445) (lf 936847139521822752) (lf 14832738445) (lf 14832738445)) (node (lf 17114718439) (lf 5903651739295679725588) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677893641) (lf 15436636262) (lf 1677893641) (lf 1677893641)) (node (lf 417811) (lf 9371756720948718764056) (lf 417811) (lf 417811)) (node (lf 991257) (lf 1112511168515915868) (lf 991257) (lf 991257)) (node (lf 16712114357) (lf 8117360110635189665818) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682645) (lf 1026927928699289640) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126003273486450842) (lf 9371810772940340330536) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338141) (lf 8560280116893024223240) (lf 6510338141) (lf 6510338141)) (node (lf 9335178535360133824700) (lf 8707863089876363362336) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3211553) (lf 120958090969136) (lf 1597603)) (node (lf 3557105701) (lf 1144052856904466556) (lf 3557105701) (lf 3557105701)) (node (lf 9445602264933595545776) (lf 806232303625043980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032807) (lf 8560289126291302236172) (lf 8121032807) (lf 8121032807))) (node (node (lf 95667109314694) (lf 3539315) (lf 9445804943405474496604) (lf 95667109314694)) (node (lf 4093992997) (lf 117660629778496) (lf 4093992997) (lf 4093992997)) (node (lf 15034097868) (lf 417834) (lf 15034097868) (lf 15034097868)) (node (lf 15906709713) (lf 738671705568083988) (lf 15906709713) (lf 15906709713))) (node (node (lf 32437673631771) (lf 1116976279800709144) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702322458773) (lf 7895918118056491204636) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 6493893499862860808200) (lf 1810525) (lf 1810525)) (node (lf 70926621024313) (lf 8191291202118238208026) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 52229017165851) (lf 1008905281906409524) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362575901) (lf 9298113871936450363438) (lf 4362575901) (lf 4362575901)) (node (lf 8657838161) (lf 5903651734897633214476) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 103365099356196) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3424567) (lf 114361826410556) (lf 1105927)) (node (lf 3154452519) (lf 102265050841116) (lf 3154452519) (lf 3154452519)) (node (lf 126457193447558) (lf 1044933529236733964) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 8117261024846317568014) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 936847140595564592) (lf 134154714497172) (lf 134154714497172)) (node (lf 958563) (lf 127553281785876) (lf 958563) (lf 958563))) (node (node (lf 51129505521691) (lf 1008892084880957468) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 87970057289736) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816731) (lf 8560027928508030550048) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218076311) (lf 963875882702389312) (lf 122606218076311) (lf 122606218076311)) (node (lf 864795044787683484) (lf 9150593972437638709312) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1153045214564941984) (lf 6936696424625011425292) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067257) (lf 8781641061171104284708) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1122313) (lf 3260753) (lf 122059750096976) (lf 1122313)) (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 876635) (lf 936847138716516372) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 8707655914397899292686) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176731410574) (lf 7822122132363240767512) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167513) (lf 16577691740) (lf 5839167513) (lf 5839167513)) (node (lf 1859763) (lf 87971265249306) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 1116979578335592478) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 9150611967044938924060) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 8781442887394336833544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852565098911132447113276) (lf 8707709967489032486944) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 53330676293663) (lf 1026937276360065108) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 8486529211176512684116) (lf 12953575583) (lf 12953575583)) (node (lf 13134604255219359170596) (lf 1062926485121482764) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162371) (lf 1071960072789655594) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1071977664975962154) (lf 1204357)) (node (lf 1008894837821505688) (lf 1035953271707844708) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 16577003528) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 140746884644876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 85771370446980) (lf 3539301) (lf 9445804931310846591046) (lf 85771370446980)) (node (lf 8560081976655523119240) (lf 136351119769646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6376005711) (lf 98417296883748) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 7674539170375017906196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929289) (lf 16913031292) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 7896161310237346398232) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 1153057309192093790) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 103364428267546) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386137229) (lf 1144021519011135528) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575931) (lf 9150593959243499175976) (lf 4362575931) (lf 4362575931)) (node (lf 6510338129) (lf 6493893502061884063756) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634747966) (lf 846766893926006820) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1409359877) (lf 3375401) (lf 130853695766576) (lf 1409359877)) (node (lf 99517145063587) (lf 95667712540696) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602263833815416992) (lf 135799081615372) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 8781695091172493295628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 7315365931) (lf 138551351017536) (lf 7315365931) (lf 7315365931)) (node (lf 14430134419) (lf 114361222430762) (lf 14430134419) (lf 14430134419)) (node (lf 15906513073) (lf 891794094777778196) (lf 15906513073) (lf 15906513073))) (node (node (lf 85232590957988797898440714) (lf 1135014318682636312) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002839869819446395028) (lf 8264898035527627112476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 6493920521460625080328) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284664) (lf 8781641055673546145818) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614550798358) (lf 1135014320561684532) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107765) (lf 7896161325630509187124) (lf 8389107765) (lf 8389107765)) (node (lf 123710025212113) (lf 6936669403027247153164) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023808609) (lf 114360215797796) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 129754989428796) (lf 2617368583)) (node (lf 11745435815) (lf 123155772080156) (lf 11745435815) (lf 11745435815)) (node (lf 7047094343) (lf 1153019920293822476) (lf 7047094343) (lf 7047094343)) (node (lf 7449960547) (lf 87970459942926) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980840616371656237060) (lf 10201686040) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026049810447) (lf 126459138850916) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376054855) (lf 12617932860) (lf 6376054855) (lf 6376054855)) (node (lf 2056437) (lf 8191291198819703324692) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025421) (lf 1116999920441557020) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 9371810766343270563868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 8117306057544056471560) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9372081034554964132026) (lf 999887084515049504) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592719) (lf 1026927930309902400) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135011022429913244) (lf 9372062987713613070400) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6913040483) (lf 8191075021639542636556) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 846773490995822634) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92919001325701) (lf 3178845) (lf 140751448047696) (lf 92919001325701)) (node (lf 97318121824421) (lf 139648580960286) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 135800021139482) (lf 1925325) (lf 1925325)) (node (lf 139104127590605) (lf 114358739402766) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 3288719401) (lf 9297861658262689251352) (lf 3288719401) (lf 3288719401)) (node (lf 991319) (lf 15839158380) (lf 991319) (lf 991319)) (node (lf 8389599349) (lf 8560009910810986151962) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397525) (lf 1144021518340046878) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 9372062967922403770396) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 8781496930589865377800) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 122056528871456) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10625612834976808796184) (lf 1144030866671910996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 9150612004428334268512) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 96766418878476) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178761) (lf 14898937898) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1071986461069115434) (lf 1204359)) (node (lf 1008911880453062808) (lf 1117019164512288870) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 1044933528968298504) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 8781541968785162420236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918820095354028164) (lf 3309933) (lf 8560289163674697580624) (lf 918820095354028164)) (node (lf 3959808043) (lf 138550545711156) (lf 3959808043) (lf 3959808043)) (node (lf 7449731143) (lf 16577232932) (lf 7449731143) (lf 7449731143)) (node (lf 16040960209) (lf 6051252713483388846100) (lf 16040960209) (lf 16040960209))) (node (node (lf 101715631349897) (lf 878294296514854936) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 9298113859841822457880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 76974940848136) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 114359544709146) (lf 991351) (lf 991351))) (node (node (lf 6936696433977169445004) (lf 1008901983371526190) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 9150620980841263448104) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 5903624713299868942348) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358756543) (lf 1062939679261016100) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 8191345257408394657840) (lf 2483200005)) (node (lf 125906229436549) (lf 117657945423896) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 1112492471449255948) (lf 1630403) (lf 1630403)) (node (lf 128108608659625) (lf 5682263785514463297550) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 7315267621) (lf 125358553464916) (lf 7315267621) (lf 7315267621)) (node (lf 6241820755) (lf 135804584968234) (lf 6241820755) (lf 6241820755)) (node (lf 17248690353) (lf 96766955749396) (lf 17248690353) (lf 17248690353))) (node (node (lf 8043492070650799079562) (lf 783712106397941788) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 9297915703657241051164) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 8781316786604770230280) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615675) (lf 8781695098869074690074) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282395) (lf 954870335869190202) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 8412670162993851039802) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025113761) (lf 8191048000041778364428) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889590849) (lf 129753378816036) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 114362497499206) (lf 11208302727)) (node (lf 15503515811) (lf 139648446742556) (lf 15503515811) (lf 15503515811)) (node (lf 7047012361) (lf 999897533097164814) (lf 7047012361) (lf 7047012361)) (node (lf 16846266603) (lf 9529802766) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525703317) (lf 10604339230) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524477583) (lf 136354877866086) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 999902483382517820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 8781641052375011262484) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 783713205909569566) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543129) (lf 9298113862040845713436) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 936823494652805128) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 6936768493214165762080) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140627843104910) (lf 1135012668542779456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 9150548947436481200212) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 6936714439023520940044) (lf 15504007331) (lf 15504007331)) (node (lf 17249050849) (lf 999895880608120874) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 756688309476966532) (lf 3293533) (lf 130856648556636) (lf 756688309476966532)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 891811142845382682) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 129751902421006) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 14362435670) (lf 14429642899) (lf 14429642899)) (node (lf 1369129474381430824) (lf 7084306412609045069848) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120967253) (lf 990900781685899334) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 90170288537626) (lf 8389566565) (lf 8389566565))) (node (node (lf 86322065875085) (lf 878304193193394216) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665770) (lf 8265096195010743402526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612319) (lf 122054918258696) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527069) (lf 140748226822176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625756967207516209176) (lf 1035945575126450262) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 8781442889593360089100) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 17180917802) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p32690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244407b84fb11ad24360f2835f081a23d2429c091011e1c1e1a1833f03b11036048808f23190d7e0f2835f20721ed420691591231103638388de87bb0f741f08963109a25d21afc7af0e0e24340f28091011a023c46f915903b6157448c87210e7a214c1f0879911ae232c0f8835f119a236c42e81a507261032429c9190e7a1c8404881e5011e076c2ae808d01ee076419f83db07ea04944788fa70f320c341cd88db119e23144298381231f052c0a78df89f4f024404780f703b20f6c0ed855d12324644390873d0f32217446688ca8e0f24341ff81e5012202340d483df1f4e1ebc0f58dd7034a06841c980c501ba037c47688f906b21c1c18f912f08193e9e48690390f6a392c0d483ff03ca024404681eb1bae24640d0857501be463c47f490d8052009c00a801d234646942dc903903d61ed43df891912221c9c2ba837721f623fc39b864b0c8a190438788e3048e2424227890d11da08cc2238fa6a34b468c788c8df1c9702440478e4b1e2206ac7354e4b8122023c0d781b31c95468e0f28091011e45640ed85b920721ed448c51a1a286276a8cfc72506ea1cd28cec519036a04ca8cdc34d0869466614f899ea32f084421951958e6e15ea8c9c0b702654646048808f01ee03740ec88ed07ea0fbc47890b511e9463e27588f8a31b0fbc21a834303b1462e42e90b4a31304cc86787faa30f143446b51858962138a8c1c3f905d246061a881d8a29b023c8a6517f83ca02440148027002a0074047917d03b616041fe81d921f2240c0fa88d6a2fb237c0f7890283d7237c0f588d6908f22e4423517b919a21428bcc1ef123945de0f581f512d924ce50781f5126545861fc82e89baf236c8b088de9b2b0244047808d1bae36bc0da8d94a2eb056474a51738c8e3d5a8b8c64304b545be17c88e6a2db23d448887b91231096e12d8620a2d70fb48b351699d4636940a58e949d37052c74d5145a28a0c7a8b3c25706020ba2324c7250c921cd24e4c7251391459638886710f0d454e1f78434a29f192c89951478e22451a883c36d07e20c1c217457ba29e15ea0dbc1b70676441c415514fa29e454a8abc16d1b7921361fb91568feb1fd4426431f86160c7a8b1c7270e8a1e928b0c1e911e9457e18883c906ca1c5419a515d922a1efc47a4839915620e28adc43506820ba28acc091011e15e40ed515781220c4c3a88390a2ab372c6f6814f1b65454e4f187c3142522de45c88b6a2a31c443c5496583da259219cc3110671453e3db87b913a5453634982ec871302441898388a2971d143c4514986220d9419a51478ce21e228a2c8451169450e8a18a0f0f7e274a8a1c7bd0f86277a8a0c0f707fa07620efc0f707de07620edc1db069a077a89fc1551b5d44f63fe913b917e20ba7abc7110ce21804762c6e70f0d078e1fe81e29d273a4c0ac8ec49deb3bd41be8f56a2731c543c551379e6a389c0a58f88a26b1764300438987d60e220f1c091011e040c0f151338e4a1c3c1b58734a2631764310512f90be21164628844a25b1d443d44899919a2262747c2630d22188a4e4c7090e6926960b28e8e92bb02444ae8975134a272409783a3053e3c0a895c6eb06ad44a638c83369d4f05640a58ea683c716040f150c586264312893c3130e4e1d44379512585723fc2199c31106650cde18883369ab340d43af902e9a5f023c6978d5905ae35ba514ca291fc60b2c6f34a2985620acc6fe4a25944a28a43da89da9faf0b347eb512387c60a7c890c73f06ff0c341bf50c58ea243126eecfad1bba0ae47ca511f8f822892177c7450f4d0bb6176834b05dd447607d8126a23708941334817914e205a5c7c4b1099d1e46290813e86630c44198478d8f221b5c3c6499186261d2c1c749858e5603ec25884e08c170c4c1c446059316264427f8984886f1ca412f85df0c3d04ae30286d90c15048e0958343024510ce21b833f08652e365c78b8b0f6e2e3288cc7170c01445e3eb83f10f5144561b9829aa227012486451118316109e04680470131105e213841706ad443e04684910092026a886c36d0536442e1a5842ea213123c023819901312e5e1b8873a96072e5c3928b0321f62e5a883c8b9109d441621f844ea2071c941ba873a8af728a450587bb13b5134e395868b090a12d42bd874f09c20d343d444cb89961b6c26951018dae1ba4264483f915620fa87fc0fb02510a7612d8622852f0a5c1a0829ca1f303dc07a8585090200c258ed0f9163a2c8c2748b24a1fb038c26750fb86ee1cea87ccb17164213b458c4b1789e613fc58b50f7811e02ba87ac70b0e6543ce04780ad015e01f403d810307f20dcc86350c9811a4322878c365086143be400887d914e21f2876c65b090943ae29186f2a1d31dfc379483d917e20f2873c2d5014d432e865883ca1cb149c24250e38e121cda053c087014d4386147807ca1bf01f403d8373052943761b78434a1b70a0c03e50d9821607e286bc28b00f91f2e1fe87450f9543563fd90d3917a2012868c11706ad433e45e881aa19b2074865c8bf100d4326245809a8f971c9c2bc87cb0f51431e394825b06ad43161fb8390a1870fdc3a8838ca1830dbc1068124a17f098c31250bd84b6187a85cc4ff0a1a13cc85c50bb86b20c2c11a83a9063942e658d8bdd216f03ec270445380d2114a85ac359072a1032308c5d70c21) (ReplayFast.packedGroup 6 0x21341f8914d11e210bc473889d0aae236c29a829f1fb922760ca829f1fb616a47ee485391e20ef407347f9811e45aa3edc8b10ff107b623c81ed095d1f4648887bd120507b60f5840d122a16fc3e882110b8a084c1058091011e07b47348f0f207e06d446f41ed802a007403d90390ebe1f6c429869f0d5e239c697846703d9214e0488f1302b2236a3edd039011e0bb41f682e90d3e1a941a99049172e1cb448847d1922a103481c81eb0122023400a8025011e36d46cb8de70fa208442df85c50426082c6fd8df9036a1d8c3af893b1bea37f40aa8da101ce0ef44b1829f0d3e0bb44af47d1811a379c0488db5122a103481c81eb0fa21f6c6fc8195071237d41be88f08fb702346f3808f1b2e1d7c6fe869f05da37fc16b85a5133d1f460468de7011e365c24084790aae37e43af8dfd0d3e0bb46ff82d7133e14d449f473b8e4a1cea227c3bb074a250a206c1eb08460e2448a88f106be113c10183a511be108c1af84810122023c7858e65081a06d448890270fa2161a227c903122a120423c855711b614d41d39024881b108c1af8903071223c409788db041a461a1afc38911e20244108820b11b6237c1d3812f1e1507ae0f587eb03be3d4481c915b06be10d41f588e7053e23c21afc1eb06be0dc48d2891486bf21341f8915906be237a0f5c1df011e394c0488eeb03d606d47b281f5109a0fc41afc1df1ea20244775808d1b9a009c00a808f11e20df40978f5f11b60f1c14f82b111ce3d248b3824083d7077c0478e531ea2024446f81db081a0d7c0fa879d11ce0b5c7b341df83be245422781eb03ca0f2c3ed8432889f468c0f581e510a6113c3edc7db03d607943e681f51e21214e8d387db83be24548d181eb03ca1f8c227c40d11bd07d6240858722ee160a0f5c1df03d624520f9c8bf113907b6047896483d707b40f281eb10a6113c3ed8091011e12040ed8583020607641fa83db0aba23fc46581f30a12276a0f9c1eb090202440f2808f03b607b422785830206214c0f981f5123a1424497491d824a14244a980df09fa27c2465c9d31382282c50987410e3e143c2818799125227a4465812501c623348c589ae91ff07b40f281eb10a6113c3ed87d920711f6e3d7885d0af5113e0ef8915089e07ac04881e5011e076c2bb885303da23fc81c87db1222463c46b48ff8f5e45b442ec72521c5113e0f6891903d60794048808f01ee07641fa88f10e821c840ef891507b60d3c0ed855d10a6049422790390f3216e4465918d119a236c42e9190889f1ebc0f1916c86bf0244047918283d707b41af88f52072077c240844f1c96162c48c87b90e5607ac48881e31229113e4ba89730f7225bc39281e303d50d7e0f6848106be161c788435f91ea07ac3d781df03ca02440468f1111be375c48a85b907be06840d283c50fb6031406f80dd072623c448888f911da0d8437d90b5225e0c7a0f6c1df03ca024404781ed0f921f4c4ef8a0f03de24cc8a0897283db07b48be81e522b207ac47a41ed83ca07b48ac872703be237c48a8e4b0aea078c48884f711fd07b681c85b322fe274a0f1c37721c5077e1af891d03be274c8bf891d06be077c4e981e503da078c3ac8481012200a400e808f1426249c3da81db10a603dc0ec90390b060d3c1a5844e83bf07940f18091011e24843ea81df124f24741af848112da161c725492183c60dbc0f2843507e243e248ec9cf03c607b41af875903ca12040488029003a023c48e81db10a603dc0ec834f06961e7c1f7844f0b05247648e81ed06be120404789210b0e1aa4176895f0b36411c7ef82d71cd5248648e87cf0a1225ba48ec35f090207bc72585870faa14243e789da83c70d7c48e892703c624843ea896b139f16cc81c496b923a0d7c49381e312420fc442681e5004e005449489c112da392c0f3894d139e1e74219915b12d5273e047884d13820fc4013801505da1f54219896b886a0f1c1b68241233226bc4c5822f1f2925967f08e6d05ae412a493c35f124e27e427c8928924f2594278892692cb24740fa85b30a1a13d481c8a010fa2273a48ec35f03ca1204048808f12ca160c0ed8e4b12d625b427a891c92cb259487c835f03ca12048bb85871c9625b448e87e70a1a25ba8bbc091011e0fbc08181d892cb07b41af875903ca12040488029003a023c49081db10a6160c395810303b20d2c4b2844f8fda1aa435c87390db61b64271861f089d25963958029003a40e42bd91950e761b6c2718641089d248649089d322ee24a2490c96522f224824b2c1f512c946a6325919ea2fb45fc47a50f986be07942409039081a161c725896d0f6625d27d3c3f10faa10d20f6c35f12063e9c87c81ed11ad43e678891a91f4e0d7c0f290f922f93c460f28091011e076c78841ed811e079404881ed11be0fbc0ec810309ea23fa87cc36f21f2037c09251a986be1d648d3c48108f2236c2ab918ca1f300a40138015003a03ec87c517d86be240c3ac848108f2154447c85310b6240ea7d3c35f03ca240c47a87c122fe45f40fa81f310a6235c46d80f71f4e04928d2c9110f6224621afc35f2347468c0d580911e19468e0478e66a31f13ec47f435f86be237a8adc08f07da456a8c6c091011a463c6da81651e1d2436186812f07011fa6186838086bf0d7c0f28091011e076c2bb890d11fe23d41f787e903b2)) (q (ReplayFast.packedGroup 6 0x206642d8818901f216c407484f917e213a413c88f104d2256455889491232314456488b918a230a441c8c5112121d644588d490cf22c443a47f1917a1fc23f7c8bd0fdd219645e88a090c722f444146d3915e1b4a238c86708e1213e43284708fe3218c238433b909e0cea008c7f100211fce3f980108fdf1fbc00851998122023c0ed517182f2026423a813e83c71c940f1425b8e52096a898c72922e1209625b882485df1c9c177464986ea1922747c7291d1d445e3949130a20f1f5488350fb8e4e445a3c8c0910f2143d639290faa17f1c9487a4b978e4a2e5a14ec729053905060488140827b024409e41438122050a0a2c0910289112e21f844a8167023c0594453887e114a3d2c7270f490e461898390871f0c4c1c747ad8e4e1eb23d3c7270f4d04fe048813e8977110425d4097811a025a39cc7250e711cd639287348e671c9439947ab8e4e1eaa061c31701850cd618883348c431ca431050bd8e5242fa312c7290c491876394861ca1771c1485d50b78e5242f230fc7290c3d188e394862288a310fc228444d887e11322f1c4430bc508ae18a822a815b023c056409b811a026a04cc08d0131259639590b689bf1cac26f44e78e56139a270c72b09c1139639584e487bf1b944b243dd87be0f72453c6830ada2294443c8a7110d464e0309191808a436a8c7c35702360c9c0734f2d8a3e3cb28c6c061231704648c4c04300f5446e16f911aa30f0b7c1ab48a9911622a28c2c7950d0523fe28d85bb11fd460e0258244a2ff017402f835692df0234247896ea2fb0ae47f24d97811a123c0c98d96a2f30b2c15c8f9681070a3c040c0810026020a89dc7670a79233608885a703fd0b9602188cc84970a241ab42438496006412140af811e019417280ae9ed707341ab4f2d8a3a1bca148c29106ad207645f881c9de33cb40ad81671de13cb67c0814d1e5921e689d88789e67023c29381d31e65373e7b58dcf1b6e053c7014f6b9ed6052c0b28f189ed73dac0ac8eec9c870b1472147fd917e1ff28bbc5bf095d45b62048ab0a2d711042424e07a2d6390c703516b858a0aac7f64e4fa0a21d7c82d4e43855a37a271fce4302b605b471f4e439c86054c7274975812225d2861c3132185459e4ea89e50f6e27728adc51b0aa53cce09f801f01592ea65d48e2502b636fa5d4c15702de3cca5d2c74f0f512e665d28b990f6e2ea28acc05b1cd5442604691089c630b0c718511f87de447c0f0514d89160276046809c9b5f36bc0b1814d02ce36f26d7d14d02de056c6d7514d9baa055c7795143808243228a0c763156d44be55c8ab10f6e2ad2058c0b10d26161a896c5ad0a790e36189838c9eb70df47ad4def85520b046f7511f868610b2744c7610ece3a2287cc0472191438e41881f6a16b0d04175481b9036034445e8810a0970234056904980264322813c013204d22b645686d2a08f0084122502780420902812c0f7113d3f9e08881f89fbf008c2424fdb944a21b27cac48b095d204e45f88129ecf0d342164f6590023d7e41881fe9ea316dc24384ae9e93043406844e38b061cac08184e2902b22c440a4f1384ae0baa500c08f12da161405684b114010e2e189838a9ca7123c7294f11821611ac785c1f71dfb206c45e882c8703146c1c04eeb80b6010403e483590b620d2760c72b23093a4604780b09cdb100c0fd4e6b808601fa734c32706ad394e0468e529ccb063c2a94e5383260272725c02d090937fe3d185869bfb011408f8287010537d62438dd78b8a12ba6e6c74b0715368622186f29b2f010404c4d438b2614f2235c46b08d2464a401c85b100534be08c80e8945b016c87b4831914e20c2512c8bf10f1280603184e293f3148c4f8c72b09c525ce0478973002602b24f4c51b0b0d278e28d85b90b0d277e1568fe693b71c4c3c4499f811a267a4e7c09101761e424e0c08f133f016c05649758176149c09f4973891e023c4b7c193013125b639587270b1525ae39587270b0525961a386ef0c3d258e143807e9287065410f493f8296232c05b91889043229c410493b8b623742499c5b11ee924be0309104885310642148356925311cc23c8927862e0c5401849218b4616c47c3491d8c2a4412420c88b108123fe0e4858491cf239c47f85970b46429a47fc8e7213a163c85048e78b3216bc2d29098813f009400b8491013d2336148811d00fd232e042803b02ba025244fc07d00f60dcc09248698386071c1ab48539116227a428c3730251213623f85848d171a2c242482581fe1382402c72707ee44b23d4c7270f511fe618880dd06d20cd23fbca250fee277c3d889e28fef1ee43df8a2c8fa3201445e87f68e6f46848a1911f141510368ae8910870316ec2ab435f90d211c2108c80310b621ca0f6c7250e6d07ae0f58091081a40e448a81ed0422084c105835f11b6237c1c9841d08221f44297838111e20c4c426839112321b7c36b87b10e6e24421c0c8d703be024400a801d061a1cfc1f2812f1e020e0442888cd104a05cc0878d4300f20a7c3fc88e68fa3236c048808d002a00943e8853711f2214c478812f1e0236d40b58e9101ce0ca444ec2b11df9214e0488015004a0c4c1c883bd0dd21b5c07384cc8fa3236c048808d002a00946fc8f0f02a204bc4298ec083db24540f6840d207207ac240847912061f443d983711232) (ReplayFast.packedGroup 6 0x43be0b592f921de14ea98dc06108994a8e04592a28ab712f42c685558aaa11d42ad531987f20baa98bc48b01314a0e16a9282a62b0fe41fd8586a5f71ff486992fb0129040608080f700f54c4e02092f6a6231e542b6530f833a0272986c01701314c2e0be8790a61345fc03e51db8a2e476a983c4c323954c160de80aca60706f44e053018922109a108c211095547468e8813ea5ff047497ec32501cd4bee00080a4a5f300ec0b58094a47f042c0a480b701a2204486990cf247d4bde248809aa5eb0904122864522654bce3d587a5067e1b5c0f652f18d224bbe131861ea5db149c0a050fb8aea43ec3748964a5d700c4493825d06ad1d1e3a3874909094ba61f48796a5cf004c010824885cf0b9c972c1c71d214b8e030891ca5c3019c87b52df8e7a1e5a3e4c7c907f61a4c177468b8d161e9a96ec7150ff14b6e95c80a6a5b31d143d44d438a2a350a96bc51b09094b56024809aa5a721342c183fd0f4d20e641c8848a5234a448d152d18a361612967c17d0a42154a966c47f0aa54b2e01a92c982ca0252963c52102854b160ac85170a754b0e238887d0a714b060bb81c12345485e2939216a57f07240565287a396145494352bd8392086a95dd0d523f14ae64078872a56f1de42a8484f8a2e213a8f5c0b723d54ad60e490f2a5670da409252b1a1a64a9a957c52703c125d60e98974a55b483c2b552ab89ae15aa954d18703ab075405652a780b2128405252a5808e05fc04c527b822249ea951c655109d4a860eb899ea53f15ac26a844ca53b0bb45a1529b85aa02a2918c143246204fa457c061220a22bc22650e7894e439a94cc48f030e026294bc75f0b5a150294ac35d0e614a4e1a882ea8ea302dc92d43f78ea20fdc3d3529187ea050a947c1d3133d4a364458768a51701ac30f844aa49706cc2ca924aa51320641af528790fa11c2942d1e72476203c44052838356129c0548681250322a4406523f80a248fa900c81d24014096812807aa4ff06ac8ca527da48e02a293dc0512499177e12f85df045549e61ab811d22b149de08184e4852309fc14851c58a2e496c2ca90cf238949d625187f0a30f02b48c390f6a4e70da419a527190322202937c4c5243149b627781f8a4d707540eb8356a30f0fe48c351e78b2a479a934c18324cf02ec0a15265890a050c3a9838aa4c7146c2a8526189b612ea92fc23b00611b4e42c86d2a4bb0cfc0ee525b835e496628c81329ed707447b552578a2e06ac0998efd03f1475628b81ab23aa04ca92ac11d22fd494e01082469e93130c7a4525189fa14140fc524f887e43b2926c1b30b36492e91d924983f2491e418880aa48b011403d524380d60d5a91dc4a5247549060918a30a47f06ac23580a4a47b02dc068523b8366029291cc3f5071548de02c84a10356052c91ac0a521aa0252919c48d0efe131c2ac50e58cb60244872523187ea2182917c369025148b60208098a4571244914c0490131489e248809ca44b205c4005223902a207a904c70f2411488625281b50151487e11b8030a43b039c38d80e8a43707244e052198cbe19743795217838204fa90ac0b702a2224a909c241048a17fc19a50e9891a12142ab865f21d1484679686f30cbe1212907c84f110948362528f10a41747bc3e8c7d100e548261b581eca30700ac12240f1a3060cd2075c0f1002e03aa903c5290de545ae3bf87731e5a45ac379520587e62182901c15123a54806442856aa3ff09f403c51fda1a202023d6c3f70ea21eb28fdc5d90c3d47e625382d71e2147de056806306ad47d625884e0a3e7010404d51f18d62181a8f7c4a7238147b6410847085430a8409b50db808a016c86d51eb8a320d7c4118132a3d3145c09b51e78a2a14ea868c11f21a1041e26e8106a39714548e551e5900602528f1c7fb012947863968be8a3bf012404b51dd8f3a160a8edc0b702aa04ca8ecc0fd020200c28ebd0d301494756410880b0149474e05b8132a3a306fc0a191cf8716218437486d7099e15628e6c6150895472e2c7853a8157433405551c980c200c28e3c0130159471643b853aa38745fc03c51c180a2439a8dfc177234546f608c8080a3771ba44f8518b80b6462a8dcc225006146de3cd837f11a7216446951b5822e09f28d9c4c30a7546c613e8080a31f012c8c751a78232469a8d6c06100f923468678517235a04ca19dc33b11a146be8678517026e46b600787f0a357145c05b8136a34f0a0c04051a5808a0a0c03c51a3817604fa8d0c035012939ae08c8e6aa33b0b8c87b519580a2029287ec11302360d5a879c2e31d213c4602880a69d4f019c0594dcd8002029a58bc75107ee0e2a49fc1b51126235600480a4918b00ac07348c38ca20b5434148bf80ce247245ec60d220909f613e828d06ad22e603380ac91631ebc8ca48af80b643ca456c089127d22ae0a48f1091430b0c721489381124672447c1511d4d1e6638d90fc8e47143458b46118e461842152c08b05491cc638f87308e431c843cc479b8e421e6a3cbc7210f2d04e60448138826302240984137811204da09ac089026904ce04481328153021c054431d86160c72190c30b0641028e04380a28157021c05540a5810e029204ac085012921861898dcc90b3218442c483b90c220ea414c86110510cee45c833a90b722e444947f390b61fca411c85b1045))) (q (q (ReplayFast.packedGroup 6 0x434c05b886b1da2011c98b9073103f16ac25542fb894e126c84886a920e5064e02881470322065c7bd8ed103564ecc01b810b016e207c41091d50fb6202c455807305f6028a09bc1931e4e04dc245936483274edc0c38b01009243249b24137a76e04dc82b819d032504de5499035026e3dec9db8147276a1634037839308064f7c83e91091da2042c0ff882f103a1d4484285b9232e048c51d53df8a5e064e96a8b00826f4edc0c98b010092026c9db819120ae062c768819320fa122c83981371ff54ede9db8f7b27ca4ed42e29364a76f4f7c9db53e788fa1a629dbd3e5091e2a4c81a81e500de3efc1358099084e004c768810b0246117423393b714694f9658093df80924c5c9b248cd8806059c46653d78d46422a86cc16121b14eee1ff83d8a76b3fec5499035276a122c23a93bb0092023404b93df20ae06440c281971ef63c9c76893d7035206bc9f29084a7af123c83e848b20e616ac9eb8efd23b54f960588587015a3a44363879f27c3019417553df95260aa481a4137828e05e47938517016e0df409b882110de4e2c22c908526da419a9ddcb01091e4ed6257936496032c047bd907d277641cc24584af27be1634549903500ce4b8445c9105089a06a434884d50aee424484284a30a2a15ac446883527ae0272580d07d27c2421428a8b0120e6164424b938b10d6218c9da93e380ce22e422681a909aa15aa580d07d152640d47df826b091612bc8888ed10996043c261845d08ce419c845806711724414104864316014f869b693df88ba419a9eec2d11ff54f6e3148a8686630da419853d9854e3fea9ebc14703f239b40859057032e3b429eac10d03f14f4e1158030a77b2a4c81a8cf7115e01040228e1327230af47df467f80ce21c49c888a908de19fa549ca9327791a0e34180a6a77b4ef49b34a939ff64ef483993d31c262a4c15884551f7e419c02291aca7a74ef48398a93008201f403093d188aa419a9e7c4c3151d4506297905721261e3420391409fb73f6c29e41b185c64b8202ac055036202929e6cffb1c260ad482b53bda77a360c35e93b0a08f004c8234683901a22a434153cb804210dc88253c98cb23fea9e3c63b15094ef654980810d7a1afc54993bca78b176430e53bda126422c87a845b0e5a419c030807d008a2a1c095863915b12d765f4820f16b92a4e9de8a9320e54f0e2338d82a783223440780a4953b3efc54e8e12a77f116c83353bda776360c147846121154eee03793b989524d9a9dbd067269e422a9dac45920cd4ece0c281971e4e3b440d580b726f52a761588ffa95270c0c35e86bf0d56422c8488a9320ce0a74307845f1b060a0c7df812b15ae08d454e914f0c6a2b7a549d2e11cfe424484593b11b060a0c030812b220a42dc36c919f1ff60b5c5498635152d4ec6233908aa75f384c9d6c2ab1ff5250e20f8942a7570df40ad8136a753123c0c3922ca74f06ac0fd882f105a207486980a9014611a40048132a74b02fc0dd813ea747064404b53a182ce39b29cfc32904814e760c08974a737063421183d8a73309e41128240a72f0b4405353958bfe17dc37952db80a2126c16892db0955229e05690f703520b3c453539384224be29c8c87110d622a4431856d0ad206a426a80b308a20b3c3068684a71f081445c538d8c1a1e4c342538b8b224e2624b84aaa70f108c20f86c8a70b126424b9086a7070da40718126a70312642554e4b812214ac1c38e4aa6ff0914121822706561bca9bec05b204a27029bdc517029e04ca89dc1670b2a145489d529f8a2a218c8698595247606cc027929ea6f3123423f866d0ab120e62048838a6ef02b410e806300ca10a29bac10309c14dce0de88b8913f01ec22680fb113d4dc60b2936f8a7a47968f28880a6db072445c52b78a3616e495b536b891648b2921c06924852f3607b858497972f2c28184fd179d2f2e5e5850917993e3e2d985991f1d20e62d981fe864320e419053698716050a9b3cd8326cb118c8395363887e1212575c31b15d54d86033844c88630dbc218535f81f627c29aec34d067e04a29adc49b0955220e44188b49c97392c0a1535994b613fc52b5239828648e409f53578056091a929d25300f14d560868a3ca6a70e5c54d5351836a46529a7c64322094d363c287830c014d2e2a387130f0d4d262bc83fd0f554d1e72d8e7f0bce39f29a2c48f033a02625d9d10513e10ed627084f4875f0ebc1da83a317653e7e1668f9e9fc70ad41608fd71fc54d0e0ca83d49f3f0ad41638f9ea6830b0c7cbc2ad057e3e5a99fc46308ba417a7ebc2b91fad4cbe071932e81f3117483240f581f203d4018533d8936029a99dccf308ca305299cc69122094cde0ca93358efa155249fd0cf21a6129449f533386363902998c0ff00614cbe38d83369f470b341658fa29f5b4cbc81482c71f594cbe16082bd1f652c9639e92df0ed62c8e44588ce96432c949978b210a122c8a997c50f0a162fca592c4f109ee13e4592532d893602a2995d06f036a39da94ac6fd25294ca63fa88c89b1345ec4604b1d80d24412391c04b01cd140605c80e689f7116c23084671b1113d658e84fb0a0213d42778be88a032f7c2808bf289f7141c39184fb17b54c9e26190eea64b194424c87f0a3af01448eb87faa64706a426a856ea64306a42c2531f91aa04ca98ec37b0269) (ReplayFast.packedGroup 6 0x224e2478892a7670f1c9d953fb87924fea997c369265d512e07d8ec0904b1cac41246498e161922a24c795288f2b8c55c87bf15c9435e02290d681e303c4121544581ee0782a21c52102fa155a985c209261551063c29432a87f0a2c040543d8a2a15aaa1dc7530cc550e62c99310902f012c40b430f861e0c348f453ed808a4fb231fc5d90c7e42daa1bc51b0b76154a9cfc04b273d50d62d484aa902f0ca48dc90fd0e45004640b8010939f060c4e754338a4206242ac543182f60e0c0df813ca36b50c403d91b500f950c602f805d236343448d8542f8382149c0bd813ea85b0024417881301a150ae2cd84d7093a15aaa14c9c1263228b2a13c5fb048950961bb81eca8474e941ab54218b624f5244fc04100c2227aa0fc0d90061150e2a184849cd346e4734541d80a248eaa0dc4851b4311046d0475182921d4291ec149247950663868732a583149c960529f894a4a7a8a0c1b3094a165428a9140a82f057493d5415841201ea93ac51524e91e5e02d919c86ff0f9c3a0837f11a61e5aa09c4910131471e8e39316a82302ec09e51b9887e01ac8dc540f81f604927b6c7ab100a0fc41ea4ef581223bd2776ceed036a3db23b5c73f0ed50c7e382831ea81b02440468dcf9b5e373aa05c71b01c649ca96ec0dd25b950261d894078cce1da20fac48103ea081c2c354058df218dca01c3630e61210e8bd8842a8030fcc17453ff8c96440a9fec6fd06394fee1b293f98e2a0cca9fbc7dd06e221729fac0dd0249394606e819e9c9302440478e511caa0df472453f381ee07629f8c2b31bb54fbe16582b91f354fb61418244a7d71c2439953e987f61eaa9f2c3d327bf0fcc1c851ff804e00549049103048d475e0e281cb23fd468624d91d723414f760a793a68d07129c34153d78d5a07b29e8c3fb25b14f263be8556a7830d9c38c823d066d1ce63878738a77b0dac19a473986d61ce29dbc36b0e1e0cca95dd2bb23414ece38d80e522914b76048808d033e083c0d380dd090211e41b48195066a4b7438d8550a76310fc220935ea75f241c4818030a2e306f48b893ad803e02b20c9c3f900f601f40809025023a095c1ab41378f0604dc6c18193271b450c70953658e5a2b429adc475095d4d463cf81cb0b0d4b6e9df908aa55743d48818080a2834f042b54a93901e22323c1d0730f062a4c23093d6952741cc3c181371b062a4c8a086caa383165c2555141a5c64f426f7c5152555375e2618ed0960301141918287048122ae02093a28f0741cc09b8d83152640d484886c70932210403093bd1cfe0b54455907d0f0621c445491050c1a4f2434049e39bde415a455ca93206a04dc6c188ab1ef6365c9d748ab952640d409b8d83277a39fc16a8061093216c4255887110d622a486980a9035206cc84289e3271a4412449c19d245121069e890728f07168c255455b8f061bca09cc51b02710bfe2d493928433148c2c141f780ce44120c9ca93275a40d209bca93206a04dc9d741398b6e161a09bd36503ee3dec09c8f27026e39fc0288a93206a122c10c8fbf0092064c84891ef1012202c3ed88310132051c0c3817f030a41f47689057006e042c201807303fe09c42d6908b0d72424a10cca9327b240d20fbc1391e4e05e48a6936483271a949d84139a6ca2a4c81a81371cfe04e482b81931da207dc7bd815309160bfc17d821885ff02dc403881d112608668bb908483ef054c0d58403021607da0c9c139152640d409b8e7f221241f40c991ef2122086435493b51ef610cc8a042fb894a4d4210cc1371cfe2a4c81a819300a241cc24d93dc832701bc9b3910920fa011c09c9057026e39fc0c98f7b03164c5a0c9c80b106220344208a93206a06ac20193a10b5a424c35486b92122422c16a827105fd04e60c9907d091e067421381371cfe064c83e8139091e06747688219035206d484283810f0616ec28d8553171e161210cc1371cfe064c83e813905f608648ca42fb891e126c6eb9072843300dc40487db152640d409b8e7f00a2064c83e848f033a48a47df826b021e01ca09cc1392126064c83e8a93206a04dc73f8f7b035610248848ed1021605240fbc8ab03ee491c8ca4139832641f40ce81371cfe0bec3be81391ef606ac8ca880b106208648848ed0843306ac01b810b029248fc2ad81f88273064c83e877d026e39fc17d819d091e171c21183810aae421428981b5232a201c40e91091da202dc09c837b2685064e09b8e7f152640d40c991c104323b44023931725b5086609b8e7f27660bec549903500a24f748e08b011ef64ecc2118a93206a04dc73f819326b64edc0d481b5021242142e08218a3832c047bd93b3084604dc73f82fb152640d40c9858d0b4641cc24586a9084e087c8488ed102124edc8e053dda72e3fea9dbc155016e00dc4038813103a033c8d5831906f60f3a9d9ca93206a04dc73f819321264ecc0aa8ed1008e4c5c83985a9026e39fc54992db20694ece8498b011ef62a4c81a81371cfe064c9d981b5210a16949db92dba0e64b6c7fd53b78b7e295a9d9cb011ef62a4c81a81371cfe4ecc403935b103a16a48ed90731da24ed62459110a76701449ee80a2a6b7201c869881d10d6476c768911109164d6c8394b01952640d409b8e7f0326053c58090930b5a10249ee93a69603053c09b8e7f0356014417d919523aa)) (q (ReplayFast.packedGroup 6 0x4fc0bd838aaa3b045403d47778efa5472108c2111195156e3bb855aa14f16ac85355618b5a4262895c6df2255557e3c4955d8db2198a7cfd1791f3d556e1b781249edf063419483ce9ccb12347324f1b9ede3c6c0b18ef8a37f063c8df4fb3a55e050a7cfcf9f1f6509de140827706ad23560d588d526f555661df8144aaaf0d441a0812484c34bac1308356aaab1c243c555538ec6350a5fac4d70b321e545fa555188fe1562aa7c307043d456e2db915a9f673ecc1588fecaa9b148c2c5554b9f16056477c5549a02a0ac47e655478bf650eaaa2c785091a19e2aa1c6e309914c462538519036a4c42a3dc78528f54956021807d24aa0202aa0d20903da1c2c123553f87ea0782a83c3172a0d54f61888315048149a61949268aa774824121553990ba07b43868558aa030c44a805537a4d63a9a88dc06704ee186c88d5535822216cc0a5953383f254c689e8094a25f1e4c89787b90f762b42a97c17b04293e8616582b91f4154b620f8308aa571824326447188e221f429f51ed810a14648f692149843018422846838f2a1a0a60fcc21183e0d5aa94c6510cd1549e2e284870aad54960308078aa470c941ab546586525192a90c02b003203ba940d28123095196a6c939ea37f14849d2818f0096024429091bf017651922fec5fd0e2a090a343c60d0d0d547e0b2912ca93b052c0d7949ca25b1d7c896551d8a4206242ab551b8086498aa8cd47d00ce10fc0478043124e498aa4ac3292929498e02d8a2d0327064c4e049a5890e16dc931486980b6258c022921b087e51f44d28868a4db13a49365517829607e2a8ac05b21ad25d60c189749edf055c0a58f6ea66b066c99a549382fa524aa89c18f0aa9544624e9478aa1f3dac753550d881207faa85c443044e00c2a84c5a1081207f2a83c31101d954161318622aa071c4430454f5893253d2a80c36506ad53fe02493a2a9df019c8829319a5c2098c98c5171a9de45c2a7ec4a328f153ee087815501a153e605e84c8a9ef16ec28d8dfea9eb194434054f38316025aa78c1a9117153be0099304a9db3f341539014a9d702b400f80e706ca0852a74c72b0e4e16228fed1051172185c0e381c3052247f2a73c6551be153963b3815b0a791f363e682eea9c7502c19a87150aa921a6047843f25c222e40e3886925d6098c412845092c7011408f8962a9c3095c14a54df87da10baa6ec3ed05d5536e3289274a9471d9ca514f0b835e3c2c3a854d980561c8aa6bc651093e1fc2a6ac269273d534e3f58432a9330434a4c47ab87e21eaa0e8c04b03a153463a9838ea99f06bc28c856ca99b186c22854cb85863d4a87fc82501de03a41b490fea9930124a5d54c581125312a63c7a10ead499e0bf9266a8571454a1554af823a52baa62c51726494a4e1a69292a3d702248f554c3817e00c2a60c311062a091aa5fc00326f552f6020848f013552ee0cb8096a38b000c8e254b9850e09e41ab54b786f60a92a5ac4c70de552ce0c08142a96303dc1ab54af864e1c8aa56c3f507a552ae0af8e6ca9530fcc175548d8cb25232a4bc045050e525aa53c02b048139a60a68e6c83a3023c0c189cf017603bc0e681d11cd14eb60e993ad028952964128030a3a705248e9549f8a2e527aa51c1ff10f21502a50c32907a1527e0a7853aa93b10242d081fa849709ec125549b830e14842ac549982be07faa4bc3270481206e0858751029202dc40d456b835e14642b554958176060439154938a420502956c5150b2a4ab2a48c067220a185c45f9318a8f30224a3c548f8652049298cc8b926324b82a46c2d30d01522e1f7842c933f016c020899f032628b2934c37b07ad3bce2909268934b023c02d8045124d223e44789a502ba05ac77949a5911e269474c525f847e497a8c1c0172305522618883150491075603181d4a90f145c0ac853ca90b0ca40c69483883e0f628c3c065230d52061708e90a8ff019c45c81c3230d51f6394872b00ce1142a3dc48d26f219e28acc2e1038e02ca146d2e105c20b7c9b68067051a441422680810e52259437890d09f2304648ac4f898b2216a47c84ea99f1205ac75447978e521142146d2e105c222e43cb805b051e0a34882844d07be040c86348af887e016c0478927115d484624692109eb305948f34f4f9e9e0ac47ac54798a321fc2a3bc24325ce0c0c87b547585025172a39c31106260f5a7a6c3170626050a07ec0fd01ee1c8a773cf4d02b23b9a853c59f0b6a429aa38c1d3015951be0be81bd275a1e42a36c39107e643daa35c0bb0302012c19480eea40f14ac90353898b3e4e22a34c47528cf11fc33c5465837e463e8dc918ea8c7084404a546183923a42a2fc01b005e0902a2ec3230485516e38c8332a8b30f440bd8390a3ef21a48fb54578e56040c1ab54558dae1b9c303545387a204ec1ec5451891a1e140ca838090cb2194435518589464612a27c11522b1513607b8124a8770ca412151d5829e475292bc14f24ad02c604780b0a35f02248d748d181122342500c8b914013db68b18f6ca8131bfca0451c5829e47129d5c517275547fe85f91fea6a317049a840f988ce03e291fc037247d3f8e1c98fe29f470b147d14fd7858a3f5a97fc04325fd45e61669178820f01a408345e18bc250ea9fec35d27f94e660229398a66f171c99b530f891e4c3a8d5c1552355) (q (ReplayFast.packedGroup 6 0x304e43593808263322cae38cc92b9a312c0988c2703560d1419e8349068e30dc09681d90626299c14f8a630d420bca098cc5918ba304c65895670356126c0a58c250ff6434c86780a9014a002414f8130984b232c04a803d056a318c64d819b28e5304e0a581ab234231741a28349025a076418983111822291c533837d1826066cacc83ff08420a7c61285b5274d31760a58c59093606ac8d08c5f012a31743fd8c1b18c3434c86788d498bf000400191d519d931760d5849b029648dc04a87fb21a6433c46a80a9197633fc16b8d1325c611846884c4bab9a332464595c718c2319c9578c2b18f6232c3fe886d03520c4c18b81450a4e312c62e938b18bd312e24d81b32b4e3432615c1a906260c5c6138c2b036605142938c4aa55f3104630815d25613d361a2834906260c5c09e92af1e99319eae68c7b2966062463352b191962004418942098cf310465882b519ad31869588c6106263bcc63d4c619852319463094b303120ad463352b198b231ac9588c15188233b4678816523414ac66208c7b19da33c404895bd2b9e338c95887faaba7115463f55d188aa33faae7c165012a00f4ab38ca188aa3282640d23b03523202ae6d3132b8933c61898317035206ac0d98c7b2b6a33c2640c313062e3204ada8d0cab970a14a9e55678506559aae4c48d249d571e66481932b8b118c60a45058b5620b443b81f90a0a14eaae1c463181957062318c1aa3930c5418b843f239156fe0c394b2ab7b10fc18a8317008647229d6c527275956d62938144a9fb0624a594a4d949e29341ca8a50a98b02dc8ea54b38a423d32a52c19d28e71e14a3953aba19e4eaa9e9c067087e023c9b09105104a185c9e945f98bf248420e8ccf903a2064c108d33f1af1074610881d103264fbe23195b6a4f349e46f0525b8296496a2fac067087e023c9b093cb2949084610881d10bea4fbc0c98d1ea7df118c0e845f583264fbc23185f5108221b443587fd29fa4e74a598007298917d62318193059653f460a85f51aa94fbe23193ef2b6952ce0c995bca7df2104165886b010a064ca598007264a35fc6aa851927de3512a59c84110da1ff416580950572052ca5955bd812a0ae40b28d60ab6b118c0c994fd859a35c2a59cf9927de3c120e8ccf920be07440c98d7aa55320b40fc525ba19e53f4007925a870f02ec1c394b283a30744705520182ce48022fac19b00ce51f4142943b065256ac2fa84c50ab60f6420d92a8a7df5254a35898526c1074610881d120da044496581650b4e200441893ee83a30744ada497586fa3fca0e8c03503a225d478f814b012a200441881110d7641dc2d993efa9e207e20e8c03503a23c7c0a580950ff6194483793ef1e3d07464e781cd26c2138426281d0a7df433ca7e800f24b63c7a0e8d47d1de60c4c0e893ee8cd3179433455bba3ea15622eec5dd0c3d56e684e8595214156de2308d80ab6711947674211ab6612640c995b71a3e084469c55b788c656ca9ddc1611c190c6618c93baab6b119c83855b39c160ae47f955b1856235729e2c2b91ab90a7614e93c5086e0912ad7c4651c2156b60a58f20ab57012c142832901de00ac9cf48c5918a4e7aad4c0472975551e1429546a39f123c0c392990a42005c09f814307ea473aa62cd7d298a3512a71c36929c5569e2d59392aacb06bc3a885192ac933e6ad3845919f1569e0c995a588aa35eaad1c5b50955568670b87951c1d004605b8010aad702eca59512d8a2e053c8964cf9832633e2a94c75f2a5154760c2914ca4f30b2470052018ece15028d8c5bd163145662618a3ca1b71c5419c502589862bba67cc45d1af5111622280f908b636020c9d0db0325100690c95448677100419d41938326327c8128c43262633e41598cb4a04b064c64f82b11969249e28c920124050b7eab588008327016c0478193193a0b7c671843f124e32c402082b1188115be1588c9c85bf0b7c22a8ce885bf327416f914318810b7e1588cb0851b127c3ca859909ae15ba0c9c19300b643dc021805b05be0b8493c951d04f9064e02d819322b228b44e082df038646c20c9c28d0082016c0c99024851b0a34acfd5732b3b1adc09b559b8d6e422aac9c2b11ff10a3614695931c221184705559987a20f3c3c281a0ab2f208c4465593851a564c158959708c23fcaacbc2b1051a3fe2acac8d110ed564e7de84611f6d564622d9070aae755f4ab98de0aafb0b2cabe558f88ae3ed2ac6c4612b171154832558988b63dc2ac3ce1108b63822ac2cecf08b63b1aac1c6e90f113bae82a845b20990a361478eeb0519560607d84e4aaff1154831557988aa3c72146c28d2af23784abec2b31bd555ee22a8e08aaf30a34abbc2cb2ae70ae47cc48418b624e02108c5b104210a36ab986bd051a1ac44205575aaea0b1c15a8f98aaeb3ebc1588fe4aae71af43588ed120e63dec709815d11962004418810d0b6207e40d484551172419aab8c4551ee155be01e803b1d6155b602194f2aad721f49835569834616dc0ee502580b640940594c2d985a30ac1ab4c37986e30d41ab5567808a54f2ab2c81d110a15b2a97c1511e313b9e0b28ee6a8a7052c79b544f87b2514c0d04f578d7e3d5a434c1c310d13a660de952e9d273a4c0ab816f1d3149e6a279278992b330c1588ca49927324c64a835681ef03dc0ee5563828a) (ReplayFast.packedGroup 6 0x56845634b938d7a1afc87a4b2197260bb44e0820107b113c659084f10a122f7a5dcc7111d8a18225dbc017003e01f25c9cfa31f592e465c88be717ca2fb45c98bb917b6111c11985671f892e462788bdd17222f8c5db8be10ac608cc3d98fd296fb2dfc2788b7c97d7163c5f2866717d50066010801900f92e565ca863317dd2fa602e811f02320a442448487091611d403a825706064adc35c86a50de20bc41fc83fb0b0e04dc5f4937b1c2a383c6cc8e091c2e369424f86510b1e145404384390ebe130c9614be9a05e383415e82c51f992c865ed84f717d11bc664a82ea80bb0a440408257060631c402e864b0d4a0bc490d89c103861394590405d852231c498a805d0686139490d86f0a6f74dec09b53ab9c1a130c6d246f1a756020202ec72b01024adc022807b00ba45fc37889f0a757095c638830305d14c5604093150d524ffc590531598e20204978c3031e2531c61f683f904390a46030892f089a098c14884ad0d224c54181864305e24bc41f68c70a62b24bc256869105220184226808127564bc634882630e5211d497883df0dda434498a896498e3018403d8045069a0cfc1fc83f318e20852a10c6ed12c94f563d98bce97a31ec43db8bd0a7571af41764c7180c211348c68489090e122c23a807b043a005c2e485bf028a13840d386db0dd20cdc638430186020db4a6f4291925e098c3948061089a486c4e08c950386138437686f121a2020414892f0a6f70b2c1628fa4a6d304dc6fb82bf1bc14ce609b85e71bc14bee02d82e8a56f0c0ca70528589224ac2925c59b27a93d660b0924a85bf4be40b582de8d2b1a5413185dc90073d640b292851102000440192c8870f14ac1c352b182f248b2957d3ab10ed487634c879d0d9546860539195800205840048f48a197432c15248d5903a434c46a4f33830a3cca76dc197084d3aa6a3881d3275a380e03294a91d2136de0e985869b534ce49704da3917212bc68ac57726c1344e0c292289a23123495b4d0d80b602ca680c7e70c8a1cd267fc21306de503a67bc645217d33c667882c1057a3eba678d023058e3e92671c4cb017652bc0488ced19c64404022917f19e2038c08a83572972089412380310e2e3682678c4cb0176440490e9495099212cc9b44ced8daa550a671c6f10dba132266fc2ab1fc929362619050875f0ebc5264cdb80960ca41244cbd9c06368c0aa8db69977239c5648ad109da2af2650c7b1156d326e32e85e2992b43dc1fc80ac9917322c7548dd89917322c713815d1db5322e0b081651b513206022824506ce52e48bf94c298ff056404a4c7b8b5a543207fc4b701fe030a639c13119d131c63c383d098cf20740994c6186260c5c0de8177027915be0988cf718ce33246388cb118823184ab3856e98c304c46338cc918e231046588311267631842b74c679962319c1558c4098cf319c0984c719962319e913910f032232741578cd698c71b743788311062e13240774c61850a17ec1214c5f8922444262ec191244d312e66982ab198130ae0be94b2984b196c24692d698370c4c1888c1a983b0a9c61b4c1b883e0f3a60acc27035630aa54fc2ad186d2a6e62882ab198524d618a8317092b01dc03a803082631254620813112530aac65844959962322c49a892910de010454f8491182a2a6ca528099032e338c62c8c7b19da31ac24a80592989305609882a919ad2a7e49a8a9f10de328402086ef0dba0c54188824904820a2c3004929808224a254fc2a7026124a602d8929013524d660a8a9f193a2a7c098833d068e0bd4149826b19160cf41a481291269303615d82a719592a7e0248311062a09041248347067a04c417a864705352a6e0c28f4c946b0524a104935822228d2282ca9b15420e8455b41319992571c64581310a0a3162437c08d1819208602495ca8a0b1414ae295670caa32943c7c2b9192d19561658c948a7721b497d886a8a0b1414620808d10de14ec02091c90caa01646714655811a01048e490d309360c4c18b80a5247606a432a8c7f2b6a340232ac49b21a602940d4923b010e10e44108313062e051428985270fe232f432a8d148a7721bc869853b0a0a126c3c78c1b00a232048ca478f8a0a310429d8c2510de126c37586dd067a0d2454f817f030a04843c7893500a2305249ad0d3010e0c4c18b80a5247606a40a285130a4e32f460e8cdf1a2a31cc32a8767021624d43f84a9f8a0a31ea437c53b18821414416886f153e30967a68c7a953f570463d817f2b8616ac67890d9182921be29d8c41011a141437586dd008247244108f4d028e05fc0c2878f2ba231ac67b85ab10ee20b41888cf119ae07e43b3920101962a7a410c08d00824724ae9453b98821414adf8c7a8a0b126c0d58c250a76311c0a7851718c2141229dc345069204b40ec81ab093614ec05b8ced26f62084437881e981b01048e4453b811a06ac24d86eb0dba0c541898311062e14ec02088e114ce2994018804f014a434c4358c0d18e252ec3c78c4b19b5303624d881e8a7714ec6388c5d181914ee0d5849b008e118c60d85ab029e145c630882d10ee07e429d8109097a541a62ec49b03564654869886b103d312e1d08a74984b0d141a4812d03b231042478c25261e312c8848c64989706ac1888a6525aa325c18d8cac984b4c3c612837d19ad30960d5831314cd))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac35a84308a57042410995130856416c3d38b710a562e6431b862d181114ae82d86270a561cb458187b3174d14ae31682310a563ec25b8c635167f2dcc3168b3c966b2cfc1d283bb166a18dc5a64b3f96e20e8c59f863716e92dc65e4862d17112b5e5b8821308562b5c5a5cb4b07760e8c5e34ad7a0b6377c35087a717ee30c456b4bf7980e30143d98bf6986318c45414b7188621fac35a85550252064c5f38b711bbd2f9e7d9813c96e336bc5a5cb71074a2d2a5b0c25f16c1099e183802f00462f9c182826697cf008c21f86270c3a1aac03e84fa84ef0da41f58277208a0cca5b1c369062210fc921928c96c309949464b338a6e14d455e452b8a6e14d45f3427787d60e2c29586d70dbe0da419a8311085a09dc92a812896632cc46188c4902ce30fa598cb3119ba058c6484b3182ca05bc643452b840e083496f83eb0a56468c305452b88f614aa597cb2f16622d842b38b6a9663158c2b08b62965f2cc4597855f166523f603280ac89d30364070940b251a4ebc47e93b109d2240296fc36907d60cd4822c6d7071538c64f18a570a62294a4f1ca5d158a14cc56948a19142278a6fdcdfb05820b348224dfb9c6237ea946c0e1283d233e12c94c487cf1cfc1f392df06fe233c156928ca72300dc26194faa55313549c8493f835624fc954484da19e20b4925469788fe162c426869707f616f43d355078cc21212a7bc49b10da207aa16c5a50ebe521a6a1c75f1a854c860d9924d285a492a295c4750a5536a60338da8814b021c86987f1014a144c9904a018b6e146c0e49461027228043e489a49ecb4b2c0b28f64a9c306cc5ef4a5594aa13cc52b54d794b6140c52954c584aa00c2a61c74d0f4953061949398a59b126440f50ed811e43b2820c4772599363e45c80ad00c613926bac54d07961e326b6cd6d1f5635d46ab4d6d9ada41041358d8e9adb09b41378d6ca977179c83d54b39ff20df47924eed9dda3de2a54c57724ed3d6e37686e70a593be682b8f5b1df1529636b86e70c1151fe37686d909913f7e7ef90f69ddb51fc7bd4e559dda3952a3fc5e71e9551ce07c8d80889320940188449020a1392a1ec63904663ef2a0dc6bf0d7a1ceaa0ac197260114ae305838b017614ac8d9429386960cfc1494de98ee619b43bf941a9bbb16fc0e481d51d2237746f489f0902f50c440b5325939e3bcc0c180692a7d03de9ae80f698274c946094927836a249a866d215219a0bea9c8d1db2b2e50f29bfc1b324954c563898b8ea52b122c8bb5145821a48f288cc1a923b537a63748523172a161a6eec5850b1214945ca44d18e2e134437691189b131cfc3b487719b121fa23b6c36727f11b363b686cd0ee12ed637e9145252928a65148ddc87630e5c1d883a91769377e82b8f9f1bbe0acc6f452fb86820d440944d539aa63f8e1358d7584e23ef26a9cd7504da354a5f7cfe317dd2f463dc8bd0a56f10e4a88481b806e206a7c4c5ab1f114a6ea3e947e9187129c4614be38bee2f8a680c3711a01306e0c88c1aa52302ec9485265839653da647c131191d341e2b78d06914f128c4534817831a205a8d9c09124c919fe251867ea1c753049bf50d58e9a1212814d34927d23a427f6c179262d3f4e49780410c8646b27e2c0bb2522338a7d6c5a323653e8e86a92ca9d8b129404390d30fe2003491d4c9b815e0b9c8fb4c718b7a414a634c43929ad2fce0ac84a7035623443fd92c90002000c8ea4bef9fae3fb4155902897d711548264be980c2435a46ac86d11aa21aa2fcc5f30bf12f8e11386191935062e0c591de950b183c5424be18812416a5efc4a725352f2e871880a97271634257406980d202fc22681030f21112e2258b1d23e9085e10b821b06de049a590c2c5272124d64e0805b282913c608c818d04290ebe15c8ff8852312b402ec3af0606017403a84870232132c08b82910912122c23a893507f20fec64a858709ca2c8427893ff0d520bb2590c13727560b14526cebf098640ba49ac3af0606095c49a86a905d524d602e8119075e0c0c23c8473126a095c868848709961c9439584f119961b5408b811f225612243c38cfd16422934174930313820e44100820707a92c861c9840529be2f2a526ca4d18d10ebe1488b21075e0114243805d0232132c08b847500fa016c5c982ed0d524aac5f083f91bfe13945ef4be180be4bea5c9c3af008a006459084890522121c02e811909962e4c9f682410e321804376935f17bf13c427e84eb0a062fca590c3af0d7a545435282ec875f017408f8291091211d45f48b21075e1ae43528be103da2f7c85e952a97bf1bb43738bde97c31b6c36b8bdfa6be2e542c143af89120a44590805d023e045c08c8487091604dc1d793ab2b0a130c5eec2cb1f712e4675882bd1d7d0ebe24384cb0912122c23a8b9113e21b6c3748337075e1afc5edd37b26d10ebe09b8787172a161c1fc8201040e07041ec8391075e3ebc1658e00972b1a4c1fd87a6972311d42c184f10f9e43d2590cbe9090e017408c84cb022e0a4424484e5026e2c84747812b2b0a2df426184f121ea1f645c890831f76179c5ca4b9189862faa5bed06108b641ea590c05d0232121c2458b2127561af4244937a96431ae435293e917d2122435e805d022e0a4427284870232132c24584f10c82191490481e317222df41038b211c2a) (ReplayFast.packedGroup 6 0x1c3c3f381ec968338141558fea967b2d041d28b44966b08347284429973e10a459a82132212538a59ac42922124aca214c06d04ce502c214843304260834599ca5324124d62566c4ff14b529563de87b316ed0cbe827832f1ae11d265a483a516d1105e20b8b3c88532954188844f069e10a43a4478b949218ec31c8b6e8e9318643c5874894ab0da4188844f069e10a4092478b81ba068a30cc3690c3208349fa461984ce10ac30c456394ae291c2b18a5e8c3309dc22783ef027a5044976882506d20cd4387806d14aa296a036c26700da10ae10994d280db051c22783ef04ce09dca05806d08661864a08878b1b9e15543bc842b159a0adc599814d02ae372a599cdb302c63ba2566ce43204510ae21590569243165c4904ac9959a2b247ba814d1e412b368288f17029e3da23c5c78b0c312b260b3815b1ddd1e2e0a3874981c2025a30cc06d25650eee0a394e325da1b5404c83ba80db051c22783ef174e09dca05836900da0cd48af94e30db60e8c30c813d02824bb400b8475013225942af90531c4a05a476c4619828e538c19891df07750e8e0a38b3313c507d6827816d02b63a5a036c27704ce2e9c597844f069e0fbc20c806d2412051ca08940b074607d42c493b10daa1d2430c878b15921d1c89c4ac9958a2b1e27f8ae08f171e2c1d38aa309fe2aa23c5c53520b63c643de812f15511d269048aa515a22b542c3852522722cd456946d588ea161a1d1c14728221b5482983a326024ed43c688e7154a0e9c56946d58abe259436d86e90f161b545528abd14de2b4c0978537074e3c6236ac6190ac62b8c27f8ac68c3329ac2b0c4ff14e5157e564856114ee157c53643a39752414a036c14728160da418891090aaa1c549fc89e900da089c79685531cca121c3c486e912ca0e8c5648bc520a50e8e1d185e3a0b6414c2ce904e8747178c1d1406d828e502c4f485551d221c5488481190daa01b4732878907461ba45e289650bc737ec2b0c5610ac62b32036c369028e502c2aa93f90e2a2dc48208311090211d43a4851d1e5a4a343c493950bc601b43098619095e1b2236ad05b20a61664a058555168e1ba436a4b478e2a502c3c48e650a3a1b564b28ac8889f0da4133842d2a021b5419a8277040e0834a088213085e2e9ca05844f19b21b5419a8b4718ee0aa463c4b4782ae2d1c88485550ef2314c1618c3a889f53a4392872b089d2cbe5d3826704ee502c1b483ed29be10b4a808213040e083439586d50e4a53a419a9411165e113c5a3ccd919de056c63e4b2f8fc21552227cb47165e113c5d18c8296070da406c8b02978f4d7c2c24ba386fa32fa302c2070c0925264a4895296d71ec45b54b4d80d653325a3cb47169a13fc5a44949929213fc4a64b9d844a09125b8c47308f6154a215cf1b17390eee5b883bb1d2605aca9743bb96e232f2163c0d90249099e13b940b06d20b1c19987f904ce0eec917821308564824a6b8ba30a122f121ddc3072322411c0308d0129ae0eec5d187e1228e1ba49af8abb8a0613dc55d43a38746299a5e2c3a315492e8e1d18aa897431f9c8994b5f8a062af2133c369058e0ccc3fc91df04ce41543588e0122fa415a197c45920990b1e38c8ba1065e099c06e80e1012e2d7c35882c697430c1c1b48331208e46440934b7382d63b0a5b1c4772aa12d7e09b917924f12d6e5a383a516bd0eee1dd83a315552d2e9f7907096632b7409442c79f7a41541638e1095bb09f492a4ac995aa2b242b38a6e95832b04727905695831d8c3b0907c954f0ad41668ffa938f3604832845920e1099e313873904cd25668dc861e8c0b0fbc5d0444f8b122cbc8294431889e271c1d1895884cf2dcc1838267154d105e317863b1675099e20b82670c4e17645609191086210549ae443184ce502c3138431082e176439483690e320cd411f823b16e60c1c3028b63053a1a8430046058c761812560c72904ca5404310841500c24d72553c62f278d10c620b836916e6502c55387eb042610c41a586270252018488b85030c5e2b0225dc4bb0eae1bca553c21306d2099c8c88128882f09dc1338b73060e2d2ca058311208e2e8c07080dd048a477c1128ba715ba105c10987eb086246449ae4417959e2a9c3db841709fe2d6a20bc4170746416a20bc42b082e1f842aa8b30974f1c9c1f8950097470da40938369066a1b5413393ed044a540420a812496e70c1413b8b7315512e865f381d896e72e8414f8a96967b2cf43198b7297432e8452d83a31fc92e865a587f90e322b625a5c30716952e7e06e90c0973b370c0a68dda9737380415b8dea97130b348be4b7196e22e246ce815b1b4d2e260a9915696e305a47494b4b8c7218d45434b03866a1b6c0614ad782d23b2a133d40b27f6099c23c833101ba12042ac836928b624249db830701ba502c56b940d042618e43024ad792a618dc49e426786d20ccc36c86d50662037407093fb276e516c31382770622099ca80841707e20c1c56b861f0d42025c6ef8f9f26722d2a56bcb0315ae2f145b68bff1802300c59ac3a30f62416a581cb3520b62c0c31693da96072b7c31b8ba10f622e8a295c52b0c5618e431a8b9e8a5714ac56bc62f0c662e72295cb9b0c762ffa133c33101c203741b4945b276e0364a05827727f60ccc36c8267119e2d8404b834b0dae2b5c59a8ddf0d42)) (q (ReplayFast.packedGroup 6 0xf1c214842b0bba105c2af46fb865208ac94645dd87de515c2c181dc8abf0c4403683c9077a0f1c1068ba7085210ac1c984830df62e8433282770bba157ca80841311cd157e395855f189a343c0ac8c828bbb177453783e515491bee33283690d621ab4357843507b60fbc13b920911ce17765378ad315a22a9456a812f0dee1ec46c4448386220da403683c9077a0f1c1068ba7085210aca3487eb241204942ea9415065255ac34f84890d6e1abc14a86790bba14ac7de848304e344dc1388dc102ca3bda36ac36901c604922b0c4a523d909c613891368a6b0114823807c8a630a2c82390d6885751a4109820708224344211814104ee092a214c20d174e01b41e49469078e0ef49178213040e1044211814104ee5404125c7250e56157c6418d170ac214d2106c06d06d2092c20f820d065208949f6812088330d4c8c3420da65e01b41e3947b0792092c91386b70d62107c210820d28d20ef420c8fbd0906322cab585d5074644da20cc24b00da0f1c997947b077a0f2491386b117421adc20f8421041a51a4215827b08522d84ab585d508320e8c274ce0d2b5a3dd2214c369049601b420f812484e3053c0ac8dd88497083403683c904f60f1c1de839306d2092c5d0842909d251ec13880e101b20ca4298860504bf019412f45318696095433283a31ada29245448a7f150e2a0453d8a610df61ef41f2812f1b1109c6a3d922706960954a348121040e108c0a0853104e20e8e1d18e3084e3351c79a8f391e1e09c45448a870f7a2a02298c5350ac218645248a5314ae297452c86370a6242a2274d38308530834214932f044a0114122442980da0f241258ba1078e489c1b4834b04aa0ef4a3d84290d3a196c21a8679040e046423a814109d1186630c815902aa36b2274c4e90a6a158459983a30c3338b40a88ee08ac3158430c812f14ae1ef452e461995561ef4552456194de1ef453a453594b62aa40978a7289d33cac79083a313c6295c3de8a5a890729241188a58885301b41b4834b041a0954125842906a610b61889255024910ae23c84830cf1097e1a5835304bd10a69c38417891212ba1ddc5a50b1e38d213dc47308fa19e212fc08f25d643da125c369069608341a9831104964c2412f806b0c2e441212fc06d07921abc1e3836906961ab421a8207041a092c5ce932f28f61a6c12a827b01b24824326825f04ca4ebc47382770f4e1d3c3748bc684f70da409342778daa519c2c3424b86d203841258045024d09660b592f9244a035a125c06d06d20d2c3568435040e038434d86af078e0954106932f066e51ec36d86d70e1e1e9c326861726be162465d420d86d2083403b80e1024d08361b4820d265e038c12c420d80da0c1c1e3941328f60834125827904cd092e036820d078e51eca0983070622092c036830706d20a5c194812684970d2c1a9824b04cf3ee481782bd1c19083603683c706d20f241a5830704aa0834718425584261fac21a420d80da0f24183834b06d2083421a87eb0745083603683c904260e8a036c26706d201b41a5842d0426083412a833104b309e40934255a816095412c80e101b209dc13d8031275e244427f88f884f700a42744277a76e09ec39c420d86d2099c036820d06961f84217420d86d2099c036834b085e1f9c10683bb04ee2aa41b4826700da0d2c216821304ee13fc55243bb841a0da4133806d069610b41098417085e1ebc10383bb0a6e1c041d3873f0856231c46088c9116e45ec4148429066a1c64227853509fe2deca028b828a6b099c1b4806d069610b41038a72889f0f94486442983ca03140b9812f0ac229ba1ddc36904ce01b41a5842d04262b4c563820da8162b141b4826700da0d2c216820d0426502c2aa8abd082e0da4133806d069610bc3d7842d041a081c13b940b0a6a0eec5c08bc307ca04bc1d3873f0fd23c6442c941111920cd437a842a8777105c29a836904ce01b41a5842f0f5e10b4103821306a609dca0586f70852113c31b86310c320e9c811826d04e23ec46b9804502320cd436d871921721f541dd4619a8160da44df89bd177e2f0438c8b610669113e3d785350dee500c45a888b154610ae1d3876a88532de45c383e5025e0e9c39f87710ed5105e20b826700da0da41a5842d041a084ca05844f14ad105e1b4826700da0d2c3f3842e80db1d2431387390e9218642148b35160601b413384170c4e0da414a911500ee01d411e8237085618d44ab8953006110ae4a889090061105e3a4861908522cd403684170f15106620c8b3f16dd106620c8b390c522cea20cc6310c6e2db220bc3690e320cd4133842b0e92189c30c8429166a01b420b913523f61a74219811908311d261b487490e2a2b343ee81ec959b099c3a48b2f159a18642148b3500da502c599ca5709fe294a597c2130fc610ca566c06d0c3210a459a8a5a94ab29545b58b66889f2b3452944198c3210a459a940b00da113c1b4812908322cca3a4c61908522cd40368b2f174e099c13b8b41168a10aca058b5b167a15543a48b490a6237e415a8fdc96930da45a784ff053e2dd43878de71fc24f5c5f74b4584ee01b430c8429166a099c5d38b4128162d6c15482c1085615543a48ded0a6229725a0cb4520462dc45a08b4896e3381c8114b418d5a2d025a4d05b14ba297c3d88a5a968f0bdc5244b4586d2) (ReplayFast.packedGroup 6 0xb1c19480750e320d3c37085d9086909561098369024a095410987eb0bba01b41e383bd01c20ca404b85cf065a09f6293956a84ab0da410987eb03da1b5403a871900da0f1c1de83c906220b1c07083291de604a410982550856146c2ac896d0c12495437691ad13e209f2215d1ad2b022aea196c42b092a4554196814f1b620acc6e147018f622a2a2ecd1f10c110b7610986d505ba07b21f1cdb11b6630b4153840f1b690b762818a7e83db0b740f68a8685bb01d438c806d05ba176431e82c70652181a16ec7210bba1fac10986d503da01d403683bd07920e4c16383290e922b0c54b8adf15c22aa4380824f0a6e1cfc1f1829f2246215442c883f11920b743b7867b0cfa199457183f1294a1e9a3a4c2f7152d1b1e2ea85d316c6146c34c85590ce61b1a390c3690fd6084c36046fba2f6448a371cb3102491b061f683050869177603683c703da084c36a94d68b730af41558f9c8ac736d444e8f00892b3b9c0b2815905623ba2215c42b092a37922afc27f1ba24eec6d244cd911e157c6de8da702923752106c74f21d5038e6dc8e0d02aa369203ac20d270601b4106932f01c61c6c03a83690622120c092841121a21b8c2664483808a120a29dc53b1c5113ee1568ff8897713ec4e3427d88ea0fbc1f8858a841b12ec070806d078e025c2b1827d079208346e88213074508361b4806d078e083413e84bb0652038404b8c4303ca0c449b4840f1661097ea08956b0c0a3dac23d825e8ac712ec070806d04fa01d41e380971c1912ee1b484bb0249157e2af913f1b3d157e0b0814f1b3912ee03683c70792084c1d1806d083e12ec13e80750abe53fc209455f9bf214ee1568dec897709f403a820d00da4acc109841f078e0f2429d94ff074612ea29dc3a31c5114c60208096897753b4821441388263f741598faa88270afc1568f9c84ff09fc765815d1ee909fe0b2816b1d45096601d825884fb0da42098213025201b41e483c704fe104c109858d03da08341ff810904fa12ec29d85310abe297452c8a5b0cce18d4845455f82ca05ac75082c51d5514eeab7853b02ca05ac74f82cb1d5514ee52e8a59012a199c4008f5f1ef512ee03683c704fe104c10981ed00ea08341de83690622038406c832909761814a0894d702ca3b9c165954a84fb084c03a806d0622108420792b315ba09f42ea453587de0fb4686427d84fa1af467a44bb8fd6064c21a834f24c509fe1b4806d0826084c03a812506522f7403683c703da535c209821304fd104e03683c707920e8c2094429850614d2209c1ed00ea083403683c920fa104c3338ad30a122b82209cacf08522b6213fc075041a01b47c5815d1dba0ca4aa441ed8e1e1c94036836906221ce40f6842308260494094950104fe495224ace29056637b2216c2c505564052215c42b05965522215cfcd05723e72214c4ff157d08a60d5853a80eb10ac3f5842b0426157c214806d065201d428d8229082e08342e986bd17b510a621582c784264aca03ac42b042601b41de836900ea55ac092407580da0f2421582130daa0f1c2ac84730852157c5b18369058e16e409280e101b20ca412a842d00ea233c24a8ba70ac61bec2ef86ed176510b61b4842b0426157c16385b904aa01b40928329082e0834216847985ea2c849b4425587de09540ec442d80da0da42158213058e04942dc920907921b541e3855908e608a42af8417085208344b6864d00da0ca45b09501081e28a2196d3f11b910b1e03683c90856084c36a83c70ab2121c3f585d2845310ac1098369058e08a212ac193086908a6215806d078e0f2411482550b6e121c4b284b52b7509561b4806d07920f1c21582130daa10a4114872b276233fc19480e108f2157c1068255065a5604030801900610cb62dc86ca84ab0da403683c9078e10ac10986d5085208a439593b119fe038487d855f16c608341888421081e54048bf8b6125d61a64360422980da157c1e3842b077a0da41148727065a12ec23a8255032610b4302858a84ab0da4215834f04a912ee1b4806d079210ac10986d5078e08a4196834f0ab2146c12a842d842610842e9432d869e084c2e1843519ea09f63928729060e14aa114c42b042608a41f8855f06d21f5c21a831104fa0da4216422980da10ac1098369065a08a220bc04126890cb61968124845301b41e483c70856084c36a84290abe2d8c10683bd06d20c4425d8417066e03848848229081e2f6a2b1c4850b16121c2e9422988860c44a80917f045200c223cc8cf2a02103c14a442988f2158a20bc6e708861bb402290e30852105c2b1c4810ab1157e2158213245d12ee79684ba885701b41e383c90aaa4e0c03683c70792155499780450856120e13c8b9c885701b41e383c9077a0c445d3842b040e104486884232926092ea74824a885701b41e383c90daa1552214c47308f2105e0228075243d083603683c7077a0f24188820d174e10a421584170daa51ea20bc06d078e10a42b184830abe105a2b1c0412825157e188836900da0f241de83c7041a2e9c214842b28d2050c0a0801f07de515c2c181e1032610d487b869d05d5105e241831106d201b41e483bd078e08345d38429085651a41c985dd082e291c2b18a5d149e296452f8a570e7e0f9437f87b3280e2c8c390441780da0f241068ba709060c441b49469077a))) (q (q (ReplayFast.packedGroup 6 0x2f4025819b0652131407747218a461212387c2ab1ea91bbe23f923324dd1b9664a81dc80d701ac30d91048897185422540f581ea0492371d47524d51b8645491848a971d9c9b745438a96150a103c20728991b761b887348dab0fe4a58436b8e060eb418e40f186d61c3c07893b68d8f1c34a1246558a4a160a31ec3cd2271181638793bc86431c3c1b58336820b041499842758e0a08cc19082748c071264a1a45f3851e46b22eec19d244d176605b92568ac71944253835e8a6b0a14121442b8a2a16449b74349902a0cb605b9390862b052c0d58a4683db082c056413d83da0c541968cd5027a334c1a48c9919560ae461c80490856191ca9e4349862a07b41968cd5056632aa196c1ed027a0c5466986650d5e0cb218ac13d069219942b78315054e33043578cb6862b0d24332856f062a04f47de86af19450d2618a8349057e0ab464b4349862a158c6524315862a1994887856f06921abc62282ab196d0d2609e81ed1896313a18ac315012614d218ac5d90bba0d1c1a2833d062a0d2418886030c8e17cc1244603868e0d1419e831506920c4412085f380922a7c62845dd83da0d1c19e829b0c051766116813d008a54f414585d91a320ab416285f3189d176609e81ed0cca15bc6258d052286313a09ec13d125215160f68cc88a6b0b1454d413d8c4e0d1c1a2833d0692151409e85350bb2177461b85f3858607b41a3833d0be632dc64b8cad0262180c455829a8be707b41a3833d22860a6c3018c968bbb17640f68caa8bb314d40f68347067a0ab415b8c391932408c301829b228622ac0988cce8a6b07b41a3833d1a0e3294628860322860a6a09ec5450a6a04f464b910f186914d60f68c39221e326209ec5450a6a3104313833d0dba1acc39a83450d3e07b41a382eb22860a6c8878ca7195204f4169872d170914d6332856f0a6a31122a2c1ed0a8a19942b785dd0bb2333c1538cb68bbb07b46068cc7055e32aa2ecc5450bba31742ec45dd83da0d1c1a2833d0692307461c45d9867a1514359834503da0c4c188843507a219c431385450d3e0f7c0f6833d068e08b414a86dd0d661cd4295454583da151466a8563854e330a2a2c1ed05660afc65541ed83da1adc2ee85450ac631441598c348ac707b435b8545045a19522a2c5dd03da1af419e86dd0d7e1cd41a286eb0d561e9c35b834706920c4c18885451a36329462895670c06308c1838cc3056a415c2b183d1079e324c3c3854d033604843638c748a8b07b435f86b70dd61b742f987870be617740f686b70d7a18f4ab3860306060c1c0f685d929fa121c35b86bf0ac60c4c18883cf0a9a15140cd81ed0d6e1aac37586ef0cc61af419e86dd0d7e1cd41a287a7069204843028c11198a321463286c7821644bc522460586920cf409085dd068a1bac0f686ab0d7e1e9c36e86e50572315462b8c0b185e30a4458810b1fbe309c0ec8c1505ae2be22f9c5dd03da1adc35e8313062217cc301830707a21b1c15c86048d8f30d41668cac8c071bbc36e83110c02090a2f9c63d0bbb07b435e833d0dba1afc39a86ab07be1adc37783472286444c14c86030bba14ac7de45dd8bba07b435e82b3198207b435e91130d6e1b743778603068e0cf48a182990d7e1cd435583df0a5517760f686bd0d6e1b7437791130c060d1c19e914305321afc39a86ab07be14ac68c41ed8dd61b741a38345067a0d242ee81ed0cca1ac435086b50ade0f7c68487a70e6a342c65b8d0519460ac41578c45209e4c4c60d941518320a646478c6f024209bc0858b0516122c1c33e87b915fa0c1457f41ed8bba17cc04981ed1a0d17ce2ee8d070be618f63c78c328be7341c15982cb1869158e20f856283db327462082c903d917762f986b11042177468345f38be633ca302c2b7187917ce2f995671832559c99d45f388ca33a22eecc41057232c22ecc6eb0dba1adc35f87888ac71bac36e831306220f441e781950f0d15562dd81c913d114d68878ca289cf2e345cc87b50f7e1f045fd405d945a017425744958ae612ba215c0492911108e2f38a82865b15bc667425f8ade33a2125c62f143107b66398c1b19ad04f67f18347068a0cf41a48c1f04da303a070c58107fa040c3d486e909cd017e02f836900da04a203acad115a61ec456a406d80ea01b41e38369027a53fc04b80e1225104f6036841f027a017c0f683c707920da49c181270652097a09ec05f03da01b41e383c92706155202fc06d00ea07b4196842302320da4894823f2782104410383c7077a0f24188807d176e017c8bf813d174e092a196c06d06d2523c196442187460f8e7ec82b91bed0e8e15682c51bd50cb603a836922524cbc0f6806d04aa4cd41968421078e0f2412f432d80da0f1c298425580da0da4a47825485bb2d1c52542c7832614d421a425586220da403683bd078e01d489480d901c20f240f68255265e155404b825f8746099a12ac40f03261b8c3028be70e4e092a0f6c07506d2084c3f581ed047a0c1c323843506960a520f6c06d078e0ef41b48311058e038406c832d04be0da403683c9078e084c36a87eb0d820b1c12a9415065201d416e81ed0bba1c642158fa707c6181c31e86af0d8d0f8e1098435069617cc31d8fbd07c638440a58f4e87c70f8c15e85628857084c196836900da0c4420786e2865b0da403682130fd6) (ReplayFast.packedGroup 6 0x327c15e8c42853f0fb41f883eb088610fc34d913111d623cc487829f1235096e3fc888b04f6096c3248b4684b72084125825b122e09ec221844116c20d9c5ad89dd13561ec43de83b713ca275482a83d1100a449c2ba87170c752d6e3df891293331ef44ea498f8f7e1f04506488b84b60db4472425b84b61fe61258cf319ea1f5c82a8b3920661d5e1548ff88c77273427689d08c43008c87b425b91ca096c180c69f049641c421f958a84b7092c59c90331042006c364825b0eae0c0431084050c764152180c24b0eae2ce4819847b005a1fe41809055085e44341f783eb1382051459e94b313311fe600d863a8eaf092c59c903319e633d4410847d08f611047bc84090c4210cc21a834b07d60a543ab93950ff1188641089e513c21ec439d89dc84b7092c8468b3920662084310825b1ef2222c2048b5b1339096e59c862104964234819898f04b52d6e1698ff8931f2ce4364824b2066006c883863b95fa384431ac2ab1ff118861fd8f1284b7008c31082d504b51886410873b16d5096e87b8e7c84972ce4313824b131e18ec338825b0c6a188212dc443005e006c21f8a1f1432187412d8691132609144d0823105ee3e925a4c68f0c39285e1a0910a8c4319c409e8821088610fc50b87290c3a188434787d706820d2c50e842f0f72275a31dc43f0c4e110c59c824b131e2d6c5a4861d0d3e1a4431d89a105ee40ac22b902c8c7718ec5adc98f0496189c410890f088610fc30e8443087e096c3478993132a1ec44cb498f8c4e110c21f898f0c420d0439d4b4f932a1ed44cb498f8496243a397c57509bd18ce39387451b4118ae4ee862913ad0dae1ac836a849718cc397862b04951cbe9ff898f0c671cbc3138b470c662084396899291df40ac421cff105563822397cb5b047a17fc1168b4f0c9219c43068821088611045b893e7224e245c48988ef11d623cc37b872f076e448c421831c96e32084349891b122e1ec44894b5b967210fc5ad8fb520562dbe1538ff096db33c47008df7057637825b1c91712261efc47b4b5b96722d3c34f8457205a3edc1538ff2969f2ce45b18b6d16b60aac5a74b6d80364bda5b5c9a313392d8e21f90370c1e40aa5b0cb35132918c631888e496b710fc704860f1c292d3e21f8ff10c1e3ff25a4c63b143d2d1e221802f00364bd43858606931f18ac319898e965f55d45978e00968b1924120429f853e19f47fe4b3da11a3fe416b8e7c9677064c25d4b398d621adc59c8b3a96672ccc5104b3b88e6006c04d843f168a2cec59e4b4588e6006c04d8e111683564c7de4b3f80fa12ea59dcb3b1c12115c7054b3d887e563c7db4b3b887e0ac47f984571fe12ce635886b70046464457f4b3593061efc4c94b33943e1efc4ec4b31887e0a0c25d4b2f9bc20abc6f5445988b235f2590c43f164210fc99f4459887e41b422c906096474cfc590d5a51af12b76abc8f1e936326c43dd89b891b3056478b482190422b7421f88d920d5251e1548df291b32b7c4a388d90046006c87086af21ae4dea46cc45b211d1436220843f1226143427988d926be2402318c63112252c1623d93b10b152b7e22a9076928f2b7c70b4821887e41aa1dcc47b005a251c1dc882113c12b7e582907722862b7a584c397073a26aa583c4730036026a46ac5ab11a92c1621f845520d52c0e230908e95ff10fc25d4adf887e2b7a57ec191262d2b7e8358add88ba361a56cc473095d0e9e4a389bb074e2782566c08f0a4a541a563c043012f05fc04b4ac5822a041a55fc3432335231e0cd88c69577024429095c895571b6cac14aa98a2e05547d64a97952e48e2551d2471cd92a7e07594f901cd23160258329031a231254dc64925e92a5e18b80c1272920fe41f91751d952a2e2919394950714949ca490d88ce35ea45dd03712523a0245ad05b058240e21b9c37312191f1e3a287090f8e1e22445c36d060e3e9a368c2310cce1bfc31b9405117622d444a888b0bd61b44a0449a393461efc4d04a81a92e00aca574a7f850e0114040801906d2090253dc5271b6d29661f783ed1d211b3636693290639278e3858d0093b7146c2ab468b892e47020bad0d50d1505ce0b9889d02e9271e8b4889d1ba205246dc49bd8226017a4b6c7072915235624d88d50955255e83e94bb1f711b3e15e85f1854e37aa2f6c5ed0d9e17c24a8ca2d04ae50a2494c2d105aa3ff248ec77b06524e6a486c2570da9242648e91cd002643fa464c4b50899231e19488c1aa42336a458c5c72791227644e815d02a23bbc41f8169028e22c479382b91e0922c678b878528a2107c35886a107b24d0c35a87ad0e7222c479d8f3f28923d02458cf2b0e5a511c57087b5156922760a888b1113922de2308f2491630aac782489d82a23c3242cd0d30ca21fc400690e68c473c7422d8f2484cb188c747826521ed215622e8f1c907f05440b58f208cef2fec5fe87bf17a507861a1833f03c119be3378677090920a60cb9228904348c44c847f98fae09ea1aec35d17691fa638984c88faf1dd43c08da0866b1c5419a47d589224a923c7c74713b515f62be93748f17094c33e86108ee30fbc0f046858f2a4614342846f0c1a15a426a8c208edf145425192c28e33149c09f4429850610a400c808104821c643fc476b8b224e4a3a4c2bf20450bee17d81b50a3202dc6338806817b)) (q (ReplayFast.packedGroup 6 0xfb407888dd005220840f1854d0e1208bc11987c7235226343dd899684671c9407884430882156c19e885c845f078c46e80f10a9a0edc2f283ed00522084119822f193908ce3848725088611042ad8da10f8e1d2c4d882331f5e0e544e187bb1395078e1db85e507da20842ba89b706b21c149ff899503c608cc31c8641144209442eb85ef112e1fd441d831d080a09ca2bac029026e199c1dbc3ed01e2237401488210aea110c2a683b72a0628243e18a18876f110c22087250bd228243dd83b7143915d61f680f111ba208437d8a1b0f821ed45048a1d0a9215d44f784eb13f91bee01485e91226208401483ed0886182438b86f98f7e140c4fa463b93ae08b4221802f003610fc4d5824727fa44c442489d9112a18a42eb85ee8c43140c4e640f181e20fb612788f681e303c41f64575888210fc39740f181e2208401481370ebe11667fa82b31f7103c641080291582093c017801b004615d412280f10c422cd417e81371ab21d7c35e807d08b11886017801b25e915d6017801b0aea19248a782488aeb20843df875900521db409b86210ebe199c4d18ff514320be415c86471ab238348898b3087db2374014802f0036245c3c683cd07da15d48b9824887db245c46e80290f1a0f34017801b04820fb2310c3fb0d264bc22f6c70d13ea110421f935f09d628122f4c4430e1618222bac02907db11cc00d809b060d0ede09e855b0f8d0dd638984ce86c731ac2ad4307aae62a72180c47300360262149cf611e1a052475f424f960e093a134c12f03ce3bba127c02904d20a4c07181370c4e0bd418283071226239447581ed2ae655f41b1824f0726517c13983c9077a20dc48b86fb11e50a4e014813704d200bc00d864b160e4bd4ab94269805204dc1348b07005e006c149830701e20914ab94293805204dc583842084f715e4402426988e6006c04d802903d9092e221843f169107b69e68b9b05722a9c7f241e3932a286ca1e89b681e3110c017801b02561804195824081c7108409b40cb907e038a014c0cb00520c02065c0290196078c125908d01e239f416a88ea81e3008c87b80cb849600a406581e316720fb41758ff90682285c21a8c5d05563842014c0290d362ce41ba4029805203c434d80cb167207b431083ed216a1b020f6c82104d207b413d8293142a1ec450842938f6e1ef4517427b944e28ac3d98a0c83db008c0f6426980464afc3d5402981e21a6c09e80cb005209a459c8443087e19c414993fb045e327c3eb8a170c4a1932078c13d0196078c0148269005e1c944f1827b0fae0a4c078822f072f0a7c7d7427b8196278c13d437585da0b4c475429f85523e62149c02f0036509a12dd04f12ea3c7a065c0cb11ed08c60978f16845f08bc11889b283c72ce412581e28197092c59c80cb03c740cc0f186af2059078e21f81b988aa40aa079c98f144e1f0c50840cb85fa00a61db80f30e121c9414f847d08e6110c00d8441005200b442e920903c60cf41ba891f0fae45ac4be8397099225fc4c380ed072a032c76140f3876e0a4c3e488210cca092c12d829f0aea0edc2218293087e1a6c85e85e9143e2ce409e81b90fae18ec2238a0314321104079882b10b6211c2f690bb13e208b44da834327f106e621f872b19ce111c50140f390421994125825b053e15d41db8443052610fc34d90bd0bd228ac3dd8a0d13260f8412b8a1f0d5e04f459c847b08e611040148de90fae17542e5863b03ca15742238a0313e215dc079834d12e20bc405081b88bd311043dc8a1d14461be42eb85e9112e1fd485d850f137224e4281879913ed15d633883b6853f0a7c12d89830c962774220843f0a1e248c9af87f8876f096c1db85748ff313dc4e8476d94561ed4513463b887e40ac202904c8aeb0a4c14f825b1042260c4ca8b61169e1f044c6869b172a4fa436b8575284a262427c891e85270a7c12d8b391042008c149898312f61db44ca8b4f0f82263434d93490c751db64108b3904b60a7c14989830eda1c94017801b027a19c497a87d701e20cbc1d4897c8edb25ec4c1802316c2264c3e187b9131a265c3e5869b0c7702cc16943978e4a11f4239844300521d2c8b5955485270a7c12d882105260e5c4ce863b0c962daa31dc8210c76269c393813d0fad18ee3dc864b13410e5e149829f04b62ce41cb863b1672008c393876d0fae02cc6648cb105a2316231dc443087e18ec4f2813d0d3644c43eb89d90cfa33ea3b6c69b05dd18ee09e87d705f2332a177c3fd05dd0e5e14f825b16722084011869b0c960b4c0598313072e289c3e187b914224d2451743979042263c3df87b5269228aa189c82113c227743d887bd13ca4d244ea4293853e096c59c882105261a6c3258b6b0c420b4e45d82d312520b5c7ec42d39cbe0b4c733429390422ce412d829f06262db42398443004610fc31d8b1710c226441fa829301664ac41978397133a279434d9131117619f44ec463b86262ce414f876d065e2c244dd83a913510cbe8118fe5054e3eba189c29f04b60cbc2fd88210c760c4c23e8473088600bc00d802910c21d2c1a7916b22720922197c25b053e0cba1cbc405080e3d82197c28b087e1abc47b88f3072e0cba31dc64b16c50a7e12d88e5053e0ede323827a853f23941b6825b167200bc00d829f085e0f2c1e49413027a19c43eb82491996) (q (ReplayFast.packedGroup 6 0x11ec23987090e8a18cc3c3833d2a71033606480f1028e00a423d847301e61b1c2ac812f01e2051c00d80e1005a032407986c701de11cc23d8559136e27d40668ecb0a66284413d854e81e703cc07881470192038400d802d01ce0544014812f825e04da0a8c47b08e611042ac870d099d04be07883b301c2051c12783d91c9d03ce078814701c2006c01680e7049e11cc49b89b703e2031c1d58ec31d460f4c402942f0702153a070d2090193244c07080c901e605cc1ba83110e2a18ca079c0e104a22082070c0c9005a03c40a3847b01e6050c0a8824f00522084221843f13ba26ec38f830d03ce27841d3813704961bdc3ad875f0f7a2ccc4ea812f12ce0c4c1fe80e10af219ec34989d10f522dac36b82530c02275c31585d70c224194841889b09b222420f3c24f13ba032409e86330e2a0ee20b9c2310771032601680f1028e11ec0798143049e208406489dd13ca1ec44f081e7045e05cc26480ca82e7093c064822f1356277441089e50f6227840b980f1028e006c016854701de0e7a117c821049e03240f389dd13ca1ec44f082310665079e18080f08193208407880f302a208cc06487b913960e6409e81e7045e1cb482a422f888611042ad934d0e5233d450e86291445079e0f384c906e9079e01680f1028e11ec0798143060208c406540c9904208cc1278173005a03c40a3847b01e6050c0148473003627141cc813d03ce0324117854904e508be22087e90729032607881470886006c220802d0192151c2ad89b501de27cc0668c6c83cf03c40a38029003600b43c680c90a8e26d407789f3019a3b0a079c0f1028e093c0148821003600b4079817303ce08cc3a583c3269603bc1ba89f3136a03341d583b7066e3b0a0f3c821049e03cc0b980f1028e00a400d802d13ba27943d889e10e960f0c9a589ab01de273437e839f019a1e348b283930c7608d44eb4173845e459a079c24f1042110c2209127100a05cc0f380f313ba26644f041e781e2051c014847b08e6006c01683c30e2603bc2a9878d0132032ca17855e82e703c40a3827b218904be4dd814708f611cc220812f089e3c5c790885707a61564413817303ce1e644914151904205441278b6284f711ec016814304f604fa119c76d0f7e1ee4517415181e2051c014882108f600b411983b906221c541e181430c6608c427687b9045e0c0406581510a8e24e428389f68603051c18044ed81e2051c239801b01320cce127882106221c5431989e50f6e275401680f1028e11ec01483c30286110421f80cb138e05442a385bb1246273426f84ef13a108c601483c301e2051c1278821046215243c6423191ee0c4438a8633005a051c23d814308e6006c3dc822f1396151c1cc80e906d2152478b8231066615344bb43b981e2051c1278821003600b421f83b901de039c389944b0992151c276822f0aeb1c9c3a2813d1b4113b64e884f313a913260788147003600b40778713088213221dcc24f06ea26ac1cf84cb0c410e7e410824f01e204f40a384ed13ca1edc4ea8547139a033419b8ec3073e0ee44dd44ed8e8a1c9c0a3847b08e6110c220802d0ab6368438989cd0aa603343e58ec3027e0e7c86189ba86eb208422087b906ea03c40a3802908e6006c276878d0aea0d8c2f480990abd17a6078814708f600b42a78143285e20122bac0291da203c40a3847300363ad404c82b91b49153e0a38473003609ca276c0f1028e208423d84730aa613b42a78ec3080e0eac1cc8ea3137226a42dd88048a9f051c23d802d06c61f2c09f90c30a9e08c44d480cd137d08c61cc82308a9f2584066896889db110c220833706c61c9c09e855a86c727dc06689b8866f110c2208c6d06c508ce0788147049e2084221801b088200b44ee823309da151c4f980c9136a03bc1d580cd18da31ac19b40c9904203c412789dd0466151c4f98147005211ec2218441005a0c441e18143138a0e642a781511262032463683378ab63b0a0a8c7150622051c239844308820da493983370ab648a463e8c6d02a2310a2a7c147003600b42a780e887871c543a583c30f11153e1b487150466051c23d8473005a050c4e283990a920ccc78b812f12e215361048f692452052c700454988e6006c2a444ed88821fa427645498652026418344ed80521e34078814708fa11cc00d8137076e392c04c80cb084256ac1834395828e006c01680ef07290ede4f9802901e2051c017801b005a1e1c8b28715143226d407780cd049208d611a8eb0872b051c23d8473003600b40a182738132032a119c14708f611cc00d802d045e28343938745027a368438987150aa603bc4f989b50a66078e0668eca81e32084221802f0036110446e80f107da078c1398233072a153411787270e8a04f42ad914704910e5607985490df2244a119c3ed04e608ca18ec4430e161914300427383c64824017801b168a09220f1c0f111ba078c13993b703360c82139c1e307da08ce07888dd0052208448987bf122e20842a683cd0e2a452c11741e380520edc0f18233026e09cc3338a2684e708cc41083ed04a31efc48b423390420fb40f188dd01e2153411787270a9e0edc2218441027a156c11987c3136a08d411784731f5e101c1ca8f4b138a4b3c861423393da283428384ed12564ec44fd422f845e28543dc8a0c845f1f0c3dd8a2a83c7) (ReplayFast.packedGroup 6 0x117c68f46ff89964eac52946fd85520aec7cd46fb9fe60aa481646f98d9e37da00dc4d300362a2a367c6cf1bc11bd61558d5c841b08342c446f1850654b2377c329031a1c8a36ad21908811b1e0b2815d1dbd19f637890f68cdf063466d832902325362334c2c105563fa2333c2ab1cc119862469440898f131c937464b817a51ac1c394b48c8f1e140cd832907ae0f641f583908c8b13140c78d2e8c83145ca72463b802e4d5a2f7c65f0bdd137e25a84de8b5f16bc9b246399d623bfc9608fba8c674bfc8bf442b8eb210aa318c5ab02ca518a317c4631a3d18b60b79552836f0ac47ec40b5816a06da315c52123a118a60bc91de8b2314542c88fdb2715188626584c314a518760ce922c8c230b447844609854e3572300c191282517e60bc92168bdf14942204289a0b20adc7fe40298f0a231caa2819b28760ca435683d90dde0a2401445ed8a4a198422045eb895212ea2f4c2a91bd5175e35692088afb100ca4c45798a8640e4203902284bb010404692a12212016c51682eb1e260d0412e80f500f115d672d81931f49156e7fb928f1cbd07fe4368873144a204c41a854101a60eb40ff4553830a14c22a7ce7f032640d22a6c17f089f02ec948844e8a9311746934547807e45122a1c40317c114de1538d348a670224427450f854e3582286c3832821006e00d8acc8a07006c3374175803605d227cc01b0f1d13be00d854289db006c8ec426180360982082c01b020903d600d80f489b3006c46744d3803643b2224c01b0891133e00d90e482e7006c0b944c980363092250c01b0bf1121600d925e88fb006c908447b80361d1a239c01b25ad115e00d92ea889f006c8d94447803643a2221c01b09a5110600d84848063006c018443f82b23bba205c5272ab21c621f6cf891f1907ce0f9866887c30fe48c082f087a71a9c25d438f8eaa0e3a1e1c4b927290ee643d881501a50ede1588f548767043c75143ab855a532a1d3c17728210e9616b932c873f06d4252815924690e6625a84b7249e25621cac51711590e068d7886a86eb4e4c23490ee81af1ed43dc8ae081a7035c00180d286d7016425091d5000648da1b1d2b929c10d7626a931a86b3006c5d290d50f510c061d68300869f0d3c7d282c31f5d0d3e1648748867b0ab47fe433390ca53d218fc2d329e90c36230830c8627135c189431da0c211746be431380b24502188c3431ecd0c06381836b26521da204dcef1209d00be0c29412805b1c1ca264029869e10d200dc02900361f7c04d401b8036208404d87d90621006e00d802f11ee00b4483402f81361c240178906818f0b0c7bd402f803623dc04d87bb0aea246a016c7c31225008e1b786d48037026c017801b004600b401487e30fba0c4a04dc0c70036008c03e80290136031c472831d0fce0c0218ec0c711ca026c18f830185fa23da04dc09b088610fc0148b210d721acc354861d121e40cc06388e50c5a18c418e890a8427084c86e40c7922e0c04221843f226211040148333067a170c2de84df00521f941ac8363122600a43f580290f5e13dc28189d113fe279c31780c7099626b406283ad06b90d8e00d8023087e01ec49689310c5e51ca1acc50f09f2280a19ecad906650cde4f881030b0d0cce1998301088610fc898813d0f2611f400d8023087e243c57f807b066e0cf41b9869911d619f4846906908ae41d219ec90f0f26110421f88e1160a259448084470ace418a19bc43f0e561c944808913088e18bc6814333923600a43e987cf06210c06325830100520c7e3f58311805e006c011802d06250c0601486a30136008c18090f7192a3c4a180c8f7062200a435186ad0f5e191c3258627088610fc898809b005e006c011802d122e243c489890b06020d8439888b311320bb4475878b12361f4c189c50d275d0c4611686470c96189c221843f226200a43d78917121e244c48588f70dee0d8433385d70e62220c2f5430d88b6417a04dc30d005211cc00d86bb0d6a1afc57f809b05060c1a186c0290d76006c011843f0d7e2cfa180c4430dea1bfc37b8609143109d61ad827484f711fc969405d80ba498a139c05d26f9095605c8ac484a7064c4a84251832a22c2127c4410e41092e0368254841b1c9c1064235832635c202ec93500b908ce1bb911c840f0dbc1034231874a448a117c48722b507c63f18d7483cf4634a8c41e3896a15f20eec3f10f9905ce1888c8082e30814ab44153823653aa0a8c1611e9104be24c95a281e730ac8df40f1a316546a070c1491e1503360da8eee819315dc0ee40c788821e62014c821005203c40a380c9019a0384079812f02a204dc0638a2f0ebe3b2c2658362818f00a40648821025e0fb418e813701e2051c079815101c21ed41f089b714360d641d58153126e07c4063831f10962114413885f0a9e102c09682c502e1054e064812f0bda5092097c12f01921c24079872501e2051c23d84730886006c220802d2a72026419e8da10ab61d2c0a18173113a38040a98db882e73b0c74a81571b4904be064870901e603c40a3802908fa11cc00d878d0f0e392c13940f381c203240788147003600b407940cd81c203240788147003600b406680f381de1b1c07340cd849e03cc06689ab13c20324078814700522084221844102a22b041e991270e1a273429b81e281e7032407881470052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174408286dd041e07bc1418287047210d20f7c7230f6e1a74083820f0bfe041436e85d1072619ec0f7840f04730fac1f8867100e9083e3de85b50b2655847c140cd819a39ec7bb81ab1e4503360668e57035e39320f7c7230f6e2184022953d0ce61a742ff81050dba041c2e880610f2e1a8455f843516020dbc013924f03de4e5425a84b309e907be37491010769041639187b70ce61a7408385d110c201840228105047a08e4324820f04760f0c0129199275e237c47a891103de1f0c1f68f8484771dd41c283d0841f1a742e888e70ce21c8c34e8649047209e411e828307a2201447587f7011e0ba44e941058ce21c8c3db88610ce6041c34e8be30bfe01143f390bf020a1a841a688e70ba20184291820f11ca0f42107c7230f6e19cc34e924f10c2110c85f80452a7a041c2e880610f2e2f8c32d83f3070a1a649ca8399096632ea082c6710e462f8c2ff80450fce083c34e88e70ba2018435088e10a460ca411d88ad020a132c07a84f4841f0184022833f16020c8c01388e1249e1dd4464852c820f1c8c43085ff0ce61edc34e866511ba1cd4180820f0822195412f80610f2e196c03688bb29724d8c0e28025020d195620880610f2e0114a9e806d00f1083e39186a111562f8c2ff80450fce01843cb86650caa1ca412f86710cb601843cb88bb26c6009411e83d907a2083c102810710b6233a39ec38527291ca634e865b2a7a22ec9b18025004e09049cf84cb24c24e543ba884f0f420f043fb90390c3224f417e89448cab1c8c4558be30bfe01143f380610f2e196c00a823d04f204f4338801d11760f449ca8729224e195426e912a802b1a7432d953d11764d8c0138241273e132c338801d002a4e5430c884f07822522180c7230f6e19cc34e85ff10c2237439a83010b961c8c02280610d3a1cf411c88e71136110c01293ae91371c8c34e88e7047208f4030879708221a8409e806d0ce222ac1c9867b00ea2f8c2ff80450fce1a741df88eb1136283c5058a13129a1ec430c473d88221c8c022953d00d50c0634e85cb0e461edc339869d10c2239c2ff88dd0e6a08b43328671118e08f411c83d1100a19dc47589d3141e284c39e830091d7493c3aa83c2918f19c439187b70ce61a7443088e70bfe237439a86a10a46110c33b88c691cb0ca4456452393a6262c00a852291c309041e8802707221d54927406b80c21e5c03590d100fd237685f811e91af01b403d411f850e0c8c20e811f06f114162828356919f4e541c294b8822f13745e6406d822e01b49cc90d0918f2c0c83b45818de6136c226452385fa40e200ec4db0a4616149b18583003a160200dd47d003522ee2918a82916b4d8c00a88f505d30ba48b7903891670db4a2e43e7a266440c121407595aa2b445528ad300ea1bdc1f390388f7b0fb4adc8f848b2716842c98f808e6f33dc06b4015802a009c54d87368b6b16d47c4859d1f0d1c36a1894228c3318646e3889d1d391b465b28b3716a22d9c3688b6889cf19dc27388b30e1a0bf45e887bd17b122ce45985930b5240f2459d03f0b3a40ea3a3c41f0e8d22c62658948878701843cb8045239200c41e1924e915b121425c924e9137011454f47e780c21e5c04891c90fcd225e06d8896913323c447683a11229225e00b94a68fcf02443f348958d1e24ba221c0610d1e110c22847b994a2296c3dc8a5e8bc7416c2f1807491230c44aad488b81fe00c2441cb5716aa1ec45a94861a7de24345a5485790ae035ea2380d719422ad2283c91111f2141c46b456795c629cc2b38aca8e032a243808a8690bf0ff41ac485d8f56413a42dc4db0a461144347858a90af40e482d88b5128d0c064d78301141d213e29294c68b031a3c2c0484b94aa297233bc67717a22fe43da8bce8f2f1cac3cb4849a25e511a423d0830b3a423a1d4c1192a490e761d4839d26a50ea654c83a915411ede35087b708c240cc3abc75720a921160f1844c9043481c09f450589ba11321d8c3b10a0903be05d804b1f8a03ba1f6d0a707d91c8e34d8723104235ec3918467169520ee15d82a71fc920de3d883e690571d541c548278f021bca410c7230d364fba1cdc7c10736416a3fccd71055e35723fac4651cf91fa61fe92d88fcf481c92747dd9aba0ad46b845818b0211423ecc4d50ad11b9637280ac8f3311848194723a6261c8c7db87230f311f5e417882d103a434c98f4723a6261c8a3e7c06b21bd1c8e39192e30f9e1f4e2308b408f9b010c3e647cf8eda1c8a3e6c5df0e111f1e2308f788e474c4c3918fb50e461f1c70447cb8b4e04342ec47c9808200ba3e3c2b11fe11ede37d904e8f57118482a4501a04640bc7868ebf0a023f623d4d04d1fe2418478e85011d8d1e6670582b11fe51e4e2838abc8f1f3eec3b58eb08f17118473e478988c241ea3b6d2e30ed31184708475b8e461d2682f846120c918ae2308fbc8a0302dc315411380960ca40c681130a011d1ea2c94828c574abc554417d82fa18aa070c40701c1020e86880828e8b20c49254731886629a2066c1b301991cbe22a902c89cb041427243a7837a0e9a394c1cb1bfd1c9e1558ff28e471a6c38b4721881216b40fd471f88aa382a38bc4552b211c2ea2a870a8e1b0bf45ea93d517ad1c2e7ad852d0db6181a384c091017600c2382d22323b51c0e6a99022897312e406145498a92) (ReplayFast.packedGroup 6 0x47a221c2ad1fe510c669e810d1aa110a60878eaa8833100c0fe4411918615945ef440fa4ee363a206c16b260d06fe382832c828306fc1c1814087db14542c787670a710fae1969271260d0f9e0af8aea87bb00d49b841e183c251321e1d0830bce3eea1e0c1ab1cd10ef61628e0e876b0b54a7a43ad855a40721cdc2ad20090e6602088ae81ab03541c4d2710a7d0e165ef880f01c90d86a6187a50e9e11020b9c87102e621aa195c0670f2a125c2ce886b065619fc43182cf0c1a3a9c9918450868f0ad47aa434585563fda19ac067114d0cae033859d09461e54438886b0cfe22a4431860d230a114423787d886030aac7f842f79c2a0ba61558ffc850f0abc7ec42798576416213bc2d1203905ce454886302e5097e81b8e1504970af47e0424988c6361211eca93262108ee16b8dea847338442328d1e828305ec0a042378e5e40aa116c82b0c160244220421995be41aa107c18d02325192106d47d2a1d07bea7e864a83d7052c49f41bba17e0f9a06dc34701b505ce2518684823f021c42c4117827a37a2083c0450851005600a921c820b1ebc56040e5810e158a06dc351083101d69b68ddc80d71a6c00a40278c76036c302401b808a0d441a082792732092c8e140158eb61a6c332825f003621840308797002a009c3b9877f0e462f8c2c040278cca097c34e80150036132439186a1004e245432d80e523fe23d448887bf0dee0d8481c806b0af23dfa035c52f045a19941c995450d9a23b417e823d11c5009e00a8723003621840308abb12c61a7493294510d4210bc03a401b827a1a8443080610f2e1c8c0228015091a2f8c32d801b00d61dfc3bc87730f0a45ac3798433004a009c3388249229226f40c7811680d7006c350806b0d3a039643080610f2e1c8c00a8be30cb619ec21983932a8a17fc67b8f2d2b92009c0f58b01122a244421a8fa70dee0fac48c883711e101ae34e872310c201843cb801500361a84246806b2b9203941c48963172e10bca6f834d07e20fbc08291972b7610c44ae905320b6159c3d88914820b01844b1842f07e22e5c1c485570aa2178c9d9889881cb011420888d680d7218403087970e460054246865b0209006e350801515760394083808f00361de44c8811f233201aa08fc86100c21e5c00a801b0efe1c8c5f187730de6041c013802501ca01143388249048a0d9c3228334822f1314074401b8d3a041c240808d01ca0054246865b0036045c33c401b8d42006c00a4117820e039439185ff0e66009c350886100c2005455d8117047a047c1d8840d20b5047e04690c310ad045e4b180451cd6484a083c86100c21e5c3918015091a2f8c32d916b26c6041628f851d272a19e2072c6a110c201843cb8723002a2aec246852f17c6196c33d83932a8a1e1434e85ff19ee3cb4ae484d301ca076c47a8911122a0f748ae86f720722c948b786931231039667b8061032a4d0c1ec8559100a0ca411e8b8f0fee114481c869101ca0bf417c897881cb260417b899a80eb1324a2885bb24ca240c30588f111ea245434e839a80d7237c47a88f10af239247778e55036a3bd200dcabb091a57242699199122a23d446f85791dde365472a8157075a236c476819f22664b740728506802b1c8c5f187b710c201140308797002a1a74a44801b00d6175403a88b3020e0a0c21a83f107de041413b885b104d041e32d82432876460c8af83bd099651a4427926121c501d6391869d0baa0114a4480610f2e2f8c03a87a3020a041c37984db0431041e195878107a20fd413b40758e461a742ea8107050e01d2083c723008a52240308be328ba090ca1d832b00f20494a2684dd041a045a035c7230d3a006c10785d110c201840358ad1008a113403d898516bd01ae39180150d3a0f9a00dc72310c201143db801529121a74030879717c619bc00d84cb07ce047c03580750f46072c08286f309b65532082c65b0eea0e144274075808a522424180610f2e141200dc01b0e46218400a87b70cde104434e8b9700c21e5c3918483008a522486884cb11ce172c56887931481006e34e85cb003501ae19587810e39006e3918be30f6e21840308797002a006c03a866f0d3a239c0354075808a5224048817b00ea0cac11b920702e60e0c0df814080eb05ec022948904920f641e7802b0f020e0c41081bb297101ae3db869d10c222ac03a86a100d640e203ac07500361c8c4308105046e0184022892f089a03fc018868f0af5041643087230f6e005402280610f2e01d4124802729122f8c497844d020a1e043ba86f30cea0e62082c68f0ced01d600d869d220501ae70b82ab1ffd0076252892680371c8c43080450f6e0054a44801b082201aa00dc72310c200543db8045048a009c121832b00c21e5ca448be30cb6006c33c924f0eea2324379401b8e4600543db918328ba21840229489090601843cb8475003605ec386401b8cea1c8c43080150f6e50ec34e82430d4219ec44a88e70b9644cc455839309ce186436883c100e9005643080610f2e1c8c02287b717c617fc339869d0fce041c08290bf0baa0054141823d050e09e400d8435068a0fc41f788bb0b0d006e391869d00c21e5c32d813d003622ec338801d07a21cf445a40158cb654f445d9363004e0234120939f099a00541e388b0820b041c39188610bfe1edc34e83930cf6)) (q (ReplayFast.packedGroup 6 0x2ce059862f08c61f72067c111248102ce059813d019e0a141248d1f1bd6366402882391c2a0b5c99e90d310d64b3211cc2390493033c12482ff1aba1314aa395b685ff12640b285ab006a518a142c4a9027a02cc067845500960a146f58e0900ce08e470a849903a219647099547259a21ac18c82ff1b710c660a794f111a108e63538238850b12a409e80b3019e09240e884a927de551c9b342498952118c6ae8d8500d61312067c52f019e347c6e89485083e3dbc3a582852b5d033e1248319019e353a18cc4a9083e3dbc1bd831908c635746988d450936056415c8d8300d624746c28d870cb20e04301431988aa14bc254831904210a1614295470bfa1aec3c3431980960244a3580bb292a0e0c8dc8ced21f9092622a82491a9e35e4a42841f1ede1d2c10642498492033e7aa80cf2a8e12ca17fc709086e07da124c3290a5e521420f8f6f0e9608342f586bb22ca14d2106d37327be4b82067c4651ef102ce317852f05fe07942af84a9027a02cc0678d391d6a167423281d11d9e1ac476840cf8932569a059c0b3072a12a40678e811cbe01ac2e340cfa5f21ff4a7b40b388aa033c1068ec71da634e403382e3259602cc3fe81d310da4e2c766420d819e14bc0f2855f08aa12a401d824900d60b8c18c8d7922363a9c10681d308360c8c6bf842b289d0c6697c8801106216ac22a831921b1033e29781e50abe16ac22a84a90342033c1cac4631a71033e97c87ff1002205443e80cf00d60b8c1ca831983523a9c18c8ff0872b4be44008831072a43646a243199d4e0ae483340cf80763614794810b016e521c7b280cf0eb20c6217fc2ff0c5d190e7bd860185723d52259c2b91ef50bfe09e82ff0966171e23184c58572360a17fc6010b8e126417f86b1098a05acad98d38898b13142ce92f90ffa21b430187fb21a6190c35a8d868c8747e43fa4601895201ac6c284650d6242322e3cd4f08ca1ac47bc459d9c824aec69c42ff883e023c35a82ff25360cfc19194750ce619c433583d10e8e14063aa844087530ca4a35818101de338ca3f920707061e041eb40ef865203ba128c92f00c21f3211bc1670b2a06cc55194e082e705cc8168237027a19dc1284375808a52e403c4237846e4c4c1288173205a08dc1d4845520561ab481c806b206e399c24d8df706ea514481882d30b390ea611b8173205a0ea46cb92852ada14021d4c173204637dc15a8fd8846f094411b8fd30b8d0dd6817837507523afa2e3c17307c70f8c81a423782e608da2dcc7610ec6410a240c1b5016e4c44acb925884a305cc3cc902c82e712040b98d9704a2180422a8be910850946300825102e6147e6cb876884a305cc31c84810d961b14128851d8582337a128c06b091a1de42e3813d28a24e1c12893430f5a147c28e94690fda1c949ca448182e6365c1f486f888870a9c72d43e985560af47cc433b81022edc985417382e6010497b817306760104364813702e60fa4a7f85d087d305cc19d86c500821a8219dc17300824bdc221867f026d0cce22a906082e7110c0b983331c1a115483084810b710cce0b9921b088604f41f4848125c20cec45c864300d64e141998769057a1e3a321c05b011e124c36286910d1a11440f1936287d305cc90d8443231655ec22a90631d8e125c3b5433380b632549708f131f2105ce0b98e0d04bf0aac7fa4173888611540b98d991c12126c12f8e1506660fa43568e17286a21c4454892f0b531834282d48d1bd50fa622181730ed10cce70a82d5093611547048e13125e168c30683330955047e24d938b0a2a047c435425f888616040b9c44302e61b3422a8e75008604643c58539057a396a0b9c44302e6097a17fc4551d8e0bfc835425f85560dd475a41738cde1b2c22180430232190c35683e90a7205cc15e8fc282e7126c2d4943504be05cc2824643888618e4321891d05821eaa321c4610c851b361ba8e408d9701ac337c2c5026d190e15e8fbc8b3b167433743a98752190c497463b85a20b546f84443888618ea364c061269e46b2350c0610f9d08f611e92208c731b2c03586c88a0b12642d482bd0c064e4c436886b0c721ff4869850518fd1a7687a9209220642fc929469b83721a665f487988d1f4f647df468588aa39d233fc455099119de19d81b882e70b540b9466f82e612aa32ac2d105aa405a329c46121190dd626185a306e9192e2308ece8c8b0b5c6f346018c8a110e221910f0082180437e904e8c9311349e5888a8887110c8394645a05a18ee3938e0a8753010c1d4456d88aa1ea21f4c45506010cee02d947d23f907ee0fd8ad720a107ee0b78b7282af07ec82881571e4107ee0b788d880af3bf486c4055894a165428a913b00aa21dc3288ec480ab06cc28a913b02ce21dc44090d310c63b1441a923b00aa02a42b6865303f6015c97483e90675186615c8fd88c17118c6b446059aba178e1598d548ba30b0c2c945b5858635c22c9c2ad1fc9160622a876d1c1115eea3e8ce68acf0afc1628de08acb02eca8581ee8ac70b441bf43638b3e0d8a291c59b0a4515663a2880a8a47129428c814d0a4514e614595248a471f5c734436386c64e02283c2d1203d141600090e689cf0ab472f44c9855a3fc2262cd5d08ca3fe225bc39925c63a02259c4631ab9050e25a84b70285120643488b888df0ab46f544118822) (ReplayFast.packedGroup 6 0x8ee17d80830ed21e6418480b3063e03d425485cd016624844828193047604ac56789571dda4d1c1e18515095621b44358a251026434c91d913b00020024951846102a23aecad49054863f02cc02093a3020e02cc02093a308c23ef4187c2c920a908ee24b849b1cf504c62d1859720f1041e08391de81070ccc11d8083095202cc0b9813109e2168c187831f08aa15ec4cf8455016638249718e1503ee12649c0860d10e222a42824415816637441cc9570863f13c418780b31bee06e61cc81b8861f12a405981730b46157418f84fb082a19fc03092e3220a18342b384b709324e041618871115252349c0886d103a21ac62d80b30ab60c3c726456789360ab4255887111520ed47fe4415816655c472b806125c6126c8828f7d0956183420a44fb816655ec5f48566863f02cc2d18455205601849719105206e18349c0887111520c7a278c4a9016605cc706902f12661154830806125c60e64882907f1cf218349c0841590ca0ed2199c23b05f61e6218cd023056e3f6217dc46109f503d68ef82830082023453f810701020064ad480f4847708ec04182fb0166064c2788be906660c64ab8841517d6154c342855791aa55e2278c333016612a420a84f10aa62172278c5a30166064c3d595a90f16192c24d84ab10da289455488b6882b02cc8ef8393020d0cce059878917d20cca18cc0b323be01049d1810685f708ec17d8415016601042f984551f6a155cab884f1209a154cad48f1d06323b1a2abc0b3008217cc9d1855717d516061598eb48aaf02cc02085f309e30adc22a8ff0882b02cc11d804105f617cc041833285f708ec0418789082a02cc17d846120aa3de47de85532b523c9418c8ece882b02cc02093a30f1204ac17d90551f5e168c2f38acf0b821e3482d875f15b50bee23082fa863300fc18c423b88aa02cc0c980831c1a3664704849b0b461da49718e15125e19449c0860d10e222a411d868081df0604077433d827a010c278408381060c26a5e80b28107020c2c080b28107020c18484150aae0cf481b45578aae02cc12e85bb0ba3224c2e845bb9ec2399c2d8938110e620d4059804122124a6475f85e31e19155e24780b30c3a0d3a28fc1870aad1056184846f1bed0c260598309082e3854041957b016624bc3068193127636649c08871115208eca7a430981660c2403081ed011a01049d491090be61922184c2392af60a3e24792d48473115411c4059a0d2016474041cb9cb64ccc7384083816612a40b9872700c21e5c09e85bb0a3e0a3c4978617010610540e589e907f60c2228fc51f01651c9e0598d972af50c66261810d06322aa2319c50102a113c620f84f1031a04640e5863323ad1c960d595168c67007c31942ff89860c6c08682fe8e47018422693cb1602503a0ffc16110d6434c08684c30e4a07fc00087228e4b058443590d310da204c08684c302a207fc0048723a1ce408a37ed19521cd1a2e3b3831b0a2e00fc05b84c301a918fe4ef902288c71f5c9d0441199b618fc9cf438387061a2a059c46301663572187c14f061d0e0e438886b1152434c20840b38dfa0ab4059430f89321944044830f070606b4468471d80e228c2386c52708811a5634a84408dfb4ee423186fd221e02cc382c6091aa91bf623180b30dea347a368c1110da11bde7fa82a920a11bce75182a9282a3da207fd109253203fa36ec615239a2c742704153815a004c0a946d1821e3ab2366c4b126c11b2617a82668d8b074c45c46a18a42060c2274691a5261b9204bc047012d19de34a81f685c30b84972460b83960e42059c0b30c150a1e1439022836f06dc7d2466f832a50da059c0b308c635f4337930f091e4b54339c7f91aa919be23193ef0d6217f468f462f971e11322fec4c51ab917ae0798d448bc706ac51a454d8cb21532114c14b045108e611c8fb48b8f06ac924927e8b3b00e401b8eb08b23011ca7944a1811e128426d93608abf065420f85bb25790ede1db8f4a86570ae47fe42638f5a3db43bd83d4816702cc305422d87e608b2097c32b025d0986949806728fa023c175834104c611444128260877320942708529027d01560b383b900a9153616b91848a6b1ff440e94bf2591140600480a689671d4c2804429822210a2232c3cf06d2087a215d2ef03ed08b61c5875304590ee63af8590872b527c18cd27124790bfe0b083b9240108d6293854c816702cc18c8463046a357417f8d83221e31746aa82af1ae10bfe15b8d7129fe178a11ac4990952353c17f8cf91aba35e432c88b9035208d46a2814f11a221dc2158d8325ee011c1ca442b895233e46bc88b9035212646ae86591a8a353c0a788d110ee16ac3208d712b520e565548d38846b0bfc6ae83951b061244887809d1aaa06141578234872b35741ca82b704690e566ae818523be178a17fcd5d1a9e34c424c865905fe145c0d5814f074a201c40e8533001e04ca17fcd4f1a620bfc6c18d450faa34e416b8499103e21b4435881321a6468217fc2d70cb216ac24c9381056e2354436886b1ae2351441e90d305fe061405383a51afe002c0d494b725d90e0e328851709324e04609886d10d610f421d8a25235e14f41c0d1210eca1d74369431988c6361435393ee85ff145476242fb856e3fe2142c2b71ed109260aa82fa84730acc7f840b38c5e02cc23195b11aa9))) (q (q (ReplayFast.packedGroup 6 0x210411442458c5603ec15e8238845308e425480b301f60bd40b9870e844f382443888a9092d07fe2f48e0083df443c02a40ff81fe02ca07dc7990166064c01ec78b00170154059803d01f6115400584a900d62fa483440fd89520154035865281f712a402a806b0ca6002e059803d01fa03ec5f48455060202cc01e800b0d3503ee059803d01fa0a2c02a85fb03fe079402281ef2456090c07d803d00aa03f42fd80b30516011412282270486120c254806b0c4a175c32640fb8a720da406e812501f64c6a0f7c0b3007a03f45f4957a83073fc4154904c81fb118400580fd0c6a40ca07ec1ff0936015407e84611c2241ec40f88d503061f5479241838142002c254805500d60b4c0ff8131093602cc436886b1026434c99e80a9000200240d581830f923c840a88e94830721cc41a886d1026060c0a88ebf1d6a0aa47614183a05e3b2c2be9050826307942d5893281fb002c05984612066384420b875680170154358813100aa00f4059931303fe126c05084a900d6002c0b1846120f62cf407e8603069e423a0b1c1e500aa19942b780b302ca058c274827f19de0ea482840fd90da21ac3fe90d31b9a0252005c13103fe126c23085b101fa12ac0988ff9016600f4141800b28760ad482a40fd895201540358ff901661154832806103ca00f415a92450e464152005c13100aa00f40ff849b10da21ac41e90d3049608a407e865905ae0e9405381a9056a002c4e78f17054a1e140cd926881fb02cc03080550bee17fc02286650ade32d47968f050122273c05d818303de46e42428a81152e4a4407e912a849707fc22a8ff1074a06a40d589cf1e3907fe0ff9571007a02cc5f487c683ff12a402a80b302e600f435891932b1907ee3798f548263015401e86b1221e1da207fc041268a0a1a01ec24b007a07ec0ff80ff007a04c4254805500d602cc83f8e151f8223540208f29005e09e2125c03d03f6092c0ff40ff84a203fc125c03d09520154035824a84a300f40fd81ff80aa12a40359036807b07fc17d81fb0262126c128803d057a18c4817425184c607fe17d830903f604c419985f102620cf4059804103f6126c02a85b1054e3fd446a881f1e0a00bc12881ff1d690cf622a8b6e86670154059902f1bee23540208f0d005e0a1a184c1fb026201540598de11f723e9402088d51dfe00bc1cb42fb81fe0bec15881fb060f0af47ec42fb84c603fe0fd82fb01fe0c1a115c22b006103fe059806103f64c6c88285df0df2023402080ff00610c1e22a80b31c1240ac02093450576413217dc1fb016637847d28041268a0e5a0fdc0550d6207ea131c13108aa126c0598fb50b6212ac43687fd11963ac41318fb911aa094477f41fb8fa607ea131c86b21a604c47cc83a5035206ac4e78efe83f701543588238826304c41db823a82630bec254805500d6194c11d8307067a12a40598173093604c419985cb06c600f41589463028e07ec08c954f061107ee0a384a90b9604c4059817300aa01ac0fd841f04c6087c56a90f5225e3ffa1b1c4a900aa01ac7dd8fbd1f861e542d792f315a90d3e35a8054867b18ac01e849b05620ccc19e9463028e12a4059817300aa01acaba8fff083e1e1413194830e72035a19ec461108d0cce02a84a901661ad40b9430784760c1c25480b302e6126c31582b12aea0ccc7fa8cb527260cf475a433386660ac42d18ff48667168c7dc430784760154a289574847708e411d82fb8166015425486b102e508ee02a80b32626374211cc0b300aa4c4c3b4405580aa04da0dcc0910ac9020e0598f610326395a02ac055058a02cc0dc80830d3206e40419193016506e602a811f81260c1a041c05508aa449202ac0b30666015408f80830732139a041c083023f01540dc40838666047c04182fa80ab02cc11d84a900aa05cc04180a1047211541d5834f06c6155c059839b25c60eb21b1c0b32ae24b8c1568f5c869f0d3c1b1839b055a02cc03083630936404440f8871115222f41da439b88aa0e6a1d5c239023e020c02a80b30666010411d889309920eac278859f03664e241568873106a141497185391fde042420c45058b3e0ab40d984550c7e52ac8848eb689e3224c27843ab912612a4059817307551326199811f112608e404184c906c613c61619052899308e40418055069f12a40598173069e3dda1c1c48f09e10d3e24d83828473147c22a80b30476020c02a9031205606cc9c492e310d640dc86983a51fb1047e199811f069e115415f8238869f047c0dcc0550666399c0dc80b2847302cc72d83991f69047e11c823b00aa0d3c08f81b3271221ac869932d08aa0284264411f895202cc0b9957125c614147be811f1ee9141628280b28aaf06cc9c4886b21a64cb4264c0b305a64b8c264902a869f02cc199841700aa0d3a28fc0b300aa141625481731ec113ee81185b9207113c6290851e8473020c02a8fbb057e40c202ac3330476020c11c84f101664b5424780410be6015405992d5091e01042f993a30c52062c2b64239866608ec05980410be608e2278c0b3008217ccabf4333866608ea24bc5a903ed0cce05984552ae62fa4704431f89962f92184d1bd01650bee25480b305ea05ccab8845520c64e24436881d05864134a648ec723be1d440c28f1c80ab115405981932ae239d46708ce520c2155c02a85532099) (ReplayFast.packedGroup 6 0xe6e088810d073517c6088810d1a650f9e08683e68bdf450c2eb450b88060b540a6850b274d17a61c981e50356298c4b68a8c8bc70a9c24d45d7a62616ee3c185b9849616c615980bc866706cc199430f851e0c3a0a6c403035605345e58bde8b5f0b0c3c14505855a02f2273c59b127d0c3e1878e7d0b3e39f4020808d0cf61014299845b1ce90c3e18785af0a0a3ef481984e7054e3592282c5050b62119c30445b188ce35a22d7c30f228616a22d5c45b205516a624d85a384960a9c05e455983661564a70430f861e1adc98988608b3f119c698430fa97a218498781e521f2048c18785748b2f4c3c2c2d0f9239d0c3e0958585061e422a2c2d3c30bce0b246b88111148515d67de850588ce355221bc45b1fe11086706800b035a141421086af086d15be2cd856e8843366421085751ea210dc35c858500a20bbe6fb8e131c1e0bbc70b45859a5234746928d2d0ca20b5494094e08aeb1af421bc227084310dc357856d084115962e187768843108470944379b3215b402281e50cf6561c98d892f086e0bb47a884490122077c8cc82d512be06cc2b2456f88121cb43ca87c48adb1af42b3d1932b0d15960d58dbe8a93152469084671c39141628286f88ab716dc4ed455780864c6c4978061235a46247a88539a84242da299d31b125e4f2c7a884488a0b567c0d644e780a247bc088803904d61f42063c3112181002e00580c709ce04c428291131f721abc81782bf20f9141600580c70d7a04c2273ce0d018f002c27380c71ba113e62db822f09f2276a063c1c50a0a1abc7b0851f1126031c7b4451f9e960afc7bd45058d7a0712278c22f13b61c4c5c780b289cf394c6fa81ac89b70b5432244c98496130615780bc816702cc2c242ef85aa194434141dd8b8a549c17781dd0435000e00186fa8137000c04d425b8006096a0fac00303e912fe001932a896f000c85144ab8006413a254c0031f911286001900c8937000c81644998006388a24bc00321351216001909c8907000c84c44618006428222ac0031b19111e0018d7a8887000c82f4419800641ba20bc00320ed10560019070880b000c73b43b780063b221dac00319d10eb60018cea8757000c75c43a580063b5a1cdc0031a750e660019074872f000c7b1436380063c7a1a7c0031e0d0cf60018f308667000c79743098006427a183c0031abd0bee001900885cb000c80042878006402a13fc003201d09e60018cb884c7000c70c425d8006362a128c0031ad5092e0018fb6848b000c7d4423d80063e6a11dc0031f8d08a60018de283df000c7e540ff80063a1207ece17045237da005c0fd20f6002c07e81628107389c2338d22801703f470680fd0016020a07ec08303de374407f80fc8473119c6a740ffa6d6067488980fe8453101470042279c22119c68f41ff8b3208f20f7cdf5010704c404181c580063dca041c083035b000c7054183a0f6058e2338d7c8263000c83640ff9e963da41578f5481fb353c2338f7881f7024429081172885020e6cb8b4b08ce020a05ec0031fe502ce17785828107000c6cb8d7a80ab117c83d400b9eea4dac0c8911320a23ee41578ff4800f16dc243851b0272160c0e28ec113e219bc55589a4800702cc05e84a900aa01ac003800303260ba481b400388aa001c001800b0952015403580b31c2a12dc834400781f6001c041813101fa0aac9c082bd10da001c3fe88cb000601540598f991d6a17ec145943b0a3903f600380bd0166000c07e81f70c2603ec0c98055205e3f6407f903105be3afc02193d30bf60a2ca1d812f856a408a07fc0b3017a064c7ec86590106058c07ec007016602f40c98455012623ba07dc055000e03ec05e808301fe03f415580b3032604bc81c86ad000503fe07d8659017a001c04180b3032603fc155903102c702cc05e8193000616c40fb86170c1a001c22a857b00b6126402a86650ade12ac43688710ffa22a446586811d7e0b3c172953681ff03ec07ec00708aa02cc05e8193055640aa07dc08308aa02f4001805501f63fc409786ad1ffd03ee05980bd0326001c18380bd0166000c00384551fe24d842bd8055091a064c04786650ade3f647fb8f99094217bc26d80450516438c28e4083895202cc05e819302e6001c005870f010502f605e800b08aa39d472f80030166399c5f48442817b000c3588054807b132c5268abc800f02cc02a9313007a001c25480b3032605cc20a84991bee383440f8455044d00f60598007032600f402081ef07324d1405e8455030502f6059800b01fe15d201ec23b007a16c405980070326126400180551c1e37dc22a8e09263607dc26a860d1bd6523437c88a5008a14e444389850ad607fc3308db8807b015424684a90166001c0c98173011e000c332856f00d609742f78c431bee1154704931b0942136c37c80450516438c0ff4003800603f2003c00b00aa02cc9898d98800703ec24c80550cca15bc059823901261154114803d0af602f409884ab10da1ff4512881d0556232c12281630a3a02541c98003000e3fd46578cb31d6a0ea47828535293e521c8f48533035a130425f91210e86195c36940bd81f608e422a803d0af602cc02d808f04520bd402a86650ade12a41228045049621b43fe82ab0a3a232c3c28eb503360ca405e856507ae0f6432386390fd61b9c3aa84468497)) (q (ReplayFast.packedGroup 6 0x341134141801a062c6fa8182801b00348a1818a801b001c21e8141001a384c84282df1da204648c6943f25b500360068141087a062c003808702f61ae45f4943f0232083c1d7858f058a1944297902b149a0f9481c420f8ca214bc7078e092756385c1dd83e482f710f402280070cf605ec0eec061263624bc8d6853900f505ee00685412b0d003621e818b23261af496d818b02820774328843d0506464c2978007094e021c16686f1059e083cac284cb098605ac148800d260e188c43b817b129649d2166c18b03ba10f48c982cd1dd50a4625f906283bb15b421e4141826e05040f2800b087a062c003829105e6158435c943f2b020b1433d902f207217140ca861326b607722b0c1e5087a002c0a0818b0522150616285aa875f0b1481842f383ca3f5c0054291858a0a420a0c13703ca028421e82830316464c00584a70cf619442a083af0de20b3c35e820f2b0a003431181410a422df20a0c6f1027a01140a082f306a646d21d7c18b087a464c2b0904d0d7a0eba2b0c1e5059a002a2a0c43d2326001c83186bd097f116c841418b8142079405580930016001c25384190f0619442d8824b23be18a40c5814706c60edc98384bf2b2903562c78515098605b401f831b0ede003c06a43078f0606d616281ac81571e0c16c81ac801b06d42b09215001a02aa00cc2cd0955001e00c9295000d07067f18a78825b130c19692710a81027e25582a9017900f61548306800f00f400c8c5f18ba001c00c803d03ca024c00583b7025a0d8c0e0852702f2027c09f412d825a111c1968811219e096c8d545098a0a1e0a01ec019252a001c223803d003206440f28093001614bc253808727461e0cad480170ca20edc265942f09860d8c28b832d02aa20444a587f0807b001c22384ab003200f42dd4217856e02f2083d3b50b7e07042938179274a085a01ec1e50126002c25380870c52062c1b18783076e145c32884c3006e192200cc10700321abc01e84d385ea038a00cc0a1003200f400382ab0dea12062338ff887c7119c240403d820e028421e8019000e00f435780a1087a001c00c803d020e1af41f141078142006408384cf855602f2083c0a1003210f4003803d09361ac408340b5816a0eda083c0a105b60062003c0a1000e133c94a94ff020e05ca267c0a1000e4a54050800700824e8c25593130f061276164824a81f7123407d4465883a1192218c429086111be022869c886f12746f743dfa1ea18aa06dc34101b50aee35b806a84670aec269421b8576133a0b1c69f00d5045e32894e6814b19d408b403d807a218431f80a50d6e16fc0f692c1083e52140c68f6f0e96182c10d40a58d6e16fc29784a70996058c6c08ecf21160144261810f0ca24be455e88fb147a14243fd80a504662b0a0b1c6b708ce17f201ec861007a3d440b1435b85ae02f2003c01906b6001a1d7c45b20a90d6e17a81730b7e12bc1628489026d00f67a8907a800f006421e8007075e14bc1ad85bf0d7a1ae4a1f90390232169401e43af86b61af46fa902e86b705cc35882db8f060b6615c80bc800f04f421e8019000e0b6c2df80450cf60d6c2d5806105b10d6e16d959d06170ebc8c982b9086d0b6e297804502e6105414583b70996130c0b5863100c2469405e82b90f061ad434e84170b4a1cb45ae40078032001c21e428ba34e05ca003c28b052216acace8b7d0cca19ec28d86bf000e07740ca8b88852337d48c9902e851704c405e82b90f06514412cc2b50955006621e8259003206b413cc6af08de384a00cc22705aa0bd4210852f008a05cc2df827905161ae4a1f80191bfa12bcaa0811905224eac2658bab0a122eb213cc67b2b0e0b6c1ef892e84b309e412c822684f304f421e827905b72fa403080450cf606b42df919305b34c6c49791ad12c645dc9ad84dd218e12249a886c284f3561c12cc1ad0d7a37da05ac03500a2129c261816b021e0b7c97c923504b21fec3ff830b21a61f6c40a91f91e2201cc19680d104f20b6416d835b0169192608786478ece05b429f887710f61fc440a800f01a110f621e83e90d9d10f621e81b71bed191624491768c7f35a42339032887b567c31f443b88ba3fc21f2c4390ebe1dba1c0c4671c21039632884c3094e0cb428b8811102a206407291af11a221ec21e843b07ca0e0429f463f8bde06b22d5c5ab206518d60b984468c631c5c3a4462ba266506407545ef8bde092a312cf61058a3dea30eca570a12296a309d03117ea40aa2f8c173038917be15880bc8a6f1e545224481858a422a1f3c419082e12041b1401d88320d8c22184d700390aee244806a8527002c21085ef0526165c1f34293861e17bc88483e7094e1af415d85f10a6e044430b8ebf03ca3c3414985f28a6f07940918d690a6e0b540ce867b021a35140f281ab02922b9c1f08ae88be3129c6aa8eff1d6205242f942bb87ce1af42f882bb0222185c30990228c2f00e4028826b2415184e75f84a702be3c342f9c1110be648fa15dcd71057604346b4814d1a890aee15d8d368be317c47d28faf029a3bfa304c1110c07033451943e78c0644240c383e7268a005c3c892c703520dec12580bd094e196416b8223219602a21f3c1e50246061c255824b0c120f9c1db4609891e0ce438a871b2935180e253910907360edc2238363247e05242f9c4fd0b8d) (q (ReplayFast.packedGroup 6 0x44889800d00de00aa072c4c3076d004600286b7000a060c0068011022201bc00384a703fe14bc2d3811304960d8c3ea812309960edc261816115de0614053c4c109550046003800d001605a40c5808700a2444c87c859d0a5e132c0378123229a3d2c751810f098624947aa82af04463da40c28eef00220cb2002c00d00de001c0c18005222643e409180a70852039429781c19bae132c51e40e581420a4c83e40a7800e00340378183000a43e40919113014e0444072852f099628f426185811d6103960c18005222602841498458814f001c0068183000a002c05381c104420a2c8a681851dde322464680e48517001c7b44221a2263d2a0e0d0f9000e3a8a053d0f90a5e132c037812307261d9c751810f09862c7c35f878c800b003403793670306003402884a70ca2062c08881c10516169c089836302fe02f416b82b3014e092c4038809245220f43ed847524ce0dec15282b7000a088425594d500e50a2e0e081830493442409841ff81420a4c09841c1801a062c088806f000e048c0e0852f03bb132c8ac83b6838300340c58183094e0284098848f052601249149299028e0edc2f983628317001c0e240e5821e00dc2618651094e021c28b81550c8e0acc0724183835a1af41c0800c82d3001c6e84113829e171a00ecc7120b5003600e86bd001a007488985671a3d007600e800d801a044c87c959e8227003422381ad26261e0cad480b5893a12aa006c00d016a444c68f86bd2226159a05ac00d003b111c00380f503590036003800d0a5e007405a81230996353c69c80f389864d5205ad143087900760068447000e129c0d683b7038a092c98984c302c2169c3c1865105fe12ac2a983630356151c4688810801b028421082931afa4c4c7fa8fb9056641f2003c0b5014203cc049843d003a14bc00684a70cf60b4c00380351e22201c3fe92f9012a31fc0a3816f01aa05040258c6308ba23bc08982ab08ce1abc7fc41138096332c7869023012202ec0899431231d0356267849a800f001c07980b502f5001e0798093016a18d421e800d000e19ec06a86af02d20aac180845b1ff105a605a85aa82833afc1558eb4816b003435b80b481f747948e540b581e603ec01a8051016a04f4049843d003a001c253835b08320eb4788839f100e0d8c3fe80910176025422e816f0886205c25540fb801a1adc05a80f3012610f41458446816b003435b80fb003a03cc0f280b481f7003435b801d000e00340798093087a14bc26580fb0b1e129c04380bd076e1964261816b0d6a4a1c2e589ea81f714bc22a83a50d62130c35a830908de172c47391e108c103ce006814101e603ec8878169030637dc8f78deb101a22a41548e01123a153470b4183803a028400680fb221e0504297867b2756132c17684db151d05a600680fb221e001c70740fb81f6050400e852f001a028433d843d276a317417684cb02d205e40c182d5151e130c75882a71d69060e29784cb0cf6408c52682ed05a6060c75f41698cf60504050800d01f60bb4079806f02d21abc14b818a82d300740b4858f01f6028421e93b50a5e132c33d8141001a0bb462e80f3000e408c52681c105ae2eac2e490390f2a1d8c5d89163175d070675982491e01062e16a81c081e70034079910f01e6347c00680fb000e19ec06a86af2b0d060e0b68b4282d319ec0a080a1087a03ec00393b5003a14bc26582ed1d9a0b4c9e74141801a1adc07dc00d01f6443c0d640fb801a06b462e84c9095503ce006843d26263174339401d801a05a4357800d03ca002c00e816902821adc07d81830cf602840068093087a0b4c0c5845d08ce33d483286b301e6423c0ff8f24831719ec050800d012610f41698c171b021acc22d8d871af207fc2f540fb82d2003435780fa82fb35a422e902a81f700340f2800b003a05a40a086b70c7e060c2e286f508ce33d476790cd01f63c920a0c169003a00340038d7f08ce05020b4c01d088e00342338415000e10641ad920d101a22a435684170a9a02f2015c6b110c1007600681e50142002c049843d003a1abc00386b70cf60354022829d0b560b541768a95055623bc3078ff8803b062c0f2800b012610f400680070cf604c40b991a705061ac41db86b50376105c2cc801d00c2258c0158785083e06547b680d6805705cc14186b5076e123402284ab242605a4015817d07cd00761d6801d067603ea0c5c1e50016024c21e800d000e19ec20c80d520c6116c0a0c6af210503560228be903b900360c5800703ca00340a0809309164ed400580d51b06421476882491e4e05e404e40d5814207940a08093001614bc0c593b50cf6132c06a86bd22260bb416993cf1d620afc75f4291857e355206ac141001a062c889812b01aa083e0c8914c81ab444c0f2809300164ed4003808701aa083c148817922990a460438007276a0794049800b222603542338f2504923b3a107c52f09963eec8298ecd0786130c087831b16360cc45dd40d58ca235fc6b88d391aaa1d9c06a4141826e050410782b9058a3f620a0c20f028200340c580071a3e014435c82ee841f050435e818a828300340a0822702f60f8c30c417b8dea35a20a0c1410a5e10f4006818b000e05ec107841f0d7e0a4415c82df1d6a0634a4283291ede1d2c3c387130e222302148cd7f08ce420a107cb8902f7) (ReplayFast.packedGroup 6 0x5040ae8559068908860fd80a102a2097c21041fb82a206dc002902f03f63d4481841fb81420544210800500523afc0ae84a70cf606cc9bf882d21a60b4c054415180520014003867b0142054416a8141021a07fa0a0c029000a05046d2415180520014253867b014237dc75f92f900761fec3ff90d3102a05441698500836f00bc002849b088e06dc02081fb02624d1404f41fb836e07ec3c18029076e0434002849b005e111c2d385d906c61f24255857d105e20b440990d30df907fe29784c309962a3c0928a3c83f707ec098800509360b140d6802f088e17442eb41fb800a126c01483b7058a06b408682d50cf6028429785a702c2130c2ec82c309960d8c2558185253907ae2618161021a3d640efc001021a4c820ddc10d227a31ea092d55705e20d3419f81248053001c05080290376077c24481eb282a07ec0ff822704420c3c8288f211592142a110c1bb03be07ac0ff8029282a0b5400280070cf602842d382ed152216f42a18220844f505411a41ff805206ec0ef81eb005e00140038227282a07fc8848d7c844f505416a867b0142089c9b5817f05da03340ed8a62844f35c411b8d7e844310cc54641fb83be1abc0dd41eb83be06ec014802f0cf607ac02586af03f6347c6f595870cb224bc03093cb0c1a1c249418db883f719ec014802f055635747fc845b060224bc9e582c108223f920f5c0290d9e0fa401441df83be092401481bb03be5054255840305aa169c0b393a70faa0d8a0efc02903bb133c0d641bb805200bc25381bb03ba077c6c1936b028e05fc0cb81991e4e415c83e81ab0a2e169c23141df837607742458029005e077c0f5882903f607fe9b581990ded07ee41485b483d7077c0ee8093037600a401781eb1afa4dac0cb829c83bf06ec0ee848b00520b5401780050cf6028416181df105235c49b5817f05da3c5c47481ab0a2e0e120efc2c30c0a4dac0cb8f9683bb001407141bb836e1e0c0148005058612aca6485a8836f001406a81ac8337053c0b28db8825f06ac1994029805e0014014819b0227450c6b44029800a077c01780070cf6028408981bb0842066c6b4902f008606dc7ec81dd199217ec014812e836f00140dd80a1036e10820eed03308b614cc81541bb800a37dc2978113000a332401781bb1ad2332c7ec865917e60ad478683a9204506ee00281b68337001424d4113800a37dc00281ba805f01bc00280070cf602840cd802f001614bc7b082d50226048c75184cb021e130c1768b0c8227044c003802f000a3d840cd8dd1018a07ea089c007005e00147b091ef100e204c0ee819b1ba2122c0058f7b0a3e0b0c7b488291a263a8c1968eee805f0774233822104f20a0c017828f03fd00be13c8221050648ac0a38049044e47bc405883102220774028806f000e129c2d38113119a31ec1528123051600bc3598f2a854b50543ea8f16850709e411391ef101620c408886170442066c0378007094e07ac7dc85a70226233477f8faf030a50540918eb1099605848124279844e0774110848b094e09e414182d7054a224c9148d131d96051c2f98f20854b0884113827905060a9216bc48b10520a9614782a4859b122c35042a5a0fa0a761619050850709e411391ef101620c408881dd0442122c028806f000e129c29785a702262334141812309960a2c9148d13028e3a5493d8c7b09863c8c8d88f2a851714bc26585a71d8605847ac84c318f6007458c42839052164c82b4279844e044430b8fbf055a3e62113c1dd08ce001481986af03ba0014110903522260014111cfa505663f62110c1dd033601bc0028df704f2089a0f5c0a10a5e0a4a0eec007038a04440378005000e066c24d81ad0c2e092c8879367058612ac44994c9023d066e0cd822103b9066e088819b03ba119c7a881eb058a47bc405813710621abc84181b32a121acc84741eb8336077400280a1000e3d4422e8111205640c42cd927b03d6057478693251d7d077600381c50222066c03780050142001c049867b0936218416a83070c2e092c111812303b9088e2fd83b5005214720eec2ed146d066e0ee819b0443001400384670c4a1abc7bc41dd88ce066c00281dd03fe4b2c3fd90d30d5e47bc81941ff8d5e41ea0eec467033600140ee86b907c640ca0eec00503ba06ee81a82b903750776162907d212610240c141bb800a3f620cdc005000e066c38783968337001424d81311f4647ba006c15d119606cc3a28800800b0014006819b088e06e635b8d82800b001400693c5033700140cd82b908ce06e435e959a8373105435887828337119c7fc86bd0179060e08885a71ec905a6049816509d1047e098812303b900462d985a709090036008811f001a464c35b93bf0d7a422a08fc00d0d7a0c2c002400d82d2047c297813d000a00342538783017a0eb41ad865917e60ad41b184ab07520edc01d92f90ff61ffc86988150c6505a60b486b1023e1e0a0b4c415026201141868061000a047c3c1800d000e129c33d83ad06b605a425586b5082e1cb40c1814b02ba0d8c0dc83b68307105c2d981bb091a0a0c0c1943b033619ac4a98b6708e6174a0c1c3b7021a060c1b181890e462bd20c1c1ab24fa1c920b4c0bd056a001208fc2d90009004600886b70bde0012008c11f00090036003800d0d6e0712006c005000e190a002c183000a))))) (q (q (q (ReplayFast.packedGroup 6 0x3be52381ab15b9036600e8069010e005431882f501421c1c066c0cd0d46004420b915322d90336034809b8d461752014c0430202076200ac051010e00240218069003a0bd40508061019a026423a80ef002a161c6ff879d218a00445528a5714de09a40f48a411562047421a4015814203bc021809908ee175400a84ab0136100c5238a5103561f8c790833d0ece297200ad2e300c2010c17a94c9025e04ec971812b04aa21bc04680610f2e010c03780c505ea0d5c126861b002a1f9412b845700f203640148a6114e22994539863704e904be97180610682437a077c043013211d497182f5025e5324077814323ba18e20a1d2e300c213740ec813b8696437a077d2e300c217542bb8b4d01de1142097c2f50956026c4b6840314a103be3838043011a53242ef829509da00c403c81d901b21f7c3f594ac819b04c42d3819b14ae031c0148a46818f15dc2264051810e01a4050812f03b617340288a6e810f00245638087001201a400e849305ea031c0c088a0818f149c22780ef17b5021e004809700d2173400480bb003a0bd4050808700220034971821908122ac42198abf03024bfc3b8850d0869021e0348493003a1a8c20c863100c21734048859b036629bc04388450881021e48284a50366021c32786890d1a114454884d505a24ab417d4069850a4424004402983560d8a006c2f50c710026004801d1da20ab475a4009801a0434261813b001201a4265914300510036063806920f9002609d80c7001a01a400e907d0b4e04342ec84c302c200142658e131e4e00ec99392f908d21fec3ff880121a6205441880d118f615f40049093272e033209dc783018f031c034810d099607848a1812322b235f423386a520f5033629385bd0f3a2d642c38bed02760dfc5de40c7801a01a4086801d05ea028426581310b4e058426185d901ea0d8c25581b5030a02f457782d12aae2d0c8b0940125d90036034800d20fa07ac842400d80d20074063800c80e7119c82e40518b36169c241400d8246043405084cb001a09e40fd848b00a2076c0668afb098641e4790814924f50146086805120f2169c0b084c301ea2bbc0c2905280a300dc028810d03d6507493d880902be1f6c82880731a2609ac7dc40c780d2007413f810d099609e49b586a5113e031c51e84c316f9031e265810d2b02050c83c85a70986176406381851e45050e08681eb0286418213cc0a1083204c40d9827884ff01a400e800d877a07ac0068e0c80d304dc0e086a5021a09fc0e081e1024601a400e8293090e0234239812305a21a3451b422f890e08bc98a855a80d3007408680a1051602840c3829d00d20ab4152c43b1ab90a76156829389023572145c1db0c0507060e08782850b1e0c0da801c85071174172427f826e07048a181e083df16dc28d84e302710786269801c8383141400e4143814206cc26b8a6d03c228fa063c2f520a6100c0638aac81eb100ca514029824628f200ec005005240dc014801d0d4a126a00ec029003a18fa034c6dd239a01a40a1953f07710076014801d01ea07049b58199113e1a942d541c18052126a07ac1c10053007407a80291ea207fa014c02901ea007400280a103de07fc87c81230b2e076c3048d8483df0a3c8a184b703de0acc13f402981ea00a412fc0051c29088e225890881eb007407a9109003a03d424791f30d56007407a8783044e088c05e4227888e0edc1b181ab029217cc91f92511dfa11aa111c48f030e48a4159824a81eb00a435581ac803b03d481780f50936089c8a1822701ea007481a848b044620a418c401d81ea089c6b48111000a40dc81a85a702463afc52684cb02c217640f58b1915de3c3481886a9030a1e3400e8b2715ee16f48cb85791625089e07a81c1805237da07ac1c1005203d49c6878281eb0704014822701ea097a13cc5cd0b4e0edc265810d09862c640f08b7e81eb03d42dc425f8052070411381ac849349249534227a28609220e0c005044e070485586ab092d07061138783044e097c87c81230862070212fc2270052384a113c005044e097c355907e84bf089c12f90f909961aac09180051da6044c8ac425f844e00a4124c005046f1aac70a401d8ece1d7c00e4227805206b42238111023e56a4110c0bd056e12aa0ffc005073100a6014903500520b6c3558005212106de35485ce8317052c08880352a621c920a8c0050b4e0dac0039069021201848c4414d88ce050635e908c82271b440868d3e80530b6c01486ab0126038a017c4870d4100a6002832a800f06ac29a882f0e49001601480050016044c003870e800b00bc29784cb000e19ec00280a105da00a408982d5279e3a8a017c141029a450c0a08151282a044c014802f000e352c1548d4c82a305340a08029000e05449b581971eaa0a147bd4151805200bc0038d4e829b00a40c541418052044c003870f1ba1044e0038029000a3d82014c0a10282024c01481510a5e443c1494029828206dc8a1802f005206dc0a0811302a214bc04980a10526224c0ff810d061e122c0468d7102be05342ac8d451afe061c35c84f883ff3b441618ec282a3044c16a8141036e00a40178005000e02840a89143021a19ec0ff8d7c83f735f40f58d7e82a305040db8029005e450c69c4113800a06dc0a0802f022505060db82211ea202840a8842103f6) (ReplayFast.packedGroup 6 0x53c0b28dc4800f514c7154001800202ec01680170382002400e80050142028c9ae93f3000e169c7158f3703560c5427e80df14d5001e0028105000e3ca2051c001017600b400b81c10012007400281150146037c06c8f29035629ac27e80078356051c2ae810905ea29bc00385bd07fe0efc0f88213274e299c53a83db07e21cfc11880a914ed001e5378a690b7a102471e8f45000e42ba06cc1c1005a000408a80a3028e042405d80170726002400e82f5000a02841f081d907b60ff41f783f501b2169c83f40d983521574124812905a203b4204812f01b104a65488a8d081204ba051c0bb002e002400e80050146041608281ab062a291c0a78e2a820b3d0c1628dc4814702ec00b83930382002400e82f5000a02841f081d907b60ff41f783f5014616cc2d38e2b1e6e052c5258a5f0ac6293a051c55d01460b44076840901b216f40978e3d1e8a0dac85740ed95422ae43a091b68153234c3cd40a394962a4454680ed0b7a10241628e3c800300140048017020a02ec0598109003a04a40a3824903f220b400082d1200e195494f901c800320b4869882f0ffa02a405184a500023cf48528c7f1c6504a60028009002e02ec05980a103b6007452382f501420bb40948a628177070405d848b005a060421340bb805a007405d949508f104a631d81650ca902ee0168181070e02ec04880170382002400e82f5000a028409d935d25f60bc40a1827d0e32073c0948851064a0ddc23c804b0306062438686630bc2176c12341898b4e12b430e81650c762a420c1d0ab055a405a0a1c0a10012007417a813b26ba4bec178802d0302005c002944508f251ac25e814305a218ec32a88032039050e0028a63149606cc0f490a51c66060c6c9413b805a045405d818125fe010c0508f4d0122005c004814319da04ec293929122fe0d5c26c807c827700144c2931b027641fa0a1c02d003a0bd4a358bda82770014843831320d101ce002907e805b00240028ed3000a002400b810d017e005c0398009003a0bd4050802d024a0014265810114d62a3c0d5861080e7002400280731da5047685582c51c5501ce004801700e6043400280bf8996040451e4073801200147698005003a002400b807301420bd409280bf0996040408e412f8b7a15dc98d9096823b2ab417c8a8e817f081caad80bf081503d60808a5280e7005c0e08009003a0014039848b030a344c9b58113024603d477282ad1d7903d617a80a105da001407a816103d609dc57440f5a02e0a9c7e740738012005c00e800500e603d40868005020204740ef924c823b001485882c51c6504162cd85a721490406261907e81eb1b1c0b08e2a80e7001477282c51b55005e0e081e1002e121c0ce8426802f07040f0819d090e002400b851b00e5005e00b81c103c206749b58123000a002408980dd8142076c0598a32802f070400480dd0382021c0f0819d003a0bd405080f5157e1dc43c88017268903d600e8005001207840e0819d26d6044c043812305ea0284176800512522c2c204909481db38ec0a58f4281bb021c0c48521090e025a063c005013604346e284e71c6502ce0d581b31e79026e0ae81491b89025e2db84f0810f121c2b240738b6e156c3be822f016500360b385a7021a130c07a4009803a0bd4006808701da0074004800d010e031c04b86a90136122c11a8105011a17b43c6848b0a860444037842714762adc06e935d071a0ec482b905b0ebe1a9403940c7810e003400e82f501da026c0808087001a002400e86a9018d0416245808d033213e2063c54322121e340634101810e0034004801d05ea4dac0cc86a90a8610cc0808ab10b66169c85682ad20310406006809701de021c00e82f509161aa4219854300121a9411a92ab0c462ad40d584f714d215dc55740ef891602347ca892f263615c4344936281db1aa421940cda1ea506407640c7956e04146c34097803a021c04b905305523fda04bc009012e04440378087003a166c0d9941d24f6202c0a3883108ba07f42018467209a088c82a4097812e026c6c1800d0916031c00440978012021c006801d0136033404b82ad1a82358c6ad81ab0a45033624580c7a6d6066400a409b810e228400e408783c20024006806989163b6a028c14f225a21e43904015836e12ba006c0690012003400a8051010e08849b34087803a53242d140518262169c0d6844703160d8a00ac00d00d2002400a84ab012e00742018131035a060c22340158012025c0048181002a01a409885a7035a059404d8a56802b2184006c009002a00340cb84ab010e01a400e87830262169c1b180298c8221e41e0400d810e01a400e800d00524b8c02885a715ba06ac53785d50d4600a2028c499058a125a014c00d010e01a409885a706c606ac53786310baa00a40d587eb14dd00a6006801d010e0d8c0d580690262169c5378015034a002417a8a6900520d2c19f82fd05f2298453187df052a0fcca50402980a201843cb8009001a095400e8069010e00540d282f5027a00a41ab94c117b500a609e80610f2e04741ba8478801b021c034801d05ea028438380cd003a0034318805100c2007403481310b4e021c00a81a5072600143d7879d00520fe41fa80c701b100a60048087014200a206ccad5154a158c54840158a620054043806901b203bc0cd95ad0931)) (q (ReplayFast.packedGroup 6 0x3ac05c952281db05e498685f8818311ecaaf4025862e009406092070da903967bc8409211d037e28a943881bb4a2c22640d9890e154206ac5e52a5100f650b94dc805705bc2a54011880a000e0988003007a031c0c980d503ca00ac091839b0996039400886bb10c100aead484ab0056064c10b936681ab03540e280670056064c95f84cb01ca4d9c06c8193117245c40e1813d2536019c95f814703ea218435d85cb089a119427086e90419036610b84ab10c2064435d88e70b962d6206ac591038900f601e8002818f4cfc0c98cf91af102ce2d38fe6807b02ac015c1930055000e0018130802300442ea8b188007126c01e85090936133c0e280030166039426585a702460e6c58c88610d5a1752001c003282a077205fd4f1088502ce98981ac8007000c255403d807a02cc24d87830b4653fc1d140bb808e06b2059c03d01aa31740d640a998fe1ffc1a483b6807b00f425585af093500f601e910f035a12ac160849a807b0e6425580a3007a0914154823c807b02a42558173016600f412840b389560abc14140a9895602a411d8229048a317c15480b2815312ac05482af05f502a625582af015237ac059c06722e24db498c834f050e22e422883ab0946163c0d492a88153317c6f540a389560ad405e40a1830a4daa016c163026d00560358782800b024c2748169087d000600a8005014640dc174802d000202849da80a8814302cc29784cb002a001405080a31da6040406c40a3805a1adc05140b3802a001405f907e81470054000800501460e6484893b51da602ec059907f0202031a06cc2ed05a62a3a063c399276a3b4c6c2810f2226083c7e090590ece05b418d80d3102a21ec039853f210e145c0838f28816702cc05140bb802a0014000839900822bf414440a3802a001405490910176028c00280151b0a05341cc40a38152005400290910176001400a80a3018b41a41cc845b0281028e0028015212202a405180ba817f00046fa802c81770b1481b40a9802a097a051d1931c2a3e84848402d800a0e6400ac163026e00b435280a3002a031405d4015805a1a94054852f005a005400086a9017e4ed405186ab02561e342658a4d09f63e9481985e717e103160169143002902fe00a8001041e00b205dc2bf0ae902ce72980008153028c00a80011ca6104c355802c81470054889802c813753441c78440812f130c1c4832c80e7130c1f6402d802a088400094ff0b71005600a80e2803b0314261831e802b1aac0554007831a4bf2000c0050002001c7be4009a85a3bba003c001005a000411c8001003a00240039589091603bc00a40619ba201663878f6080a3130c751401d800a00047be801d000200b60e286a51ef1007600e8001000e562411c8029a6d6066444f401d800a00040048f7c802f024429084408013002434f80068013002400b80010c49005e3558006801300046e84007838a0006003800103fe43e4004400da7960162000c029000e005c000800500e63b4c00281010f9648fc6c84001800e001476980050052001c0068017005a06740008227003a1adc0288123022601840508097097a48fa028cd6f00a235da04bc2ed1a2210cc2bc82d31615018605082ed1e2a3c241688a36803b00a40038017000a044c09180dc802f0074006c007001a00a401681a103fe3d4400b400d800200a401681a1033e1e140038005014207fc00689a500c23b4c002825f00763ca491b906880c31abc98d892f00c218bc26e86b30dae1b6430f834b0f4e076409c400d800e00147698007000200a401681ff000a02cc05081db028e0434006931b125e1adc17680972aae259437686af0c3d00b6003802d229a07fa04bc2d315f100b60008007005207fc01680970996133400280f51da5025e244851b0d66025a016c029000e02840ed8005016600b4523809b1d35016698d8449125d00a600480010faa001c00280290246044c02c80bf1da5016600380090b2e07fa014c009003b001c8a181fe802f001412f90871b0a505c769400d800a0284086908700b24932004c001000e07fc35b800505ee40da003c1630003001400e80090002001c00680170806028c2d380291e86141c9ee40a3800a42ac15b90168053169c0148073800a3ca2006c1c103c20034023817f262d003600480051da60024002909100e600740048007000a003483f40078002002400e82f5000a001c00b840301420bb479482d30bd1014617a80a105da100c6a48d6705a217a2003c00703820784245808d0002002400e8005030e01442ad84f9059a044c091801708061f84576815f1da5014600381e100020704004801d05ea001405091090226048c03984030146057c77180511a7d028e0c38aed08660c4488f85c307720e0c5798af127ee13cc57a4073800a00240009058800f07047a8801d0012070400081e127524dac0cc801708060bd400280a103b602cc53480071122166c519810d1dc50146088859b0366507492381fc805b00140638daa802f001482c400785ea29bc2e185430e6100060e0802d00d2000400480170176001400381c1003a028c03985a700a202a40c58d848153001405440518b4e001471d8dc51a5606ac088927b00a2290471985bd1c79028e0168009002e02ec002801d023a028c0a880a9858a3d0a051c0051c760ab46f84007800e) (q (ReplayFast.packedGroup 6 0x5a60458491011a11040b491710b7e14b20b4c491011a022c22086b30b9e15cc825409f8116124491392f7030a004c29684950159022e0b1819b01161adc04f41498326050a08ac6af1fc5027e8878148811719ec04f808a80db002c036800b0117024c08a8038801743e40db81690116002c0b7951d007e076a0b7c1ab059205a688981ce81d300040c3408b827205a4005848b0ca24ed47f6817901da0124107816f025e06ac0e581d9094614543b3816d011603a42618470829305240e74169a226073c09c93b5036e002c0ed813902d2083c0d5416fa76a06da0b4c1550d1504ee15b81d88017002c011813b02d2073a09dc0ff112604ec0d541698016052607f82a703b1002e011809300161af4187413b8552076208fc19726d5044ea0c93eb1349042e16282b90315031e3528467030d02fe0f280388177023c239409f8a5e004201cc0bb0022027c0d68039051e092a04fc0390496027c0a1808f075a0ed405e82ab056a0ae424d84ab0f0633e4221814102261b3423e871b0bfe51da05dc0bb0072092c05f8169035902fe0a180bb03261b2c24d40bb802a00e412580bd014602ec44980c68177028c03580390496027c25e81c5075a0ed40a180bb017e029c87995a90d4e02bc09d84d10dc5031e15c81ac8177028c01c824b017602fe10981ac817706148ef40a78936141400a40a38442005202bc1b107a500e605e85e3017a00e402b83628073050c0c984470072029c04f84bd038a02ec1db810b247a204486780a3261e031c88c8130817702ec0534057814e015c1db80bbab52028a02bc0a700ae028e15881ac80af07140a18193088e081c02b8418813f027c2558019035a084405e409f838a05bc22380a3076e027c20c8019035a015e9878131017a015c1b1818523be489c12582b30f05015e2ca8751035e015a051c0190176028c0d6409f803206b404f80bb014756a425592f7017a0adc3c1409f817e126c2828015003206b405f849b0146027c0ce8010817f0edc0e2816f088e042c00c81ad040e0d8c0a480bf1462047c0a1808f091e06740e84211856e0abc3c1910f0495031e0a188b9018d081e0a181ff8d8a031a0e8c09b04b628e2099c019035902fe0b78122814700640d685050f0648ac2d14019803207fc24d40198126050c1088019038a07443c182070bdd003e007846d0265006605187830032084405187830ca2050c10b83630cf605bc22380350446106428c80bf02624cdc20b879508ba166419a8442817f14642518651010a050c0ac8c7f0ff631a405f88d08147050c108867b0146088c20c82190179088e2af8010843305bc22380350422085c05183630cf61574111813102b231fc10c87fa8447107c0ca8785266e3db4a3d8737082d086628c841f02860ed486782b104961ac420a845f08864a6c45c9475064606a4338931d07a1085e05e816f088e084410b8783040e0862106c0bd041a0866158824a842f024c0a181d1038a050c9b9933e84270b6400a4211873205bc591814303ee1854430420d85b6081e05e8259028607fc24d806b19f2110c1d683b50d62050408981f701b6187a0ffc16f05ea111c0a1845d0422524443040018002167a0e5c001039507f6000854e83f700049a341f5800238fa0f8c0011d1107ae0008e8683d3000473741e1800239620efc0011c8907760008e7283b7000472641d98002397a0e7c0011cb507060008d98836f000472041b38002391a0d5c0011ce106960008e82833700047404199800234c20c5c0011cb906260008e8a830f000473e418380023a320c0c0011cc505be05e8143032605bc24d417f8286064c2f8416f855606b40b48143032616a2008c001002105a60a181930936443c284415f909a1d4201fc5a7021a00fc0a8c4c3072905363ca84a30b425592036c0010a5e01b20a1c001080902ce9658801106202ca073c01f0026039a0a0c00100d6004209dc44708320edc40d83628273000472b412f800239ea094c0011ce904760008e7e80f3006c03c80ff8002399a03cc48700b627045168f511bea12bc0d482cf0b8640e403c835528fa333466886e5051a005c444864f0dc101e609e805d008201145148487095e170c35792ab027a03c433d8f51205240e46fa805b192a28b4819867b0e5a40c475f8f610f2a0434595955705d5006e00d902f000235f40c98e7880db19ec0084023800239e200dc01b004601b42878d5680db0974889811c8047008c036931300f212646238c4901fe011402e40ffa6261b2203cc2fd00da4c4c17a82ab04ce19ec02282fb04a628b435791ad20265414542900280db0004036401b800235f400d806d81fe450c3338d9a8037006c011c42d0262450c29d401b80360aac17d801b0556016c17a867b0d5e27045168c95004601b40228079235a5414809900305d619a430794c1040e2aca036d31304cd008e33d8252803719ec129805b2626126464a8c49145a270462382f500da29f43598267008a006c011807880db016c33d91430d5e28b46238c49192a389c1368de5008a01e48d68e1b2a0a183c559806d06de1acc163411d9a460aac6b04107820e110208ac1e50015044e37686d90bee1002083c27b0202160a082c6e90a4a040419b8582820314943a6844081eb1bb4331824e81df19448c240e992b6436c4a040b981d2) (ReplayFast.packedGroup 6 0x21dc43d90cf102a1d4406981db014e070404c911303950266050818502462bba048c12f0b1e14540db800d02da047404590ef03810036006808782ce04e2006c00d02f606dc08e808b038205740978087030e043408e8143005a1adc359819b01fe069441c856f10ea20ca043c6af028500360a1800d030e1af407f80990017050c00586a50335003600681c1000207940a18029014500360db817b010e0b2c0e78001008a0574313812f01b2076c048845b001a04a2043c1b702f604bc086803b02ba050c06c809503b62004418818301fe20e416081a5010e06aa0c1c6ab028505ee7a8814282ef496c8f141518b4e05420b9c1bb25f105b601184c3036d059e6fa814282bf04ac335870b0881054e09c8015025d03a60a18f51004601b6074806d014e0702099c165016504c616581ce81d303a408e412d88ba00fa074c0e90a5e1abc008406d8336022c036811c820b041463081bd02ee054c64d40e799360b9c05780e6820b0e9c98281bd1c0503b636b955c818312cc1c840378d7e16dc35580368163023c22040a9818213ba03ac4cb15dd007600c852f0d6e004200cc0ff011602a200ac0150c8a01d200ac019002a007407f40a983820aac0ec401d802a007408e4099858a070204bc2ad03b10076156801503b1006600a809900ea1adc04b8019007e04742df86bf255614bc0c381a508b61d7c2d2872d02522fe48c9918d177207ec00e81b6812f1af403a4019816201d435b8099002a02a40e0848b0d7e4ed435580ed03b614bc04b800b02be060c82b81df0ec6006204bc52f031207740d981f103ea025a054c015015201d2058c01500ea083c0e080a98d6e0474053c2b903b1025e28b80968147116c0944099802a008c7a88074806f121c28d8107020a03d401b4075802a050a01bc9f103de0d343d34015802a00dc03a4015a6da0054008809911fe00dc00a81d5237605ba04cc0150aaa004201bc03701324db40ea89f926a21afca3081c911fa00541754099876a026401b936d289607242e094e926ed02660e48015002225cc0994037813200dc95f40998b82072496880150d7e004201bc5c1039216243cf801527c2518200cc5a50259005695a80a708ea02c400a849b003244440da4019803202c409892bf014e149c1b1921b088e11d400980a3006e06b40c88098806f0edc01b80a88147028c058c6a900e9029e05385bf0161029e95a80a6816307240584019a57e018c03381c9140225cc47f81ad1d8200620afc08b20ae07ac0b3816d03c24ed40ef40eb88fe4c140de801f1d2205141f995628193019c45c9361192a040c06440d9835e057a052c08f014a0362073c41d031a43f407385c9043d039e20e818d21fa0c9474c821f01d6039c88090f726964f9201fc03f1b0a111c3558d69005a0b1468f9113052100fe22381731a3e00fc6b491130e0905ce01f817a81f70d44031867c807f111c01f86b71b063574257844709160ae468f4089a75a0fdc53d403f8332111c044818b03aa19ec2df85b70b7a353c01f801b275a1b1429381d307ee162c76089f10dd20e2c9ce8d39024603ca044c173032e022407d4197888e065c25740fb9af203ec2234173888e06e40cb844702e612ba0e2c599114d05ce3288d7f094619ec2238199011e16342e485c52052361c00d87950a2a229c009802100ce13946bc843909ae281c0b94197888e12246c1848b278a347a044cd4f017e3574044848b0912131468f40899a9e02fc0cc86bd007e4b8404481818d7e173a044c1990cee005a01fc58d1a9e02fc0cc8d45007e347c044801b0b6e170c6bf8d8709461e54a678889111a22a441a949d1ad203ec6bc806725c222e437282cf1aba040c22986590d0d03ee22d86bd1b01022601f8d1f1a9e03ec0bd80bf0b7a361c6a2814b0332060443b8089093e35e468a88b8811306646a2851701121adc6c1865118d22344a788d788317075ca404181817e351428b951f037103ee6a2803f1a3e353c07d8d7e807f35146a78181003602fc87c8d451a9e02fc69c9113007e35520c0c0bf0b6e170c8848d7f1b0e053469c40fb8296163425181af0a6a20bc442856b24da471407d41798916074c9d68f33045a3a420b7c7a703ae05ba0b9d20f0ad105a61558180829305240b9406b807201ac7298010813f0fec1ac408d8922023404f865f08f619e404f8169031605e4255418b8cbe12443ba8679028205e688786af28a905a604f86e70dae1bac37486df011a11f204fc09f02d2177425541698d6e443c04f85dd065d037634890f6813f03740b4809f0cb61974045817908564b820bcd313088a413206ec6af01b905be1fd8e9082d3022c06e809f0cb6317491392f7030a004c87b81690dca1adc9494169811603742488da301ba022c97b801321ee027c913818527be1adc04592f7002643dc32e865b217a3254989941518ba443c33e8f13068219ac35986af0cda1b041e883210a5651ca06ec09f0cb6004204fc14109220234220809f049e14a40b486b7204612d437686db0116443c35981630d5e4c4c14b860702de037413287330a5505be7de82a71fd505a60458c5d25ee004c37283510d6e058c33e409f89220234220809f20a21abc9898491011a110404f910f0d6e0a5c38181690d66416c0b784331ed215e42d68b8a82df022c8b880750a59)))) (q (q (ReplayFast.packedGroup 6 0x48c01f84290d7e122c006809b1faa0abc810409b8016000404d905706c23e3c3ca8b29162202a477c8b2d080e0e8458a8b0f14b243c2036c0010d6e43e40c98015003a1af403640a18036384c35b800280af406c1578fd08037000c00d80570107122c8a6808f040a12ba02bc0030d7e385c00d805701061d7c3b08e01032a3832041c0010162006c09e80832536028400186ab022e0b3c05a4057800202c400d813d01064a6c05080030d56045c1678057016b02d470a80ef2ae6228c0f99474816b19940f640578002006c04188b9038604f494d806701420c1406d87590ec23804000800d0326520c1ea8323064a4f7c02680568163006c00a8e0e8143000400190f700c63a4400d8075001a028424590f9041e45340b884ae814300049708083816a000203ac2e10001015e00586e90dce030c115401b8002000c35e801b00ae028200dc00101b6006c0068067117204f4058401b80063d4400186bf00ae385c000805700ea02ec97083030106006c02b82370005006e02b8003001a37446dc8deb225a0acc15b801b10fe3784700943b10a60352041c00100061af40c980828177000402b80b580061af4050c1930a9101d600080030d561af435f8057001a064c01f80a11c1e02d422f8074816b000409e80db001a019c45c80b1992a029ca2b9360814338bc6ec8e371c72370471382710ca2128c0d795951a8501d66dd8dd31c36387c0d7814f0ca2128c46888771a86388202bc0010016199400180db001a064c24590f92226015c35f86bd0d5645340478fbd095e032413280a1003a43240d1815f014e004c14c90f7192a14ac18280c100e9028600086bd0d56003424584af01920994047911301b6064c2db80a702560a64a0d852a80eb0c844e483d080af00040058003222643e424580db001a064c01f86bd011e0acc02b801d014e057c14c80751ff1015e15990f91d6a4c3c159805705923d4a02bc001001a43e435f86bd0d560acc98780570cca064c164905b1fde0534829806d824601b202bc2c91e05000e01c80a10f06028400181ad017a000402b82b709564e8c009919d0021015e98780b0800706b4000828f0326015c00140b1895602d425082af0951029e1a1925c8147000432880670f2a0712050c06b03590036000800d0142064c0519373097500660a28019027d028e00686a700220004a3780a1801a00e204bcb3b000102460008193007e117c830405580aa4182047d04b0001022e0008193007e117c8928e0881131c7452440778002064c01f845f20d500363558001032600fc35e80f900021af4006807701b6022c270808881170004376861f03ed02269b08000810f117483540778002018c0e680ac80db121c2db800b00021afc09e806d03aa062c06d800d002a146c05d8037022625ac08380ed25c20d5c1178b8f060a0c0c0cf89a5079a0de2036c00b000207540c580db0916444c35f801d0226146c2db80bb261e00dc4b5806d01da04f4970835706720c141bc407584de108a036c0010606412487b405988360c8ca3a8f5707b10146000804504e50076000801b003a0104139401d8002006c825801b091612bc028801d0002005401f8111021e032422e8ea480a3005409184cb00a228f400a8577024613ac51f40519f2a006e00a801d0342133400d86fe804705e4000401b803a000400d8015004600fc0c980588047005400d83b3002a006c7ba80150036014400a888f01260684037812300e9006e0498015003600740d0806d004600fa036c015012600740d0801b02ca1884000819304e601145c8402382ca005403780ce803700740498015111e0684765810d003600040c99240803740bc0008ecb021a005404981a1111e008c037827300360754518804500ee41fcaad8fb91492294413686a50d520392011cecb021a005404981a1111e490200ec00d003a3aa4000401d801a086c00e80230916038a011c0010046149c34680b0805307544f840238002074c748401d802a00e200cc3c52409003600081ff0d7e000400c81d31d220b8c35b800d095a0222006c0010016074c293801f028a018c03380b1096600344f88696803351c4000400d80161ba407a400b811e00060a180010d6e0062000c08b000203fc048814280030004005808700450006313800b001a050c22d800100460474094801d0d56155a00ec0010286116c09481e50052042c0e0400b8016000408e806d03820074069400b823a061c036800b038101b60a1811d026201b40518143232604a422d80918d7a061a036c03f018e01b200ec00d023e050a006c01d001a008a00ec091003a03a40b181430d5603fc045c0970239007604581630039022e0db814301161aa404885bd0d7e00542ae800d0986132c0a985a7021a2c6409282d31755022e09b81b70986028404580910aba054c0d281870b4e043494b872d10f6116c433812906ba1442045c0f301b2029c04581fd0116050c35b80fe8117024400a8139036e022c0e080a7014205ca079c1430d72069206cc08b0382050c16286bd01fd022e045800b0239029e0488015024606dc048855d001a132c07981528123003404880228147042c0b481e88143050c0a3816b26d60702048c12f0122029c0e080a10146034e09d81aa8147083c0a140a1836e0034265816d028604e4086816123ce) (ReplayFast.packedGroup 6 0x8e43b80bb01aa02f401180ad00e603b403480a9260e05540b0809b019e02ca039c023015a02ec89d807301664ed405440238176122c2978015003a008c0598edb0136169c32080ec805b041405a808f057200b2082c0bb0916023c06a80bd05664b5403b40d5811e023488782af00ed034e43180c98a2a12240b18b930192128c05140cd88ba022a055c0f1022d004600881050885004601c811f019a004408e80ab031e005402a844d0246016406a80d2824712348fa84e126f212d4053411f817e05fc4304105820a00e208ec04712dd04160a4812c8007146c26f40018002000c08240dd80060374000400b801612ca08dc16f0001045e001867d0001039e0738000822751b400040eb81d60002052c0a50001043e001817c8203002c0804079800601e201ec0030079042e001863481fb000c07e410980065372083c00304c20002081c00b06c1038e00180e281ff000c50b40fb8016140a07bc00b02e903d652c800081e74c1400040f184660002077cda9000103b6001902281d3000c81c40e580062932070cc950001017602e800081bf03c400040db83ce000206cc00329de000206ac0032525034e753800081a3471c00040cfa2e20002066c8bf000103269f18000818f4c0c00040c5801611ea061c8b9000102be057800081832704000406580ca0002031c063000102f600190348177000c24d40b5800637da059c0031ec102c60018cca815b000c81840a980063afa053c00b0881028e0019036813f000c175409b80063c3204bc0030865025600184348127000c2174091800640ca047c0031fb1022e001902a810f000c14d405b80b6000203bc0031f4900c6005803080eb3a440004071815a0002036d0f70001019e0e9800080c306f400040598386000202bc1c700010156033800080a728ec0388a7c80530004014840e809b00040018b9d208e19f201bc001000603ea013c00100ca095c87b401b80060d041a58434801b002c000885f013e3a42004c0610007002435b80028013000c35880030576004404b848d000f0004005936103ee4b8445c81e30d29001608d80068007001416d8002800b04dc00680050d56006c00480270a2a37d4790402780020034794801b032600fc22e8f1d01461afc7954009800204dc00286ab0012006c09e80db00ea009c8fb811b032600fc28c80371da6117476380a30d7e3b5201bc001026e00143558009003604f406d8075004e47dc1bb804d006e023c7fe404d8d5601340628001026e0014004813d01b601d4001802723ee0ddc00d803709461944006889d032600fc02983eb1bea4182026c00103260a9201bc0010946194405b8003001a22740848193007e00d445c81a9040208248f5809b129e255440884ff01a1006e00a800305723fda004c001026e000c00286ab002a064c01f800d0012006c8438f231d9a00dc45c8ff703520ad40df905320f217144a140378ca200540068f2320c610e424f80371bea41e201bc001000602140c9803f0a2e4a24196401b8d7a00146fa80010012001409e80db00ea009c8fb8425006e08740d486bf000204dc001800d107e1aac0c9803f00364b84167804d00aa3cac1f58ed480ab000c6a1887f11520ae40778ffc809b0034840907f1e421464051401b800204dc355800d032600fc00d8877018a194402a84a310c6037c4688f2a803704dc0028015003602446a18076806f000401b813700060014026938f0572000c049808b1ff101360008005002a1aac0018009027a036c03a802723ee024c0c9803f00b201342fa80f8806f000409b8003000a0024006883f027a036c03a802723ee024c0c9803f034e022414091788013002409b95770005002600286bd0011009e0008193004e00fa004c6bf006e0c9c0044037800201d409e80db032600fc8fb802788ba15ea004c04b084a0a044628379217e0f7c01380cc800b1afc0008137032600fc01b800500ae002404340578002064c18e40098002000c0c9803f00120ae49658f54801300040c9803f001a200443e8009225a2152004c003001a0022002c001001a000c01b8137000a22e40d486010002000c0c9803f006a02544008831022202cc0fc85b3210100de000800b090e00340c9803f006e3cac77781111ea23c8c22e8f1d036222e4794836101ee14da01bc001001604dc05381a911723a44171803700ae3ddc0368f7c80af00040018193007e052c22e8056814f04dc0538f510002000c0c9803f006a4224a9a8f76814f01b4053859b0d563df2053c001032600fc001803508ba029c0a581112a65029e0008f7103623df2036c0010a32064c01f865108ba01b47b880a31efd01b60008193007e000c01a806c8143002c2db851b020d026e867800f28f1023e15c800280a7000405b8003001a227428c8193007e014c21c8035010a0d7c41182a10fe501b60a5817680af00040018193007e00d40068f1d20c641a432881768037420c845908f1a8641ea001c0030d56000c050848b095e006c0508003229a0814047401b8002006c00180a100da43e40068193024643242658013015a1b9405381030302506c27a401b8002000c050806d0d6e444c87c801b001a064c01f86bf261e394c82b842900ae026c7a18ee51f260384859409b8002006c05080031ca643e488986b700da4c3c82b80570326)) (q (ReplayFast.packedGroup 6 0xc038800501e6082c10180cb1095002600b80050f5e00cc24481630bfe17ec00680110012004c11f806d00e2045c033800f003603fc10180f30015003e3d78735001d00463d7801700661224006800502c6009c8cf8117009e01cc1b680d68013000c00b803302c600dc2fd848922261ebc0048117003e409c0009133002203d41b2810900be024c03b80750dde0f1c03080cb05b900463d7800d001f001406b4009802e00cc0b180370f5e12242fb85fb0bfe01941a98341044a01b401887350482009400784b90011003e3d7801700661224006800502c6444c1948897001e00f402180fd1105002633580a6800b00440198015015e009c0028671009900163d780150682001400d8017004e0d44004801122260114025800100b600b46e840158006005c0198489018a1ebc008801522ca00660b1803f022d005600b86af00650026001800105563fd400480010556001438787590b5a059496583dd1002144c28b88310e4206a40388075003e00647824009802e004488980050eb2013c03881a90002002415580150b5a0594390882f144a14f4289804f01c2011402e803301f603c401c401580063fd2008c43d0006005c0198489018a00143d790c9229a023400980110c7a0e4c03692050739001600b8083087a1ebc00b808300a200140798061003e019403a80332862058c04f4005806619c400180170f5e020c0288033000a01b403880e1002a01640b1803900ce4bc4022804b00aa032c0444015879a058c3388048800b1ebc00b808300a200cc3ba80150056018c0028053079a19c49734005809e0084009801f273e336c002805680c7013c1e4841d25ce409c02bc5fb00e5014e00180cb0f5e014c02b8391079e48243dc4053809e018c03a821527be01541b483ce80a3000c3c68b2f0912031489c915102c6090c973806e805f0dc403b402d8812014a015d3d10fd201d2014c5cf00522ae455b87b3156100a60148ae50f822b52014c7b50f762b4a007c00302ae38346dc815b1c010036006800f0f4603dc349857f00e9005e0018141006500461e580968017002c1eb40038066000c03d80110d5e03e2003c46708ba001c8324011805608340144003800637d4016400382c603640278163027a12340088785005e1acc02e80e1022e000c9788353002e50cc2638050805f02fc000802b0e1e00a2008c02f0a42013c0558011004e01a2017c04f005600a401786b3000500be05f83470955000e0b180028057058c246806b0d661abc2ee858500fa013c0158007000701c406e8003005d01f603586af01f201ee0b180d88053123403d80072b0d000e39594a9000600a425880a480f7058c357807b01b2098a03dc6af0e3d01e6357805d00ce1cea01fc065009e4b9c8238367007d01de07a8094804703d4011402b809e01c4070805d008200ac98b4073804e00fa024d2f1048500ae9788201005500ce071807309164324889809d0066011c000868f057e0ab49a08eaf033a06440c28f9d1e8e012477d40738a120002005c00b022501be013811680d3013c038806100a3555c028406786820cfc04f405d809e01b201cd2f1009900d601a83730071016e037812080ab01bc093403f80de021a01cc039007d00d601a803e805700ac01f4051810200fa020c041007d0116022803e809f016c01f4049821a0542007c00f020500be24380a0802300bc00840438a3a000201dc83b000100e602d807a806b016c03e402d821600e2015c05b00fd008e1b68094801f040408d4001817600043528091001e037a000c0a3000200fc00780cc8003000405d806f00f1003e07780d88003003c01190cf0002005405981a900ce026c28b91d30152053c09a80b10a8a00ac05a802d00e500ae05d848b1db60122007c0bb00e2004c060803f00020054059802d00b900060118863015a163c000808b08ba10dc01f81a901810006056858f00a202d405d8043016602c401d80010136056404285150046433c29785450186036c0d4803f001e00d406980bd29b600ac05180e701d900ee02880b5010a02b428a8023219e02a401d8055013646ac05b92030352030c038808b009e10e495b87ef0546023a02ac0430166031c02a80f280a3010c0598023219e02ec9da80cf0152026c8d591db035203440c8804981da0df40474043815a008c29780bb03ca165402180b500a200fc088845d0116030c06981a9017a01a40238049015203942658077037e058417f809b013203b2034c0ad0176010c02ed0c90169014602180b5016202ec2a2804100b9010e021802d007d010e0118863017603040d4942b0116036c06480512aee02f2016c45d0266022c0d480c2804721dc01180b501aa02b420680a9005a012c03b82b1011d00b62a280bb016221dc01180b501aa02b420680a9020a02cc03486b301d218b4076858f0002026c96284bd008600b402ac055021d00b62a280bb016221dc01180b501aa02b420680a9020a02cc03486b301d218b4076858f0002026c96284bd008600fc03680e108ba022c01681068087063402d91bd0232010c07080270171041643b8023016a0354056840d015201a43fd80bb259600fc35780db0122037e22d808a81ab02ec01180b50ff614bc0588545002a035400e4069804601a405a40d581664b2c039c0df007d01a605e82b9011d) (q (ReplayFast.packedGroup 3 0x47e140058002385a001ccfd00031ebc00b803302c6000403c80090016000400d805c8003005c0048001087a000c86480470039000600087af002e00cc244800d000a0024005800f004600bc08a8700801f000c3d78017006612240068005001200a4005c001006610f462e808d00760a7a004c003000a005c3d7911300120044019848902c619e4357800d0cbe03ac01f801900da01c407080270072090c022804b2266032c005800e8023004400a801300da006e00280170f5e00cc2448163001a019c03b80d6802b002400b803302c61abc02680270031004600487af27fe54ea007c0051092081410480888017) (ReplayFast.packedGroup 2 0x19800d001e001c0058001000a010400180108003002c003800f0006000400480450021000615e80008017002c038400f800e0172005c04f000f00cc005800f000d004609e803480030004074400f8d5e005a006c6b3002d002e24480168013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32690 : (runProg 6 (evenMask 217) (s32690,get4 s32690 0) p32690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R Z7597 u85 85),(R u1 Z3 1)⟩,⟨Z804,Z4638,Z804,Z804⟩,⟨Z1618,Z5855,Z1618,Z1618⟩,⟨(R Z2588 u98 98),(R (R Z6982 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3749,(R (R Z7758 u34 34) u98 98),(R (R Z192 u72 72) u100 100)⟩,⟨Z1026,(R (R Z4792 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1902 101),Z6270,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u56 56),(R (R Z7135 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4020 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z4943,Z1232,Z1232⟩,⟨(R u44 Z2236 44),Z6582,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),(R Z7320 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z703,Z4270,Z703,Z703⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨Z2427,(R (R Z6844 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3202,Z7462,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R Z7631 u85 85),(R u65 Z26 65)⟩,⟨Z830,Z4704,Z830,Z830⟩,⟨Z1647,Z6016,Z1647,Z1647⟩,⟨Z2644,Z7008,Z2644,Z2644⟩⟩,⟨⟨Z300,Z3818,Z7811,Z300⟩,⟨(R u22 Z1047 22),(R (R Z4838 u8 8) u72 72),(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u37 Z1971 37),Z6366,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2889 120),Z7190,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z612,Z4078,Z612,Z612⟩,⟨Z1331,Z5029,Z1331,Z1331⟩,⟨(R u101 Z2311 101),Z6722,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7356 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z719,Z4412,Z719,Z719⟩,⟨Z1507,Z5410,Z1507,Z1507⟩,⟨Z2445,Z6905,Z2445,Z2445⟩,⟨Z3251,(R Z7499 u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,Z7674,(R u65 Z62 65)⟩,⟨(R Z930 u86 86),(R (R Z4744 u8 8) u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6062 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2678 120),(R (R Z7043 u34 34) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1109 22),(R (R Z4871 u8 8) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u44 Z2129 44),(R Z6434 u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u120 Z2906 120),Z7232,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z668,Z4139,Z668,Z668⟩,⟨(R u91 Z1380 91),Z5103,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),(R Z6766 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3118 57),Z7394,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z754,Z4486,Z754,Z754⟩,⟨Z1532,Z5675,Z1532,Z1532⟩,⟨Z2471,Z6928,Z2471,Z2471⟩,⟨Z3280,(R (R Z7529 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7735 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R u91 Z979 91),(R (R Z4768 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6170,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u101 Z2740 101),(R Z7101 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,(R (R Z3984 u8 8) u72 72),Z499,Z499⟩,⟨Z1182,(R (R Z4901 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z2219 u108 108),(R (R Z6533 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),Z7282,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z684,Z4204,Z684,Z684⟩,⟨(R u27 Z1401 27),Z5165,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6812 u85 85),Z2389,Z2389⟩,⟨Z3173,(R (R Z7424 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z775,Z4548,Z775,Z775⟩,⟨(R u27 Z1560 27),Z5794,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3305 120),(R Z7574 u85 85),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R Z7606 u85 85),(R u1 Z9 1)⟩,⟨Z810,Z4652,Z810,Z810⟩,⟨Z1626,Z5866,Z1626,Z1626⟩,⟨(R Z2592 u98 98),(R (R Z6992 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3755,(R (R Z7762 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1030,(R (R Z4797 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1934 101),(R (R Z6309 u34 34) u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2833 120),Z7162,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z565,(R (R Z4026 u8 8) u72 72),Z565,Z565⟩,⟨(R (R Z1248 u72 72) u86 86),Z4951,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6622,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2973 121),(R Z7330 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,Z4284,Z707,Z707⟩,⟨(R Z1494 u85 85),Z5361,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2433 u103 103),Z6848,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3206,Z7475,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7640,(R u65 Z30 65)⟩,⟨(R u65 Z872 65),Z4726,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1651,Z6034,Z1651,Z1651⟩,⟨Z2649,Z7024,Z2649,Z2649⟩⟩,⟨⟨(R Z324 u8 8),Z3824,Z7839,(R Z324 u8 8)⟩,⟨(R u22 Z1097 22),(R (R Z4846 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2011,Z6398,Z2011,Z2011⟩,⟨(R u120 Z2893 120),Z7198,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4094,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1350,Z5041,Z1350,Z1350⟩,⟨(R u101 Z2320 101),Z6728,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7360 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z724,Z4424,Z724,Z724⟩,⟨(R u22 Z1511 22),Z5417,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2449,Z6913,Z2449,Z2449⟩,⟨Z3260,Z7504,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,Z7682,(R u65 Z67 65)⟩,⟨(R Z934 u86 86),(R (R Z4752 u8 8) u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨Z2688,Z7053,Z2688,Z2688⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨(R u22 Z1113 22),(R (R Z4876 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6454 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2910 120),(R (R Z7249 u34 34) u98 98),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z672,Z4154,Z672,Z672⟩,⟨(R u91 Z1385 91),Z5131,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,Z6777,Z2368,Z2368⟩,⟨(R u121 Z3137 121),Z7399,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z759,Z4510,Z759,Z759⟩,⟨Z1539,Z5700,Z1539,Z1539⟩,⟨Z2481,Z6932,Z2481,Z2481⟩,⟨(R u120 Z3292 120),Z7543,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R (R Z7739 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z989,(R (R Z4773 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1879 37),Z6192,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7112,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z507,(R (R Z3995 u8 8) u72 72),Z507,Z507⟩,⟨(R Z1195 u85 85),Z4907,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2224 44),(R (R Z6538 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),(R Z7294 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z688,Z4220,Z688,Z688⟩,⟨(R u91 Z1423 91),Z5176,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R (R Z6819 u34 34) u98 98),Z2403,Z2403⟩,⟨Z3180,(R (R Z7434 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z780,Z4594,Z780,Z780⟩,⟨(R u27 Z1571 27),Z5799,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2562 u34 34),(R Z6960 u85 85),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3309,(R Z7582 u85 85),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z7618 u85 85),(R u1 Z18 1)⟩,⟨Z819,Z4668,Z819,Z819⟩,⟨Z1635,(R Z5978 u85 85),Z1635,Z1635⟩,⟨Z2616,(R (R Z6997 u34 34) u98 98),Z2616,Z2616⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3776,(R (R Z7766 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1035,(R (R Z4819 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1941 101),Z6328,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2839 120),Z7176,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4038 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5001,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2246 44),Z6658,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2977 121),Z7338,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,Z4302,Z711,Z711⟩,⟨(R Z1499 u85 85),Z5382,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2437,Z6872,Z2437,Z2437⟩,⟨Z3210,Z7482,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R (R Z7647 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u22 Z896 22),(R (R Z4733 u8 8) u72 72),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1655,Z6044,Z1655,Z1655⟩,⟨Z2656,Z7028,Z2656,Z2656⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3854,Z7846,(R (R Z350 u72 72) u103 103)⟩,⟨(R u22 Z1101 22),(R (R Z4852 u8 8) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u121 Z2093 121),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2898 120),(R (R Z7205 u34 34) u98 98),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z639,Z4112,Z639,Z639⟩,⟨Z1354,Z5066,Z1354,Z1354⟩,⟨Z2341,(R (R Z6738 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3074,Z7374,Z3074,Z3074⟩⟩,⟨⟨Z729,Z4444,Z729,Z729⟩,⟨(R u22 Z1515 22),Z5558,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u44 Z2453 44),Z6918,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3265,Z7516,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R (R Z7691 u34 34) u98 98),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),(R (R Z4757 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1815 u100 100),Z6090,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 Z2703 37),(R Z7069 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,⟨Z1151,(R (R Z4886 u8 8) u72 72),Z1151,Z1151⟩,⟨(R Z2168 u98 98),Z6476,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2923 57),(R (R Z7254 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R u91 Z1390 91),Z5141,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,Z6790,Z2376,Z2376⟩,⟨(R u121 Z3144 121),(R Z7411 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z764,Z4524,Z764,Z764⟩,⟨(R Z1548 u86 86),Z5736,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2485,(R (R Z6936 u34 34) u98 98),Z2485,Z2485⟩,⟨Z3297,Z7558,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3694,(R (R Z7744 u34 34) u98 98),(R u36 Z161 36)⟩,⟨Z1008,(R (R Z4778 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R u37 Z1888 37) u38 38),Z6210,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 Z2790 120),(R (R Z7118 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z511,(R (R Z4002 u8 8) u72 72),Z511,Z511⟩,⟨Z1199,Z4913,Z1199,Z1199⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6550 u34 34) u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2944 121),Z7299,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z692,Z4244,Z692,Z692⟩,⟨(R u91 Z1427 91),Z5181,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R (R Z6829 u34 34) u98 98),Z2409,Z2409⟩,⟨Z3184,(R (R Z7444 u34 34) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z789,Z4610,Z789,Z789⟩,⟨(R u91 Z1586 91),Z5805,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2567 u34 34),(R Z6969 u85 85),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3323,(R (R (R Z7588 u34 34) u85 85) u98 98),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R Z7622 u85 85),(R u65 Z22 65)⟩,⟨Z826,Z4684,Z826,Z826⟩,⟨Z1642,Z5998,Z1642,Z1642⟩,⟨Z2632,Z7001,Z2632,Z2632⟩⟩,⟨⟨(R Z295 u72 72),Z3784,Z7803,(R Z295 u72 72)⟩,⟨Z1039,(R (R Z4826 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1961 37),Z6354,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2858 u103 103),Z7182,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z602,(R (R Z4046 u8 8) u72 72),Z602,Z602⟩,⟨Z1307,Z5022,Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z6690,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z7347,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z715,Z4376,Z715,Z715⟩,⟨Z1503,Z5401,Z1503,Z1503⟩,⟨(R u44 Z2441 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3234,(R (R (R Z7491 u34 34) u85 85) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R (R Z7651 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z913,(R (R Z4739 u8 8) u72 72),Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6054,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2663 36),Z7033,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1105 22),(R (R Z4858 u8 8) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u121 Z2109 121),(R Z6419 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2902 120),(R Z7219 u85 85),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z644,Z4120,Z644,Z644⟩,⟨Z1358,Z5082,Z1358,Z1358⟩,⟨(R Z2350 u38 38),(R (R Z6754 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3102 u108 108),Z7387,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z749,Z4468,Z749,Z749⟩,⟨Z1519,Z5618,Z1519,Z1519⟩,⟨Z2464,(R (R Z6922 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3271,(R (R Z7525 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R (R Z7695 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),(R (R Z4762 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u36 Z1825 36),(R (R Z6130 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u37 Z2716 37),Z7079,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z488,(R (R Z3976 u8 8) u72 72),Z488,Z488⟩,⟨Z1167,(R (R Z4891 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2181,(R (R Z6496 u34 34) u98 98),Z2181,Z2181⟩,⟨(R u121 Z2932 121),Z7278,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z680,Z4182,Z680,Z680⟩,⟨(R u27 Z1395 27),Z5158,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R Z6806 u85 85),Z2380,Z2380⟩,⟨Z3158,(R Z7419 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨(R Z1552 u86 86),Z5752,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u121 Z2516 121),Z6942,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3301 120),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3743,(R (R Z7754 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1018,(R (R Z4785 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1893 101),Z6248,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2804 u86 86),(R (R Z7131 u34 34) u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4014 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u22 Z1203 22),Z4923,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6560 u34 34) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2948 57),Z7304,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z699,Z4258,Z699,Z699⟩,⟨Z1446,Z5199,Z1446,Z1446⟩,⟨Z2418,(R (R Z6839 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3198,(R (R Z7449 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z799 u8 8),Z4622,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z5850,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z6976,Z2578,Z2578⟩,⟨Z3353,(R (R (R Z7593 u34 34) u85 85) u98 98),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R Z7599 u85 85),(R u1 Z5 1)⟩,⟨Z806,Z4640,Z806,Z806⟩,⟨Z1620,Z5856,Z1620,Z1620⟩,⟨Z2589,Z6986,Z2589,Z2589⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3750,(R (R Z7759 u34 34) u98 98),(R (R Z193 u72 72) u100 100)⟩,⟨Z1027,(R (R Z4793 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1903 101),Z6276,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u56 56),(R (R Z7136 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4022 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u120 Z1234 120),Z4945,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6588,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2953 57),(R Z7321 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z704,Z4272,Z704,Z704⟩,⟨Z1476,Z5292,Z1476,Z1476⟩,⟨(R Z2429 u103 103),(R (R Z6845 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3203,Z7463,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,(R (R Z7633 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u1 Z836 1),Z4708,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1648,Z6018,Z1648,Z1648⟩,⟨Z2645,Z7010,Z2645,Z2645⟩⟩,⟨⟨(R Z321 u8 8),Z3820,Z7815,(R Z321 u8 8)⟩,⟨Z1060,(R (R Z4840 u8 8) u72 72),Z1060,Z1060⟩,⟨(R u37 Z1972 37),Z6370,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2890 120),(R (R Z7192 u34 34) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z613 u108 108),Z4080,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1344,Z5033,Z1344,Z1344⟩,⟨(R u101 Z2313 101),Z6725,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7357 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z720,Z4416,Z720,Z720⟩,⟨(R u22 Z1508 22),Z5411,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u44 Z2446 44),Z6906,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3257,Z7501,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,Z7675,(R u65 Z63 65)⟩,⟨(R Z931 u86 86),(R (R Z4745 u8 8) u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6064 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2680 120),Z7047,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R u22 Z1110 22),(R (R Z4873 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u44 Z2130 44),(R Z6438 u85 85),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u120 Z2907 120),(R (R Z7238 u34 34) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z669,Z4142,Z669,Z669⟩,⟨(R u91 Z1381 91),Z5106,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z6767,Z2358,Z2358⟩,⟨(R u57 Z3123 57),Z7395,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z755,Z4488,Z755,Z755⟩,⟨Z1533,Z5677,Z1533,Z1533⟩,⟨Z2475,Z6929,Z2475,Z2475⟩,⟨Z3283,(R (R Z7530 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,(R (R Z7736 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),(R (R Z4770 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6178,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2748 u85 85),(R Z7104 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z501,(R (R Z3986 u8 8) u72 72),Z501,Z501⟩,⟨Z1184,(R (R Z4902 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z2220 u108 108),(R (R Z6534 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2937 121),Z7285,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z685,Z4206,Z685,Z685⟩,⟨(R u27 Z1403 27),Z5171,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z6813 u85 85),Z2392,Z2392⟩,⟨Z3174,Z7426,Z3174,Z3174⟩⟩,⟨⟨Z776,Z4550,Z776,Z776⟩,⟨(R u27 Z1564 27),Z5795,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,Z6951,Z2537,Z2537⟩,⟨Z3306,(R Z7575 u85 85),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R Z7607 u85 85),(R u1 Z10 1)⟩,⟨Z813,Z4662,Z813,Z813⟩,⟨Z1627,Z5954,Z1627,Z1627⟩,⟨(R Z2593 u98 98),(R (R Z6993 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3756,(R (R Z7763 u34 34) u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1031,(R (R Z4798 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1935 101),(R (R Z6310 u34 34) u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u120 Z2834 120),Z7170,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z576,(R (R Z4028 u8 8) u72 72),Z576,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4968,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6626,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2974 121),Z7332,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z708,Z4286,Z708,Z708⟩,⟨(R Z1495 u85 85),Z5366,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2434 u103 103),Z6857,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3207,Z7476,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R (R Z7643 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1652,Z6038,Z1652,Z1652⟩,⟨(R u36 Z2650 36),Z7025,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z326,Z3830,Z7840,Z326⟩,⟨(R u22 Z1098 22),(R (R Z4847 u8 8) u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6402 u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2895 120),Z7199,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z617 u108 108),Z4096,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1351,Z5055,Z1351,Z1351⟩,⟨(R u101 Z2322 101),Z6729,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7361 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z726,Z4428,Z726,Z726⟩,⟨Z1512,Z5552,Z1512,Z1512⟩,⟨Z2450,Z6915,Z2450,Z2450⟩,⟨Z3262,Z7506,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,Z7683,(R u65 Z69 65)⟩,⟨(R Z935 u86 86),(R (R Z4754 u8 8) u72 72),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6082,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2691 120),Z7056,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨(R u22 Z1114 22),(R (R Z4880 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6456 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 Z2911 120),(R (R Z7251 u34 34) u98 98),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z673,Z4155,Z673,Z673⟩,⟨(R u91 Z1387 91),Z5132,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2369,(R Z6780 u85 85),Z2369,Z2369⟩,⟨(R u121 Z3138 121),(R (R Z7401 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z760,Z4512,Z760,Z760⟩,⟨Z1542,Z5718,Z1542,Z1542⟩,⟨(R Z2482 u108 108),(R Z6933 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3293,Z7544,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R (R Z7740 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1001,(R (R Z4775 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 Z1881 37),(R (R Z6194 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2780 120),Z7113,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z508,(R (R Z3996 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1196 u85 85),Z4908,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6540 u34 34) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2941 121),Z7295,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z689,Z4222,Z689,Z689⟩,⟨(R u91 Z1424 91),Z5177,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z6821,Z2404,Z2404⟩,⟨Z3181,Z7438,Z3181,Z3181⟩⟩,⟨⟨Z783,Z4595,Z783,Z783⟩,⟨(R u91 Z1580 91),Z5800,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2563,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2563,Z2563⟩,⟨(R u120 Z3310 120),(R Z7584 u85 85),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7619 u85 85),(R u65 Z19 65)⟩,⟨Z822,Z4670,Z822,Z822⟩,⟨Z1636,Z5986,Z1636,Z1636⟩,⟨Z2623,(R (R Z6998 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨Z247,Z3778,(R (R Z7767 u34 34) u98 98),Z247⟩,⟨Z1036,(R (R Z4820 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1957 u98 98),Z6338,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u120 Z2841 120),Z7177,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z592,(R (R Z4040 u8 8) u72 72),Z592,Z592⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5010,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z6666,Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z7340,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,Z4304,Z712,Z712⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨Z2438,Z6876,Z2438,Z2438⟩,⟨Z3211,Z7486,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3473,(R (R Z7648 u34 34) u98 98),Z35⟩,⟨Z898,(R (R Z4734 u8 8) u72 72),Z898,Z898⟩,⟨Z1656,Z6046,Z1656,Z1656⟩,⟨(R u36 Z2657 36),Z7029,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R Z352 u103 103),Z3858,Z7852,(R Z352 u103 103)⟩,⟨(R u22 Z1102 22),(R (R Z4854 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u121 Z2096 121),(R (R (R Z6411 u34 34) u85 85) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2899 120),(R Z7215 u85 85),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z640,Z4114,Z640,Z640⟩,⟨Z1355,Z5072,Z1355,Z1355⟩,⟨Z2342,Z6750,Z2342,Z2342⟩,⟨(R Z3099 u108 108),Z7383,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z733,Z4448,Z733,Z733⟩,⟨Z1516,Z5587,Z1516,Z1516⟩,⟨(R u44 Z2454 44),(R Z6919 u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3267,Z7519,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R Z7692 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R (R Z4759 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1817 u103 103),Z6092,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 Z2708 37),Z7070,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z482,Z3886,Z482,Z482⟩,⟨Z1152,(R (R Z4887 u8 8) u72 72),Z1152,Z1152⟩,⟨(R (R Z2169 u98 98) u108 108),Z6478,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7255 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z677,Z4178,Z677,Z677⟩,⟨(R u91 Z1391 91),Z5145,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z6795,Z2377,Z2377⟩,⟨(R u121 Z3149 121),(R Z7412 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z765,Z4526,Z765,Z765⟩,⟨Z1549,Z5737,Z1549,Z1549⟩,⟨(R Z2486 u108 108),Z6937,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R u120 Z3298 120),Z7560,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3696,(R (R Z7745 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1011,(R (R Z4781 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1890 101),Z6214,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2791 120),Z7126,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z512,(R (R Z4004 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1200 u85 85),Z4914,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z6554 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z7301,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z694,Z4246,Z694,Z694⟩,⟨(R u91 Z1428 91),Z5184,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2412,Z6833,Z2412,Z2412⟩,⟨Z3192,(R (R Z7445 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z793,Z4612,Z793,Z793⟩,⟨(R u91 Z1590 91),Z5820,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,(R Z6970 u85 85),Z2568,Z2568⟩,⟨Z3327,(R (R (R Z7589 u34 34) u85 85) u98 98),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R Z7624 u85 85),(R u65 Z23 65)⟩,⟨(R Z827 u72 72),Z4688,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1643,Z6006,Z1643,Z1643⟩,⟨Z2639,Z7003,Z2639,Z2639⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3786,Z7805,(R (R Z296 u72 72) u86 86)⟩,⟨Z1040,(R (R Z4827 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1962 37),Z6358,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2886 120),Z7186,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z603,(R (R Z4048 u8 8) u72 72),Z603,Z603⟩,⟨Z1324,Z5023,Z1324,Z1324⟩,⟨(R u101 Z2304 101),Z6706,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),Z7350,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z716,Z4378,Z716,Z716⟩,⟨Z1504,Z5403,Z1504,Z1504⟩,⟨(R u44 Z2442 44),Z6895,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3237,(R Z7493 u85 85),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,Z7661,(R u1 Z40 1)⟩,⟨Z918,(R (R Z4740 u8 8) u72 72),Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6056,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2667 36),Z7034,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3862,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1106 22),(R (R Z4868 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2112,(R Z6426 u85 85),Z2112,Z2112⟩,⟨(R u120 Z2903 120),(R Z7223 u85 85),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,⟨(R u27 Z1377 27),Z5083,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),Z6756,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3103 u108 108),Z7388,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z751,Z4472,Z751,Z751⟩,⟨(R u22 Z1520 22),Z5619,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2465,Z6923,Z2465,Z2465⟩,⟨Z3274,(R (R Z7526 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R (R Z7696 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),(R (R Z4765 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6131 u34 34) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u101 Z2729 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z491,(R (R Z3978 u8 8) u72 72),Z491,Z491⟩,⟨Z1168,(R (R Z4892 u8 8) u72 72),Z1168,Z1168⟩,⟨Z2207,Z6510,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z7279,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z681,Z4183,Z681,Z681⟩,⟨(R u27 Z1396 27),Z5159,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R Z6807 u85 85),Z2381,Z2381⟩,⟨Z3160,(R Z7420 u85 85),Z3160,Z3160⟩⟩,⟨⟨Z772,Z4542,Z772,Z772⟩,⟨Z1553,Z5789,Z1553,Z1553⟩,⟨(R u121 Z2519 121),Z6943,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3302,(R Z7570 u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3745,(R (R Z7755 u34 34) u98 98),(R (R Z189 u72 72) u100 100)⟩,⟨Z1019,(R (R Z4787 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R (R Z7132 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4015 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z4928,Z1206,Z1206⟩,⟨(R u44 Z2233 44),(R (R Z6564 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2949 57),(R Z7307 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z700,Z4260,Z700,Z700⟩,⟨Z1447,Z5201,Z1447,Z1447⟩,⟨Z2420,(R (R Z6840 u34 34) u98 98),Z2420,Z2420⟩,⟨Z3199,(R (R Z7450 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R Z801 u8 8),Z4624,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z5851,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2580,Z6977,Z2580,Z2580⟩,⟨Z3372,(R (R (R Z7594 u34 34) u85 85) u98 98),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R Z7600 u85 85),(R u1 Z6 1)⟩,⟨Z807,Z4644,Z807,Z807⟩,⟨Z1621,Z5860,Z1621,Z1621⟩,⟨(R Z2590 u98 98),Z6988,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3752,(R (R Z7760 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1028,(R (R Z4794 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6298 u85 85),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2831 u56 56),Z7146,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4023 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u120 Z1236 120),Z4947,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6614,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2955 57),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,Z4278,Z705,Z705⟩,⟨Z1477,Z5337,Z1477,Z1477⟩,⟨(R Z2430 u103 103),(R (R Z6846 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3204,Z7467,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,Z7637,(R u65 Z28 65)⟩,⟨(R u65 Z859 65),Z4722,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z6026,Z1649,Z1649⟩,⟨Z2646,Z7022,Z2646,Z2646⟩⟩,⟨⟨(R Z322 u8 8),Z3822,Z7835,(R Z322 u8 8)⟩,⟨Z1068,(R (R Z4842 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u37 Z1973 37),Z6390,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2891 120),Z7193,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4087,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1345,Z5039,Z1345,Z1345⟩,⟨(R u101 Z2316 101),Z6726,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7358 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z721,Z4418,Z721,Z721⟩,⟨(R u22 Z1509 22),Z5415,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u44 Z2447 44),(R (R Z6907 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3258,(R (R Z7502 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7679,(R u65 Z64 65)⟩,⟨(R Z932 u86 86),(R (R Z4750 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u120 Z2684 120),Z7050,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u22 Z1111 22),(R (R Z4874 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2150,(R Z6446 u85 85),Z2150,Z2150⟩,⟨(R u120 Z2908 120),Z7242,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z670,Z4146,Z670,Z670⟩,⟨(R u91 Z1383 91),Z5113,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,(R (R Z6769 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u121 Z3132 121),Z7397,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z757,Z4504,Z757,Z757⟩,⟨Z1536,Z5693,Z1536,Z1536⟩,⟨Z2476,Z6930,Z2476,Z2476⟩,⟨(R Z3289 u56 56),Z7534,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R (R Z7737 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),(R (R Z4771 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1837 36),(R Z6182 u85 85),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2753,Z7107,Z2753,Z2753⟩⟩,⟨⟨Z504,(R (R Z3988 u8 8) u72 72),Z504,Z504⟩,⟨Z1193,(R (R Z4903 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R (R Z6535 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2938 121),Z7290,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z686,Z4210,Z686,Z686⟩,⟨(R u91 Z1421 91),Z5172,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,(R Z6814 u85 85),Z2398,Z2398⟩,⟨Z3175,Z7429,Z3175,Z3175⟩⟩,⟨⟨Z777,Z4552,Z777,Z777⟩,⟨(R u27 Z1565 27),Z5796,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z6953,Z2541,Z2541⟩,⟨(R u120 Z3307 120),(R (R (R Z7578 u34 34) u85 85) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R Z7609 u85 85),(R u1 Z11 1)⟩,⟨Z815,Z4664,Z815,Z815⟩,⟨Z1628,Z5962,Z1628,Z1628⟩,⟨Z2594,(R (R Z6995 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3757,(R (R Z7764 u34 34) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1032,(R (R Z4815 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1939 101),(R (R Z6311 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2836 120),Z7171,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4030 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4970,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),Z6654,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2975 121),(R (R Z7333 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z709,Z4288,Z709,Z709⟩,⟨Z1496,Z5370,Z1496,Z1496⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,⟨Z3208,Z7478,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R (R Z7644 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z883,Z4730,Z883,Z883⟩,⟨Z1653,Z6040,Z1653,Z1653⟩,⟨Z2651,Z7026,Z2651,Z2651⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3835,Z7841,(R (R Z348 u72 72) u103 103)⟩,⟨(R u22 Z1099 22),(R (R Z4850 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u120 Z2051 120),(R Z6406 u85 85),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u120 Z2896 120),Z7200,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨Z1352,Z5056,Z1352,Z1352⟩,⟨Z2325,Z6730,Z2325,Z2325⟩,⟨(R u44 Z3069 44),Z7371,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z727,Z4440,Z727,Z727⟩,⟨Z1513,Z5556,Z1513,Z1513⟩,⟨Z2451,Z6916,Z2451,Z2451⟩,⟨Z3263,Z7509,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3570,(R (R Z7688 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z936,(R (R Z4755 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1813 u100 100) u103 103),Z6084,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2697 u100 100),(R (R Z7058 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨(R u22 Z1115 22),(R (R Z4882 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2166 u108 108),Z6460,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7252 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z674,Z4162,Z674,Z674⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z6782,Z2371,Z2371⟩,⟨(R u121 Z3142 121),Z7405,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z761,Z4520,Z761,Z761⟩,⟨Z1545,Z5722,Z1545,Z1545⟩,⟨(R Z2483 u108 108),Z6934,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3294,Z7554,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z139,Z3690,(R (R Z7742 u34 34) u98 98),Z139⟩,⟨Z1002,(R (R Z4776 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u37 Z1882 37),(R (R Z6196 u34 34) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2781 120),Z7114,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z509,(R (R Z3998 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1197 u85 85),Z4910,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z6546 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2942 121),Z7296,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z690,Z4226,Z690,Z690⟩,⟨(R u91 Z1425 91),Z5178,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,Z6823,Z2406,Z2406⟩,⟨Z3182,Z7439,Z3182,Z3182⟩⟩,⟨⟨Z784,Z4596,Z784,Z784⟩,⟨(R u91 Z1584 91),Z5801,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2564 u34 34),(R Z6965 u85 85),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3313,(R Z7585 u85 85),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R Z7620 u85 85),(R u65 Z20 65)⟩,⟨(R Z824 u72 72),Z4672,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,(R (R Z5990 u34 34) u98 98),Z1640,Z1640⟩,⟨Z2626,(R (R Z6999 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3780,(R (R Z7768 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z1037,(R (R Z4821 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1959 37),Z6340,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2845,(R (R Z7178 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z593,(R (R Z4042 u8 8) u72 72),Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5011,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2278 37),Z6678,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z7341,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4308,Z713,Z713⟩,⟨Z1501,Z5384,Z1501,Z1501⟩,⟨Z2439,Z6886,Z2439,Z2439⟩,⟨Z3219,(R Z7489 u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3475,(R (R Z7649 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u22 Z901 22),(R (R Z4735 u8 8) u72 72),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1657,(R Z6050 u85 85),Z1657,Z1657⟩,⟨(R u36 Z2661 36),Z7030,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u22 Z1103 22),(R (R Z4856 u8 8) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u121 Z2102 121),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2900 120),(R (R (R Z7217 u34 34) u85 85) u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z642,Z4115,Z642,Z642⟩,⟨Z1356,Z5076,Z1356,Z1356⟩,⟨Z2345,(R Z6751 u85 85),Z2345,Z2345⟩,⟨Z3100,Z7384,Z3100,Z3100⟩⟩,⟨⟨Z739,Z4460,Z739,Z739⟩,⟨(R u22 Z1517 22),Z5596,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2455,Z6920,Z2455,Z2455⟩,⟨Z3268,(R (R Z7522 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R (R Z7693 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),(R (R Z4760 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6094,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u37 Z2710 37),Z7071,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z484,Z3891,Z484,Z484⟩,⟨Z1158,(R (R Z4888 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2170,Z6482,Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R (R Z7256 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z678,Z4179,Z678,Z678⟩,⟨(R u91 Z1392 91),Z5146,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2378,(R (R Z6796 u34 34) u98 98),Z2378,Z2378⟩,⟨(R u121 Z3150 121),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z768,Z4528,Z768,Z768⟩,⟨(R Z1550 u86 86),Z5750,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2487 u108 108),Z6940,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R u120 Z3299 120),Z7565,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z175,Z3727,(R (R Z7746 u34 34) u98 98),Z175⟩,⟨Z1013,(R (R Z4782 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u101 Z1891 101),Z6222,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2793 120),(R (R Z7128 u34 34) u98 98),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4006 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z4918,Z1201,Z1201⟩,⟨(R u44 Z2230 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,Z7302,Z2946,Z2946⟩⟩,⟨⟨Z695,Z4250,Z695,Z695⟩,⟨(R u91 Z1429 91),Z5190,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z6835,Z2414,Z2414⟩,⟨Z3193,(R (R Z7447 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨(R u91 Z1591 91),Z5822,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,Z6971,Z2571,Z2571⟩,⟨Z3339,(R (R (R Z7591 u34 34) u85 85) u98 98),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,(R Z7625 u85 85),(R u65 Z24 65)⟩,⟨(R Z828 u72 72),Z4692,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1644,Z6010,Z1644,Z1644⟩,⟨Z2641,Z7005,Z2641,Z2641⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3811,Z7807,(R (R Z297 u72 72) u86 86)⟩,⟨Z1041,(R (R Z4833 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1969 37),(R (R Z6362 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2887 120),Z7187,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z605,Z4054,Z605,Z605⟩,⟨Z1329,Z5026,Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z6719,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2998,(R (R Z7353 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z717,Z4380,Z717,Z717⟩,⟨(R u22 Z1505 22),Z5405,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2443,Z6901,Z2443,Z2443⟩,⟨Z3245,(R Z7495 u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7662,(R u1 Z41 1)⟩,⟨Z924,(R (R Z4742 u8 8) u72 72),Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6058,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2674 120),Z7036,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1107 22),(R (R Z4869 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2117,(R Z6430 u85 85),Z2117,Z2117⟩,⟨(R u120 Z2904 120),(R Z7225 u85 85),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z665,Z4126,Z665,Z665⟩,⟨(R u91 Z1378 91),Z5085,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),Z6761,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),Z7390,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z752,Z4478,Z752,Z752⟩,⟨Z1527,Z5673,Z1527,Z1527⟩,⟨Z2469,Z6926,Z2469,Z2469⟩,⟨Z3276,(R (R Z7527 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7719,(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R (R Z4766 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6146,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u101 Z2732 101),(R Z7095 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z497,(R (R Z3980 u8 8) u72 72),Z497,Z497⟩,⟨Z1170,(R (R Z4893 u8 8) u72 72),Z1170,Z1170⟩,⟨Z2214,Z6512,Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z7280,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z682,Z4186,Z682,Z682⟩,⟨(R u27 Z1398 27),Z5162,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R (R Z6808 u34 34) u85 85) u98 98),Z2382,Z2382⟩,⟨Z3166,(R Z7421 u85 85),Z3166,Z3166⟩⟩,⟨⟨Z773,Z4544,Z773,Z773⟩,⟨(R u27 Z1554 27),Z5790,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),Z6947,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3303,(R Z7572 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3746,(R (R Z7756 u34 34) u98 98),(R (R Z190 u72 72) u100 100)⟩,⟨Z1021,(R (R Z4788 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1899 101),(R (R Z6256 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,(R (R Z7133 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4016 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u22 Z1212 22),Z4938,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6568 u34 34) u98 98),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2950 57),Z7308,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z701,Z4264,Z701,Z701⟩,⟨Z1455,Z5277,Z1455,Z1455⟩,⟨Z2421,(R (R Z6842 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3200,(R (R Z7451 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R Z802 u8 8),Z4628,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z5852,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z6979,Z2582,Z2582⟩,⟨Z3373,(R (R (R Z7595 u34 34) u85 85) u98 98),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z7603 u85 85),(R u1 Z7 1)⟩,⟨Z809,Z4645,Z809,Z809⟩,⟨Z1622,Z5861,Z1622,Z1622⟩,⟨(R Z2591 u98 98),Z6989,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R (R Z7761 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1029,(R (R Z4796 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1933 101),Z6308,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2832,Z7160,Z2832,Z2832⟩⟩,⟨⟨Z560,(R (R Z4024 u8 8) u72 72),Z560,Z560⟩,⟨(R u120 Z1245 120),Z4949,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u44 Z2239 44),Z6618,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2956 57),(R Z7324 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,Z4280,Z706,Z706⟩,⟨Z1483,Z5354,Z1483,Z1483⟩,⟨(R Z2432 u103 103),(R (R Z6847 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3205,Z7474,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7638,(R u65 Z29 65)⟩,⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,Z6030,Z1650,Z1650⟩,⟨Z2647,Z7023,Z2647,Z2647⟩⟩,⟨⟨(R Z323 u8 8),Z3823,Z7836,(R Z323 u8 8)⟩,⟨(R u22 Z1096 22),(R (R Z4843 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u37 Z1974 37),Z6394,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2892 120),Z7196,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4090,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1347,Z5040,Z1347,Z1347⟩,⟨(R u101 Z2317 101),Z6727,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7359 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z722,Z4420,Z722,Z722⟩,⟨Z1510,Z5416,Z1510,Z1510⟩,⟨(R u44 Z2448 44),Z6911,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3259,Z7503,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,Z7680,(R u65 Z66 65)⟩,⟨Z933,(R (R Z4751 u8 8) u72 72),Z933,Z933⟩,⟨(R u36 Z1773 36),Z6078,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u120 Z2686 120),Z7051,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨(R u22 Z1112 22),(R (R Z4875 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2162,Z6450,Z2162,Z2162⟩,⟨(R u120 Z2909 120),(R (R Z7248 u34 34) u98 98),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨(R u91 Z1384 91),Z5129,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z6773,Z2367,Z2367⟩,⟨(R u121 Z3136 121),(R Z7398 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨Z1538,Z5696,Z1538,Z1538⟩,⟨Z2477,Z6931,Z2477,Z2477⟩,⟨Z3291,Z7540,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R (R Z7738 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z985,(R (R Z4772 u8 8) u72 72),Z985,Z985⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6190,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u22 Z2771 22),(R (R Z7108 u34 34) u98 98),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z506,(R (R Z3994 u8 8) u72 72),Z506,Z506⟩,⟨Z1194,Z4904,Z1194,Z1194⟩,⟨Z2222,(R (R Z6536 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7293,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z687,Z4212,Z687,Z687⟩,⟨(R u91 Z1422 91),Z5175,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z6816 u85 85),Z2401,Z2401⟩,⟨Z3178,Z7432,Z3178,Z3178⟩⟩,⟨⟨Z778,Z4592,Z778,Z778⟩,⟨(R u27 Z1566 27),Z5797,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2554,(R Z6959 u85 85),Z2554,Z2554⟩,⟨(R u120 Z3308 120),(R Z7579 u85 85),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R Z7610 u85 85),(R u1 Z16 1)⟩,⟨Z816,Z4666,Z816,Z816⟩,⟨Z1634,Z5974,Z1634,Z1634⟩,⟨Z2600,(R (R Z6996 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3763,(R (R Z7765 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1034,(R (R Z4817 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1940 101),Z6318,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2837 120),Z7173,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4032 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4990,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6656,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2976 121),Z7337,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z710,Z4292,Z710,Z710⟩,⟨(R Z1498 u85 85),Z5372,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2436 44),Z6870,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3209,Z7480,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R (R Z7646 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R u22 Z894 22),Z4732,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1654,Z6042,Z1654,Z1654⟩,⟨(R u36 Z2655 36),Z7027,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3841,Z7842,(R (R Z349 u72 72) u103 103)⟩,⟨(R u22 Z1100 22),(R (R Z4851 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z6409 u34 34) u85 85) u98 98),(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨(R u120 Z2897 120),(R Z7202 u85 85),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z621,Z4110,Z621,Z621⟩,⟨Z1353,Z5065,Z1353,Z1353⟩,⟨Z2329,Z6736,Z2329,Z2329⟩,⟨Z3070,Z7372,Z3070,Z3070⟩⟩,⟨⟨Z728,Z4442,Z728,Z728⟩,⟨(R u22 Z1514 22),Z5557,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u44 Z2452 44),Z6917,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3264,(R (R Z7512 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7689 u34 34) u98 98),Z88⟩,⟨(R u27 Z941 27),(R (R Z4756 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6086,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2700,Z7062,Z2700,Z2700⟩⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,⟨Z1148,(R (R Z4883 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2167 u98 98) u108 108),Z6462,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),(R (R Z7253 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z675,Z4163,Z675,Z675⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,(R (R Z6783 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u121 Z3143 121),Z7407,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z763,Z4522,Z763,Z763⟩,⟨(R Z1547 u86 86),Z5735,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2484 u108 108),Z6935,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3295 120),Z7555,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z141,Z3692,(R (R Z7743 u34 34) u98 98),Z141⟩,⟨Z1005,(R (R Z4777 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u37 Z1885 37),Z6202,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,Z7115,Z2784,Z2784⟩⟩,⟨⟨Z510,(R (R Z4000 u8 8) u72 72),Z510,Z510⟩,⟨(R Z1198 u85 85),Z4912,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2943 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,Z4242,Z691,Z691⟩,⟨(R u91 Z1426 91),Z5180,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,Z6827,Z2407,Z2407⟩,⟨Z3183,Z7441,Z3183,Z3183⟩⟩,⟨⟨Z787,Z4600,Z787,Z787⟩,⟨(R u91 Z1585 91),Z5802,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2565 u34 34),(R Z6968 u85 85),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3317,(R Z7586 u85 85),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R Z7621 u85 85),(R u65 Z21 65)⟩,⟨(R Z825 u72 72),Z4676,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1641,(R (R Z5992 u34 34) u98 98),Z1641,Z1641⟩,⟨Z2630,(R (R Z7000 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3783,Z7796,(R (R Z294 u72 72) u86 86)⟩,⟨Z1038,(R (R Z4823 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1960 37),(R Z6350 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2847,Z7180,Z2847,Z2847⟩⟩,⟨⟨Z596,(R (R Z4044 u8 8) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5021,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z6688,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R (R Z7343 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z714,Z4312,Z714,Z714⟩,⟨(R u22 Z1502 22),Z5400,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u44 Z2440 44),Z6889,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3233,(R Z7490 u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3508,(R (R Z7650 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z911,(R (R Z4737 u8 8) u72 72),Z911,Z911⟩,⟨Z1658,(R Z6052 u85 85),Z1658,Z1658⟩,⟨Z2662,Z7032,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u22 Z1104 22),(R (R Z4857 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u121 Z2106 121),(R Z6418 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2901 120),(R Z7218 u85 85),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z643,Z4116,Z643,Z643⟩,⟨Z1357,Z5081,Z1357,Z1357⟩,⟨Z2348,Z6752,Z2348,Z2348⟩,⟨(R Z3101 u108 108),Z7386,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z747,Z4464,Z747,Z747⟩,⟨(R u22 Z1518 22),Z5617,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2463,Z6921,Z2463,Z2463⟩,⟨Z3270,(R (R Z7523 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R Z7694 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),(R (R Z4761 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1824 36),Z6098,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u37 Z2712 37),(R (R Z7072 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z485,(R (R Z3974 u8 8) u72 72),Z485,Z485⟩,⟨Z1164,(R (R Z4889 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u44 Z2175 44),(R (R Z6494 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2931 121),Z7267,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z679,Z4180,Z679,Z679⟩,⟨(R u91 Z1393 91),Z5147,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,Z6800,Z2379,Z2379⟩,⟨Z3155,(R Z7418 u85 85),Z3155,Z3155⟩⟩,⟨⟨Z770,Z4532,Z770,Z770⟩,⟨(R Z1551 u86 86),Z5751,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u57 Z2490 57),Z6941,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,(R Z7567 u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z181,Z3742,(R (R Z7747 u34 34) u98 98),Z181⟩,⟨Z1016,(R (R Z4783 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1892 101),(R Z6244 u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2796,(R (R Z7129 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u22 Z1202 22),Z4919,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6558 u34 34) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2947 57),Z7303,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z698,Z4252,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5191,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z6837,Z2415,Z2415⟩,⟨Z3194,(R (R Z7448 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R Z798 u8 8),Z4620,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z5840,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R (R Z6972 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3351,(R (R (R Z7592 u34 34) u85 85) u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R Z7630 u85 85),(R u65 Z25 65)⟩,⟨(R Z829 u72 72),Z4700,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,Z6014,Z1646,Z1646⟩,⟨Z2642,Z7007,Z2642,Z2642⟩⟩,⟨⟨(R Z298 u86 86),Z3816,Z7808,(R Z298 u86 86)⟩,⟨(R u22 Z1044 22),(R (R Z4836 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u37 Z1970 37),(R (R Z6364 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2888 120),Z7188,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z608,Z4060,Z608,Z608⟩,⟨Z1330,Z5027,Z1330,Z1330⟩,⟨(R u101 Z2310 101),(R (R Z6721 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7354 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z718,Z4394,Z718,Z718⟩,⟨Z1506,Z5409,Z1506,Z1506⟩,⟨Z2444,Z6902,Z2444,Z2444⟩,⟨Z3247,(R Z7498 u85 85),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7673,(R u1 Z43 1)⟩,⟨Z929,(R (R Z4743 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6060,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2677,Z7037,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u22 Z1108 22),(R (R Z4870 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u44 Z2118 44),(R Z6432 u85 85),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u120 Z2905 120),(R (R Z7228 u34 34) u98 98),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z666,Z4134,Z666,Z666⟩,⟨(R u91 Z1379 91),Z5086,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),Z6762,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3112 57),Z7393,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z753,Z4480,Z753,Z753⟩,⟨Z1529,Z5674,Z1529,Z1529⟩,⟨Z2470,Z6927,Z2470,Z2470⟩,⟨Z3277,(R (R Z7528 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R (R Z7733 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R (R Z4767 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1828 36),Z6150,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u101 Z2734 101),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z498,(R (R Z3982 u8 8) u72 72),Z498,Z498⟩,⟨Z1180,(R (R Z4895 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2217 u108 108),Z6514,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z7281,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z683,Z4198,Z683,Z683⟩,⟨(R u27 Z1400 27),Z5163,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R Z6810 u85 85),Z2388,Z2388⟩,⟨Z3172,Z7423,Z3172,Z3172⟩⟩,⟨⟨Z774,Z4546,Z774,Z774⟩,⟨(R u27 Z1559 27),Z5793,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z6948,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3304 120),(R Z7573 u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3747,(R (R Z7757 u34 34) u98 98),(R Z191 u100 100)⟩,⟨Z1025,(R (R Z4790 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z6258,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),(R (R Z7134 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4018 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4941,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2235 44),Z6578,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),(R (R Z7310 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z702,Z4268,Z702,Z702⟩,⟨Z1469,Z5278,Z1469,Z1469⟩,⟨Z2424,(R (R Z6843 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3201,(R (R Z7452 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z803 u8 8),Z4632,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨Z2585,Z6980,Z2585,Z2585⟩,⟨Z3375,(R (R (R Z7596 u34 34) u85 85) u98 98),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32690 ok32690)
