import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s43438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609606975724) (lf 96768029491236) (lf 57349)) (node (lf 88521357615255) (lf 963877532842246168) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622837) (lf 1135039057962696732) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 87970325725196) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9740205152083657170948) (lf 3252619) (lf 108864805060676) (lf 9740205152083657170948)) (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1135039058768003112) (lf 1614019) (lf 1614019)) (node (lf 15772475619) (lf 87970459942926) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801155093) (lf 3309873) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716705222821) (lf 131956429316192) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972559) (lf 9298276029010826690656) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 7305649324896429572116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416622121) (lf 6641584557038233780252) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868617) (lf 8117360100739585015816) (lf 16711868617) (lf 16711868617)) (node (lf 8389599349) (lf 7305793443383040573466) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1335431) (lf 141304358756543) (lf 8781541981979301953572) (lf 1335431)) (node (lf 7010483411371519295630) (lf 954870333855924252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9297969747952281223198) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026334) (lf 8191147079233580695564) (lf 12913288357932669026334) (lf 12913288357932669026334))) (node (node (lf 1206988891270258698) (lf 3211535) (lf 8191345269503022563398) (lf 1206988891270258698)) (node (lf 99517145063587) (lf 1008913531397734458) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 8486529190285791756334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081079493) (lf 7305703364793423233038) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7822230218758660702340) (lf 3473723) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 128654538801314) (lf 1135043458626453624) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430134419) (lf 8190984947447971807240) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 1212436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981871590655615122) (lf 3178861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751766697) (lf 6862972507520915324956) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117010369560772760) (lf 9445615746041636225032) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980549813) (lf 8707863086577828479002) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630814725) (lf 70926889590881) (lf 8191237171017337569328) (lf 4630814725)) (node (lf 10625756950164884652056) (lf 1035935127282958366) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 9150611968144450551838) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918370892693662) (lf 8707754992490189996044) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 9597722761) (lf 3522841) (lf 130856648556636) (lf 9597722761)) (node (lf 8412526037914533249156) (lf 954873085252239432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528713) (lf 9150611983537613340730) (lf 4899528713) (lf 4899528713)) (node (lf 131407143297191) (lf 8191246159524894654478) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429708439) (lf 3227975) (lf 14429708439) (lf 14429708439)) (node (lf 130304007577765) (lf 6862972505321892069400) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785941) (lf 6051198663690790535176) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773255855) (lf 120956211920916) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10478164982626875817996) (lf 3375481) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 134702322458773) (lf 9150422815860589019164) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853147) (lf 8781713103371979554824) (lf 14832853147) (lf 14832853147)) (node (lf 8389615723) (lf 8707655924293503942688) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2617368583) (lf 141304224686305) (lf 140749300564016) (lf 2617368583)) (node (lf 12953329821) (lf 1144021519011135528) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664302850080) (lf 8486340035802906968104) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 123710025212065) (lf 5682263785514463297550) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 15503581351) (lf 131955623100427) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 9371972920119112007752) (lf 1925327) (lf 1925327)) (node (lf 1941739) (lf 5903651739295679725588) (lf 1941739) (lf 1941739))) (node (node (lf 88520954929301) (lf 3539285) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243183) (lf 9298194924635115274264) (lf 12819243183) (lf 12819243183)) (node (lf 1540282755446259734) (lf 84671522357256) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 140753663525040) (lf 7231862351899992031258) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (node (lf 1368215) (lf 9371900838335818137628) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 81373255860236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 8707854082677108604960) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548869) (lf 1153060609204256988) (lf 108862657576996) (lf 548869)) (node (lf 88521357582479) (lf 131954482806808) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911))) (node (node (lf 110512261111943) (lf 3383707) (lf 8707854102468317904964) (lf 110512261111943)) (node (lf 55528894275619) (lf 1135014320159031342) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 8707583856803861233678) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 83418980840616371454885892) (lf 3473717) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6789194545579406164104) (lf 1035953271707844708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 22549364808) (lf 1135039062794535012) (lf 22549364808) (lf 22549364808)) (node (lf 132507057627309) (lf 8781388850795878055956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85232590831888008332066826) (lf 3514795) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1369129474381430828) (lf 8264898035527627112476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711950549) (lf 8781442887394336833544) (lf 16711950549) (lf 16711950549)) (node (lf 8389566565) (lf 8707745992987516633114) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597603) (lf 1153061709118554334) (lf 8781641061171104284708) (lf 1597603)) (node (lf 8191210140627843072142) (lf 131954482839580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862863) (lf 120955675049996) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 13758734477) (lf 3326223) (lf 122059079008326) (lf 13758734477)) (node (lf 99517413531813) (lf 1144021520219095098) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 8486340042399976734772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1099008066820260036) (lf 8781442890692871716878) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1677910035) (lf 3375425) (lf 1677910035) (lf 1677910035)) (node (lf 1417261) (lf 7895909108658213191704) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 5682236760618164142088) (lf 51132995625029) (lf 51132995625029)) (node (lf 1648386740300103726) (lf 8117450179329202356244) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 16174686381) (lf 8412499009715336232988) (lf 16174686381) (lf 16174686381)) (node (lf 6376104027) (lf 8191345235418162102280) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 140747824168986) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221568645) (lf 14167680482238421467200) (lf 8117459201921619902512) (lf 13221568645)) (node (lf 10805829789) (lf 1144021518340046878) (lf 10805829789) (lf 10805829789)) (node (lf 17114325151) (lf 9298275992726942973982) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329693) (lf 120955675049996) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 11879440521) (lf 3277083) (lf 129757271130206) (lf 11879440521)) (node (lf 2751782947) (lf 1035937878545055816) (lf 2751782947) (lf 2751782947)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857387475110) (lf 8191345238716696985614) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (node (lf 1433647) (lf 9150395792063801491480) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 7305577260705321746440) (lf 16443416773) (lf 16443416773)) (node (lf 9372026984762365821102) (lf 122055723565076) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86322065875085) (lf 3473785) (lf 86322065875085) (lf 86322065875085)) (node (lf 1098979476296204436) (lf 7822320292945868685340) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698569883) (lf 7305550241306580729868) (lf 14698569883) (lf 14698569883)) (node (lf 8523833435) (lf 1310752) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 11208302727) (lf 141303956250817) (lf 129755526299716) (lf 11208302727)) (node (lf 15100813465) (lf 900827139401121836) (lf 15100813465) (lf 15100813465)) (node (lf 141300197695665) (lf 1080973873006575656) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821469) (lf 7231790287708884205582) (lf 17248821469) (lf 17248821469))) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398220994) (lf 1144046260170244168) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1925347) (lf 7305604288900155785236) (lf 1925347) (lf 1925347))) (node (node (lf 10805780631) (lf 3473751) (lf 10805780631) (lf 10805780631)) (node (lf 131403519221903) (lf 6420178592157042720796) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 8191075019440519381000) (lf 14967038103) (lf 14967038103)) (node (lf 1007715) (lf 8781388854094412939290) (lf 1007715) (lf 1007715))) (node (node (lf 18144022421519) (lf 3309953) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639465) (lf 8486511165991677591580) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 84671790792716) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020102025499227619420) (lf 8707863089876363362336) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 548871) (lf 70927023595583) (lf 130852890460196) (lf 548871)) (node (lf 122608365609119) (lf 878288799225069596) (lf 122608365609119) (lf 122608365609119)) (node (lf 1531963) (lf 9150341752166807830558) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 8191093036038052151308) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 13490266249) (lf 3326217) (lf 8707863109667572662340) (lf 13490266249)) (node (lf 55528088969221) (lf 1008913530995081268) (lf 55528088969221) (lf 55528088969221)) (node (lf 11953940559313576148996) (lf 1117024660526923820) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 64328745918501) (lf 7231862345302922264590) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (node (lf 828759099802173576) (lf 1144039662764933220) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 1144052859924365436) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 8117360107336654782484) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 102815008792731) (lf 3539301) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879702701) (lf 9371702679952213475356) (lf 11879702701) (lf 11879702701)) (node (lf 16711852185) (lf 1114120) (lf 16711852185) (lf 16711852185)) (node (lf 7852564533) (lf 108861986488346) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409359877) (lf 1148555359906676926) (lf 8781650068370359042084) (lf 1409359877)) (node (lf 53328528793629) (lf 878294296917508126) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 1080973872335487006) (lf 4228243487) (lf 4228243487)) (node (lf 140202699612319) (lf 8117450174931155845132) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1215997189164187654) (lf 3195157) (lf 130855172161606) (lf 1215997189164187654)) (node (lf 125905424130181) (lf 1008913531800387648) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 1080987067951611956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074083391570215076) (lf 1163278) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5838725143) (lf 3547567) (lf 5838725143) (lf 5838725143)) (node (lf 59926403915789) (lf 8412426949922274918424) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200348022960848916) (lf 78074452492296) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192058031) (lf 8781532965983954173972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15944730714125) (lf 3309935) (lf 15944730714125) (lf 15944730714125)) (node (lf 16174817457) (lf 7379508363183486566428) (lf 16174817457) (lf 16174817457)) (node (lf 6376087635) (lf 9445723832432693313544) (lf 6376087635) (lf 6376087635)) (node (lf 206716307144760) (lf 8191093047033168429088) (lf 206716307144760) (lf 206716307144760)))) (node (node (node (lf 11074183301) (lf 141304359002305) (lf 8191345257408394657840) (lf 11074183301)) (node (lf 106113677910169) (lf 900827139132686376) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862583841) (lf 6862972514117985091624) (lf 70922862583841) (lf 70922862583841)) (node (lf 70925010329633) (lf 122055186694156) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 11879587981) (lf 3490079) (lf 130857722298476) (lf 11879587981)) (node (lf 6912598055) (lf 1135017070347386952) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 9371954901322555981888) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 9445723835731228196878) (lf 7315742819) (lf 7315742819))) (node (node (lf 31338296188949) (lf 3244369) (lf 31338296188949) (lf 31338296188949)) (node (lf 61027123601455) (lf 9150422813661565763608) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330671253) (lf 8707529810309797806088) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 130851816718356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682645) (lf 3219847) (lf 121506840682645) (lf 121506840682645)) (node (lf 516119) (lf 9150485866255372320796) (lf 516119) (lf 516119)) (node (lf 53332555817045) (lf 8781289767206029213708) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8191237162221244547104) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 9482770506747171700928) (lf 130855172161606) (lf 13355835527)) (node (lf 1335331) (lf 131954482970668) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 9150593959243499175976) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564941984) (lf 8707529813608332689422) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161207443) (lf 3522857) (lf 14161207443) (lf 14161207443)) (node (lf 31338833158153) (lf 131955758227542) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611405) (lf 1080987070233313366) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 87970862596116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805780629) (lf 3178845) (lf 10805780629) (lf 10805780629)) (node (lf 16040583343) (lf 7895918118056491204636) (lf 16040583343) (lf 16040583343)) (node (lf 999917328870719638) (lf 6493992579054663139336) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056437) (lf 96767358402586) (lf 2056437) (lf 2056437))) (node (node (lf 17044242358287) (lf 878287699444989976) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543129) (lf 9371954881531346681884) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 84671790792716) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768237) (lf 130852622024736) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204357) (lf 141304358985967) (lf 8781532974780047196196) (lf 1204357)) (node (lf 122606218076303) (lf 878300893853155356) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325083) (lf 8264952079822667284510) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451359) (lf 96766418878476) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 221195) (lf 3260685) (lf 130855037943876) (lf 221195)) (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 8412553062806469427246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604253569890156580) (lf 90169483231246) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550774947) (lf 136355548954635) (lf 12550774947) (lf 12550774947)) (node (lf 14430150867) (lf 76974940848136) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 8781442893991406600212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 102815008776339) (lf 3457383) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030849705) (lf 1080958479038251036) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711753881) (lf 8191237149027105013768) (lf 16711753881) (lf 16711753881)) (node (lf 16712114389) (lf 8707854079378573721626) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2483134469) (lf 70927023841345) (lf 1441840) (lf 2483134469)) (node (lf 35736342732825) (lf 954870333990141982) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 1080987066475216926) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194702) (lf 9445615748240659480588) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 11745353871) (lf 3408153) (lf 8707863122861712195676) (lf 11745353871)) (node (lf 125906229436549) (lf 131954483134528) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 9371846811632964010042) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1612349146651181094) (lf 107761669537806) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 14429659287) (lf 3260741) (lf 14429659287) (lf 14429659287)) (node (lf 11611185293) (lf 6862945483724127797272) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 78074452492296) (lf 14832804051) (lf 14832804051)) (node (lf 131407411994799) (lf 8707754996888236507156) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129505521685) (lf 3473779) (lf 51129505521685) (lf 51129505521685)) (node (lf 1387172460663054372) (lf 8264979100320919928860) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 104576584825608357357961242) (lf 9445732839631948070920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 7231916398394055458848) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1006706695) (lf 141304358904001) (lf 122057602613296) (lf 1006706695)) (node (lf 123708011454623) (lf 1026927928699289640) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705568816) (lf 7084360464600666636328) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8657838113) (lf 129751768203276) (lf 8657838113) (lf 8657838113))) (node (node (lf 96766553849992) (lf 3326241) (lf 96766553849992) (lf 96766553849992)) (node (lf 15503532199) (lf 963886881576763476) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 9371900862525073948744) (lf 1794253) (lf 1794253)) (node (lf 13355992209000642732130) (lf 129751902421006) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10330428900450345598996) (lf 3375445) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11142112670088899641358) (lf 8412679151501408124952) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1761367) (lf 84671522357256) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837104) (lf 8117288053041151606810) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 990879889489084564) (lf 3539325) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1515687) (lf 8412670146501176623132) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 7231790286609372577804) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 8191246169420499304480) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 40134926082057) (lf 9482761497348356702400) (lf 1818718) (lf 40134926082057)) (node (lf 1351843) (lf 878307492130979886) (lf 1351843) (lf 1351843)) (node (lf 1153027619828400288) (lf 1080989266169593896) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181492323) (lf 7231817309306648477710) (lf 7181492323) (lf 7181492323))) (node (node (lf 15944596496403) (lf 3522863) (lf 15944596496403) (lf 15944596496403)) (node (lf 10920724719606218145800) (lf 1026943873429831776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 8781370836397368541204) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101715631349897) (lf 3162463) (lf 101715631349897) (lf 101715631349897)) (node (lf 8781505959783715618958) (lf 9150296715071022415900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150809) (lf 8191093033839028895752) (lf 14430150809) (lf 14430150809)) (node (lf 2056403) (lf 120956614574106) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 878304192119652376) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639513) (lf 9371972895929856196636) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 7231844329804901122060) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 7231916400593078714404) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 90117) (lf 1153060609606975708) (lf 8707655926492527198244) (lf 90117)) (node (lf 88521357615247) (lf 1008913529116033048) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526441) (lf 1144046257217454108) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 8707583855704349605900) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 10268778631) (lf 3416479) (lf 9445624786226239815748) (lf 10268778631)) (node (lf 24741763391523) (lf 1026927929101942830) (lf 24741763391523) (lf 24741763391523)) (node (lf 1630403) (lf 1144046258022760488) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 7231844330904412749838) (lf 15504007331) (lf 15504007331))) (node (node (lf 46732801187861) (lf 3326257) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318121808009) (lf 1117015865977405536) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714383) (lf 9372063005305799114848) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823917) (lf 8117306064141126238228) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 35737416605737) (lf 6862945485923151052828) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430052505) (lf 8191147077034557440008) (lf 14430052505) (lf 14430052505)) (node (lf 8121131109) (lf 8117450182627737239578) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597575) (lf 140204578824415) (lf 8191345250811324891172) (lf 1597575)) (node (lf 8191075032088930599054) (lf 963877533110681628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 8412553054010376405022) (lf 4362592315) (lf 4362592315)) (node (lf 12913288357932668993566) (lf 96766418878476) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 9887652997285959254020) (lf 3244303) (lf 120959567364166) (lf 9887652997285959254020)) (node (lf 125905424130211) (lf 131954483085370) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 9150620984139798331438) (lf 1630279) (lf 1630279)) (node (lf 134706081079461) (lf 8117360104038119899150) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822230220957683957892) (lf 3506491) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 128655344124076) (lf 1144050657881211000) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698569875) (lf 76974940848136) (lf 14698569875) (lf 14698569875)) (node (lf 69826438291503) (lf 129752305074196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983952629915) (lf 3195245) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11879686313) (lf 7822203199355556839452) (lf 11879686313) (lf 11879686313)) (node (lf 1117015867253129368) (lf 8117459179931387346952) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443547861) (lf 8781650062872800903194) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9463472261) (lf 70926889590849) (lf 107763951239216) (lf 9463472261)) (node (lf 10625756967207516225564) (lf 131954482855966) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 9150620975343705309214) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 8781541968785162420236) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10805698701) (lf 3162395) (lf 140752253354076) (lf 10805698701)) (node (lf 8412526040113556504708) (lf 963880284506996808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 9150620990736868098106) (lf 4899512329) (lf 4899512329)) (node (lf 130857387704518) (lf 108861181181966) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 14429642887) (lf 3342663) (lf 14429642887) (lf 14429642887)) (node (lf 130304007577741) (lf 7896017195049270280216) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804037) (lf 6493920521460625080328) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762366017742) (lf 8707854076080038838292) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521223397525) (lf 3408249) (lf 88521223397525) (lf 88521223397525)) (node (lf 101167217803412) (lf 9297996768450533867548) (lf 101167217803412) (lf 101167217803412)) (node (lf 14967070931) (lf 6051171644292049518604) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 107762877497376) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764852231) (lf 141304224686273) (lf 108864805060676) (lf 4764852231)) (node (lf 15100813469) (lf 878300894926897196) (lf 15100813469) (lf 15100813469)) (node (lf 106115691323553) (lf 9150422822457658785832) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821471) (lf 6051198666989325418510) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (node (lf 15503515783) (lf 131955624009812) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 9371981927318366765128) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 6051225691885624573972) (lf 16040943843) (lf 16040943843))) (node (node (lf 84122774184073) (lf 3359063) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702671) (lf 1135039057694261272) (lf 11879702671) (lf 11879702671)) (node (lf 14967038163) (lf 8707556831907562078216) (lf 14967038163) (lf 14967038163)) (node (lf 1007733) (lf 7305649328194964455450) (lf 1007733) (lf 1007733))) (node (node (lf 18144022454295) (lf 3506559) (lf 18144022454295) (lf 18144022454295)) (node (lf 104465954029718) (lf 8265105201110486532124) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839366271999406669852) (lf 8707529812508821061644) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 8781641058972081029152) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 90119) (lf 2089087) (lf 120957285662756) (lf 90119)) (node (lf 122606352326807) (lf 1116999920173121560) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622825) (lf 6641584558137745408030) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701915) (lf 7231862344203410636812) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13490004101) (lf 3178761) (lf 8781641078763290329156) (lf 13490004101)) (node (lf 29140078370853) (lf 878307492533633076) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1080980470344876076) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520101) (lf 8781370833098833657870) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 828759099802173604) (lf 131956697751652) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 2752584) (lf 9298276032309361573990) (lf 2752584) (lf 2752584)) (node (lf 139104127590605) (lf 9445471637450629873684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 85232590957989897477251082) (lf 3375461) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1369129474381430824) (lf 8486258964412544385052) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101239449) (lf 107761266884616) (lf 15101239449) (lf 15101239449)) (node (lf 8389566549) (lf 8781532969282489057306) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 873787397950718084) (lf 1153061709118554302) (lf 9445723847825856102436) (lf 873787397950718084)) (node (lf 8191210140077751713934) (lf 1116999920441557020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 7822284265248361283614) (lf 4228341807) (lf 4228341807)) (node (lf 123710025097375) (lf 1146892) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 918828892453707908) (lf 3358995) (lf 8707863110767084290118) (lf 918828892453707908)) (node (lf 95119098552453) (lf 900827140743299136) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 8265006135112823734324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099008066820260004) (lf 107761669537806) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2080579607) (lf 3408193) (lf 2080579607) (lf 2080579607)) (node (lf 26941055082509) (lf 6198817661073102192664) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045637) (lf 5903597689503081414664) (lf 64327672045637) (lf 64327672045637)) (node (lf 1648386740300070958) (lf 8191237155624174780436) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 18143888236565) (lf 3162479) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953460905) (lf 9150368772665060474908) (lf 12953460905) (lf 12953460905)) (node (lf 6241869907) (lf 120955406614536) (lf 6241869907) (lf 6241869907)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 14167680482238421270592) (lf 8191246178216592326704) (lf 10000375941)) (node (lf 106113677910173) (lf 878296496611885096) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 7379472340983537303592) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690051105) (lf 8707854071681992327180) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 11879587983) (lf 3326235) (lf 130856782774366) (lf 11879587983)) (node (lf 3154452519) (lf 131954817695755) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 1080987068756918336) (lf 13490512009) (lf 13490512009)) (node (lf 1071983720075411622) (lf 120955809267726) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13745439023113) (lf 3342667) (lf 13745439023113) (lf 13745439023113)) (node (lf 26941189316623) (lf 7896044216647034552344) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295802005) (lf 8117233999950018412552) (lf 14295802005) (lf 14295802005)) (node (lf 9372026984762097385646) (lf 8707863083279293595668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506572230805) (lf 3506553) (lf 121506572230805) (lf 121506572230805)) (node (lf 134152566636692) (lf 7896107269240841109532) (lf 134152566636692) (lf 134152566636692)) (node (lf 16846119067) (lf 8117206980551277395980) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 129753110380576) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355786375) (lf 141303956119745) (lf 130855037943876) (lf 13355786375)) (node (lf 123708011454617) (lf 954870334929666092) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 9371846801737359360040) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101304993) (lf 7305577264003856629774) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 26940786663433) (lf 1008923977362178134) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738501) (lf 9372081006510169096264) (lf 14832738501) (lf 14832738501)) (node (lf 2056427) (lf 8117261028144852451348) (lf 2056427) (lf 2056427))) (node (node (lf 10268893321) (lf 3490135) (lf 10268893321) (lf 10268893321)) (node (lf 11745419407) (lf 6862900449926877265948) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 87970057289736) (lf 14430036119) (lf 14430036119)) (node (lf 1007699) (lf 9445471640749164757018) (lf 1007699) (lf 1007699))) (node (node (lf 52229017165847) (lf 107212852920331) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639449) (lf 1080987066340999196) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 7305604284502109274124) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227553884) (lf 8781650066171335786528) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 548883) (lf 14093889002893577404510) (lf 7305793448880598712356) (lf 548883)) (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 172631513350203) (lf 8264925058224903012382) (lf 172631513350203) (lf 172631513350203)) (node (lf 69825498701855) (lf 90169349013516) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7379454317793297612932) (lf 3178765) (lf 8781650085962545086532) (lf 7379454317793297612932)) (node (lf 55528894341157) (lf 1026927929504596020) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1135039059036438572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 7305649321597894688782) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (node (lf 828759099802157192) (lf 131956831969382) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6107603027) (lf 5239505895649074839560) (lf 6107603027) (lf 6107603027)) (node (lf 8855504637150434525356) (lf 8191147083631627206676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102814874558611) (lf 3359079) (lf 102814874558611) (lf 102814874558611)) (node (lf 132503030849709) (lf 6862963500321660567580) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 130851011411976) (lf 16711950537) (lf 16711950537)) (node (lf 7852433461) (lf 8707755000186771390490) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 2105473) (lf 140748495257636) (lf 2483101701)) (node (lf 35736342749209) (lf 878296495940796446) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 9371846796239801221150) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579599) (lf 8191237151226128269324) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1215997190170861578) (lf 3227925) (lf 140750776959046) (lf 1215997190170861578)) (node (lf 99517413499013) (lf 1026927930309902400) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 9150620987438333214772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820014244) (lf 130851414065166) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10268893331) (lf 3178821) (lf 10268893331) (lf 10268893331)) (node (lf 11879686309) (lf 9150296712871999160344) (lf 11879686309) (lf 11879686309)) (node (lf 12544308438262509879316) (lf 7231763262812585050120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203907735759) (lf 9445615752638705991700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51129237069845) (lf 3482023) (lf 51129237069845) (lf 51129237069845)) (node (lf 8855301943827497320616) (lf 7896017197248293535772) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255168603) (lf 122054918258696) (lf 8255168603) (lf 8255168603)) (node (lf 206716776947768) (lf 90170691190816) (lf 206716776947768) (lf 206716776947768)))) (node (node (node (lf 13221666949) (lf 141304358969585) (lf 120958090969136) (lf 13221666949)) (node (lf 123705863954585) (lf 954870334661230632) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862534689) (lf 8264925063722461151272) (lf 70922862534689) (lf 70922862534689)) (node (lf 8657838173) (lf 8707863078881247084556) (lf 8657838173) (lf 8657838173))) (node (node (lf 11879587977) (lf 3178785) (lf 140753327095916) (lf 11879587977)) (node (lf 11342766243) (lf 1144024264971190283) (lf 11342766243) (lf 11342766243)) (node (lf 1486246157188874250) (lf 1117024661869101120) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 8255283307) (lf 122055320911886) (lf 8255283307) (lf 8255283307))) (node (node (lf 31338296188937) (lf 3260753) (lf 31338296188937) (lf 31338296188937)) (node (lf 61026184060943) (lf 9371846792941266337816) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206549) (lf 8781316786604770230280) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363505) (lf 140747421515796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506840682637) (lf 3375485) (lf 121506840682637) (lf 121506840682637)) (node (lf 319511) (lf 9298059818845317169180) (lf 319511) (lf 319511)) (node (lf 68725987057755) (lf 5682263784414951669772) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 107762877497376) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355901063) (lf 9482770506747171569856) (lf 1802332) (lf 13355901063)) (node (lf 6644080675) (lf 1116999921515298860) (lf 6644080675) (lf 6644080675)) (node (lf 1153027620231119008) (lf 9298167911833444024360) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040483) (lf 8781316789903305113614) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161240211) (lf 3408175) (lf 14161240211) (lf 14161240211)) (node (lf 31339370061833) (lf 1117010368419266646) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832738445) (lf 1144046261109768278) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399517284) (lf 8117288049742616723476) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 101715094446217) (lf 3195229) (lf 101715094446217) (lf 101715094446217)) (node (lf 16040452239) (lf 8264852999531353325596) (lf 16040452239) (lf 16040452239)) (node (lf 15101255893) (lf 90169080578056) (lf 15101255893) (lf 15101255893)) (node (lf 2007267) (lf 8781442897289941483546) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 878288798956634136) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120705081) (lf 8486529180390187106332) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 6051252709085342334988) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 140748226822176) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1335429) (lf 141304358985951) (lf 9445615761434799013924) (lf 1335429)) (node (lf 122608365592731) (lf 878304192388087836) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845889723) (lf 8412526032412612132894) (lf 16845889723) (lf 16845889723)) (node (lf 69825364418591) (lf 7231916387398939181068) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1155085) (lf 3293453) (lf 140750642741316) (lf 1155085)) (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 9150422825756193669166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497681093) (lf 8707601871202370748430) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 6641530511650192507012) (lf 3359035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15772115117) (lf 136355549569144) (lf 15772115117) (lf 15772115117)) (node (lf 14698586323) (lf 7231754255613330292744) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 3506535) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953460911) (lf 9150359765465805717532) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867253227720) (lf 107761266884616) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114357) (lf 8781641055673546145818) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 4630618117) (lf 70927023808609) (lf 129754184122416) (lf 4630618117)) (node (lf 53328528777241) (lf 963877533244899358) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 9298167906335885885470) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 8117459182130410602508) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 13892837519) (lf 3424537) (lf 8781650099156684619868) (lf 13892837519)) (node (lf 6641602578041397330052) (lf 1116999922857476160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8486511182484352008250) (lf 1646665) (lf 1646665)) (node (lf 1612345298024710182) (lf 8707745986390446866446) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 10671546515) (lf 3342661) (lf 10671546515) (lf 10671546515)) (node (lf 15906218149) (lf 8264898033328603856920) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 8707502788712033533960) (lf 14295916741) (lf 14295916741)) (node (lf 140203773485231) (lf 8781541973183208931348) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521677) (lf 3506547) (lf 51129505521677) (lf 51129505521677)) (node (lf 1387172460663054356) (lf 8412553052910864777244) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14967087323) (lf 129751499767816) (lf 14967087323) (lf 14967087323)) (node (lf 140754200461496) (lf 8117360113933724549152) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 2617319431) (lf 141304358772929) (lf 8781650074967428808752) (lf 2617319431)) (node (lf 10805813401) (lf 131954482937896) (lf 10805813401) (lf 10805813401)) (node (lf 11806492703664705568800) (lf 8264952085320225423400) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695200) (lf 130851279847436) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 96767761825932) (lf 3391779) (lf 96767761825932) (lf 96767761825932)) (node (lf 11745419427) (lf 1008922877850550356) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 9371909869724328706120) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428896601853558792) (lf 3391829) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11142328850567662002214) (lf 1080987066072563736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 52232641470535) (lf 7231817306008113594376) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124990128) (lf 87971265249306) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 990879889489084556) (lf 3359103) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515671) (lf 1080980469271134236) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 7305577262904345001996) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 108862389141536) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205143286557491204) (lf 3162371) (lf 1933420) (lf 9740205143286557491204)) (node (lf 15235063971) (lf 900827139535339566) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 9298185926231953539112) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 8117261024846317568014) (lf 6913024035) (lf 6913024035))) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318121824421) (lf 1035951072684589152) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 1117024664016584800) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399468076) (lf 6493992585651732906004) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10805780617) (lf 3211615) (lf 10805780617) (lf 10805780617)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 90169080578056) (lf 15101255881) (lf 15101255881)) (node (lf 1859795) (lf 1261594) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 878307490654584856) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526453) (lf 9150620974244193681436) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 7305631306099873546252) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 7305703376888051138596) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 155653) (lf 1153060609606910172) (lf 8781442902787499622436) (lf 155653)) (node (lf 105014166282395) (lf 1026927927625547800) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526425) (lf 9298275991627431346204) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 8781370831999322030092) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 13490004103) (lf 3514795) (lf 8191345268403510935620) (lf 13490004103)) (node (lf 55528088969251) (lf 131954482987054) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 7379508371979579588652) (lf 1728707) (lf 1728707)) (node (lf 8634112179769926238370) (lf 8191075022739054264334) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716168319113) (lf 1135030264486920288) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978770998018190) (lf 9372081019704308629600) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091597) (lf 8191093040436098662420) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 32437673631771) (lf 3440993) (lf 32437673631771) (lf 32437673631771)) (node (lf 11215908654132681343016) (lf 7379454319987958022172) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868569) (lf 96766150443016) (lf 16711868569) (lf 16711868569)) (node (lf 8121131093) (lf 8191237158922709663770) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1335443) (lf 140204578824383) (lf 120957285662756) (lf 1335443)) (node (lf 8191210140627843104918) (lf 1008913529384468508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 8486340030305348829214) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862875) (lf 107761535320076) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 11610988677) (lf 3260687) (lf 8707854103567829532742) (lf 11610988677)) (node (lf 99517413499043) (lf 1116999922454822970) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 9298194936729743179822) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 96766553096206) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230220957885309060) (lf 3522875) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 128655344107682) (lf 1144052856904466556) (lf 128655344107682) (lf 128655344107682)) (node (lf 8043744303020015894674) (lf 8781280757807751200776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1648386740300103782) (lf 130851816718356) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 981886983818403986) (lf 3244397) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953460909) (lf 7895990175650529263644) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867118911640) (lf 8191246156226359771144) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443547829) (lf 129752707727386) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 70926889394241) (lf 8707746005082144538672) (lf 10000343173)) (node (lf 10625756967207516209176) (lf 1116999920575774750) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 9298194927933650157598) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 9445624755439914237964) (lf 1843297) (lf 1843297))) (node (node (lf 11879440525) (lf 3195163) (lf 8781713149551467921500) (lf 11879440525)) (node (lf 8412526040113757855876) (lf 1008916280780783688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1477220814650114056) (lf 9298194943326812946490) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130857387704486) (lf 8707754993589701623822) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 7895918115861830975622) (lf 3490121) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 130303739076749) (lf 8412526029114077249560) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 81372987424776) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762366017710) (lf 8781641052375011262484) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 134152768102564) (lf 9371783744745506291740) (lf 134152768102564) (lf 134152768102564)) (node (lf 16846151899) (lf 78074720927756) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 120957017227296) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9597689991) (lf 141304224555201) (lf 120959433146436) (lf 9597689991)) (node (lf 123708011454621) (lf 878307491996762156) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 8265006128515753967656) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321377) (lf 6493920524759159963662) (lf 15101321377) (lf 15101321377))) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (node (lf 1384489) (lf 1117009268907638868) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 1117024662405972040) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 6493947549655459119124) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893333) (lf 3408215) (lf 10268893333) (lf 10268893333)) (node (lf 16040468655) (lf 1144046256949018648) (lf 16040468655) (lf 16040468655)) (node (lf 14430134471) (lf 87970057289736) (lf 14430134471) (lf 14430134471)) (node (lf 958563) (lf 8191093043734633545754) (lf 958563) (lf 958563))) (node (node (lf 18144022454287) (lf 3539327) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 9445399575458545303564) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 9445723845626832846880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 155655) (lf 70927023726687) (lf 1343524) (lf 155655)) (node (lf 105014166282383) (lf 1135014318682636312) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 7305649320498383061004) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 11342651529) (lf 3211529) (lf 9445723865418042146884) (lf 11342651529)) (node (lf 55528357437477) (lf 900827139937992756) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910847266882) (lf 1080987067414741036) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 55531981545509) (lf 6493992582353198022670) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 99516339626131) (lf 3522869) (lf 99516339626131) (lf 99516339626131)) (node (lf 792726454291169416) (lf 1117018065000661092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 2752608) (lf 1135043461646352504) (lf 2752608) (lf 2752608)) (node (lf 139104127590573) (lf 7231916391796985692180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590957988797898440714) (lf 3391845) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1369129474381414440) (lf 1080956280014962716) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711852233) (lf 108860778528776) (lf 16711852233) (lf 16711852233)) (node (lf 8389566517) (lf 8117459189826991996954) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1089541) (lf 1153061709118423230) (lf 122056797306916) (lf 1089541)) (node (lf 1318945) (lf 1135014318951071772) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 8412580075608140677150) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 130851279847436) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1171471) (lf 3391763) (lf 9445732873716808532038) (lf 1171471)) (node (lf 125905692598437) (lf 954870336271843392) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 9371846808334429126708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1062975421309026468) (lf 108861181181966) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5838675991) (lf 3440961) (lf 5838675991) (lf 5838675991)) (node (lf 59926672416805) (lf 6862900447727854010392) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 6051171642093026263048) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735787) (lf 107762072190996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18143888236557) (lf 3211631) (lf 18143888236557) (lf 18143888236557)) (node (lf 132504104607913) (lf 9297942725255005323292) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255152219) (lf 8707854069482969071624) (lf 8255152219) (lf 8255152219)) (node (lf 206716776947828) (lf 90170691190816) (lf 206716776947828) (lf 206716776947828)))) (node (node (node (lf 11074117765) (lf 141304359002361) (lf 108863462883376) (lf 11074117765)) (node (lf 123705863954589) (lf 878300894658461736) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 1080958479843557416) (lf 1581121) (lf 1581121)) (node (lf 8657838175) (lf 8781641047976964751372) (lf 8657838175) (lf 8657838175))) (node (node (lf 10805682313) (lf 3490077) (lf 140752387571806) (lf 10805682313)) (node (lf 6912548903) (lf 131954818703432) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 8707854072781503954958) (lf 1925227) (lf 1925227))) (node (node (lf 18143619768329) (lf 3178833) (lf 18143619768329) (lf 18143619768329)) (node (lf 61026184060967) (lf 8412553050711841521688) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416725) (lf 8191020976244990836744) (lf 16443416725) (lf 16443416725)) (node (lf 9372022478413690945710) (lf 8781650059574266019860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572230797) (lf 3539321) (lf 121506572230797) (lf 121506572230797)) (node (lf 516153) (lf 8265042150715703230492) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 78074720927756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 130852622024736) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10134610055) (lf 141303419248833) (lf 120959567364166) (lf 10134610055)) (node (lf 15101075617) (lf 963877534184423468) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 8486511172588747358248) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474209) (lf 8117234003248553295886) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 14161191059) (lf 3457321) (lf 14161191059) (lf 14161191059)) (node (lf 31339370061861) (lf 1026938375871692886) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906480325) (lf 1080987070099095636) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 84672327663636) (lf 1941613) (lf 1941613))) (node (node (lf 88520954912905) (lf 3539287) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040452263) (lf 7379409283991684235292) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 8707583853505326350344) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 7231916395095520575514) (lf 811091) (lf 811091))) (node (node (lf 34636831121423) (lf 109964249595915) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 9150593952646429409308) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766869) (lf 8117261023746805940236) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020088513050675347548) (lf 9445732852826087604256) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093889002893577404478) (lf 8117450188125295378468) (lf 77978150488493595035746308)) (node (lf 122606218076311) (lf 878296495806578716) (lf 122606218076311) (lf 122606218076311)) (node (lf 1414197357364863002) (lf 9150368773764572102686) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 69825364451415) (lf 8707601870102859120652) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 106507) (lf 3195149) (lf 9445732872617296904260) (lf 106507)) (node (lf 88253503491431971867082756) (lf 131954483036212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 1144046258291195948) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 64328208785445) (lf 8117306060842591354894) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 99516071190661) (lf 3473719) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745468579) (lf 1117019164512288870) (lf 11745468579) (lf 11745468579)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 9298240007368015970476) (lf 96766955749396) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120407060603027) (lf 3408231) (lf 120407060603027) (lf 120407060603027)) (node (lf 106114751783081) (lf 7822194192156302082076) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 7305793433487435923464) (lf 15101141145) (lf 15101141145)) (node (lf 16980582645) (lf 8781541976481743814682) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630585349) (lf 70927023841401) (lf 8781713118765142343716) (lf 4630585349)) (node (lf 53328528793625) (lf 878307491057238046) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 8412724190796216795166) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 107761535320076) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10671480967) (lf 3326229) (lf 8781713137456840015942) (lf 10671480967)) (node (lf 125906229502117) (lf 1035935129564659776) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1144046258828066868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8117450176030667472910) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 3195205) (lf 10671562903) (lf 10671562903)) (node (lf 11879686285) (lf 9297870665461944008728) (lf 11879686285) (lf 11879686285)) (node (lf 12544308434414017740820) (lf 8117206978352254140424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203907735727) (lf 8117459186528457113620) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237069837) (lf 3359091) (lf 51129237069837) (lf 51129237069837)) (node (lf 1482805) (lf 8486313007608072929308) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 8707863076682223829000) (lf 6376087579) (lf 6376087579)) (node (lf 17249018101) (lf 8707601881097975398432) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13221798021) (lf 141304358969537) (lf 8707854091473201627184) (lf 13221798021)) (node (lf 12953329823) (lf 963877533915988008) (lf 12953329823) (lf 12953329823)) (node (lf 70922862469153) (lf 9150368779262130241576) (lf 70922862469153) (lf 70922862469153)) (node (lf 6510321697) (lf 8781650055176219508748) (lf 6510321697) (lf 6510321697))) (node (node (lf 792721504878035080) (lf 3211553) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 11745435815) (lf 1144024264971190339) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 1135039060378615872) (lf 1695949) (lf 1695949)) (node (lf 7449960547) (lf 8781650056275731136526) (lf 7449960547) (lf 7449960547))) (node (node (lf 84626873552489231146975240) (lf 3293521) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 61026049777679) (lf 7896161310237346398232) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 6051225685288554807304) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 8781713109969049321492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506572181645) (lf 3391869) (lf 121506572181645) (lf 121506572181645)) (node (lf 1396149973103722518) (lf 9371846795140289593372) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718605909) (lf 5903624713299868942348) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 8781532972581023940640) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 9482770506746634698944) (lf 129757136912476) (lf 13356032135)) (node (lf 1306097770557636643) (lf 1135014320024813612) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 1153027620231053472) (lf 9371954888128416448552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181475939) (lf 6051225688587089690638) (lf 7181475939) (lf 7181475939))) (node (node (lf 945840594210685075) (lf 3440943) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 10920724719606218145828) (lf 1135024766928781398) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906480269) (lf 1080989269927690336) (lf 15906480269) (lf 15906480269)) (node (lf 1639370194860933164) (lf 87970862596116) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10268876937) (lf 3277149) (lf 10268876937) (lf 10268876937)) (node (lf 131403384938639) (lf 8412426952121298173980) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150857) (lf 7231862342004387381256) (lf 14430150857) (lf 14430150857)) (node (lf 2007251) (lf 107762474844186) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870927) (lf 878294296514854936) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825541145) (lf 1080989265364287516) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 6493974566855176880140) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 8781713116566119088160) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 8117459195324550135844) (lf 1597573)) (node (lf 122606218043535) (lf 878307490923020316) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845856923) (lf 8486313008707584557086) (lf 16845856923) (lf 16845856923)) (node (lf 12913288357932669026390) (lf 7305703363693911605260) (lf 12913288357932669026390) (lf 12913288357932669026390))) (node (node (lf 1206980094170578948) (lf 3326221) (lf 8781713136357328388164) (lf 1206980094170578948)) (node (lf 88255274414894044227608580) (lf 878307492936286266) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 9371846805035894243374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497681061) (lf 8781388847497343172622) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7822122132367603810436) (lf 3391803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550791331) (lf 138554572824700) (lf 12550791331) (lf 12550791331)) (node (lf 14295916691) (lf 7305541231908302716936) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324327) (lf 108861583835156) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120409073868947) (lf 3539303) (lf 120409073868947) (lf 120409073868947)) (node (lf 132504104607919) (lf 9297933718055750565916) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008923978503880856) (lf 8707745983091911983112) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549861) (lf 9445723842328297963546) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 70927023808577) (lf 7305793455477668479024) (lf 2483200005)) (node (lf 53330676293661) (lf 1008913529518686238) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 8486529181489698734110) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194654) (lf 8191246158425383026700) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 13892968591) (lf 3473689) (lf 9445732885811436437596) (lf 13892968591)) (node (lf 8412526040113757855906) (lf 1135014321366990912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528773) (lf 1080987068354265146) (lf 4899528773) (lf 4899528773)) (node (lf 1612349146650951718) (lf 8781532962685419290638) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 14429642899) (lf 3162439) (lf 14429642899) (lf 14429642899)) (node (lf 15906218125) (lf 8486258962213521129496) (lf 15906218125) (lf 15906218125)) (node (lf 14295916693) (lf 8781289765007005958152) (lf 14295916693) (lf 14295916693)) (node (lf 140203773452495) (lf 9445624759837960749076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 51129237020685) (lf 3539315) (lf 51129237020685) (lf 51129237020685)) (node (lf 11363716797751741415444) (lf 8486340029205837201436) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832853203) (lf 130851011411976) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 8191147090228696973344) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 141304224751857) (lf 129754184122416) (lf 4764803079)) (node (lf 106113677893785) (lf 1116999921246863400) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705503264) (lf 8486313014205142695976) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15101321437) (lf 140746884644876) (lf 15101321437) (lf 15101321437))) (node (node (lf 96767761825928) (lf 3457315) (lf 96767761825928) (lf 96767761825928)) (node (lf 15503515811) (lf 1026937276360065108) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 1080987069293789256) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 140747018862606) (lf 15906726115) (lf 15906726115))) (node (node (lf 10330428900450345598984) (lf 3473749) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91277957943850287122137102) (lf 8486529178191163850776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540282755446358038) (lf 7305604282303086018568) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1153054011731837104) (lf 6493992588950267789338) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 990878240020267148) (lf 3383707) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564839) (lf 9150539909450900865052) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 8117234002149041668108) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 8191345248612301635616) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205152082650513412) (lf 3195139) (lf 1949806) (lf 9740205152082650513412)) (node (lf 1368227) (lf 954870335063883822) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9150620980841263448104) (lf 565315) (lf 565315)) (node (lf 15504023779) (lf 84671925010446) (lf 15504023779) (lf 15504023779))) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (node (lf 92919941079177) (lf 131956428505099) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 1135039062526099552) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091627) (lf 90169885884436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12416458905) (lf 3277151) (lf 12416458905) (lf 12416458905)) (node (lf 26941189365801) (lf 9371657643955939688476) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 8781388844198808289288) (lf 16711950551) (lf 16711950551)) (node (lf 137455329886418) (lf 129752707727386) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 86441664369572614550798358) (lf 900827138058944536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 9298194926834138529820) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 8117288045344570212364) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527069) (lf 8117360116132747804708) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703836) (lf 107763145932836) (lf 286725)) (node (lf 122606352326811) (lf 1035935126880305176) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 6493992581253686394892) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110511187370119) (lf 3547567) (lf 120959433146436) (lf 110511187370119)) (node (lf 55528357404707) (lf 1116999921649516590) (lf 55528357404707) (lf 55528357404707)) (node (lf 1859779) (lf 8265006130714777223212) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 87970459942926) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3391797) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716705222793) (lf 1144037463741677664) (lf 101716705222793) (lf 101716705222793)) (node (lf 22549364808) (lf 9150621013826612281444) (lf 22549364808) (lf 22549364808)) (node (lf 139104396091565) (lf 8707601874500905631764) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85231410240267290920763402) (lf 3490145) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1369121227842879528) (lf 7822176177757792567324) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101239497) (lf 8707655911099364409352) (lf 15101239497) (lf 15101239497)) (node (lf 8121131061) (lf 107762474844186) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597587) (lf 140203773386943) (lf 8707854084876131860516) (lf 1597587)) (node (lf 8191210140627843104910) (lf 1026927927893983260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 9150422816960100646942) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862871) (lf 108861046964236) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11611119757) (lf 3293455) (lf 8781641079862801956934) (lf 11611119757)) (node (lf 125906229436579) (lf 1135014320964337722) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504451858498) (lf 8412553066105004310580) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 134705543946405) (lf 8707655914397899292686) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 128655344124066) (lf 6198808653873847435288) (lf 128655344124066) (lf 128655344124066)) (node (lf 1744981) (lf 5460875831733246869512) (lf 1744981) (lf 1744981)) (node (lf 1648378493627318318) (lf 7305793440084505690132) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 132504104607917) (lf 8264925057125391384604) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 130852219371546) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 70926620958785) (lf 8781532981377116962864) (lf 11074084997)) (node (lf 88521357631641) (lf 1135014319085289502) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 1144046257351671838) (lf 17114325167) (lf 17114325167)) (node (lf 6510338141) (lf 8191345237617185357836) (lf 6510338141) (lf 6510338141))) (node (node (lf 10805698697) (lf 3244315) (lf 9445804943405474496604) (lf 10805698697)) (node (lf 1368103) (lf 1026930679290298440) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1080973874617188416) (lf 13490512069) (lf 13490512069)) (node (lf 127008761233574) (lf 8781541969884674048014) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 1062946280693858444) (lf 8486313005409049673752) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832803989) (lf 7231790284410349322248) (lf 14832803989) (lf 14832803989)) (node (lf 8855513644349823500462) (lf 9445723839029763080212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682651) (lf 3449251) (lf 121506840682651) (lf 121506840682651)) (node (lf 134152768102548) (lf 1080969474154692636) (lf 134152768102548) (lf 134152768102548)) (node (lf 14967070875) (lf 7231763265011608305676) (lf 14967070875) (lf 14967070875)) (node (lf 8523833451) (lf 122056528871456) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10134560903) (lf 141303956250849) (lf 1605700) (lf 10134560903)) (node (lf 12953329817) (lf 900814488306286603) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744801) (lf 1080969474959999016) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 81373390077966) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10109185061857406386195) (lf 3375401) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 26940786663461) (lf 1135023667417153620) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925339) (lf 1135039060915486792) (lf 1925339) (lf 1925339)) (node (lf 1958123) (lf 84672327663636) (lf 1958123) (lf 1958123))) (node (node (lf 88520954929289) (lf 3424599) (lf 88520954929289) (lf 88520954929289)) (node (lf 131404458762415) (lf 6198817663272125448220) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038151) (lf 7231844327605877866504) (lf 14967038151) (lf 14967038151)) (node (lf 958547) (lf 8707601877799440515098) (lf 958547) (lf 958547))) (node (node (lf 52229017165851) (lf 3277185) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543157) (lf 8412724189696705167388) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 5903651734897633214476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619436) (lf 122056528871456) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 286727) (lf 70927023726655) (lf 129753378816036) (lf 286727)) (node (lf 122606352326799) (lf 1144021517937393688) (lf 122606352326799) (lf 122606352326799)) (node (lf 9150449853405299277976) (lf 8486258965512056012830) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 8117306059743079727116) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13490135177) (lf 3227913) (lf 122058944790596) (lf 13490135177)) (node (lf 55528894308389) (lf 954870335466537012) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 1080989266438029356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 64328745918533) (lf 90169483231246) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 117108525670547) (lf 3359031) (lf 117108525670547) (lf 117108525670547)) (node (lf 828755251310133384) (lf 1135032463510175844) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 22549364808) (lf 1144050660901109880) (lf 22549364808) (lf 22549364808)) (node (lf 9298240007368016167116) (lf 7305703368091958116372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957989897410068490) (lf 3457381) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751783085) (lf 9150341751067296202780) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295834777) (lf 120955406614536) (lf 14295834777) (lf 14295834777)) (node (lf 7852564565) (lf 8191246166121964421146) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 872488965) (lf 1153061708313116862) (lf 8707863092075386617892) (lf 872488965)) (node (lf 18144022470681) (lf 1144021518205829148) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 1080969474288910366) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 7305793435686459179020) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1215988393071165446) (lf 3178773) (lf 129755660517446) (lf 1215988393071165446)) (node (lf 125906229469349) (lf 963877535526600768) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 1080981570393391156) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099004218327990436) (lf 120955809267726) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5838659603) (lf 3522881) (lf 5838659603) (lf 5838659603)) (node (lf 59926672416781) (lf 8264852997332330070040) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509879364) (lf 6493893499862860808200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203907735783) (lf 8707745989688981749780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129505521691) (lf 3285391) (lf 51129505521691) (lf 51129505521691)) (node (lf 16174686377) (lf 9371729701549977747484) (lf 16174686377) (lf 16174686377)) (node (lf 6241869851) (lf 8781641045777941495816) (lf 6241869851) (lf 6241869851)) (node (lf 1693423836756607032) (lf 8117306070738196004896) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 13221601413) (lf 141304359002353) (lf 8781541988576371720240) (lf 13221601413)) (node (lf 10805829785) (lf 878307491728326696) (lf 10805829785) (lf 10805829785)) (node (lf 70922862583857) (lf 6641611585233067819048) (lf 70922862583857) (lf 70922862583857)) (node (lf 6510338081) (lf 9445723834631716569100) (lf 6510338081) (lf 6510338081))) (node (node (lf 11879424137) (lf 3440927) (lf 8781713150650979549278) (lf 11879424137)) (node (lf 6912532515) (lf 1117002671837872200) (lf 6912532515) (lf 6912532515)) (node (lf 110514207752328) (lf 9298167925027583557696) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449976939) (lf 8781641049076476379150) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143619751945) (lf 3211601) (lf 18143619751945) (lf 18143619751945)) (node (lf 34637904994319) (lf 8486340027006813945880) (lf 34637904994319) (lf 34637904994319)) (node (lf 134705007206597) (lf 81372987424776) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 129752305074196) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521223348365) (lf 3187075) (lf 88521223348365) (lf 88521223348365)) (node (lf 466967) (lf 1080973872201269276) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 8707502790911056789516) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 8117450185926272122912) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208351879) (lf 9482770506747171700960) (lf 1622086) (lf 11208351879)) (node (lf 8265006124671624773784) (lf 1026927928967725100) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194036617376) (lf 1080987067146305576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17248821409) (lf 81373390077966) (lf 17248821409) (lf 17248821409))) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (node (lf 26940786647049) (lf 1035945575126450262) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758931085) (lf 1144046260975550548) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478765) (lf 6493974571253223391252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 101715631349909) (lf 3490139) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 122609976533143) (lf 8781370829800298774536) (lf 122609976533143) (lf 122609976533143)) (node (lf 1666398940121808978) (lf 8117360110635189665818) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 52229017165839) (lf 138551552344075) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 9298167905236374257692) (lf 4362543145) (lf 4362543145)) (node (lf 121510733455517) (lf 8191048000041778364428) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025498824900700) (lf 129753110380576) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 1106053) (lf 14093889002893577273406) (lf 8191237164420267802660) (lf 1106053)) (node (lf 105014032031887) (lf 878297595318222876) (lf 105014032031887) (lf 105014032031887)) (node (lf 1414197357364863002) (lf 6862999530218191224862) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 52232909938719) (lf 8781388846397831544844) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 122891) (lf 3244301) (lf 129755526299716) (lf 122891)) (node (lf 88255274414894044227608610) (lf 1116999922052169780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 8486313017503677579310) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604257418382426148) (lf 8191093037137563779086) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 117110136316053) (lf 3506487) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550791341) (lf 1135033563021803622) (lf 12550791341) (lf 12550791341)) (node (lf 6107586579) (lf 5682227753418909384712) (lf 6107586579) (lf 6107586579)) (node (lf 9298226494919463764140) (lf 8707655917696434176020) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073885339) (lf 3424615) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879702697) (lf 8264916049926136627228) (lf 11879702697) (lf 11879702697)) (node (lf 16711950489) (lf 8117450172732132589576) (lf 16711950489) (lf 16711950489)) (node (lf 16712114405) (lf 120956614574106) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1409392645) (lf 70927023841377) (lf 107763951239216) (lf 1409392645)) (node (lf 53330676293663) (lf 900827138461597726) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 8486511167091189219358) (lf 12953575611) (lf 12953575611)) (node (lf 140202699514015) (lf 8781532961585907662860) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 11745222791) (lf 3375385) (lf 122060555403356) (lf 11745222791)) (node (lf 125905692565637) (lf 131954280783936) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 1080973874214535226) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 8191237152325639897102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10268893319) (lf 3227973) (lf 10268893319) (lf 10268893319)) (node (lf 15906250925) (lf 6641584554839210524696) (lf 15906250925) (lf 15906250925)) (node (lf 12544308438262509764628) (lf 8190993954647226564616) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507191861423) (lf 108861583835156) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 18143888187405) (lf 3391859) (lf 18143888187405) (lf 18143888187405)) (node (lf 31339638464533) (lf 7822257242551085383708) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586587) (lf 8781650052977196253192) (lf 6107586587) (lf 6107586587)) (node (lf 16712114361) (lf 8781388857392947822624) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1105927) (lf 141304358904033) (lf 8781641067768174051376) (lf 1105927)) (node (lf 15100813471) (lf 1008913530189774888) (lf 15100813471) (lf 15100813471)) (node (lf 11806208975238511067168) (lf 6862999535715749363752) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 70925010313249) (lf 9445732841830971326476) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 87970460827784) (lf 3277089) (lf 87970460827784) (lf 87970460827784)) (node (lf 11342766215) (lf 1144024269602144328) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 1144046259633373248) (lf 1679555) (lf 1679555)) (node (lf 8255299691) (lf 9445732842930482954254) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330320810210796666888) (lf 3342673) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 61027123585039) (lf 8265105198911463276568) (lf 61027123585039) (lf 61027123585039)) (node (lf 9003002017000365523092) (lf 6493947543058389352456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663541484) (lf 87971265249306) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720662262378037388) (lf 3416479) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564857) (lf 8265096193911231774748) (lf 1564857) (lf 1564857)) (node (lf 51133398294557) (lf 81373255860236) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114816747) (lf 8117459193125526880288) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 9482770504547611443392) (lf 130856648556636) (lf 1122313)) (node (lf 11208532131) (lf 1144021519279570988) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 8486529186987256873000) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806307) (lf 84671925010446) (lf 6778806307) (lf 6778806307))) (node (node (lf 1220629) (lf 3457327) (lf 1220629) (lf 1220629)) (node (lf 10920724715757726105608) (lf 1144031966183538774) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1062970472097415308) (lf 1080990369439334496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1639378441399517228) (lf 8707583860102396117012) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 12416393365) (lf 3342685) (lf 12416393365) (lf 12416393365)) (node (lf 131404458745999) (lf 1080950782456741916) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868629) (lf 8117306057544056471560) (lf 16711868629) (lf 16711868629)) (node (lf 2056419) (lf 108861986488346) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 878300893584719896) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 9150611967044938924060) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218701) (lf 87970325725196) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719085) (lf 96768029491236) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 108862657576996) (lf 1204359)) (node (lf 122608365592719) (lf 900827138327379996) (lf 122608365592719) (lf 122608365592719)) (node (lf 137451705688218) (lf 9150395795362336374814) (lf 137451705688218) (lf 137451705688218)) (node (lf 12913153249393756520478) (lf 8117360102938608271372) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1206988890263601156) (lf 3162383) (lf 9445804930211334963268) (lf 1206988890263601156)) (node (lf 95119098552483) (lf 900827140340645946) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670170696942895236) (lf 1080987067548958766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 7231916388498450808846) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7822230220957885309074) (lf 3440955) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 102266259734690) (lf 139654084452478) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698602707) (lf 8117197971152999383048) (lf 14698602707) (lf 14698602707)) (node (lf 61030076833839) (lf 120956211920916) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16174686383) (lf 9371720694350722990108) (lf 16174686383) (lf 16174686383)) (node (lf 1117015867253227672) (lf 8781532959386884407304) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549845) (lf 122056126218266) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630683653) (lf 70927023611969) (lf 8117450194722365145136) (lf 4630683653)) (node (lf 53330676293657) (lf 1026927928028200990) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 1080989265498505246) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 108861046964236) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 927837191354310790) (lf 3490073) (lf 129757136912476) (lf 927837191354310790)) (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 8486529196882861523002) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 8117459183229922230286) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671546503) (lf 3211591) (lf 10671546503) (lf 10671546503)) (node (lf 97318390243469) (lf 9150341748868272947224) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 5682263782215928414216) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 8191345242015231868948) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164982626875818004) (lf 3252619) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 101716973625493) (lf 1080966175619760156) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 140746616209416) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 96767761055776) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1543626759) (lf 141304224751809) (lf 130853695766576) (lf 1543626759)) (node (lf 123705863938201) (lf 1135014319756378152) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 9150395800859894513704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490653) (lf 9445804899425009385484) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 96767761809544) (lf 3522851) (lf 96767761809544) (lf 96767761809544)) (node (lf 11745419399) (lf 1035944475614822484) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 9371954905720602493000) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 8781713106670514438158) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345582600) (lf 3490133) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702695) (lf 9150620972045170425880) (lf 11879702695) (lf 11879702695)) (node (lf 1540278906820018198) (lf 8117261021547782684680) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 140753663541424) (lf 90170288537626) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 990879889489035404) (lf 3408255) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564823) (lf 9298113862040845713436) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 8191020978444014092300) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 120957017227296) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9740205152083657170950) (lf 3227907) (lf 2097280) (lf 9740205152083657170950)) (node (lf 1859747) (lf 963877534318641198) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 1117024660258488360) (lf 581699) (lf 581699)) (node (lf 15772459235) (lf 6051252710184853962766) (lf 15772459235) (lf 15772459235))) (node (node (lf 46731190542357) (lf 3260721) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318121824393) (lf 131956428505155) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 1144046261780856928) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639781) (lf 7231862348601457147924) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12416393353) (lf 3318163) (lf 12416393353) (lf 12416393353)) (node (lf 35737416622125) (lf 6420223628153316507676) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 7231916385199915925512) (lf 15101255833) (lf 15101255833)) (node (lf 2007157) (lf 130852219371546) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550765582) (lf 954870333587488792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622745) (lf 1117024659453181980) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8191075021639542636556) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872513900345131228) (lf 8191147092427720228900) (lf 9445872513900345131228) (lf 9445872513900345131228)))))))
set_option maxRecDepth 524288 in
private def p43438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199e3339252a54f1dcc3bb8806a54b20743a452a39422095450e52a185de407a94fc04d25114a76274929b890e1df294cc6e7252f0ce48a3529584f20c7a949c27905754a46202846ea51f100c238528d877e048293ec04d04f249f244ec92711394a2e2a185fea5130ce405548d7935e235a943c41124b31b9c1939259064525ce4e88972a50b1b9c3a452838a8e17fa940c6e7064e00a4274527f8dce13a293ec339057549ee331863ea4f302fc93bc06501bd197e2dd881d0cbe18fa93ac3730dce451a939c0eb101149c6208926f8dce0c9a936c0eb24d7171c0d05269805e027a933c90112a9499610f8447017d498e13c802aa4c30c14049525f805e01f292ec25b0b49496e0d6922501c6478a464c9af1191496613c8346a4af1d4c3a4525584f20c9a929c81d0c7d49460248092a49f01ac26484b4925324a422d524d8f72168a925c279057d492691e809ea48f05c4922c54b0239490e0b8854b01d64906029811ca47f119c23583e2a47b238c37b523b86e21d2291cd22321cd48de2268872a46b11043ef5233828e08fc04982e5071948c63f086f6a45f21e439a8872920325fc480522d92ae14228efc03b23bd48ae00c922989ea02aa913c05309d6154424d511d89e24472912c095006e06dc04e5223841208341f15221859a0aaa90fc6550a1d487601b80a311c61bd24d3c97f134d486e27780aa8c83015424f463d8c82137c31e521989c2139c31d52178e661cb42745171888645c290ac7d51001484e02484cd093d48462058310a41f0444906c3ff078d482e03d889f913e273c4454df59bea06d47dd520987b60f5c11552078cc2180a4a5c94b09a5481649a894ea40700ec900c09f23ff14248fec89d124e255a8d5c43d08e1223e4df888e93b746ac4ed51fb914247e64e889a2a2e745cc1dd51f7887a216423b51f583763dba8f9c185082947c61ed83d7044124a649491ef93ba276a8f6c40b0f7547ae2da81f7031147a61328474a3cf098423a51e5a3ba027a49ac9d11269478e0c491e1a1ea224a8efc09d091e477644e89271275476e1f08220a3b325044df88a2a3af25e44e7894c925f24bc49889d8a3ab04041dd491b93ba246a8e9c3af01b5474682684bd2085473e16c86c6a39b04c4288855ea397089c1dd51c981fa471e8be83ba921b10b40c283f9025624328e2c5670c75470e0bd826ea38314e43be518d87da46328dfc171023546f62059164a377111c3a351918f3a46428dcc403087a0eb423851b78f0a43ac898c7b112c746ac4b1510185ea0f5488088e6921b07f41ea9131119d221e443890ca36b1f3c41451b393ae256a6fdcdfb097a37e28d8d19b02b546be1fd91ad8f420f1a487c3d50f62243c8d5c9dd1381220e441891d082546661fb919891db26cc47651a987f611c28d3c7071009469608191a38bb6061477551a1925a27164e389c4a33f1e74401519d82ba466e44289caa3330be48cbc7b1232b23b44d989c8a3270fec1e351918e0220028c7c3f70f0e0a2c8c6c7b10772089e48389c28447088c1ef8226a3170ea43b04de78366379a46ac241112a274446a51899dce06d478f51878f42200a8aec7a122b94616443892ea2cf459c0ae48bb938e22ea8c1c969133326cc4cc51818f2e45d41ec87baa2ff1e6c20087baa2fb45dc0ac517b93ae22e24dac8b702b1222644489b50edd45e68a688b6a2ef241c45c51758cfa1b1a8b9c92b120f275c48351718fb620b28b7c889121e0f52475c92d138e23aa4c9c9dd132545b603c8d4ea2d705648b4c3d5220222da8b3c8bb138e24b28b2c7950f753b860dd8ee0a2c71f3c3be51619252115a8afc17b012545763e78802917f06d40d68ef2910b221445f515b8fb61df28acc1750125455e21591558f8a104a8a9c99313ba22da8a8c28d05e9453e4c989dd11cd45364ee8962a2971f3c41551498dc2451e13c8320901317040d0480590121dc44024c5987e60fb462c51458eee1aaa359c79f100d1ab616e86830d8911e635687730d6511d623c83d708e9450e6698d0d1072343a8a0c207227f03ac0d0513d8f461aa289dc43d105911a6234846507c544e62b384b2934b269449bc9bf126d44de2018311226b0f7423850e3809e438a899c35d07aa23d4898c9c7122512d624184b491ef26cc47b431385b21b22186c30d07b20c4a897c2e1225b19f4362512b80720cac04f9129870e22544e888fca24f0d943a34881813e225c44089370921449644c9123935e25d2890c47d0d260104248511f8a361df288ec6e109d1446e36d84e8a23309fc3be5117867a1c4a472c97f11c944562e1877ca2270d4c8845111867a1c52887c5c709d10a6601c8299013f025404f510d80820bbc25f910b80ba01f2884c0970161441e2ae876f12ca44164eb89b6927b273c49e510387aa2414880c9dd121d43fe0a78240a1fb018c05850fb912643e64e7889ea1ef059c1f150f5939e230a879c8c513a22282471c9a712fe226a14cc299112e26fc47150f1879e0f4422d50ef8bb21e2c3f449879312261a876c423082543ae288855ca1d3110c3ed841ea1cf140c05f50e585460ac401550e389de1272870c2e10d95437e16c86c4a1bb15c409c85a4a1b70f9c14983b8a1b3108c2128c9aa1af01cc25c50d587ce1162155c6730d710a7e14f82ab00552d261f383f11691) (q (ReplayFast.packedGroup 6 0x4dfe19a9308a21f13fc887537d8a96126a9bdc49b26f31e8c3555377899a126a9bac7e30ded4aae2bc84b2918f159c258487f81c616bc04b887f0692442445088c5002a4c8c13892aa90ff0c841918271082221fc463818ca6e74d242485371910a05729b7c05922254db64c68994a6d7070c89f53698cca18ea9b3c74d0c7a1ad42ac84aca6cb13f40388349017d4d8e13b802a924b24944f2536180a612829afc1c323194d7600d8320a6b71a7c353877ca6b3171c333535783f224629aac52d09294ca63cb867d0d55004e87a85af0312004c48853238b5e038c0c6530f8d6a202c39252eda61e43f295fc02f0139496e27580530aa2128290ec5b5136d47ae02c80ae82df0cbc934416182c205bc1f151e389f612ca144c28910f5477e02c9108925f24bc3f451c589fa01c405f518d81d6047289cc5bd0b7e1a7c3be50d5813e27a6000910893cf0d4c87e49dd83ee267c4ebc00d015d0c1e36783530e510bfe17f830707c5271e27c89c693ab13ac9a949d180d6120c93149cf8a064b324e3c5bb238926fe0179322937b02548ef49bb8132496a4dcc0952439220601d8880936f00dc8f1490d845e24324d9c787231926be23e93289357140c976466789fe199a4cfc09923d522fe0d888be931313e489c448f88fa123a249c47d0925125623e8494891b11f4246449188fa1242256c47f0959063e04c818e830f02640c3418d813206320c5c0990315129e23f84a6895711fc255418981320622059c097016502be04b80ae895311fc25449318846435204ec0950139028604a80a08147025405149278a064afa32fc4ff0cbd22b649888ac924b24c449248f9926223e2478c93111e1230649888c091bb271c46e48cb924e232a45ac927116922a649388a889a72744269401593a20052470c9d111c116e64c485b892d726244b5495f9312257a4a2c989128923364c488cc84eb26cc13a498f9366263a4c6c9d7136d22ae4eb88aa90fb275c43e497f93ae27524bcc9d7131924764eb891c81cf2774073496f92fe27a24a4c9af13cd21fe4df887e928326fc4a04911939e244243dc9cf10f5251e4e789aa922f273c4bc476f937a1dba48ac9bb0edd244e4dc876e8db3267c36c45b992de16e2269c94909a524464a384d287ab245c1ea48df922a0f5246ec91307a9236e48883d484eb237413a48ad91be09d2455c8db04e9039e45580e690fb22b4073401590fa005243fc87f002921ee43d8014a1fb025c87e535380921272909c481242519062408640a37321648dc4c5987ee316225cc483097112c624184b0a1af120c86b4b4987e62d22292c4850a49126e240849aa1b71e4486d44b7890612da259c48309651a1624386848933120424c44a18902128224fc481093d1276240849ca68312049a052278902489a9a8c85d2379452619d9148a1c71204871534f8a4e17fa4bec9af12f9478e04a81b101c6478c051534d804a0c640d2534b8666451a9a4c93511194d1e19982bea68b0aec3d29192a687170499f534180aa13ac2a786a709414cfe335928aa67b13ec27453038b7e4c0a99dc483098e489a931c04724c54a2e275928aa67313e48e2533789aa137c2ff49b192fe26c299ac33305794cce27593318902150c250532f901a1ca2996c04909d612042a184cd09354cae02882be8163018c04b847f111a228449f807b00fa02bc05884a9025a10c41659322a65300ec198869311014c9e3ea8324a64b019c992531d812a4c72992c06907c54c8e92f807b07ea440247ac3d51226271c47a835aa64313fc2dd86610c75453e8a782f4a63f269437a5317897a00ec98b850aa63b00bc98e4891924e224298ed31726294c6e0e38808a63300dc01c8efca62f253c44a809ca62b130428553138c9a41e2988c64d0a194c3e1a48320a61b1e74400530b890213ac2a1805509354c2637383650641441602e925e858b0f543b7910512210af6162801b05794c1e1fd840502354c1610983e2a60716f43be5301a1d24afa48cc3d512622462462c9d111894bfe19c9274a5fb009409052538dd2494a7abcf571bee37a40d78e289eaf3d5c0d681bb1ef13d5e7e281b51ead4bee446889593a2225297cc48509d14bde240805509394bd622a907e92eb2ac455f883b157524e64ba89af12714bce3ec882ca5e33d3c2969096a5df0dbc1f152ed903e0ddc3a452e588764b9411452eb8882107a974c37321cd1b963bb86e50d8e1d32973c6570bc94b961ed846ea5c71bac3be52e186724b7e13c8324932f271c4cb52dd8dce0c8a481c92712054b6e2028470a5b314643be52838cba4a0a96bc7b910e54b561a3837325a71b9c92a49b7936e1dba968c04b039203ac09152cf80420afa966c3730dce4ae2965c86d173123464c488d0a4db25cc4a749a3843249b2458c9a313a2253a040c9d1116101fe040800100fd4b26224882c916726fc45948c39186273c4994967938e259a963c27905814b1624386e909d14b0e37586e90ef94b0646189cf11a54afe1b99284a4f7207493d52078b76481a46cc92711b14af627492bb8dca1b8c3be52b9864e008405f52b787f611ba95ac4810092133424e52b3877e0f8a8bdc38904860d240f080be92b745ec4ad52b1840e49aa957c5c50dca13a2950d2a11b4d4ab60a3811ca557104419252a98b8e068a929c27f064d) (ReplayFast.packedGroup 6 0x222a8a0c1c3228154be1388014a8471c6438987d1284554b63fd866d0c06139c387454f8bfa14fe36f86dd0a9e14fc3be552b805e00c46eb552983aa072483995251ef5549e9c5894caa4b19540f2951f0a11548e4548956aa4324444a6551f929a43e48f5551d9122255aa8dc01510fb21f446d5519903a18f2a8bc5252975545602e93e5805e4f92a89c7fb0bf95446a098712aa1f25044a8550da3fa0272a85d26d0bd15426280863aaa0f255428548e3805e1bd4471809eaa0b47f404f55038b5e134aa80c031111e514aa7fc037013d53f61c380b329f743e447d526182e6498295ec483257953e600f8092a9ef171c11454f58db61d22a6dc7a529b553ce2ca928a853f0c1417e829f29e303a41f154ef82ee0472a76c7e10e2d53ae3ea841ea9d300ac08682c2a7574eac24854e7926a1242a72c67d0ef952ce2e294b2a9c717142e194baa9c301043498494a9bf018c05752ad8ad612ca883c035091e4ab403d45ad8b5a16ac01a84bf095201ec0969106a55b149c95654dd8c8a1692883c48f092212a4255852b0ce6441a941c5bb03aa4a0aa6dc2b5078952ae2a594aaa9b3187c2ac84b2a57b13ec95e54d786a602caa6ac06b0906132c4c454d387da1eba0bfc17f25dd534634084b8a99b533408254cf8c0617fc3cf87d10ef95336006807aa997038ca4444438fb6110c415534980b200fca299349279d532622081a4a79f00fc9e754c7922e187aa62c97f0fcd530e0f08240a9831bac9d854bf83de192ca3854bd8b961724a5dc69b0d421df2a5cc97321ed52de87b9465296b22a44bb54b38dd613a2a58c9b1114d51a6018805928a6222c87c9468a95f07948f554ad8a8652ae263849aa95313bc94f54a7866a02aaa52c69328b1528e2649226a94301142a8925b023a048c3d281730789527e32e85fca93b13c4389549180921204276935309361a6ca099491276105ae0bf816b07c5526e2dd84f10cba17fc30185450a724a763fa9425253952663ce86aaa92f16ec88e5495916a25da1bac37506ee0f8a9fdc27927f54bbe1b592eea927087410f83e2a1ef192c87b54918b9613a2a47c1cb01d60692a46c88d112a4afaa45c2a7005552260f385b50311521e33485fca7cb06dc9f29452a51b05dc94654858d5a12e2036c06d00de0f8a982c2172609520e4af8914a903144433985330d2e263c4ae547f8a22157429991b312c951f6029937d89da4df2a3dc91912da157487585ab0bc54b069608240a8f34d6c9a953898b5e07949c48188a8ef45bc47382f8a8eb4aec887416582ee05941f153fd89064ff2a39c1e1015d51c6a32824111ae22928acc04522b146360e5918ca8df011c049830301b551b60b183e2a8d701d41f1546983ca02baa33c0e3020951960f780aea8c703ac02294618a8e05d408e545f8ac61492a2ec06303ca06b4a2dc0af21f60272a2cc6cf0de94d1e13c93468aa713c43fe85530c09515e36d910ea80350043be545580b201eaa14d4290139514e0a7807aa8a31b9c887544f86420c94a26c2d5289710fc1bc46498c921782a22c4f528895126027833d2435511e27a8345009a02aaa22c33d0155510e8ee9354a8830cac04f543f86a650ca144c27f0d0904261448108a87b156429385a0a87707dc4db5439a84e43f2a1bc403061550d61af8320a86707dc059543181d6046c150802aa85f1f54975542d8a8e047aa15c66d0c0550a68ee8490a84f228444a809ea84b1b7ca11c6dd0ef950262789408a843046c08e941f8f4e0f12a0ec0e30362267aa0dc27f0d5d506615d82bf0d460f1aa0bc7550ff61c52a0ac4ab06921ad43a354138dbe1b749d85411a6061df436f84e8a81f1a1c248540d89a625eaa05c48109da13a2a04c7130e2e1fec3af54078b9610740d2540585ca01f2922c0532489500e19b8712a5ef13b497b540181da14929ffc025057d4ff636d933ca5ef1a9497b53e386560bbc9f19104a6574cac1e351d9a1f24e9487e4125a3b243f208fc1250032047a9fdc33b057d4fe62df85c1083d4fde93492fb24bd4fd6370833706414fce0078298a7d313c4351869d27d14fc610180be892f13b434d86a1092e4c0c30286ff09d14fbe2e4877ca7db0dcc8a453eb932a25e434b52f98ffa1fd498192f90ef94dae101936aa7d34c0c30185ff0fea47029f3c1b1270d4f9697d809ca7c74bec93453e1837a14b44de53a7a74e49a29efc1f7015d4f7602a86a526654f3624e849b279a13a29edc5c50ef94f6644a80a2a7af1fdc3be53d589e24f4e3fd870ea7a313b426486a526a54f3e296848ea79b171434d93b0a7970ff41e353c98fc21c3a9e3c0550d4a12829e2c87910ee4f0e3e78830a783092405f53bf88861f6c41849138d2e263c48953bd9332237a9ddc54b09414ee636d87510e254ede9a4848ea76b131c87153b386c645229d8c53b0a921df29d7c5af031943de2d485e282f305e487b53ad913a02729d5c93d12654ea62b58144a74f00ec25f9105051a12429d2c34922914e8e21f841ea743065c2e485cb22320c929cfc4ed0d421c5c3cf84a0a73b01242a59376a7371e7c40153998e2e17ec2505397897612d29cac81d0c714e4e07181b303114e463ee92eaa71f0f8c9c6c13b027e00aa9c5d0f9015d4e2646488a5015d4e1e0718188a70b19ac30153838f46155a9c0c7e30df5))) (q (ReplayFast.packedGroup 6 0x4c9429395f70aea0494016893babf21254499893b21f2227404f95f121fa38faafccf871d7238d4847943b1e5957de0a285a301c212ec71588fb1f0e3ae48478f2d036257b2a78c06b0d5e19f4618c4cb096923ee01d91e5091d2206045860104de11b427384df1862220442c874d0692151c300826f0b8216fcac4844d11f653c2afac0332bdf016403e48fb8b76169c27384df2bde033447d8329064a4e5e13f930291f723ec1c48ea520b23c54a1d8e2291f723f447d8901112a43e44aa95f121fa50cc884850b2152015c9cb55f19b9a53fc73755ef89ce136406c929f2be20a2498154f18b823dea440c26f1862022c2e085bf2b12119c23584e709be1d1c1b695ef29e20c94afb92e111021a1498155f380a2046a440c26f23a2139c26f8747069211ac23394f12bee0ca42df85bd0d0e0adc15a83e326b62204074811a910309bc2e0846d089a16ec2d184bb2bea3dc444080e31e29220670c95f308fa2202af9cf0d036257caafbc4e726061a14af88600abeb0e244809506abe74104af68e9eabe3150c23c55ef8b8216fcac4846d0b7a16ec27384e32be215c40a1813d260609fc192868500560adcaf755f189ce137c3a3836d0ad648faaf7c0a5068d474627384df10aa21a43a14c318116180413785c10b7e5624af495e70aee09bc226846b08da17042df95890116139c23395e929e20c9419493032bd2579c39883490c021afc2a1858d0b823ac46188f711f220e24a7d90fc986330c48e8838911f641bc65bd0f921f930c665b8bcf030a30c2af6d4332bd743cc4cf55e9a4a64c0aaf3c73f0e6221ba045c26f0b8216fcac484e709be17b43fc885f10a2218c3a187490692022c2cf54f189c60094010801b028a0b6a253c05129e20472092d3250125022e35a85bd0b8216ec27384e30ab212bc0a1813d260609fc35f832500564374194802d014a022c25d8125094e224c04f44a7a1f2129c76990fd2151129e49e90f92bce129c76155e7a3be50cc6b041259b9a38fc09284a6895f15c425785a4abcb16fc2e084df06e6032c966939101864962966c26f2b124b32af1c6cf1221578640e9256abbf07842ac8622abbb0cbc37b55db83c218eaaecc0711311575e0de95b32bab44942f155d3ab6e12f4ae8c94f126a4f3aae7c9530a19531e32785b503ce531c44955cd8b52134aae5c5770965572644b8895126e253c24785090a4e1914300460780c612aa300c60109b2181aae3c1ad065e0282adac89521f256d404e55c58faa55baae1c03b2a6957064068620861f1024187523da47a028aadfc063095156f62e382070c754e4e2d79392ab77232c4bb4939891e24e42f155b9a3fa14324dfc02f00b2477c057925f00f610c4095837d059626faadbc4bd243d56d600080aeab6700dc0de809cab63017425455afa40a123aad6c1b52b5700ec04e48af829e06ac0718105115e43e4a5755a9802e007c2e081cd09d2069418d80aa91d70fbc47555a78996024c2c284b2ab4b0b3417b55a3a2fe0aea38cc7830f591c4638884db0e315686398959f85c21b12acec2d506150b6e01582db07c523ae17c88eb08bd566e095823502b956663e887d309d1565e35786ab26fb014c263937cab2b10cc40a5593897a1422ac8c48109d613a2ac7c4f303a617faac6c6e72695562e3c387b0ab1310dc20f426584ca11caac3c7bf102956163c583f123a9560e42784470e6a452aac0c78502b255fe8cd87aeaafb1e843ea841f07ae10fc8a483c4aaf720e4abcc42908b555de397882eaaeb109c22d5573825655c60808158aadf0644975556d8a0e475c30e556b884e55a642183f30f5e559e8d0845aaac7142ca919108aabb1b6c38a555b8f9e20b2aacc5bb2a5313fc274428385063642a80d3030fea17f2923c0390662027a920c00101390a0e8379039099e12ec14192410976013c19a921b01a2031402e90731f923ac490f952912a254047905241866a0314068804f243607340ea8fc91d623deca348f208507133c25d8283005a00bc019952b1c12152c13c833309421a943539559248e06a4aad955c8507133c25d8283248155863238506a48338ac98e90731c5649040de80531e414cce7af92431df9491e02a9559248306a47159073037a54e40da8f211f923dec07592468507133cab193332ac2150c25d900d1c56025402e847f263a4c544a78951112a223c04f807d00f60a0c0a3801501c203e49208f20a667015499986a520f5558eab1900d1c560cc404f9565912a253c98a55638dda09e419993412ab65574ab0c1a92ab1557ea879314aabb150c302928b0cd220043759326aab70ccc13c84e70b8216fc8a3832506c2107aaacd31d1c55555e19f80aaaaab06eca86921eaaa7112441854238a4a508aa89c6692a2555463f085fcaa9f24f444785acaa9b265c4b386b90eda1572a97d52f057d552e44791068b5b01742d485ac921323b448454c9a99244fa474c2f511d21a5aaa4c05d27ca00d423e888d127e253c03d84a90a120534327823b013a26f444b947f126e1e3c24855098b765422aa3c4e70e2555160e389798b8217fa474c97911d1550e27385feaa83012c0ea80aaa8a700c4a29553f8a721514a12553d8b8e54ee0e4913eaa7354dc8fe921eaa6f00bca9ac1bb013954cea8e8508aa6305f40b483e2a72b13fc9ca538ba716) (q (ReplayFast.packedGroup 6 0x13ac24c4d198f0a1eba3ffc5f30f3e1ffa2f6c62d083f112441743199d323ae43498ed8831b0fe409588dc82d34d6c02a84a082cf4c64a958d18826f0d04aae413381c600dc18c818c8117022c7fb87f921ae107cabf81690bda04cc9ec85bd0b8216ec26f816701b20dccaf280bf26061afc09b9372a1af17042dd93912bfe57a41b9930082cf05b40b3808301ea435a20fcff70ff255fc0b487fb0b7e17042738347272e107aabfc5c109ce137c1b287532bd243a43a4441faafe0c820b4c0cd1fee1fe42f6813327b216f42df85c10b76139c26f8169083e43a41ef83710e9a4c0c35f93738ae2133c2cd41699fee1fe49ec808b2bd20db49b9873f0e6205a443b53739fee1fe42f884d9253e1fec09984e7260611e41445301826a08aa92bc03526e653c27fbc08b04ce4f6498085c10b7e3fdc91785452bd10c5608b831482d305a491f48f99d8607dc7c841338a8604ca0bec8f9133904ce980808b09b21fec2f887f924ae4a7c02784a10d5609fc33e813302fa57962e084e709be57a4931d0e90e9904ce2718137026600aa0bec17d2599495e3fc87fb0b7a16fc2e084e709b2137c92b84a126b6498a92bc7f90ff616fc2e084e709be006c02a957f2bd20c848749257068d55fe1b28371068e107c19252638d5609fc33e957f0e861d1c8749262aaff1d4c42783470e9a0c941b8841eaa5b1fe435554f1898600d403d54298076027a905c059241644229ecc7b5011610342e084e709be05a42c89303259a494c874874910ba4c06045825b0c014b361b6837107c5498e1928365068d435e2719262856f2534285408b856e1ed404549dda1ea43e44ee48c99192254a440c8950bdf253c285408b8bde17042df808b03a617c44408ff724b209849174ff7a1d25624439488188da1d4c43c45ef856e137c26c84e70b8216fc04581d103a63fdc2f885bd110252ec81d86870f2e0ca40e981d10bde06a42e085bb0b4e38acafc899f0976169281dc74f2ab93576abf815c870b0fe40809580856f137c27385c10b7e022c0e881d31fee40ecaf49397056e0c9419485f103a606a47158881070a1a1c2de85bf29763ae44cf84bb098612f469c8ec300d635721c2c881070a1a1c1a485bd0b7e1704050889321f2442402b90d71aba12ec4cf94bb1f0d435e2e093009abb137c25a86bf26050e161a483850b7641e21c2d4332bda228400293d8856f40ecaf483650116074c2739397064a0d1c1c282ad056e1a1c194837109be17042df81d11fee17c40d485bd04c20364917935b0f7217042dd85a7024a12ec71595f9133f00eca144467827a00aa1c2d03b2bd20d9404581d309ce4e5c1928347065217c40e8899f0692137c2e085bf1fee06a41c28467058200b498182890e7e1cc435f8875089a38ac2e085bb0146226c449890121f2435c87e91df016635740fb8da4a1af0e24752446789ce4c0c1b2836d05124844af34385a07657a41b2808b03a6139c9cb8325068e17c40e8899f08ce0e1413c80470581267e8c983c7080248ba233c5bd0b82137c4e880f5027a119c9814385860a0b9426f84e309b2139c2e085bf011607440e98ff7008e40ec13c8325065217bc25095e906e20d941a485f103524c0c14493250e7e1cc4015887501c2113471585bb133e3d2401b80a31136240486b889321f2226c480838521fa412a4cfc5c1259a3bb44cf95ed1cd1267e01d80a3112643d44cf8e6ea59b17042d38037259a028c44990f9260339f487e8f90a59b00dc051943b1136240486bc3851d4940ee26f84e70b8216fc04581d103a63fdc2f885ef0b7a16ec874841f2b1221d41ef83d706e21d3c3a99303078e1d3406c827f0cfa1afc1908571068e53c42ce4ff786e64f040658017004201c4032806f064249bc874841f26021d341eb874f22ea0d1c363831105821dcc1e3408b8b7e170426f808b06e6579496687fb11024e44a9695e88633232444c80a2862b1e9c1e4413f86623fda052d03b0656403a045c08b0b8216ec27180a52c2204fc2208319271a08aa09fd611014a022c86b85c10b76138caff822b027e04ecaf483150055584604585c109ce4e44192827f2c0d02962e0808b09ce006c05293910649583e25e8f369277384c3498e58814b24ec052808b0b82006c273939124de1cfc1449607a606435e3fc85450c0124ee2dd808b0b82006cb06822b2a5a4c0c33e84df0282119c34383290b7a16fc273960f0e8e0d241b296070ff60cf4a5d86010a4e169c01690d71275581e15b9606ac1f0adcb0740a589ce137c05282b72a5a4c0c33e87432c1f1d3c3a9960788f2013c02480d8aa5b1fe43d18600814b139c26c84df2c0e1d24a96836501495836222844124dd582e219916eac131efcac387e912fe277a475c42507020b2c47556078ea61d3c05256058c02151498156038c1e43aab00d1ef130502960528347008e0362affc4452bd1435e022804b01b1119e35f90d68117022c300854508cd57f6902850aabf700fc24755f78a1600fcad755f19a9e130c79654f1808e024496351d1865e0cb4704488189ce13643a7870e88cf022c13785c10b7e5624236846708d61364440874f2aba0cf419d95e906da0d248e854d38f0e534a8e8c6010a8603643a784d92aba0ca4273870f0d0e18042e085bb0b4e137c18586af29e219f42a383e323a2) (ReplayFast.packedGroup 6 0x5da62e081c70c055d9e22a8388aecb10e41bc57638dc21c52bb0c5a90c3d5d7e2d486470e4259bc8eb8620a86301ac265915909060114075802b05a650c2baec1c3040a5c1c21b826eaeb71e94354498989062622a18c04501d605b40e180d30126046c1fe943106155d66022816d26bd46ee8dd8742adbf011cb6f5757808a5d5624180eb2d1a00aaba9c67d21bd5d4633085feae9f132c8ac54438076510cad9574d8ca61432ba5c7e10df54d3eb2b934f2b5526f623e89bcae9319542f1521b809e486a939c1cb24e55d1e2649352ae8b0154a5657438b7e52eaba0c05d29e15746ae8921eaca31304b2854a5865a5292a4fc5bb293d5cfe2d495d6ae7b0d4c895573b868e0c82a30c17528c15ce6b5391fd2d755cde07783e291935c3446494caae6b271448f573380520c82b98c4f909d11d2e3a58620ae5f13c42ff572d821600aab95c5eb09d15ca646e89850cb55276370949ca5674d8c959572780b25192b92c88913a61fa2b91c4e92537121494d52d189e655040ea804b01d61704968811d0c0a1e841ff83390789532e0d594caa9db07240759106a99b179436694eca45b0d1438b48b58caa130c01a852d029e06e49168891116a5332b90c1c91345519e0d59466ae3f596c98a571d80665c6e1779680a61f5aa487e48c789f2159c463930f0c7953060389646a58b120427492c529815c66316882ca777014c9dd51418b8e4502b8bc5c1038e4cfab0dc5e32246586ab8ac6e106414f1e27693c6ae270124264849aaa3f00ccb4154ad89d652b29c8d51f243d25e627989788337066c9c8571186520c82b87d3cf02b15c363278508ad0b013c2a196428c9707bc32585a92d095c2e2b3859cae1316a4488547183de51c2b73c2510809249627c84ff0d851d2e21787cb0826249440a47458e9613843a24227adce089ca69570781d6067a9b1c48300ea4d8ab82c1bd1b1d5c0e35784ed0d555c062b4863a8e771cec3a084e8ab1b0d94ac656ff8f8a1fa2b7ec79107755bee30883ceadf3040c2ed9620822f1e9c08b920cadef1bc43f356f58f065bce1fb87aeade30fe468c56ef87ee1ecab66c42f2d99459e09583f122ce55d2b76c91b22a95bae48d8904add31e341dd56e78f0e0ee2b72c3fb2dc71e841e256e18222075ab6fc303057d5b76223882eadb720e4b6cc7bf102d5b5e3d787e912fe270ab6ad52328655b4e3fa9678aad31e04ab456d18f96205aa46c02f00b2523403e41378ea204dab67c687133d5b363e58613102d5b2e02f806111b95b2621d8472ad8f10041e356c588021e6c1e256c38f4e04648c951ab880e21548d556c185c20de2b5fc79723d95a16b42861ead7b22a44c05461808a53e4a3056bb83760282618c06b18615ae6322863ead6f0e1c1f78388ad6b0734055544180725102b59c32924e95ac6874863cad5f194cb3b56ad93861ec2b55c56b0d820f8ab54c349253153eea7d8386ad4f195428656a589ca1d3287fc1b921fd5a0602e84c12d024c52b51c3ff078559260a79648a4c3011c930567580e22554b3a89b109a21c92b50c4f9118d5a3eb479108ad3f159cb1c569d88320c7ab4dc55909715a6620892e0ad2f49b42f2569589ca00aab49d5210a0d576624195d8ad23017c0f480aea7174e2c03d52cf802e4b3ab47c8a713621ca2b46c0210d5a12d2b45c047268d5a2603584b4ad0f19f43615685930222a4057568380b2142cb40d51d00f9441626093152a3a4412b3fc35322520282077c0ef04020682b3ec3fd078549ee27f927aacf70bf413b82baacf31a8c34e877cacef56e4ad9567589fa25544a689b1122e188430e81e10ab202fc25c83490d6a1caab39c257017d59c6405872aacdf191c286554789b2551ab36c049093d59ae1f683bcacd310b448c56678ce61aeab32c1ed23d5598e28180710d7e12d2b30c263288d4b7e19d92de92271b3c36b8912acbf278440b541580c643e449e9415221159762d781af03114dde02184ef26ed596e45886f4acb300d4261848eacaf00ec24756558ce61b4c9b682aaa9b316a448b90f90c9651940f7805729b1576e49e90f900c656fc05785592bb5594e27884e70dfa1812b28c05d0955593e3f086f2ac9b0cbc04f534f83524d3ab25d1032b094eb6897849892ef17949d68976ac930bbc03f56478906131c4c455d5a3c20272a89d5d501411d9e2dd853789e2544a298c5370ece14c2ab8c3eb2ae10f3e09890ea82bf17643c5853682af057c1e7815690271efc4095645805e58caa35c07328d5590e277849a92f307344bc5641811a10240c0563f93ba224ab1ec9cd0f6158ee0db8fcaac7316ec27c8638a51f0eac947563789860164449889721f2223c88480af00fa53c4095843105960fd48b55635809e1282b19c0592c6354cc03d562faa461432b16c1750b4958ae86e859aac53009400d8120a5fb014497e82c2ac4f465c17a562584f20b0a963d2c7068d587e1de89072c3d588e1d88474ac431444299561f9386562ab0ec9090779586e4a98508a3ff47fc04e533d89064cf2b0cc94f0a1d585e14789b2ac2b0bac487561380b247ac44f94f0858b19cc1625611835a56aaaffc07109fa12caaf4c4c31b7510162028472abcf131c24c55e589861422abfc227077954ae27584a0a7b319acac75319874a11d2980c0490941435e0fb91ea9fef)))) (q (q (ReplayFast.packedGroup 6 0x498e1b9827924c5619e0e8811ca2a748848a9970eb07b017401a983d00f960beb10982f2441063e0c7811cb07b56c42559741025a60f2c32d0e924b1244e36a8912b0c7045c1e387a10c01618621c8470b0bf5b8c08f46f98922269437c56998d9a5a62c2ec6cf09a5616e4368474b09710f4417565b8a7a612a931d26324dd53a60288212922b5f8cb2d94e91c5516e62dc8914a29f48841668153229d6166a8e95e4b0af1b0425c54e9a9d23f22c2ac0eb0449612e076945eb0831a1cc2054e9a9d2612c83d5025b02a4092c28c9190a261dbac1ed0eb23064882918d541307a0ca4918584bb02a4032a74cd910a16013401a894f12a224d444784910d0e612cc28848300e20ce413c924b058600ac1fe8f2129d203a494f92ef30a7136c94b5851806a1244343924b05ca5a04837584f84f61a12c26c5592fe9612e01a84910d0e053cc20807eb0530264c144d698c8e35a2425c455101a212ac23c071308d612628894832c41611e2b384b8b08b1b3c37b58438d0e492ac20c2e52497013419c924ab07f1b3494b583d89e6075430240fb81f621ea9f5c67327d61ae2c1dc999139160e6a298dd6b06f26344ca9220b06b264cc19c9c10f6160c64a7893512761242c17c95f133560b6405874c831f0094070818eb02f0264c16417382e6605ac16c5b5281a5fd2c15c4d124e160a62d795e2b04f5ae428358258d263eca98fc0410d260cb498f5195a32a0bdac11c65520a159f6154967cb043195485b52678a16499c1c3471d8e3a18820b1c04502c603a408e581f80ca4ba2c0ec30505fa0f8ac0dd16f11ce0bdac0cc13507c5605e1df95f2aef700ac07492ee828b058c0748144827704ecbbd5815abfa4482c09c63510e55fde02383052fed4d960f09364b023009415d580f843e4ace1bb91c4833313f44e8837304f2471409d81988427072c93980eb0246084c10b92b2b0175f9c8e2843b089221cabf3c447087221ca9c3c483008e132c27e8065096615aca6a82792fcd49c60d59386831f49c40c7565b898612f4c05965b1b4d60162d79804b01b01c426184bb2fa25dac6b5580b8182596c25e8e3eacb713f4b2d580989e6075494f580789e6073494f5805835e178abf5d7eb0cd21fcc3fc91c112f1600e2a392d0b00313ccb5a57ff86ee087c873550988aa194412145638b764a0c279865d0a02013413c8339253e5ffca84863f2e02158c87480f525c2139418f80b700555ffe19c827901724a5c18f86eb2add5ff604c85af2d4e5ae6af1894c80275a9c009894c935b1b3c4a789ad0a1a1ca440596b8aff70734bfcc5c10c095fde1df82baafeb079c2da861e91b7247446d57f183725fc2bf9c0eb03920472bf8c52d21ed5fbe0e697ed8b82068abf5c4f3039a19a477557c781325f1abcfc5c72f3d5fa6349832d0de95f9e0cc802aafcb10ec237419986e649bc93c81992c1a0892b2dc4bb2cb601c425a86b50966156426197e31a4635ac6dd8d852fa226242b5864f2ed6253c4aa894d23f226c448b97e51af60cb434994a50dea36f426883730c3e07848e257e580e2120c19c804d04f249d40158dbd0d9e1c9c1a497e1afc24712bf1c0c11c555f8618f977b88820664112565b898612f46d380c11c7d322e646857319155816b2d976aa91f13ccbbd4eebac0a180a770c5c1291d22fe45f8ee1036e06f47ac4ee1917e3b84775548b8572522a9ffc01927fd501618083bf05794b3e02b9405259d5f7e2d781b50bc95f7626c84e70e29594e7bf81b520ed477627887112ca61c5a051c0a323ba123a461d3cf11864e4abedc4bd21455f6601d9505aa0a142aa01c6e128055f5e31686350b3d3fb632386531fd95f567ef81bd1de95f4e25e8fdaa82313c4a0857d1931236cabe7cda92bb2368abe6c4f10e1e139c2fe578189aa5e02be5c7550a020da436d92a4af935de4b8657c78b6a2442be2c5b503ce062abe1c6e106c60c8abe0c5e90916142285ec64f0cb242f2bdfc4bd0a155ef63668910af7719bc13757b98a4e544abdbc2792f654fbe2e593eeaf6b1d7c38a57b3864a4e8c19057b1858655f438b57af912a5e9abd6d2050a1d5eae26c84e70e2d5ea625d8988af4f253cb3757a5ab720272bd1c01d00520aeabd0c501017d5e7e07581a6af3b1e941e2579b8ee21ddc357579982820f8abcbc3fb2d915e56370832525be506abc9c79d0d5d5e4601d84bd2efd5e3e248978da40a5582bc5c6872f131f843885787a3fa5a9a9c4c1af27114e8627393a08027026400956f98f265be2b7bc7892ded459e1199166ab5313ccad452578986495aad3c06b2b4d50ee2da943a826706c4099558187f25602ab9c3eb2ae555ae3c0956a844f0fb411357858f061ec2457c031115d04fe197813e811719b4045426587f60992acec40b2b394f8623e93e0a6ab00fc9aa56e788765b9ab3dc0472cf55b6e21496daada310bcb68566b8f0e59aaac5c3ed2b15517e2e1945ea50713cc94154ab80a652aa9acc20726b14c8e0d99322a63f4c7c24852658a024992aa0c4f32a814b7e37092deac87013cb21563589de58d2144c6e905110c561ff8314af071e84907578189c21c52bbfd7790a155df643d888b00f94cae99582bcaef7170499e5779a40a1242bbbc1cb28c55dd6322850caee713e42419496aee356acbb7c8952edb253cbb5c64f0a19) (q (ReplayFast.packedGroup 6 0x628e0db8e66b1435b1409051278dce449ac4fd21f313b47f4ae157258376363a28bc5172e49626e096947e80b7016c6c85897903a4a1297dc09f112a253c44990f925f6606e8f582350a114a161b2928480b7606cc4d958d312e016c83e589bb12e00ec7589899b12a142ac4bd8831f9126be1b191c491df47bc40b405b815a0dec4d7803b08fa605c2859539129e25344a88895126a24f444792bf0922123c347851311de00ec04a847d302e142ca9c894f12aa25344a88895126a26c444792bf244a124424781ad0d1e144cc4c805b312e46cc299589980fa01ec0a6853312b246cc0739897059221eac4bc6cf132a23ccb3398770e4a10cc1ac540f926a503ac4ac94f129a254444a90f9111e4afc8f5822f28a9624e2e386632671624609a8180b107032cc41588f927a56c2b13c3f72c4d541ec3b89b12a0d141e3268506a0671a4c819588d840e4ce2c45c4bf20dd6226349900cb0f761ec44d58858f4a4832c41c9bf0986034c6c8586780d612dab45c3032d1526fe4df97d8b0bf563476d49bfb0363ac413c8329050200ec285894f129a254449a90f9111e12444df86872dbe3642c2ac6cf0de540060e89000a71701649c545e18b521782c0dc9af2019605e04a96b9ad72142ac06c66b25c5602e44688a1137d5fe626885e0afdb05c40e8854730be4002bf0c33306495f4e2488687268d4bee93492fb28a9407e25e901eaeaf0cc48064e9986623a62b59c6cf11c55aaea9885a4ac0313ec43c88750f72207caf8d46b09665aac25a55e9a8d62622aead36307c556be4a6895121f2223c4df55a789863642a52d3ef034d4db63e4936ca913149c9c3d5af0a154b9e0b084a6a5c7225449a934ea593120c99e87492ab216fc96451c18a8a4702946c07109654a1e3f192e6814700ec2fe86030a4e06a4051527983965fe2929c32724a64b8a91cc1b1013924a6b5b8929071125764ae815311da0bd291ac1c72fd944a62a38669095d40b60749854a00319ac2a3860084eb0b3c13a4fb382e219ac0e8860104de5b9408f49b982e2151cc3340fb81f601ea4dbc051251924561a38c8e8daf4c148e246c9835a57541a6460b8cc654622d9c6d70b6624421a8c2e10d910d360d694888293620c26181491b0a031c48a988302920d4425d834d20ba182c4db8895129e5dac7df49b789fa0194259855908fa417c7df86cf0c9e4894c0b8f152eae3dc2305d4d520b10d460a4891520ba0d34063835129aa416401d8fbf2ede027a1a8c329066240021a6c149310612f4826429f86625aca0ccc79d0d61052648a9883098612ec01d8095091211f40a480c7053e01c427e84b513121ad41a6964d1136224c44a89b121ea253c1a881988b73205cb00865a833336f46d986cf2bc60664286435189fa12ec03884b30ad6262425a8db30d8259bc2868dab0c8a19346df923f06a21cfc398988510ed0d4625d84fd00e212d436089891b66471491c81e10406093c3dc8d610b4a16d49f385472be10d3606395e8853f620c26184bd0292031c6d3421da25259320a4c915310600ec83d964d112a253c0a4980d0292620c0c5c4bd0986369a0a4c91520f6620c25d818b029213f403284b50966535401d964d112a253c44b89371136269c197829f1f663f9cc1297e9294a5384b3786fb0d9a3fc4293850d1fbe1f84b3186c10c8a19341b98ff3043a471214fc4fd00ca12d425994d50076593444a894f112e24dc44d89a7065e5dac81686932fd25294a7086fb0d9a432c29387e10a1a5a9cb3186c106e6191432c90b7238a433410ec21d0b4a602c0b5421d8d8215942b587b90f6a62141f193030efa1cbc91a4149b10612ec0c584fd00ca12d435a8915007641ecb268895129e226c4d888930136025423e814929aa3f9c28693871fe21b3caf181998c161c920a4c915007641ecb268895129e5dac0c58483008e0a04c4184bb09fa019425a86b5096615aca6a889b1362269c449832f0986025423e81990eb65a34865802b0d9e5774af194590a1a1c9c39296a70fc21e2424586890c8a19641a4880b029243348e297e110de3d2443a95a708760a7a0ccc9150332062a0a8c1750a8e16920a4c6cf2c9a226c4d395dd0f86225c4598901065e06dc0728105047e05440a48389071a0d441a6981a81cb039407185b88317019448a803b20f6593444a894f112e24dc44990f51136269c1979883097a026cbe9976b2152087480f86932fd25294a7086fb09a242c429387e10a1a5a9c1b986452fb6439c30081e1043206a47c892870315087625e803b2c9a22544a797d32ed642a4280889711660cbc04d821d24f20d244a784bd0a1a5a9c32c97db216616ec32f89ad216108760238065097600ec0f0821d0432087c7c8981d035a45640498f37028e038c4db810509a2122c4dc58878432075ab59d6b31ff562162b2856b09fa01c42c087b90f6a12d495d86c113560f8ac41d883207123be88296512e820fd416680ff05ea14cc4af88eeb107245483d803b31032204b2646eb8dd60c82c3fc3fb07c50666a6a809b0331400693a9000b0fb1964287587b934e5162b4cd699264561e6280820f017d56eec3995bb272561de3678726b0eb15640f09760b0e716bc29681b30bc561c61df811e922b2454c37c0c31c5561b64a78935279e3512c35c6530a1d61a64b688c12e1d) (ReplayFast.packedGroup 6 0x4c2c7fb912d225e19f435583d907ba47143cb879d030208942d285c10c8a18140d498f8b20364047fb58f98a1a25544ab88d9136209049b29876b1a719543278e46a9bb053c03886ed0e3648940db99071132225446b894f2ed6591c06494dd216d60e630185730c095f4634086c4a9bb01c427e94ad0a86131c02a8ff7251a12d4897867d0d5615ac89691c50f2e0f640f0818129ba0902bb6c7a50ef9346e22491c480b75c7c064805b2eda346c6a38d95244a01c444a894f2ed6142cbd48d98aedb03246a780c91b4e03240388d23137e489425d88952eda5f4202dc05b1e5a016cb8f908100b638d427e9225112a253c285976b0976423c2b3928c80b70324261805b1c555a762b2969cb02f11a49e257d382ca58a2b8fc0e71f914eae9d595b0ad0f60a44a6564f80725412a79d22709d60a0a073c0e731f10c4e18996870d5a0afa073c0c501cd4636367971e81cf60e426080e71c5654e483980c92fa61304a9c907300a6130423f92270aa2496c2758687263a06a40d6964f1f4a1704a79918cac9f1b3c2859817129e169c8fc964f0c0960c61989504aa2f1a849d0841d2a2d5f4e27684a306f60a0c913529d8a024a72a8ac9733209039e0739066a01f051c8c64e1389be181235bc6a509da4eea073c0c530725f4c07395152019039e25f95fd30725f4c35b80e7097e122425180c92cb2149c724921f129a254449e888f2b625d042ac814731c658a4b6284cf0b41039e25f80c91c2657f4073495984fe634a073c5cf006a12fc244805d01ee11fc251965909221e3c285894d12a224f448b888f2ca256c4ba0807d0a2258840a68285051a2564a3f864f01ce5f1c2da871d83ce1c72073c0f701ce21ec267833714cd1ade25f80c90d6e545402d900e8d6f00d425f837b0d6e644cc18921e8d6f03dc2e78e59097e605435b57d380a200d425f850b2d02253c17297d28d6f00d425f850b2d02253c4a68951126a24f444796590922594435b95b0b227383cc0a8e4ab2231754c22529d8b7613c42a3965b293e1ff494e590f806a12fc04f88952a916436ae6894f2ac1642e02e93152a3a514ac31c5272c8560e60629838ad3b03ccb4e495d87fe618a35bd7410f1e1adc4ae9620aa9f253c4a68951122224d4aa758ff8eaa63fac84c94f12a2225449a888f257e596407f9740aaa313ac9a080552a561a1c34f86f326065542c83c6552ced64163f085e8b2070a0c98557cd8cd21fec27897cd2a7e1c3aa8ad89d012a12f4020847f00ba5454aa48895126a027c9d396590922222c4478695050e24f44a8887b2b625c34097c12f28fd6406343964eb07363e47e498390982545479057438b7a5d0ac1cc4c100ba142c4a8888f307163fe3fd8710a6bb126424f84db26b963f61cb80beb1c3079ca6585b531c163ee370940ab1f303246c85483a90614bac7bc501292d63d60648d22b1cb13b4c72849ab1e71304a8a58f18fc66152465c8cb29955f0e19b97c2b1df06b4bb7809c93031d54a0148cbafea232c4c054178cb21432537c4e109aa505a531ca63051e29bac76c331200d3766c758dd9007a382ac75c039006e3bfac74c8b128b1639e25e90b0b1cb006cc71c36327e96386462897b0c41637e2688620b1bb19543238dfeb1b706c47bc58d98cd633fa8eec03b112a24d404e8491091e06a48ee58d78ff64332c4ed89d2b6d63564aa89b10e49634e35787a50f4658a285ec65521796346adc809eae175c2c75745418a8203b408e574f9ab206c46a2507580d65d3a7becf7d036a41d2c67c05928a553dea7b81a4a68b0c0c0238279268a5a2ab1dc3612cb93c8eb1d8f22ad3b14e4292565d86020bec1f1534f86c25a724ebc1e513ae59727e5cfcb037641d2973d2e7269e3c849f09072b17709c443d534fb1764b9c9a78f210a16253c44a92251f914d3e79084f10076142c4a78895126a02740d88f7b0cd617049a758cd8922123c8eec6870a4e477216dc2db05be0f8ac65d45f0ef95b3e27887112fba5b3c30158c98f1e14a448958c786be05aa164c2850591500699397b2a5cf4b9cbec516b87ea01648ef80af059645aa7e3d07f0cb219347e3455389e2154c30287f52801631619b8714b1871a1cc5a58c18dc25ecaba8c5bb03a25d42b85c1bb1d0158deb10812d317923a646081588cef1994b8542c9859219dc47452fba4d200ec97d963690fb52bcb32887ca2d704ac218916ab17f09f419358bd92b60562c5dc9bf20f55b3e0d496ceaf8303ac0e1811aa8c71a1ca015423aa8e508a973c9bf00764b9c75897c120f6627c83994630352072c04e8f7b112651744ee906f31735dcc83c54638076518c7bd81ad11020272a31d89f28c641cac5bd4d5216d5f0697394e781a63f22a46d7ad09214b9e01d92e71b223ac4a73899f013a523444a828d30155e26bc497c0a9cf00ecc4a95e5046208ec9c552e7865226fc01d907b1b223f2475894e70502602c44a8935013a124424781a90d0e149ca028051268e1b849a582fb06c24b9aa73d00d0076142cb41894f051a539ac5ac4f1280562ce3228508b1630d2417283b2b15f43e48ef58adacb61df2c55c80d190555f6370811f2afa0c9401298aaab8316d40fb95c0b157006c08e58a983de537a4dfc05b019226fac53c6072b7e537c87e82d10556460cb7d58a5887a1d22be9c9352fa5))) (q (q (ReplayFast.packedGroup 6 0x4b06a65864f0356053c960599788fe578aaf0c4ff2bc166561b982192f41664e8a08f74b32300ec25e9504b31f133497b52abae8e59b426a92aa93af253c4eb894cb31b010ca22598b83ca2dcacc4c03305de01f2cc3c33d0e2d09ee13d86bf3241643ec8a990eb30b233c0fe598389e6074c94f55f585de57d2cc0c50b2a3a5152cbfc349252d65f64a785d30a1965ee13c991cac631304b1859798ef61aaacbbc3450e2565d6a2c91fb13cd46ee3a191bb25e565ce0d485e8b2e309c4a0055dd8d9e5772cb7c4e10e1d65b62938498b2d712ec9f0596988224b7acb3c2792801659601c809eb2c71cd4223882a91f323e4854413f87d22422052c13f01496586195832f204d33568a1995d19a9657e2228378b2bb20f4cae4cd5906a3352caec8431a21656e2229798999f20d441d8cce928b25144e554fba9f64422947c437251d52fe0dc94bea7cf17040e585fe8e731ce417097d08aa74c0c2a951e1806e4f9c8f0923891ab06dc46a9224a94303ac0e594a0b2b307341a1804f015550ae3fd942ab2af5ebca9a59558c8e16a42f1912312a659baca9c5710b3d65460628148b29f58d490d870d0c0903ee01880fab27f01249a9849b0f4664faca6c4ff0e9a1d1c40e8760b29719f49d8594982920362c8fc6df09c201acb89991f0a3212ca9e6c481002e4f32b98c5c709065cc2ca3c04b28896516bcd870eb287012c0e7944493af231487c89d6b2831b84c9fc6e90d5564f625d9684b277081c98d5939ac8e005ca565937805e2254c8b589789fe625aa72c5c30b8a139c27f881d0e9e40ec38987430fee5392c99d93326a564d6ba393792e2564cea71940aaf430194bd0468385ba1a0c363593183ca537abbdc2792ef564be06492e6ac7b04acb34963cb25b0eec0df88cd121564ae43487bab25303f4b3559279086089ac92c2332ae924261dc890905ed648e1f58101077960de3399836a06f40dc19590069bd338a46eb81b31bd1648636e8684ab971634ae5591fa9765d1abeac48109d655623e5c7cb2faa38023e5c7cb1c9206dc7a047cb837206ec6f046298f96104a312c6290c4a13a2c8ec6a500aa0afac8dc4f10ff640eac8cc1cf01b9645e0da809cb22b1304a9c59138a4204f407a5557809a555aaafd55f2ca1642e03884fd096950b60e8817128594a9627f92a4b203130c285952326dd63f6177912ab1f31b6c2789558b1eb03240a4573f8c8e5cfabdcc6550b5e5ee2c76c94f129a225487c90d4a4ef49dc87355c98076267c04f81a92b914bee26192fab1ab12f4c0a58d389866052c4cc4db25c15f3e2609452af0f152cb2155b5929e56d44a65755897a4b9ab7fc02f09826262b1cc4c1321555460f291eb251b43e44a696a6a4f3253428651ff89864b9a448c895126a22449d345e58fc217926f2c4f127f936960d6976f257d36561b485030db61d443a34d7b806e47fa55bc78d2dfd1bce07193888427020c015405b83364712009d71f00b6004c71f80c91b1a1bcca96821321451bce06486f3247a4202379cd95031626fa109c6cf244e154492d84eb09761a1c285894f112a47e495f86f3035a1f8493c8f76802735ec1098ab71bca01c427e856709721ad46f880131c9135ee10980712c8e35ec55b8de500e213f406489890ace12ec25c89bf0d6a356c6cb80138caa004a6bdd52d247a421c55bc07109fa1b3c4c485670cba12ec25c96390a161ad440598d48427016c715871b1b4a032455b9755129e22549238d7b251a0144064854704265542baad76b1b652adea96923d210e151c91e8ab729d3377c286894f112a537495f4ddf8c9e423a55bd23d005e53a4847976b129e2254c76809e802706bc36780132ffa63e40f08233238a377c1cd8ab6802706bc009559180160044af1528dae4a4a32aa8d28d035a3562a6ec1ad1ee94a36ad58d8aa47b130c4df4da580a601c427e84831b490bee03884fd05f60c04a4998fc9bcb08644d74da58a96131c24f84b52d1a44b4897802b07ba40b48e24da389fa131c038868180a65d5202dc6cf2e3e032402d86811bca352468e9225320e226c44a8da3134e253cbb5850b1b4a12ec9464de58d025c7c02d8e3f2a5a379436794dd247a3cd2a96d7872a6d48f601784eb0b76150c32e949f25161f840d4923d257e0cc444d8f01134e5542a6ecde50d9e4894c83889b112a269c4a7850b0976428c946c4eb0a866404a4f4de59e3a489444a894f2ed642a2340c05b00e2591c340805b2e3e03242638de51a2a3534327976b251a16a46a594ad005a644a6f2cde531e94a3603884fd096a1ad4946855912aa25344d8891726cb61dc9b2861e9bcb131c0649225006e641c44a894f2ed6644cbe7468180e2016cb2386809bbf0e7c8e24681a9ba016c03884fd0dda131c94684b50ab21ad4c698ddf0c9e5dacb3a880d12aa25346f289b1122e61dc1a491c503c2187cbb085a71bba56442758543261619a43408ff72a5a17f2c69c0c9005e644cc69850d129e2254a9b8f1eb22713f4263928d0ad601c425a86ed0e3613ac2a1930b32263fdc0a3912d225e19f435583dd238a1e5c3ce82250b4a170432286050a1a06a4a8658d38caa193c79f54dd80e2016cb23805b29ba053c03884fd0192131c25a86b53226634cc7c81b91c91644e03884fd098e12d435a928d0ad61bb438d84eb0a86) (ReplayFast.packedGroup 6 0x37a29ffc59512b9067eb83819f27fe5a8a8c4c4d709c617fa6f4cde92312636e0de98dab46f0b2cb1351978f0a465ad18cf211c5606f48395a2187620b7c08b9a210efe1e843cd87a5268a5a8c07b81113462173c770860104d668ccd1b8bff179e2f6c5fa8c01091614c48d989c30f5a20cc41a8405087a300ad1bc60104d668a2d1ac61b079d68ce1d29540b46368843d293452d46044408582df04ce0eac1d2839b201a68c4d1381a509ce0c8ad18cbf517320a345c65345b4420f049a25a2f837a3cb29a2c3ff04ce0e949a28180b45b0ccc94a5a2bb0ce12cc27d86acb45338ac7bd81ad1f912f4e1fb81310c3646da5e6cbc917a617645e65a279f923dec0d79072b44b062c4d1c9a309824202d10c2df07fe68841e25a2389021aa2d10c39b074a4a52d0fc43b17c9687631e8b7120f1686e24087010d515b7e21e987e84ef5b9c128846904ee5b7a5f2cbe50441686612e8111030167de08881deab130f1c3ba80f4a9ef2ee45e0883b17892f96a7b819e85bb0b745f2455580520c9a16fc43705be5a8c1ff987f04fa56242aa817108dd56261ff848328d65cb25f1c5df0bba2b6a2aac43707fe0b7c1e2987f0ee209f41af95892d4605c42aa8be3315b0e941904be585c65cb25f1c11109ca139cb96806f045244fa4d1c18b1b351bae4df8dba8aab10dc16f96a302e210141ff83c50ee2562408889a30b8e44fc33196a32dca5b141ff83c52f3a045c1d8886f0c6a166c0b88175099e155406b46e99c9236ac7ef8ecb2dfe428a16fc3ff086e099c237827906660b7c1f1835f0dd50b7e1ff843704ce11bc13c83332dbe0f045f182df30fe4a6c1af99f726961ba4c564be387fe483c08887a52d16060216fcbe307fe10dc133846f04f20ccc1af96df0dd60b7cac44be3886e61fa16fc3c1227e138c3ee85c905be5cb43be82b505c60a2216fc4e309ce5cb416f914696e32dc45f28be30c362fc25f2c6130c222f925b8cb7316e2183c5be5a178faa45244035a158faa5622d09c4b9099d41a6834832f1c4968461978e2ab41f160c25a8570adbf0ffc1e381810f4a5b7acfbc43704f20944114813b08de01bc064802b00a20602cafd48b2f395cb608a972c85af0b5ccfb586385aa02e4caf48f3923a23ca91cc4bb30c535ee91c8d7ab41b06d498b5703ae06126ac4ac02f3129682e373994ca97352e44a796a6a663013c2799330b0d312f4ce5557daeb255f26bdc4c11af551960f7938aa1f743eca3254278076509ca325631806a12fc02e95932c62253c4a68951126a24f4447848f2b6201f4294812d07ea61a42ae5a098c9e41e2d03c6e106764b7c13c87130e2a1a8c34e94010faa4a6c3be85c909d168169738e2aad6b13cc1a196b526ff006c9bf5a0383de535ad00c1470b4567fe499893721f224f44a894df2b7e1844284525fa1f2223c8b5925e8e8b45c43a258bbb1760c9acfed06720de67a471559fb86ca4b72cfcc2a90fdd67de169802ab3eb03f4b7e59f38fae20a29e6c4f92c8e131c9e680752fa25a82b16c54b2c5967c629695d6b3df06a4a2259ed85aa0de2cf5c2790672438c375935ab3d312f44df511b8a06446aa85c6552a16487ac3dd87b0141208641084450c7d550e26d9542a98b1e1ca69829da98a270a14bc6e10645001e14e8007052d679e3ee97b2b3cb4034cf1d05305de36aa2aac5552c6945163b891448ef71dec3bb85ccb04b60947f759e1826a18b411259df83de07947cf59dd851e4032cedc3dd07ae0c22cecc33d2a81675e4eb921ea62f025498b5723a9be548cac946fd8fea1bf43fe9722aea3151cba859d58db613fca0559d38dce5f52ce8c1a92435552e49a954ab39f13b4b8958ef807663bace6d5e324f1672e03199b2b393029cb62811eb38f45fc2d24629923618a2879d41d21e6435ace2c1bd1af5623633285c73119670ec74850cb3830174b1859bf8a4e519aa39c07b25c62232463d473118d66f62a2949ea1cf00940d3437786ee439acddc1e1272566e631d863d0b8a658acadc28f324d4546165837d22a11fbe1fe96e28fd70b54cad47638fd61d8c3f753c387fa0f8a230c4472785117642691b4879b11841e6845cb36f214ccb1517387ce45ccabc595d883a494a8a1c83d18fd386666a914332ba335a052d07b23a2029470c59b580c6519487c894d09765c32cd9d70d2a465192bbec47f00ba1304bbe59b1809e66bea2281d301b966b619a9540b3575194a91976ab35301c4c3c80dea21700cc177910ab34f0124264806b012566966c8995985de4032960c1e7258133564058cd4999f20f4667592b89ea6562a15c4f1285564961f8992481cf08b40734fb38a8e3ecac91c24b2fc93fb632a8fecab53008cad4558f8cc2563a13dc69d04f563ae203992aa99303aca6457e18f26648a314c42f0c515a762e4969cacab00ecc75427584f25f820a2c67b04e9019e033814490ff06cc43f4109807a04229b3c4ff26cd57b63479654892f120424b5549b13a5522a67c4e7299d48de3dc9236a483038c0d995ec8c97536432588932481668e02794aca51b4a344f359a18b8e086493d599f80a605c42a5935eab1f16ecac758a7a1f224f4c53599d83ca549accdc0eb0392171c0f081a0aa4f0164a9395e4b11f184483c5239898216d491c91e111261844c475999812e43e4488801128c9)) (q (ReplayFast.packedGroup 6 0x287c01540d589ba5a92052c06f014a46bc08a80d5247e05d406f40d580de0c22052c11705be5b7cc3f843b080a437408a825d07fe0294a6d894501aa042c5dd8b7517f22f645fb8be70c26273c4ed410b81aa251486e811504ba1014c3f843b2dbe0b7c08b815f021653dc5bb827730ae2fb2085c117080a437408a825d01aa042c0afc7830f1e2f72085c11705be01bcb6f987f084210ec20290dd022a0974052894505ba0ffca6d89e101aa2e0c0858267170a045c0af81e303e607ac5bc41f3822e07cc5db82a117bd07ce0f58a2b178230143e296cd0bb2277c4bf87e50dda0d1c13c82b30426037a0f5c7ad13b627045e191ef2db1078e6038be1178a30245be8b910f5a0fdc2ec87c5059627044e5891b22de261c32d81e3082d057e08b860117922dc42c18b870596057c3098c0717c21eb41fb85d9138245bc0f581f31eb1057e08b8b6f16f22db42ec87ad091627244e1898f2366057c29780f70eda5a8c1408698970f2e443098b6697070ffc5eb8bb917de1e3c5c18b8585520c2a150cbdd05422e1a5c1cb7317da2e241508bf096ef30245e48bef13b630125b4c4ed26c103564a283ff014a536c86e811504ba1014c3f843b05ba5b7c03781170f365b141e38b85247e18040ba85990b0a190431e8b71211e36cc85b8bcd097e03548e290a893c32e8c5b48ba1175e2eb45d48ba70f1e184c41b96d913b627845d589672df616145d2494587fe0294a6d90dd022a0974202987f0876108416e96df00de0b7c08b826b128a11d4419886b18022ddc5d18b69175e2eac5d4878f17062dfcb7989c123de5b6430d857f17492dde1ff94db17ea1084600878917fe2efc5bb8c0305422e345c1c2a9011a676a150c7c50541029686e811504ba101416e96df00de0b7c05249db90766022052c117170602945ce8b95173e2e4c5cd87c5106a41fc31489d321de276a052c297252a02925c2c17108e92e0e94a96c493b74b2c5cb49cf8f0a1e2c602495d93b61eb212ec25d2dc1045608a825d241e04443d293452d450f161fb82cb05ed0a961be9a36822b099c08a806f022e11d41528863128a1802152c115080a01bc23a82a50cd22faa152c11509e6173c202987f08760b74b6f806f05be045c1ff864512ba18042ff918901ee5504b7185bd04ce67e498c82a5288e20cc42f88632e5a2e1404183c517062e1c4e78b8e878b2f6c1e28bff07ee34621e2c9c3236614c4ca880dc822b101408b83ff022a5e0cb719447100a21944318beb17b604543d0978307fe5b8ca2388070f7a1de4402886310be2194c3f923f106646bc202843b08420b74b6f806f05be0f145c28bff139f1e144e74b858c122dc42b88175238a03724e7c7ad138247bcb688c02878b2dac5e28bc10c26205c4f089c50e325bbc5dd82af1705045603781150613099c23a4277908220dc603411584ee05d408a42a185960fdcb7989c1123647bc8b7841703e65b6208ac3ff05ba01bc16f811506120a84154831e822b61fc91f83ff04ee045408b90dd33ee5624202843b05ba5b7c03782df170a0f1423480ab067a18f42c2886f0eb6273c06e43c587fe045ccfb9589078a46525e4cbef16f6184c60443c5ab12511c1e296c50eea03748e29372970b16542bf886b01ba4714d128bc917aa2f445c28b6d17a62f2ac4cc14901b9465606e814920cd09de86e923f33ee20cc085840505ba0b7cb51989907fe060403b83c70f361dfcb51804d0502590405582a5010609dc50b8a2b14260b2c3d683f7232967de08881d8a1bb61fc21d806f05be045c86e84db09ce068c12e9783241e044423a87a52d46521ccfb9345ac82492a86ec2dd05be4d1408890dcb0b714b4765494584d6616a262c945098968663278fceb0131eb44ed96d0a68b0b7416f987f08765c1c86ed2552d451016c3f843b05ba0b7c0d484052e0e068cb5184e724a91016037840504d611d43349a269c2713547094405835261fc21d82dd05be045c1ff826721ba5c1c9a28f570c02550c2025589ac6a536c90d53458352045c9a2860105be61fc21d90dd2e0e099cd135345a1ba0ffcb71980903520ffcb7194470f420b7c40387d125c14376037826730fe10ec16e96df05be0ffc1e3879b2d4606040238775022e023c04196410b364d1486e91c501b60ffc1e387a524965a8a9a2c1a912ba5a8c9548469021637a405582a500561374271863e88d3135426c863e88cb4c4c83f4405a4aa5b8a16ec43930fd01be1cd806e84ef0ffcb96802b2d46011c0c0406f80de136c16f83a50645042e1ff810b2b1101bed10859507fe4d1416e81172f3a4d84085811504ee01bcd1082df02ea10142328469099e51acb4a4405adce160c0b88405087a6872c2bc83517e15a561af827d2d2a0c9a9ffc07509f6615a16ec3ff05ba099c0c05305908241fa16ec3ff078e1e94b4596a284ef688404783ff343109460cf8251325e3f4c84799cb210109467008e51339638fa0cfc0c91b9a64bc75c406fb4420b7c1ff81a9074a68ccd1c806f2d460f1c13b93ff0f961e94231965d033d01bed1981a934420b7c08b83ff02165c1c0d28251343e137c27184d901924c142c182dd00de657c25c9361099d68e6d1981a934420b7c1ff8267011e03140c0810b343e5c1ad19da2107fe68e4133808f344e68cc0c05a39b45209ac0b881a912ba) (ReplayFast.packedGroup 6 0x3dea47fcb81166e317c4868c4e90930ca483f9039071a23fc5988949171e31c459f8849166706142ee987e96632cbc5c48b3b18a62436168890c965f0ca483f903910820e3447e91f90df641ec383870318f52cae5978b671822302c5c58b2a965f2d1c5ae8b2f166630546208b7901fa10ac8c88c49166a5ba2597c78716622dcc61a8b2f1826464407e842b18760eec59ad6ed12092cc65988b7523224c145bd4b31a0fe21045c58b3123222cd25c5c78701fa472cac54b5d983e306460d9191260a30825a3d221132a264c48389c107725e1460f43b98f220a3c1dc4b3d90561cbc416860932c6290459e8c43181e3074b0b8c3c967b2d1c5c58c5d167a31dc07e99f5025645f25a3cb4717ee341c5ae8ca1169e2fca5fbc42d2c2e328c5fd8b5f05962ef6cfa8bb58256440a5a3cc9719662ed45a38b4f85962432520ca4119522d3c6618bbd18c232ec095878701fa2fdc0ac88411172331448387cf23220ef41478cbe984b1f6c8b890e9105649ac2e38027310e485a520ca41184a1f6c8b890e910565144c43c7090ec161fe07e878d3259615e405864503c210d430982350256566c31e891905d63ef2bf2d1f12fc960663a182e10e91602627686a50e255f86276849aafb31a0c36384870055275e4eb850ca8ef109416583ef28ed5ec632996eeaef70ab48a348b18ca622c49c056d5adaa59ba5eec2d517b95d2e2df8604ae8733ec67e884319955cd626586bf2d1156e6adc9440ae571a1cba58602ae071cbc43956fb8c9a5bbeadc964c9757149c5d556e1a1f21b3c488801122253416ba197aa836306c47bd4d03929e0ca48ee4cd19a0634144218cd0adbf1d44aae56d787b60f5c11456cd82060eea204c4090816168ab65c6ff0e1613a2925d4e333a937b619c82791bda492ab63c43708720c9ab52c4e509ae00a4190839b087211d423796a307b240ec1bc56a38fe21fdc94d46498b521f8c324565f84fa0dacb8a561d867a1b8428183732e2a0c8c0108029017e066c8ca54eb867a13d43708717009a511c8a492df04f2492c1b794eb058607241fe91acac370bbc019889eabbb012c0e493e301b956ee260921eab1313cc0555581825a0fe4165957392322734ac555678272683aaa5c42d082a07f43a0c8d1124518de3ea87010e1659e443b9a070b9203cc3a081a10c6e4efaa7bc4252ad11dbe406932f0e56134435a861d0ab2619a33ac7890f8219d43b7548d815e548c90f53e3868648a29eac6470b52586a9e5c1a11bd14e3e3239676a6e718841a4880b0e9129be19b8a6f22394d161969038a59713049f1525786e666a2907c4c32bf947ce07581c90096552a2f2c5e50e2d4796a008714a3370724ca351958dc213d427451798f8a078a603c2d5180e0c428bbd12f321543760a180669eb3009413f98ca9bdb4f2c1614de78dc213b496f82790d4a0154bd84dd586a620343954dd3b2262742604c3dd044a4712603c3d706f1301603a86c1096930061a489a9867a5c524d0c5d32bb9240e34393d4913f0164af7889f222518661a989a11352269c30c8947120625541838389107e143247ad6832ac6142ccc082e905e2253487c80af086204ac47a4bf9866249a2444c09712211f1e028977a8dab47bc3e388890daa20520f5c5d9046a20dc0f54bf781fa05648cd94d28bef17dcb954bf58f025b5a4b1c785346a258c3d74bf187e61e14119957317df45dc8ea4be1908e2f825f6c23901fe210cab483d12b012f9e20387ba8107020c06f492f847a1774497957a97c30fcc11e95671a3126363c2851113192f7e222938e97bb1114c0c4bdb8f1a0ee25ecd7e122ee55c25ebc5c50c712f4e11f8429107e056440b91ef116d2f36096815c9797098c5e4c0a703bd278e30d8435346a5b644b589e2978b01e40aa4bc387e222e449590f102a92f063cd96c6977f064405c822288cf1e6c20083c88287050c2334bbb825608d4ab84bb9825a056a5dbc12d0a2204042af917902b52ebe3c8828f2c3a0bda3b5c78b0776242c443895f13b214cc3b587e8975b67cc8da87148a7f511c27986a5278e14fc2fd922c97571a1c5bb494b8d9e252a5d4c527242525de2d4864712ed2e9e2c6858710f122bea349239115d2e962e999969747621c05f4ba1859a24225cfc35329f52e7626196828c3326844a389a9120643e41a98307222602cc1c496b70852564430c96cb0f92597a5cdd99711252e5e0179504916322c42864b958c6a11240a0882d0ef215c25c9c4c3006a0164285956333025a0c4a682cb07ea43e48a880af11ce2e46218812b22dd2e1e2619980970b016492b4b83ae6a1ec23d9c8410f652df67de86471f752dde01d91e509292dc601f948c96df121424084d70c06155a5b6d9410645286e3ef929a93c310ac20949dbae061aba45fc43d10aa11da20bc8bf082e37b46ee81ab1bf925163ec91148d3306bccc545b98bbe2fd220bc4171bce375220bc1b9035e374a202c3ab06190ffe06f98f501b50c26195900c85bf13e426742ddb2c2392c1968e0e85670794ada42a189c600aa13bc0432451020e06d8083017d09760fb95ba8427135c272871683e713b425040a589865f62037c3ff00de02941ee826708dd07ae3df8613086a16e20f1c42d23e5057e30984352db1045e50d8a21145e2894515878513b50456513802a8217))))) (q (q (q (ReplayFast.packedGroup 6 0x189675c908f1e5a43cc7c3445da67a133a15cc04d236a419c15c8e2a85bf251416f84e885731fec3e78051009a0064aa993bf294a37a44cf422788ba089c2309148844f1c2c22e87cf0572011c158869d0d4a1bfc386879d0e0259e45ae822688bb1f3c34e86ff0e161e7422e8827103a2d6222ec0470562013400b870d0e0211748a5843d088e49945af445d909a21443fd86ff0e1600743128051009a1e74380845d21d2685c31b9a0703be18cc12d85a288bb1a94386879d2f29089e3e78051009a0064140873b08ba46d4aa993bf10661feca5282268e770144023804d003a0a045b088330ff62144426873b0e7a2dac274473b85022d9c39d8b6b8b92089e0ee8de917a2089c5d84b6787661d1c28180d896c31f3c00b8b5922761124223837716bf0ecc06c4b5db44a005c27d84b30a3e4ff25acd55b003a20ac4a2952896af492c276849c96ab1ab489682c096a70f7440f86c485c701ac17186c6843b0cbc5cf8353000208725a8c4cd00925f8427694910a9214ec9a984df29761074873995c969f43ec9124b4da3f225cc32987e32ff24dd2400c7cf0f2a213440043d18c1e47bc8a696d907a2580a5a5c3d707b202e4b6b83790c121c6c409498f88060eb48fb4769851a1bc43c496f51392270c4c7897f0d2e1da4b7b4b4784ce4a42403c7d5100d2d163cb86a896872a244218a86966f1e04ab487af07a2467259ac3f923622ada56ac135089218b411291711dc219c2569c0fd0776242c4838885125643c40ac43d387d61e4414783bd175e242c1e9888517892ade3c287b092b704ac213916e91a30fd4bc2476b8a222ee44ad85348ec710e41ca84768ceb0fac07e878d238d14be42f8be6848f091cc758ce8848f1e6466c87950f6a091c2978ad3199114be3cd8cad048e2d4c1f5879919b204043da879719c21e546758b472b0a24144858887229a257c33a857d19be1764422876a848f091c619859719be16145a642478f6a091cb738cc8848f1e6466c852f026a1e54675879b195a1e5c670877f07ce2f6cb7e96cd051e03dc5ea8c6b048e5902297c1350b0a336c288879519d61ed42cb8cdf0bb21edc3cb8ce10f3632b43bf890b120e221c4af892b13b25be4b10852f17aa03dc123818100ee2adc0b582c70ec632745a28bdd199231ac1f388d08ec72adc3da879b195a5b9c3b183e719912ade3da879b195a1e54675843b0882332465c8b43156d1d8e09a87b50f2e33843ca8ceb2dce33245a18b350ec640cc1c0981d18d52b4e5a28c9d0f3632b4675878b080e2d4c08083eb07762414485888516962cdc619467596a61e2c2938ad315aa336c2ce8511025a43acb1086450cea16a4a068620969745343cd8cad07d61dcc4248bbb19c6337c2be8cdb239a2e4425182c70d8d2d1e5a381e104662d2c66c85890aee337c5a6ccdb0c7a623a5a5d17f195a0fac3c98bef2ae12d1e095813116a6161466d4b45a2fe32b421c840717ce1e643cb8cd9168a31ac1ca82d508ee0f8c1859531045a049c1408bd916a52d166708cad05ca0a3c80682bd071e61825a1c40d0b2e459466f884519d52d062fc8b3c967f093405c80da967b21848d34b39814e036a59bc2552d910e8620183a108dd2cd621284589667053cb0f4b31ad7e1c42597c79731d52cb62a1860096571334928488191020282594d46b09712c9e3cc8be683830f544b58560837f06fc0d881c094830fe4bc249f9830a552a036c06d017d252603c88d0921b0a3c03c8ba0877306141dc4909820603fc4fb48ff942628641478a2691a31e44147890890930b445c8482db0761ae2399c78723910ee6095954a81530ec421e88590772479c98c8255184a02a43af462f825659a2054c7d90e6a1ccc054928087730ec421e8859235246e48f3931904ce0954612847107ca09b411691ab089a20b4cb1882b0c124aa439780a90772290459e86870e064644903862f109233e46598bfb16be310c5998d0a9093212483f907b0fc621047bc8c37030a2fa2424cbfd188a32945a78b608c5f31b45978c7c87730ec421e8859235246e48f3931904ce09546129963105602a4416847107ca46ac1dc862f0e061d82396d19d0f6118be38d872d0c5e305c6138c2316d62cb4910828f132a241cc94462f859a1c6c3178cc116a2326c910812b11a118be38d862f194e48843c198348c5f1c6c424862e91a310c49de462f859a1c6c5a68b4113f248842189217133a18bc48c813116952126166958b1382264c5c8922119311cb66068b3918c6315c628878705a22e44c19470980824e1a1dcc3b1087a21648d491b923ce4c641338255184a658c41580a90e5e1c6c41692a90c1211c41f2826d045a46ac405844d1656212447f870307724a6c90b828912890ee64168c2532c620ac0548707240e08b438d8b2b0e5a4aa4193801b0e060b3438d8609004a00a408d92170c5e0ee438488d091ff0ec447f48d191a22d1247fc8590ec12346216812b12320f544ce896d11a21ae40fe876d030a15745d94709885a1c2409588fe8e1310b4384813111ff246446e899d123e1ae43b484128e132d5c5ac8b290f4646945aa43b9859a48844ce9669025604c41dc8b42815302a43849258877348844ca89070771212621688ff109224345c78c55167e0b445de490d885a24345938b7f02560b44ab9490d830a) (q (ReplayFast.packedGroup 6 0x4b42118159116e246c8b7917905a229145a18735184132e646e891f22ad094e224825333c132ce2249718995b06a483f844d003a009c091811d22fe3074240848302ea1654d128bd49953165c0494ca39616122c5714c539e42314c8bf81a920fe210c2268bef183a308c64881b11946329c57280ff183648343d28b0d091616545ea4ca789021214652c7a70aad328e0d4907f183a308c648844d17de138c26b84870902121424186050f4e456c552866b0cba162c2c38a0b17aa08e47ad8dfb030a291411180c10315314e0d4907f108a328c62989090b2e2a440818ada9947210c2268c1d152e03f40818c1b0b162b92484c909151e03f44ff4c538b12314a650cc25157e2af441b8ab098db31b455c4c9d9e3606c47124c9b8b22046a64cc795181931c658e8845160125d66388974992f162c4fd4c9580726342648c4e3004e069461d81a09847308c421883d164931f624384812eb52d162438481168931ee1cf832098ef2c044238b1a98e331c4583883d160531c6423883f164531b658f883f160131ae2f68a4698c71e943584c6189ca00a4cb187db0649317e2439a2298bb04745e04c5796362c7c41a8b1c98ab20ec58d4c5389c61e645b74c51a0fe0074013811b024609ac2c88bbc971f00a400e879d171d313e21c98a4989300a49844c4589ae00741d280aa98871394b994c4182562f6261eca2d145621045124c3b8c5a45c21cec3a709ca00a41ce83209827121c2418c12986f297c58799dd153130d658586f1163930ce6198c35160e20d45824c35907621045924c3396422c8c41b8b02877328f45128aa10772280a613c48709061cc48704a6394c60a2c1468a92984b3094592883f160930964228839160d307660e8b21108e2c12611cb2310722c82610d07f183a210c41c85ed1645307e83f8abd157620d44208abf0bda2ac25f9d6bf17e5307642188451605306e505884313f530663ea9186982f095405f4c159592473c5284c138e5e1b0a608c3d92269303e24384831612473c52c4c0d8f9e4a6a3b5c3eb02021daa605c5d914491d8e136876297fb12042418091099d2fee81b8e2497ef2b3c568883515ad2d0e5a18a7897bb2f7452f4bf3890e1204014801d2b461e5c3574bef8902419a5edcbdb162d2d862858b6112992fa6145900c97bb293c4218a5c97b72c544218ab497ab2aac567884315a12f4658f8b1b107a2ae25e2cb1d1636210c55c4bbd96022c744208b1a97771394014833706492ece58f883916392ec60da8f74975f07bca2d4b8b971628f411f8a3497434ef435c4b8f8f420b025c5c23504662ac24ebc65513ad2e0601a968316ff0bac1798035241e123c2488063262a557cab1894d12a248841a790f9127a223cc1e899d26ae47aa17acb9111ce0bd25bdc6872efd2de60d88d7a96eb14b4afb4b6b8a024aba5b3c12d07f246c43d74b61a1f24bb25afd00d066238aa5aec4db327d2d6627585432bcd2516cac9680924b17046f2473d883a4b7a39dc5fd0232180a37fc03509865e3a319c9532ed51896bb0897d2b9d1676079967888bb0f641e3967a844f089c83980511e4218cc3128051008e013401686a50fc21a1c22e996b0b3a366a319c04d1c5518ae83981bd1e41117635280470c4a133c00b84f90ace117425c4625844e0144023804d005a005c00c86a50d0e18ac31286330dfe378471a852d09864e1a37fc6250c661bfc79695b3112a253c4c49a250a151bfea218f208c67421c7248f410986267c0d487cb2562636a315c7e10c4a41cc2cec59d1bc238d4728935509865e322cec62b211e1674796462b8986510c248978d1e9118966d58d231b36510c6a7459d837a25da292c0170032159429284df0965117600e869d0dfe1c2c49284e92b320b7e2e19678844f007434e86ff0e161e7431982df044e1a7427d959f22910b7e2ce862b0e760b7c3fa8047009a00b434e86a50d0e18948338b5916b9089e2ce862b0e760b7c3fa87fb044e007434e86a50dfe1c2c38687010d0e251439e845d09d216f4b3c445da0ce137c023804d005a0a045ae92e320fe11746c88b5f30163b0a5afc4df005a4eac02e8559340251ca5aecd231c7e4eac2ac91c10b352d6697380d88e7b0b7c3fa80170e79251616f87f5002e189439ec4b70aca59e2312c6a520ce011c0c5459d8c561cec16f87f50ff60144023804d003600b400c869d0d4a1bfc385870d0d0e459420693e92cf247042ce81a928be15642b286250e7a36449d5899f1c7d189671a8eb9211e366c84d8f2d2102018c31295451fa6053c32894708e7b1cf47618e3f1b4e3cdc85490f300b23e445a795451fb51cf625f8d231a72353c6d9806328022d3caa28d6a8c5717e400e86ff0bee006c00c870d0e7a18ac40494008e7b006c37f870d28021cec00c866b0e1a1bfc2f585f9228e069421f81a10be65b4c11481410a491cee00e86ff0e161cec274869d0f3a4c0a39dc7f50d3a470427e87f50d4a011cd1284df009a00b400c86872cf214942ac873b1c7e348c9d58e348e7768948338491126e25444cf81a931664cda31bcea525ce3ae2319d30309d111766488c951076323216fc6a5008e0b7c3fa96792d3a133a16fc70d0dfe006ca0042b999a6332c41d8cd6844f089c25d8047003a1a7435286ff0e161e74380868705be0ae422e84df340d) (ReplayFast.packedGroup 6 0x2c9483f82c5089a2c841f98359161e1e0c163983506fd0b1e0418b2520fe0b1460e844d16420fcc1ac8b0f0a9a2f542bd8af50f0617b452384270262243c83f8bc5090e120c16384250d962f745ed82d10ebe0e645a1454d96422fbc83f848b15ce5e144e089cd132645341bf85ed148e110c553854d0ae62bd22a6c1312cd2111e83f848709060b1c3658bdb05a212945a185610c125b721bfcbc50e361cd43978b4317b60b44155435981060b1459083f320fe30742268bc5164a2fbc241835917aa0dfc5ee842518262f6c2238b43070218bc38d854d31160be2317c485090618bc2528af50c4e15c41ef882e8c5f13940148483209a0c849fa918a888f41fc22682c501062c945e28c1317b6307459083f306b20dfc5ee842517aa111c39a882f0bda18243138a4715ea109c25281310381153647889cd11ce264c35c87650f6110965e282cd05962f6c6138b4286ff41fc5e284870906473c5ed837f05a22d0c39a8c6107321c0c3ac437f964241fc5ea84870906473c5ed84250a9a0dfc573454d8f0a1ec44e08993229a15fc57a84a50d7a473438d8c6a884b2c84506837f15ce2adc4e685a10906189c5ca9171148e18bc553437f890e12043d186af05020abc4d98a9886b3020c1628b2120fe30742268bc5164a12042418c13099e16542bd858717b601dc5068af515ce04b41ac8bfd17b90d663c283f3059a2adc8cc89cb08aa4dc2162c083058a0e4c58e42c581062fbc83f8b0f058a0d6463842c581062c3c5f782c5160a0d662c98ad10916162457342c581062c946098b1722fe2a641f381ff15a21634573824d23da16042cc877115ea2834cdb812d047e2a24ab8842505a245a2126ca99161e00a400e8a5f04270b04cee41ffa2fe2c3c5f78029003a122c573879923da0b0461b4083a0fe21142a6808303fe084c6128c7132c61dc48f6837e842707fc2a6808317de162410983590b26309c209857d088e1cd4cb185ed105e1dc43de87db0c12165c8f682c5049a109c3a38a5315be27fc3788ad88e8f122c52c8b09140a2bb4378c3ef059a04b425281c0858b29445608ac713fa2b0c54f8ac907de0b343c5812d0a22108c162435984262fbc6518358842741fc243848509065afc3cb91810b2e0e4c5d98ae314b62824589857d22b61e2c1f782cd15e22a8c096842322de24148ea917f152907fe2a6808320fe2fbc0ff82130b121bc43a38bb30b260e4c209474797de139426e84830afa17b465987bd0b2e164c479918107261d1a479c71b11e62b345288ac1158e2b0c397878b0a2260dc56448f391ee122c5418a59140a23cc57648f794fa294c4ff8ad911e70e0403c812d28ed1bc65f796bf0b26104c659877123d9104e56b8b1109162ba2109d07f108a2fbc2438483184a2a045ca842515d6084cb5f917f23da473c57c8a910f322bec1f38adb05a2122c5628599140604b4b254213a0fe0dfc63841ff8a9a020c83f884503fe31c45408a3d04260dfe1bf8af907270d745f9437f8d0e295c014801d22fe0b04cee8a908427109483f884517de121c24196bf22fe47b48e78af915221e6457d83e715b60b442458ac50b321bc450141ff8a9a020c243848306fe07fc1948bf3042616241c9917f239e165c2098add150628fc5848a93140a109416883e70de32ed4ac243938a9a0dfc0ff832901062fcc109859722fe16241c984138de241ea1c9cadd147e281452c8a93046604ac1458bd886ff020c5428a430b121094571837f16165afc52d859707de0b2c1c08a090466256c8b0437f97de122c1acc593159907fe2a6808317de00a400e8023004e164c0ff8a15143e0d7408a848b0b1228820ffc54d0106164c01184dd017e098c0ff83592d7e474c1d780a704261d820ffc1ff14d10d763818b4486b3164c00e8023195212042419a24849b28fc2458a388223121c2418c14810741fc421844d004613745158bc5183a308c1268083154a1f6ccb180bf022229cc13181ff87522ce2088c4e500525c42041c24d20fe113442184e5005210443e2835d1836020c1f783e717ba2a5c088967d0649020e83f88f3183a10442268c23148a109c5e280832dba189c579813106b229cc1c98413123e23740ff845520710d66272802906520c92041c8f3183a097c5228427089a2f1424384dd09062d0c0418a7306fe278448f8921123a23dc495845706b20b1c16886cb17b50d6646e81e906b123ce60e825f148a109c611844d178a137438d872f0e6a2f6c5a182d1010629cc1bf89e111e60d6a041c3a9014e020a1aec7c5089a41fc4218c23049a29142138bc507e208cc095835d11ba1d060ff872f0e6a2f6c1688b4283ff0b1c83f8bc5090e120c3658bdb05a20b345a18bdd088e5b741cc860906f202b40ff874108250d7683f8843049a2914213891f22a9093683f8c23183a11345e28843090611241268c21187618b45ca95770e361cd45528af317b62d0c86c87c505a22b54629907f089a2f1460e8c230c5a1124abb8bdb05a2094c09a81830452105405689212c8223dc5ee838106b92b5683f884318762a94610873521b2120c5ca8af3049a2b5483f884305a2314e50583f1025a32e22a6cc53035200740138cad0a9a45fc64d454d995a03dc83f8843089a121c2428bc5183a308c6098bdb0a9a162c2b9915b14162bcc55283f10472))) (q (ReplayFast.packedGroup 6 0x21045588259143a120c5ca857f146a061411789fa854b020c0c6917f15761e0483f88411562096450e8103157e2fbc27184d70ee21e9c3d28cb3155a18145598a350bbe122c5ea857b0ce22abc3048595026251fc07f89fa84b3020c55d907f02062afc12c8aad054a2f542bd8aaf058e1dc43d28cb3156628d4098859513f60fe455b91b7138218244c9837f10510b1e5ea929b0f7a15ec5578bc5157612042418c13099e2f6c2ca807713f60fe41638ab30ce62adc4c689c2858f0fe4240979b05020abc5ee8425232e0bda152c08304b22ab455d907f178a040c55f8bef090e007425d848b15661e944ed8281056a0abc5328bdd054a109453c96270e6a0dec3af42598902121408c85f5194906360c6917f0106063412c82c715622ae41cc822d15160d641c7439987262acc5f78591155a122c2cc8aaa871f2a2c55c801d004e27ec1c78aad024217640808f40871f0e4c5598481090a1e642c6855723da2aac07b8a4f00f20f4a1acc08304b206341638ab907262acc3c48103157e304c55a84e309ae17f42c887990b1a27ec8f68aab07d6243452742c784c60964041818d0b122ab43c5857d155e08b45f784e309ae287430285df04d228745568511003a009c24189fb023a03fc79a853312c2164c4608aab097e055a12cc26d0206138c24284dd090609641ef843d08762c1c524863f0ae2623c57b425984b20634203847084b30964081839d163e118c0c68407003a008c01382c7105e0d64b4a83e286b3138c26e820b2e010b1e2728c49071e155412cc103073a2c7c0148443074a4c220ffc4e309ae007401381210bfa07720c6d07f037e096483f81ff1082020c5588257010607fc83f884115620634081808306b22afa0dfd07f03fe21040818083058e2afc55881bf06b319948b841bfa0fe07fc4208083058e2ac412b8083058e41fc0ff8841156206361168263030b009c27181a7010628d454e87c520fe21045588a1d03c6061448f8923119a06fc2ef8aad192e10b40818083157e41fc5e2812b0e820632163d07f03fe210411684e3004e09ac0d4826d18662ef421e825525b628f40d08a0321d22a843e2842d22f20ee448f8609031a612cabb873515f60b44540426b84da09845124265886e46a20ffc10301062aec591843d03fe0fec2388083157641fc12cc3b104da2ef20ffc08315762a5c3c681ff04c231141d88a2b152e040c5918083157608b483f8bbd18a209641358c91148a282c8748de907d603f455285cf030a64b20ffc0831576040c591843d03fe4b6c50541ff82062c8c24181ff025604b45228b9515e507fe0418abb152e08b413086751455040e041907f101607fc6198c57020620d455d825f84da588a126c3fb086e11ca081d07f03fe202c6198083157a09b40814213823a37a2081d07f03fe202c62b8c3301062af408183b123d1040e83f81ff1016020c55e810307f630cc126821309c6135c26e86050ce215ecb648642849b084c5738083157a040c1fd907f03fe202c6198bef17ee122c58787a503160994126826b08e509363d2801d004e04748c9421383fe020c55e907f1016315c1d8880b20fe07fc0418abd02061e9c0c58c3307f6084a0c5c4e509c610dc50d410383fe2c8483f880b090e120c0c591cf162e30cc0818ae70b0e2fdc0418abd08062a643c383ed049a0b443b18a888317040c57381ff20fe202c6198bef003a008c241858717ee162c049818a849b162c2b987b1141a2bd44e0812d094a264c8b7880f0d79040e54c8083157a41fc0ff880b18ae30cc081825f06b1040e1638b17153207fc590907f1016315c619848114be0934166810305020a2c23c870314e9040e54c83ed0f0e1ec44e1890714be589cb35837b02050d660418abd20fe07fc4058c571866100c1d6830b050211d4116825904d6291c6208a0c858f07fc0418abd20fe202c62b8c33090e120c363825f87ba0f641d8821384da11da081c083157a040c0808a2d141a097c23a41ff901641fc16381ff04260d642c4839886b341fc0ff82130b122b8c5f78483152a15f42c9859715e22b345048ca307d65afc8c08a5b162601e42528bb684272c7441b8b0083ff202c83f84e309ae007426e8027042607fc2cc85930b1a28342c08b0522fe2b9c2fe8af50c722a64090860f025a04041f590eb1e7e25b432b88e883ff0e4c10981ff15a1084e1c982c7101641fc41b821315f216241cc859707262a4c2c98589003a009c090858915ba28140808ac7090615f45768359181e129479b4359803a008c172809322d9084e83f8837058e101c40584e309ae120400e84dd004e084c2cc85930b1a280c2c0917f15b617f45758639152204840808f491e82203430d8be30fc64bc47a88a3d144a1d44c914213a0fe20dc16383590a9a084c5938ada84270b1c40585890732165c2c4857d15b2007401381210726121c241821314a60eb48e78adf094a3cdc48491e91441084e5478029003a0b94109454d958a16245604359a0fe20dc5f7848b06b22b121ccc4e509c6007401385970f364a6c3ef843704ca31721accbef0916149c00e80270b2e45fc4fe8a8d0242040479042c79016020c5f7907f1942162455c8aad058b0e4c2c98ab309162aaa041cbef20fe1134041880b107232846118bb30b2616241c98ad115ce122c58740838106) (q (ReplayFast.packedGroup 6 0x43b23aec18515a21d843838a69070640e22bfc57f159e219c9a8818515a115fe1d7857f030a2b444ed8ac70eba2764555475d8f060614568907f05ca04441d783f3107a1ec456b89c11386560c6068993120e29ec3d082d1151a0aac86d871b14d21c1c3ae457f85ca0444419886d10c2215c5558ad115ae0fcc3c087bf08521ebc4e089cd23de4614b6d88150d8e1c6c53d83d3146e186c561857f324a27f23f6c9db15a206143c0883310da215c5558ad707061efc2148a690e061fb454696f3298a649c4e0931f23de1b3c40a49db90c21e7483f8c0d15ae20f412f8aaa93b309b423a49c7890e686a4d9c7f92535263e4038324921b2434a6987af0f0a2a3a4c6c42908462aa24b1c3f312c5260e24384810e021ac22fdc1190bf5259663b8ab8923b121c242891c92bf121c24287a10ef92526557860f157d22fe45f8a609257007401382131441248e00e8027260d2486240801d090a009c8df8556923b1df427180270faa1fcc0d28f56921f3154580490d822624163cf85fa91ef1e7c60645fb890212142fd855691e7453487548f1890e120c3a186c2917f22fc3098a30919b062c237413f94ae2be454882cd051e04fa45fc6090c1e1d8c52a48418c12184c3078a470ec62bd22e9c5d309a51fb615a87ec901f139426b870f29b61c523b2c7870ec91d0e272801d00461374013848330325f643a147ed890e1204631479996362bc45048a9515c604045b3476587da55fca694763890a120c0a085708eb3138c26e82070c7d1d1e591860f16051d061fc87ae8e470fe41f88aba87a306144198ab1155a17641e889830cb519460c2883315ca27fc1f986508de310fc96f46c78e46565233ac2d52ec9195e55d862f154919463c0812d1ab918be3e290ec8c5b020c2428483028215c433198128107020c0c28abc820706140818b248c4f120424184ce8beb30d4538458b8c222bda2b0c18510662bc458d8b1f14861e04b7987bf086a186c47789c08aab108c22c44bf897e55220c5c43d03150f4641b83d08a9b09245df452f87d64752252c4f5245911de0359a2a88c71334b164447807612420afc83702bd10de27d9734885b0fe455b424b84965e5a215c33b1bcd109620388be882719744e343d580965fca1e9c39730c50ee63ca852e875b13ec60241858fc20612058c02f01610e9e27d92c8873b0bccb0a43998d9e57b21c7c4db323d0dfe26c94e486b31334a4842c789b6533a162c4eb329d0a9601c9830802708b4009425388fe61720c6c28d201906160c2818d08ea094c0c2825989ca00a4c564253830a0e6c0c2818d08e909365318a59149a0a4c5254247831a06142038103048e096458f4247830a0634081907f09c6135c00e84dd004e093412983b5054a2c1c12385990b1a283c2c085fd15d2048408086390bb23bcc3288f3e854b101c1d891f684a7061420382a5020645fc54d424d830a101c25d8253054a0e4c0c2818d02062fbc27284e308262a6c3cc824d14350a960c2818d04b1094e25d8185080e06341c9810317de094c293841304b310f42394253830a06340818be7076a12ec1c9840717de00a400e84830f32104c8fb898f074e0b045298a63203d0616081808317de2afc0c28a8b04a62ae41c98c1307322acc55a89fb07d609642458aad0f3247b452782cd12910966041825320fe09645588ab90732061427184d7155616342fe8659071d096612980831572162455682c517dd094e041818515161e340818abf20fe12142418bc5157621041f68ab104b2094c5578b950ae215fc51a857307be27ec556882f2aee475439a8bdb120a21245a14253a0fe020c0818abf030a2a2c3c68bc515760fb44208ab104b245c454e87c5058e0a9460f82530e6a060c5a1842b17061052152c2c701062aec83f818d02062afc0c28a8b0f1a2f141f68841156209641528bd5146a162c5568c1317b6129489891cc858f41fc041818d030a2a2c3c68abb07da21045588259054a2f545f789fb287a2ab4163867085ef07dc7ad42c79516120c2fa8547143a03f4b0742a58af619c455785cf0b2a161c4fd8aad02024754b10895f12150966041907f15762104558818515161e340818abf0c12189c3168aaf146a04c412c89fb054a2f5417b90eb058d0bde0418abb07da259448391d5058f161c55642a581062aec1f682a5153a0b1c4b589cb2b150b1e0418abb026241fc5e28103157e15842528ab52c7a1cbc22342a58262020c83f8bc502062afc24384850fb6456c22199630e361cbc5a18bdb08620b4446f83d5133225ac15590eb15661e8c55642598106040c55f907f157621045588627155e18b451a81310c12061454583ed0b1646dc55641858206020c55f907f090e12148bf8abb0f0221045588259143a0a9494d915b0f7a2a741638aaf05ee18243168a35030a078c098822f123e27ec4b3858b21d62ab217bc083090a121c0818abf054a456c54e818d22fe2aec3c0907f10822ac412c929b0f7a32445e28bef05ee28d460f844904a6088c38d87350e5e08944fd80ad16862f6c09383f908560b4448c8671226627642e7837b0fda1bb40a442f7890a121c0818083157e0a948ad818d22fe2aec3c0907f10822ac412c8a1d09c6135c0f08185045e27ec2c586050ce10b1e24284870206020c55f82a522b645fc55d878120fe) (ReplayFast.packedGroup 6 0x740d0825725361e7c09184d7003a02ac27280290f960c843fe839f07fd214e3ca929a909f1394014826d10ca4c64190839b08e906662438481033120ee1d891e6905b007405392c68fef1214241859f04de0504beb85708f9f4f3c32997ac82171394014810b109e560c21783208217009c3e7895f08b6120424184cf011e007425d8bfd193223dc090929b171e042c3f0900d049a0ca43fb98f5105a622489086f915ba281454989330d6a040449e8f370c0e39ba3fbc10b0f9e257c94d8b8f193240341268027003a23dc09087f70ffa41fc41d885191fe2424790483b814e2f2c0ef826112c920b61268329004e00740908483215e3d3c484999111fe029c72c46f9a01a0104c4486f915ba2c3452c8a0516121b3c33c842d059a20b240bc2cd22d1204e4ad88b68fdb15c43f5c3d320f11fa627280292d461f541ff839187220c9a3edc029003a50623e0c795090e12143be87d5177611d23d9c48107520ebc3aa847918fa5e8a3d8ca7714ea29b451989e314d51eb601484e5264d0e0663e8481005200741c0475d89c6009c18b81a48e331e744e34657945e28ac41e8a1c8c5f42a486590c920b23b4c728832f06a600eca1c4629849a40322eec57107b60f7c238459b8c7e15c22aac78307e620f43d88af70aaa283a2c5c78316cd15fe4b2887720fd15564e5812d110a056a22fc90f163d116e03784238906108625e906e87a70f4c583858b14910f4e1e98a3d0c1e28ea1e9c6130c362baa1e6c3532da90e0e1e6838316422af45168af5141a1c641f9812d047246721c1ca2916362ae41c18a08879b2c3c5598b0d140a289c1c1c3f304722cda1c0c2bb08f10636271818c853b1e041f9829d0f5d097e085823d815221640c28a752372463c52f418d8f462dba0afd4e1134a5fa208cc487090a1e9c08c915b0efa329c3de85cf02be0fcc5fa415f8232329c2e78b0d0f121fa44e9891b0cad044e05383fe82171e74606406f84be2b140378aab159a044c0af8acf108e0fcc83f818d109e2b4408583cd125a27143d9410b95a22aac56783f3108e00a400e8023004e08f411b810b146e1ecc4e691850aaa2a7c3ed956e859702e4190418d95562b140af8acf108e41fc1f98029003a008c0138873031a08f411b823f021628dc4fe97832b8a2a344868a9f234224c20c6cad708522b14567884720fe0fcc243848108be24b44e28d1915821e7cb51903907520ebc354818c82bf2aac09a815f15ad044e566806f04be0b2c089813590a63264041411384be01bc56682cb15562b14567884707e641fc4278ad107a610843d989c1139a246c8c28383022655d451b411384be2b140378aab159a0b2c567884720fe213c56883d308420fcc24187b31382246c1c189c312fe1e044f684e309ae11ec014801d0046009c12781130c06042c2ee87e91fae1f043e195212f7d044e09a824f02260e021c1c029003a008c013822d047a08dc0858a37022604d41c0d64114a20e0c1c08a6914f60c5c3178a9e88432b3c5688aab07e62b144238ac10bb234644e58987084208dc51b862d0b35108656284850906196c304962a87a716945628acf1556211c83f884f15a21e044fe8741139a461411f83f3090e1214ab594f708b628dc53d8423245e2a7c1e9915b062e1e8c0c642cb95562b14243848115ae20fc214907f02be2b3c43983f3059627f42d2823f0f3e116c49689c52d461d043c186a9158d0b2e5628ad709c613741658ac10af218e4561860f20f10b2e1f98429107e00a400e8023004e34645f089c1139a042c8c29579046e28dcae28629153d057e41f907f10ba2b440af89e5230a277c4bf87bf21de2b04210957b047e0b2a210c3f1059716444fe415fadb6057c304860f146e1d8c561406f84be01bc08882cb087a214496d8c0d0f3e1e542d242cb80de097c5628ad7159a218c83f883b07722b3a12cc0ab07fd04e61cd98ac82230e6c12c406f95a206140378859159901be56881851066097c5628ad70f7e01bc52881391586183c3ae8ac90afe2b3c437878107621eb44e091ef0d8e0b2cb6c8a7b146e1084088475d82722b440c2875d15ae2b14561860f15a21efc0c28833159e21bc1fb8c270f6629ec4e0843311dd04e65688ad70f7e06144198ac502722b243ae8acf10de0fdc61387b314f6270421991ef102e057c3048763146d1d7643488f082732b440c281390aff21a4566413995a22b5c3df818510662b14567886f0f020ec43d689c123de1b1c0af8a7b146e5f9c088c255169611ba037cad115ae1efc0c2883304be2b141728403159a21a40888acf0f0215fc03789c123de1b1c0af8a7b0fd628da037d4d30e822a344fe813900dd15fe5678781030a20cc561860f12ba1efc0c288330d8e0b2c4098a7b146e1c6c1e9425f84be2b3222cc39726950b2e21a861b2db1097e2bf8a5104be2b3c1fb875d106621b4430885715562b4456b84290f021ebc4e089c9138627348f788ed12fe4614ac382cb158e1fb422c42cb8e361efc5678781106629441fb82cb0fcf1d6c37687e68ebb15fc12f8acf030a2b444ed818d085f1c1c8c5418d94a22b1c014801d057e063453442cb873e0ea453d915114d1097e5288487090a219c2cb857d030a27f45618ad107ea04b43ca8c0d0efa2b5c3de87d5153e10bc12f8aab0eba0e7c53d82cb11b6)))) (q (q (ReplayFast.packedGroup 6 0xa438082bf09ae12ec271848109ba009c241885d0dfa133c2c6917f20fe023c08e824d11b61f3c80543ed822e078c08583ed2d4641fc3e08c6c87db078c085845f2d4641fa08bc4810906116c08b8213819a133a08bc1e308b6045c8c4858d022e084c069810b03c646243cf84e509ae121c26e92f925361fcc83f876108bd084e313845a822f078c085845b022e41fc10982670b3225d2109c45b0902120c26781e308b6042c08b821307da09bc83f8029003a02441dc845f138e10bc15f96e50c510fb683f84e309021374013848304aa25d43dd88530b02133c1ed83d70faa18e406381a50455084e0f1810b022e41fc27184dd0f2a25d412a863f03c6042c83f879508be25d41d8879f090a120c2ee859e822f078c085845b09ca00a400e821310c621745fe96a30c4e023c069826f022e1dc43cf879d0f424b1c2cf87630eb25eca08bc45b0c4e023c271802708b6078c10996a3100e069442e88630216007413783ed0ec615d4304811d1bd2045a1f6c1e3042621742cf81e309c6042c26e86390426218c137845b2d46201c4e389210a4e138c01381a517fa12ec2408029003a120c26798f52412507c15f832911f638aa125c9f11456288c2c58a268427078c085845b04960b2cb5182128597120424180d3099d092e2718027034a06843ea825510a615fa109ca2908b6652404780771066121c240848504261e7c2c685570aea44f458d80f715e22c2c3c18b671411084e00e80270425078e165866f004e092c0f1845b0f42161c2ca801d023a0f2c26b929f0496078c3d082cb10c22474514424b8596116c0f185930496098c05387e912bd094625d84810906133c33182508597078c22d85930496161c2ca810b003a009c83f82cb235a04741318b4126322f42165d07f03c6116c2c9824b02160fec477424b88b6042c0f1824b0596009c2ca801d0b0e04748d784d70156138c5e8907f12be1f543f983e7834a37a451442cb804e165400e8587023a1e8401489c717fa0afc1e5424b8496078c3d085f909ca00a4b51898e8497078c3d085fb0bf2098c22d85950216138c2408029003a008c26e8027090641fc8c38671100a1f542c9857b0c86092c5e8890f0e02133c5fe8077057e0b2c1e596e301ee0f641f297d9077a26341f38a0b15e62c545dc812d102d0f9e41e855516210ef655d89fb155e04b459a42cb94c2297441e8a4e83c7120422d8483099e116c048807703c617e413185950216007401385930b0e15ec09082cb10ca47a406781de85970b2c5458a9b151e2a5c41e878520fe21843cc42cb881e009c00e8121059627044e189cb120e22141de83e70202283c50589fb107a41fc4308a0887cf2ba44ff8aad14a62b6448784290e4604b483f916f10c20b344788ade877b0f9c391815b077a04b456c43e7941627d4b35828f121a28121dec7930a5d0b2e013801d024217e4243848107da1e4c165872302020f9c45c8907077a0a045e5979304990b2e5078a0b059627ea1f6cae5121e534a1f3c3e7157627ec55783ed17710f9e5a483e71772283c1658a0a87cf2bdc57982cb907a534a0f1c45b0b2a213c0f185871442286450e89f10f260f9c2978101121622143138077177215ec51141e38cae0b2c26b801d004e046c3ff81e320fe1fcc6f480ab066a40e20f1c7ff08b6009c00e811b0b0e242432b87d50f7a1dc4165884f0c8a042c24187f90b26243c0f1891b04ae24c47878eef1dca5c8c0d78e651e221fd40a4493187520ebcbd1898311b51ffe22d8587109e042c3ff845b004e007408d85871212195c3ea87bd109e042c430859320fe243c0f1891b04ae24c422a8ef092632aec54589fb0f0a0fb429789072d59078e4988abb15162a744fd878503c65bac2974931969224c441e8a9b17e2283a498ca97154a1e4c1dd96eb03c5246e5228a35107a29223ffc909163e2a5455c8a0915c61e4c11c91730ff3164c5e8465788b6120424184cf109e042c42987f920fe2f4432b82cb08b6138c26b801d09ba009c047811b0ffe1c1c05586fd1bd11ffe013801d08b6023c08d8091109e042c42987f920fe2f4432b87ff121210bc8c888da921f2ba4572883d1559236e014801d0582093477e47f9821621843a187f9003a008c013890f25365a8c3ce88db0cde5a54c4c48db88b6024433788da921f19bc24384830d96116c487857b0902116c01184dd3425243e429884f08b60074013808f0122046c20788db121b1e7424384810052007435486af0e1a506246dc01d059600a41608669201a689c47f47f98596236c83f886125361fe43379a27145123de1d48c7a91b7042c429884f17a220cc165842f2746310a165c84f0216138c01381a50faa214c16588db136641fc477c42f17a1236e013801d08b6138c0d082570216213c0d287d50596236c42988ef067a6264047811b0122135c94f8199065212ec3f086b3167a28a448488f10df31be47a748ef8216116c00e802701be0ffc047870702362f4483f8a290ff61f2a46dc85309ae00741d48337294e2f4483f8a290cd2007401386b302461f2a165c4e3004e06943ea81a104ae139426b8029003a02ac46d82cb25361e7c3ce87f902460b0c19087cb072e23fc80642cb89ae007405584e3004e068427280290596036a46dc84f021641fc2718027034a1f544298bd10cae) (q (ReplayFast.packedGroup 6 0x68400e8267023a135c13685fd017e139438a871710b243a4597907f037e30f45738a0d154e2c1452380ff234502fe27284d707620e9438a40ab8046035427284d7084a02ac19e87150e2e21648fb818507f62c8412f8a988157008c055885908e902ae011845b097610f406a84e509c6135c00e80270e1e4adc05585fd017e2d1c09040bf8d0e1f2c4cf8e491bc214b40ef8a208157216c23a402381aa139426b8103015609b4436845b097616545fe86690af607ac0f1870f0e2a1a1c12580db004610e40cc87cb133e392470095d11bc1008e081886b04da008c26e80bf0876066495b87cb1796044a125c4e509ae44420f5c4810906133c067825083c702ac06a810310d6116c2408483099e63d45fe886d0af6198c1368a5b163a4b942b04199803a009c95b8120822728ac50989f1145e286450b8a2308665602055c45b0902120c055808f099d02ae06a84e309ae17f4240801d004e120c0558261023a044c2674117945627c45108385143102ae2408483099e035427184d70bfa045c12581e30316040c43783b117fa12ec27284dd0906464c237929b07b60f643ef824d0156066406081eb0eba1b943ad870304d507ae081886f0762138c24284dd09065f940f5426b80520074160885120190666014801d0f96066447f82c1201902ae06a84e509ae007405583ff03321c5a126c4e3090a137424181d9032207aa125c10310de0ec4271801d090a13740138483024204741fd992308de18fc1ef995283c7035427184d70bfa045c0f183fb020621bc1d884e3090a1374241846f07be10ec0f5c63f32a5078e06a810309c6135c2fe811710de2ff425d84810f52066406081e324fa11e20f1c0d50f521c0cb5241998d0e1f2c0ef89f1144228644cf81011bad045e06a8103003a009c31381170242044c3da84bb01aa040c31388690122045c0cc84071199066606a84e509ae00a400e83a5019e032438a8b45058617d412692e71c29044e22684e3004e03341308255034237a4495826b2546044c4f84117820621a400e80271782047413084070052007401381210f36203cb628c5f031611bc1d583a52655044e51781eb145904460808764821728442aa823513e10356014801d0216078c08880d520fe25d46369351072645fc21782c10c510356b5181e302160444089857f022e116c313879501aa066462f85810122007401482bf014e63d4272824b04ea0ffa125c4e309ba18e43a1848304920b2c1e9862e8333078c0858111022615fc08b845b0c4e024406a84e500525b14192819909ca00a41c8882c822f1f54429411388b6189c0f180d52d46042c27284e30052137408b863f0492571419283a90225045e22d81e301aa5a8c04780770e3221745fe810b090a120c83c824b0ae21d8c2ba812707b60fb411680d3022e20b43d083c701ee14bc22f88be8a5f2c0c56d8b351405117e22f83f70a5e1cb459a878315b914be507861313e5117e59186131489045e014801d022d0fb622d871917fa0354014801d07da0ffc053811687db139401488f68497116cc7a808f01aa078c08584810906167c1e989050492088c0e4907b33fa0ffa08bc2bf2dc618a2088c0d5022e0444431883a822f0354130845b01220eacc4c96a308e9044606a826102220dec23a96a301aa0984088837b090e12041ff80a7022e092c3ce86b12f461eb44af424b8052007415f900c8223035413081e3021600a400e811108ea217cb5183ff014e092c08b846f07f60aec80642599ac636b46b699d71a75045e14081992dca093208ac74715e503560f1810b09ca00a406a81150afe04e408b424b8afe138c24284dd09060f7c21d863f0ae20f4c82c411783c6042c06a81150afe139401496c701aa28a40f1810b01aa04542bf811708de248c1ec83db09ae00741f683ff01564adc194845b31320244047814909761f84272848709ba120c12587d5062e4a6c94f87490f3e1e7436589090df1092e271848509ba009c2418be50c7e1fb208ac115022e138c01388530faa1fcc0d29a2701aa28a208ac0d5022e078c085845b09c6135c00e802720fe117c63693190b1a166405585ff023a1f2c51440d587da042c26e848301aa1e5442e88530f761d5c3b083d9073e1b9206ac3ed022e078c08584d7003a035483f897526320ec412c40d587da045c0f1810b08b6138c00e80271066189c03b808f31ea03543d0895f138e1f543f981a5022a03dc08e8575344e092a08ac4e3090a13742418ca7235a167c1ed91f10b3503560f1848701aa46243f991c081ab12140f1810b09c61374241811507be035422288210fd9035608a83dd08b6023c0858bfd10c6103c013801d02360fb4014802309062434bec82c101aa1d6c1d48628822b116c04781e302162ff4431840f004e007408d83ed31ea20cc08b84bb09c600a401184dd0a5e2434160858b0c7e15a45f288070efe1774c128b0d15262acc08a8a0518b22b4a2eec55520f61954812458b80520074160845b03c6023c1f698f5022e1d8c83c84e3004e06842c58f5b304a3a1c0fb8a3e8b17193c2aaca25140608e4558452f88b6023c0f1810b004e0fb4c7a811709c6137431c85550a5e0f4a2aac4e309ba18e483c452f844606943ea86b30b3d0fb6b51852f07da045c0f1810b20fe588c4ba452f88b60fb45fe8707003a) (ReplayFast.packedGroup 6 0x2b9a0c5c0d50046020c4198aad155e2af44f18abe830b040c06a8023010620cc51f8a47148a1da4518415b81aa008c041883313fe282c4fd8a0f1402258c4f94139957e2c8c5748a2f17da283a08ac035170d044e4a697be821700d49c341038206116c25d86870902121c35787a30906133c04787a5004e007409081851e41040e06a80230106121408a81030f66042c3318873103a206cb3c875a8207045422d80d50046020c08184e309ae521c2438481003a1214013848310f221c433785950af62ff4267807702720ad4090815b0d52456c1a28bc90225056e15a80d50046020c419877f0f3104e627284d70e2a0e02085c45b09060354011808317fa042c09c80a707021d3c24084cf018206fc3d984bb0d0e056cbbf850b0002253487c8eb1222640e20add0b11db63fc48658063335504e622d84bb0d0e04e4085c45b0902120c267808f00ee03540118083022a12ec08184e309ae521c00e8027023a042c337857b0316056c3e580d50046020c4198a21139e288c51589f10a5a2d9a0c5c0d50046020c081845b097604542408483099e023c085866f0c8a009c00e811d09c6135ca43868703164a245b88ddc83171a1c04d87cb133d042e013801d023a0354011808309c6135ca43868710e602fc3fb80a90342056c20b899f0215056e26b801d2511042e27180270342105c0858dfc822b116c0818029003a009c2cc8bfd022a0d7415d815b18b9061601f977e82b703542718023022a04d404187b50906116c62f874f17fa0d742c9858109ba18e43d98481099e16643dc84bb0206135ca4387db02b6073c06083d504460f4c0c2818b1fce42dc769928d20b1062e24190a11fb23e3c4eb8ec0830b42ec76a8feb33ae3e8a0adc687027306a44cf8e2a822b116c2c9859901aa008c04187b90f6a317c08184e309ae521c2728487003a121401388750e2a456ca6d83450242044c0ff81df0492069a089c027003a048427183e68207149c343810282230354011808310661e043a087af07e627ea081c45b097657f4246402381aa121c2408029003a008c0888113030a040c1d8885908b62ff408a87a3227a1abc0c585750e060aec1fd813908dd0456014845b17fa007401181152d860b0425d85270e12403208ac15b0332044c0c2810310b20444434845b004612042418575022a1e0426780770b1e12ec41985270c9e06320ccc113030a040c42c811108b6008c2ba84e301aa135c30181391fbe056c089818502062164088886908b6008c24084830aea04543c084cf00ee163c25d88330a4e191c0c6d38715d6280c01f8b6682b70444089818502062164011845b0aea138c06a84d70c0604e426e8639031a056c7f3418d82260614081845b0222138c42c84dd004615d431c90b682b712042418113030a040c434845b099e01dc01185750b1e12ec41981112ba219545818aeb14061e045b3413989c6137409c410382260614088802301aa139426b845b02b621bc21e818d2d8606943878199003a00a41618103012210120d2c0230a4e116c25d818d035226f406a81a5014e38aa0d2c4e509ae121c240871522790636011811108b6163c06a8113030a056c43784e5090e00a400e8485004e06943d1818d22b6046c49194db0649069606a84d709ca1c3c83d80230222116c2c7857501aa044c0c2815b10de138c0138a09145206941168255034243a45808af11546290c09687c50c2227e20d2c0d50bea0e94089811108b606140ad886f087a00a400e92b707420b04c448b0a8333098400e83a5014e0e84963415b8b1a008a089c02301aa044c59081178b1a116a089c0d502222c14011845b02262ff42c78a5f141a0fdc08b8199161e23444e588850b1e283427284d70902120c267857500ee2bd40968bcd02b608b411d80f7145a329c5e48717020506661d884e3090e1204014848509ba120c89e87030f461abc267818b0aae15d4bfb847108de216409cc2550c721faa08bc0d50222008c27184d70c065b0c54c958b00461eac22d857501aa138c08884d70c065b0c54c8113022e08f4619411781aa272c4c38885139223b44e091ef139a008c271811109ae180cb618a990f0e09842e78b0508b6044c2c78a0d17fa297c1fb83b10976149c26e907f10b22c9431c884130ae5b4432d8a47154e1c24599854d078a2a22089c0d516390446011858708b502ae50480ff15c502a62cf97d70ec5008e2728029027202ac0548023087a035427184d7235611d4948846f1066216c0cc83fb080617f40818bc902260a0408b87cb144228ac4f881111431045e06a8023015202ac8d5843d08de0fec20184e309ae11d442d85fd252206640818bc90672044e2718487090212140138479201a1ea447f915b034a689a081c4812f4611e431440bf817e2b9c51685db160902fe5f18c0b144102ae13084e3004e09540d0801d04ce047406a84d704da17f401180ab08b606fc6f48c3d20fe216451440ab84c2138c0138255034243a400e8267023a09b442a8bc1048e044a054c02301aa02fc8d584d709ca035401184e3017e02ac08180a90e1e0984013825503420074133811d04da17f4116844d08b62ef483f846b29b606fc6f492a313e204ac08b41bf8902120c109411389c6009c0d084d70bfa2b9c5168aa7160a291c8d28a9882070984271802704aa))) (q (q (ReplayFast.packedGroup 6 0x2e9ca4384e502061c3c0138029015642fc2fa80a7017e2f0448440bf815228a2055c0a90a5a2b8a014c4d709ca040c06a80a90e1e3d3c7a085f5014e02fa013c02301aa02a4041887510f21ed4211806f174e007494d881b0b323c840558116803b008c06a80a9010621d443c87b5084601bc2cc8ba7020600a400e8027023a06a494d881b1032044415f80a7022f120c06a80230106138c26b80a9084601bc5d3948709ca040c387907b20f241cc8378e2b20fa16a404a803b17360272088c0d50046020c0548027003a628443c40a98152045c08c8023015204d408180d5010620cc3da929b0f7a049c09c811115d22b745298ae7155a28843c483ef125d04460118111024e04e40ab8027028e007408e80d5010602a443380bf08b61ed494d87bd09c604d426e85810c72135c2fe883302b61e2c09f8aaf15ee288c1f8892e82b72c94516884101fe3cfa0abc23b047e287209fc13901520354011808308b6120424187b525361ef426780770b0204444338135106604fc55f894907a104fe1f88bcd117225fc877413981aa008c04180a910ce049c05f84810906116c26780770b0204440a3883315622b6c2aa8b0515d628943c5851101fe14cc8d98bc2824f049c06a84e509c6008c05481350106116c24084830f6a4a6c3ef886709ba160431c84cf09ae17f4088822d1716064411180c103b5049e06a8023010602a443384e3026a137422d85810c72135c2fe8139024e3f7c85b824907a504e606a84e509c6008c05481350106116c24084830f6a4a6c3ef886709ba160431c84cf00ee04644198b0715622b6c5828aeb14ae278c4758a3d0a9a2a02093c02301aa049c55685d91579049e05480d50046020c22d87b525361ef42c08111026a0fc409385d90a5a2c9457a8841025a2f4a093c11107e202a406a80230106116c3da929b0f7a04d42c084bb15d22b64096860f2bee2f4a08ccbfd08b5044606a8023010602a4433813509c6135c26e845b0b3216042c68a0d1406283c31c8a01290e27fc2ec860f216d02a608180d50046020c41984810906116c5fe84cf00ee023c09c88731826049c0ab80a913fe282c4fd8a0513ea281c1f9811132b627244fb88ed0f4e569494d86930f7a0a72054c45b17fa120424184cf00ee023c09c802301aa020c4398c13024e055c25d872301522aec5278ab5022206144e440a988b62ff42408483099e01dc04781390046035404188731826049c0ab81031066056c5c5823f01522c0c2aa8afb0f02046409f415b80461c8c09384810906116c2678077020603540ad862d0aea28e456e8ae502561e0c396415b80461c8c22d84810906133c03b808f024e055c0ad80230e461204241845b099e01dc25d8a5d15e62c545e688bd030b23b438495a482b70354011808310662cda0abc45b0206008c06a8abd15ce2c1452f8b21141a2c3c2ba823f07de1e0c57a812d0e59049e01180d5010621cc22d84810906133c04780770206149c2cf80a902ae2af45828a5f164228345878a47046e23441f781271395055e22d84810906133c047802301aa020c43985270152167c03b883302b61c8c5c5812713965bc455d8a5d1606291458a959b059a204a093c987110a0354011808310661214241815d02ae049c095852d0ae228f4304865a82b7116c2408483099e023c01180d5010621cc29380a909c6135ca4381031066282c4fd8a03140a27d44f985d9046e1da48518fdf332206fc724413988b6120424184cf011e035401180831066215c2c3866f027227fc50589fb141a283c3c5811108521efc4e089c303d647bc4bf95870e361f9a09cc45b0902120c06a8023010615ec2c388570c8a133c04784bb106611ec391813913de2af45738b2115ea2c940c687850a2204b421491b71382185436a96928273116c240848301aa008c04186690af6161c267808f00ee2ff4081883302722ab456e8ae514a62b6432887830ed22d9c11c8a6b01ee2f2c510413980461c8c22d8bfd0902120c2678077011e035404188570b0e15ec334815b03c219bc32281031066139426b8029003a04e455d8b0d16462bcc0c58199177203dc2968bcb0e2e0afcc7a9889030a42920ccc7bf0852121c24188b7117247bc4bf95872dee1c6c53986c30752029c58a8b3f0d8e2a1a0c5c01d004e0474515823901fe177c779413988b61204241857b0b0e133c0478077004606344e0914d02722abc1de8511025a157c07b810101fe062c50e413988b6120424184cf011e161c0c689c123de2ff403b80d50046020c42b857b0cd2056c33781031066121c5f6813915ee29545768a2308521efcac387690e3607ac53686c3014e2bbc59f86c714fd04e622d84810906133c0478587031a270c483958517da25fc4e0914d23de1e2c06a80230106215c3228077097620cc23d8511025a2d9c875855f01ee14b40c5813913d610a43df95870c2a609c3f2418b88b62ff42408483099e01dc04780d50046020c42b85870af619a40ad81e10cde198c322810309ca135c014801d17961c5c15f98f52dae06141e18a92830b1204b91831882b7035401180831066056c0c58a39146a291c5228a3b030a1e145f68b670f62284407b8bca8317008c39180d5010620cc095818b0466057446089cd031a2b945908b2313c62bca0c6c0d50046020c41996f10222) (ReplayFast.packedGroup 6 0x9f4a52821b06f11d8e83e928d0eb11d760608eb88e8f40343a38d231c4617947244747a01a13d483986550e8e361482180333382053c78a82832f0d1d1e8068d910bcb56eca8e818a89af3f242f287471c5613d480680410e3612f49c3977f20e6030475899d700c666cc26b90590d623dc23a3c5e501be1d06b0e80dc8bcb1794020900c8bcb17947e48741097a56dc4a789350922123c3a38e2b207214443acc0c11d611d1e72d905f09ae030475944d7ab6e253449e90f9097a018ccd9948d21fa181c26b95be8e8317948608e4920a614440608eca8bcb179401a80411ae517967e48741097a56dc4a789350922574c80687471a9e348cadb894f12e60cf402584f50d0e195491481a90392356437085af0bc91d1e25e8fc92b6e253c49a849112a2223cb40910d1c4612f47e4828d0d0e195424484f50dc20cf438987170ebe21842678c888e870264a81412f825e21ea3a0d7bf12a2223c8059039221a363a396c4cd103a49ec23485c50b8651e2391c4ff0c290f7e1ef95e08e3f0cdcc8d45ab8ca65e921e9c6cf00c6025c23f850b0a9a558cc86894f129a0d5c12990f9127a16aca6f84a902620f4a38cc4ff0c591bf61a486b534151be60f0834926cd007600e8b6a8dcb0074b6545f7803a17da36ac01d27190b6e00e82da828700740a146cb803a465216bc01d05ad1b1e00e972c8d870074caf46b3803a446a358c01d28ad1aa600e98f68d2f00743e34657803a522a328c01d282118be00e94968c5b007493f4629803a5142313c01d2b31186600e95588c2b0074a594613803a51d2308c01d221d183e00e911c8bf7007487244e9803a13a2015c01d005517d6367809500720cc4923924911262254cbe99968bbf1b3c04a96ef2c9a49245d288928bbb149c0f945d9929a59ba2e4c9ad06925e822d9cfed1fc916b62d68329332116b68ee859b929e5efa2ccd1d91125163e49a84468b170074032827906764524bfb87c68aff0074c7c45618ea6449a2abd5eb27bd15563a998968a9b5a1c28545338a5a4e1a297c6e1097a11fcbdf977f129e1a1c00a99710e2d148e1a9956289cb4a641a484e521f914464f384e5aa465efa271c45d06f11376020977e89af0f3c1a59183055512ae806803d10fd123635985a48917253487c930e87270d143528392890f14b42f14485aa465582241c52702ea0f52240c9dd129911ee35a994c805307dc0144471803a452413c97f706da4b345ef90dc88df253c1a4983f09a5118600e914925be09e4bfb843f06f20f84b3d810d05b5117e22291db06f1116ecf3832488b30074277911b0b7a16fca5d9330816f0074026914925be09e4a7580bd016e465401587dd0877148cb3c44398a920f2a217c6e123c910a6ab08fe6884b24fc4488942884700cc4a7894d12a224d44478491091e01f414280fa81e71a6c38a87f101e5105e27795112c690fbe04b8033098211fc4a7894d21f224f487e94df2ca256c4b4083550e3e0d5c09882f109a65c241f740f3a9764ec4a2f965b01e60762202c09708fe253c4a68951126a43e449e888f21fa59442d6871f12210fde04b803300ba130423f894f129a254487c893d111e43f4a6f96512b6201f4168843102620bc446e8919119e267435c867909a657342d781fc87e722dcb8743ef91ba16bccc243ed972222da1f3c64733890bd6aaf82d109825a04cc083f505e90f4e1e981fc80db524c03643df89ce49ea1e9c8cf12ce15721c8c03507210f462d9984887930cf4c8d43c580ba130423f93152d025dfc4a782e50d0e54ba1e1d77f270e1e3c9f543bda5fe037216cc2d92d010ec6260847f0a161b3caa743a9a2a65dfa1d0c33d072758d429384f524361c5c0d4990487231304bdf96812efe4e1caaf894d12a21e3c2968673127a223c34b95b12e82264409683f511d10e1626097bf2efe4e1caaf894d12a21e3c339893d111e1a5cad89741131604b44794139803a13b49dc96df06d2140c6ca911b249656648ba94bb07c20f641ee85c902710e0e02c803311e90e063ba85cc86bb63a4285435b8fe24f5a193c5a50426168a16cc2e530865dfa165c6cd32fd0b0635698e2853b00740758053005509d639f846084d7070cb83425f8dc20c9a128c7a707fa0f22126c2d922e9092e00e8a6e81471fec27896cf0652028cae484e71205091e9968eb6847f4dec9a9423d83ee06d4a2d423b985230b42458c2a846f172c95e42138f464b620ffc5af137507ae293966c83c7018c9c4800528b9076ea919a02837f5434a0b41a78b825cba0d2c01d088663e48b8417d82fa0d6a0ccc3fd055e5e720c6c3f112b626d20c5c4c12215061622c934682b71e5c2a4966c82af36f4ce98db2827f02544d095e28273089403641359a4606f46a74127824e06b48fa41279bea3d6a08cd70310f1045e03584fb099612ca088c4c92bfd040ecac905881ab0c848a3941a817f207c3a440ab8d9e186437a40a983762eba041c647211d01be6ef8fd2803b2fbc08c801c8053191cb914023ab26543c255401d89ae139408180d501521c3c011808310661204241842300de007433185950cde15ec2c984cf00ee63d40f580db004e17d40538382804f42bc7f78ed93396432200ec0d50046020c05488790f6a21d400e88192535007600e842300de02a406a8023010621e42cc84e309ae)) (q (ReplayFast.packedGroup 6 0x1b2a42bc6e10686550426080631e5a514c0a7888b111e51949c5920b127a25440f083492b7e61f428783230ab2425432281a50c79215603b80ad01b91eae26080630b9e1eaa428d71f0291154e2a9907a904336ec99690968f8363d43e04813b2a23b623e0c7c102911d7626095330eb9137625e84dc8fef4bd481c47a9819e34e22a9c4f31f920cf480687a90aa61fec3fb87ed0182204c6cd47f789e60cf43fd882d2a8213043fb875d111e2544287864f211e204e2a18d05290d1d7602e84c10316514c78a45538f523f242a987f710aa3f243d48553102612ecb42875d09765a143d489a29027204c996875c90271fdc4078851067a1b842798d850a1e25544b788130fc25ed22a9c7a9067a55047e484c100ba1fdc41085530ffe214e32c864f2199154e02e84c120c261f44a68951127a223cad894530ab2154c78647f78d521fd42a18eaa8f530cf437084f3097a01043d487fb16f61c5a3d4c0411f921ea43fb885310ab19643278ed7018236e2429c041097a0cf437084f32b26253c4aa893512de124434387170fc217c46c98813207221460628d38902741e4425907e8be30cf406082770a0a17c436547f7897a52243fac65d09e61d2c19e86e1293e25e43fa8f5928011ea619e95410f521fdc0628813018a0104ce0814f1cdd1ea62e786090f51213e6d9932d211d21066c2932d208520b633487fb09e60d0c3aa97dd0e2a54fc2fe482186865504260805d102e5c7c7379453111e2544c3e8edc902f031476d48138cb2193c76b480f9b7a4cb484c4553a662150c78a869b0d4207542a947ffaa6666223fbc5cf0fee1fe632787a88fef564c4a8888f031640e23ccc03300ba1304ce080232b26053c4a7894d12a21e6449a893d111e5f24b2c95b100fa1a54c1747ed9a724cb475c474b8ffa66f20f6c05d098200d4ac980233382253c4a6814f126a24f4b2c849109521e3ca4040f381e607b471543a18d0e2ea20f6cfc903da41cc1d0874b0fda15a403184ef251a66ac3f4907c8fdb3f243f28f7a8fd7033c7b847e98c5241e23a5c75903d915a60679038874341ec8398fc9201a0e8483340678ad2019a0d7c47f0caa14344a785a912ae23644a68917118a06bcc1481e72f8a54243a547e79cea63d47b047e58caa675c91c9931296a60123e3d9d7291a07843e345e59dbe63d484e422f89fe18b430a911e83db3f24806822f0bca07b46c845e5a01a17946c843a1b1120e822f2cfc90bca40e40628eb08fb7410c0628eb8845f40347e490bf1b5608bc76587cf8eda4c52117cdab201a00cc4a280c520a507b6add894d21f243f449e965105a21304ad88951111e253c4b9939103d207b403199b30caa00ccaf7945505e208bca3d47c79e5e3e24a9e90908f8b0724a53476d8982018ccd98033012e25344a890f9127a223c87e96912cca5944ad895ef05a20bc448c899d12da15743b68515332e1ae23e0d71f1b811efe25e805d006a6704b28807d229e1242379c0630a162534ab190f905ea537a26bd6590922062cc53888a851b052425e8d771ffa2e0474a40f389ae03cc0a9c0cf1c55053600c94f881e73f24079865509ae0a348068d230066130402e95bb338225340a3814f127a3784b2886b5029a38d427693bb02a6396c36d87511b2a3734cd9941509fe39420a9c54b098256ec4a6893d2b62156402e971f1b9a4e44a9299b303c237c4728979f01d60cdca8b9244829b00cc02e84c12b762544447807d05d2253449e96510d6a43e432a99c1029a054c1d086f31cb60aac6ca899d1b9a599448c46f3ae3e10146e643a1897a56dc0209778851b13d41a18fc90caa403414680c50f7e366c69c921b00c606a41d084bb21c6590ca3e869b0a4e504c6a793b10de6358420e832306920e7c87e87152a2a22821d0c0630686486c32a921f33ae253c4a68d6112e643e449e90fd09520d242ac83a127ea0a5c34d8025083a4ec4a8b47bf8686031432a84c100ba56ec01999c1129e25344a8814f02a605344b990f9127a223cad8807d05d21e6c90d81a91d625994cd9947a8f373ae479695252bba3e1a146cfc90caa122425e95d32b6e0104267894f129a254449a888f0922123c29380c5051a34e4147cd4f33ae57746b0428d8d0e24f427a834308fe0174ce0807d2b62051c146828f050a15645338c8510f616843cd80e122fe1d54a1140f389ae03cc3d6c0cf1c9103ce26b80f31c911d9627f86270ec903ce27a83431f921eb406290871b563b2c90d84c100ba1b843d8987d21861d544c080f30f6766cc85b47b19b560174765894d12a243e4447993128a63e5caee8f408f5b3f2425e80c51d9640346d580630f5766cc3d4d7bf0f3300d402e84bd129e25344a88935127a223cb2c84912b625d04a29869531351e5e248877f8d0e1d023a3c1e1303d0e8637083a08e8313d4370911689af135c3a38e2b1f921d0402184f520ce13349bb939d0a4e41cc5ab877f0f0f655483c477f83723c823b4c37306411d9627f911509d11d8e0a799c08e8f135c7e487470ec6396c7118e491c6a4a3432a804909da13349ce8dcd2d4e5f843e5894f0a4e25ccc0290f71be2394428083588ec7403423f8fc909ea41cc3b19043099a4ddc9ce93530a4e152429d94131e2a1a6ca5d81b9007a03047528063296e416419e887f1ee2107414b8325004a) (ReplayFast.packedGroup 6 0x223cbe7879b0f8e3aea0b4c60905020e1484340b581e605a47158fc920e60e4c05a87ab018a1224376865508fe130402e95bb129a254449e888f2b625f3c83e86cf20f2156cc86800333821d6c5658afd0b26161c58c8ae1085a1e144e191b30a6902d637680b5035e21443fa41af818a1bb40a4906a816b1bb423f805d2b76254444797cf035e5ff44288f1b016a3dd20d7c05d2b76254444797cf129a24f44a789350dda1954140854121263cc43ae9047016a06bc7c545418a8205221c9cfc920e61c243e087091f9241cc32a95bb129e25cc1c9907a8e1341cc7e487cf0e3a1c243fa471d9f92195402e95bb129e25344a8893d111e5944be780b70e391fe601a97c88fb70e14847471d922e11fc4288f2f212216a405a8f890e3a1d0a05ac279009a072407580b48f9f1f3c0608dbc8f9f56ec4a6893d2ca20a0484c87bf806a1304b4082cd078502d694f802b09b202d489f416981e605a4715475dab762544447894d127a253c49a865506f65c7c3df906a82d305a47e4875d0f5703046c8475dac7241cc7909721062711fc83e97fd1ef505a63ae85011f921eac0b487f506261f063d480c11b751ea6a2392f7278e1a940d484bb0a4e14ec2a4950b284a1ea23d5c4f509de425a0b4c05d0a021eac18995bb129e25444b9888f2f9e05a432a839282d314047a7854b2cb618540b44393a78e504c1c94313809a42fc1a293c70d4a0c4c29d94130a92613c9ed84e88f5702dc84b47a98fc212923aec60905020e14384c0b70f811a360f0880b0c451806281862c8b93140c2a184eb0b761974a4f97d525161b8ca4c925b2a56005c5d141138a0613ac089454186f61efa26ec5010b910f2671a932d1a4503ce0798e2a852319643278e5681e703cc011829082c71b6c9e9402389e63f2401186ed0aa6058c031868d09ba07342e08541009e150ca95928b0c0a45141e44541b356423a26ecfc933be537c87c894d09ba5a1425d850a89bb677ca6f90f9129a1166bb5908e82c73f2401185530dda13cc806868d02c6116442787ed0a061fd4027932d2d0a150ca958d4f09765c344a788c5299635840e685c10c0a13a4371949888b35c743ed96852e3a01dc2798282879319a4986418f818a39ba0b1c4f302c64cb4b428d912e3a0a0a0b1c54702c61fd47554163a5a2075427980332e3a012ca5384c120823a7c7b6864f2e1a0dcc0f385b53382253c0a388c5031d044e2dd862c80473f2422c8163004641ec2bf900d0226213cc5488a1114a43e446288d7129a0f2426e80cf2d6a353ca658d6089bb193c26e96850976143a26ec1ef0c9e090c0218d8a84871fdc0f4d9ef0485044e2bf84c10066044ca32814f1e5a66d4b424113a11e3d24027854303e61a6c45786a126063e7c0e682c480471c6c26e811303d2008a089c063097a66cc81785bb09fe1974aed811289bb018c25e99b30e3615fc80680230cb20f24866416388b21c6c26e816333b220820b1d28300c63f2425e99b321924a0caa081d50096151c0568fc927c603740ba81630a8267242b8859f0c8a008c80644dd815a550403b80dd068641ea22cc4dd0c02116441046f3818a1ea222cc7ed018211646cd46019f921bcc300907b0afe031473796b51da64b0473e460180ba13047e4900d09ba1bcc300905d3312222c49e95b10ab2425c02785432a56451438490c90c9e1ffa384c4f30b761974a4f93952619180603b8fc901ba15fc300864f0eb91bcecec907a8c03116484744dd9f92403425e84dd0c021c2440984f30afe033c3794709897a1c243b6c1491db11c26279857f0eb21bce6a78d391b661accb8685c1129e358446294ca8d1b13cc30cc6e70c3118062e7871b0ff21e6226ecfc90a8e012c0ea928309ba180406094451db1180602594451b75137638d85cf0f32191432c864f0c02635c8644385806a0e121aec511097a605401a86f2852313740798fc90d1a0d7480687cf0522145e9968d9085233f242e7835d0e12403414887cf1b36033c42042918d9e018c04b847f065a0d4c4f38b9f32ea5a3c45088a705221a2c348828523f2094c4808015308a1f24bb385168e134034407806309821db4cd985090c8a41ac2a190cb12f24a0c7d394691ea10d767e48709201a1eac1ae8817265a3614b8f87ec902f205c42a80cf1d3d2156b8f8840902f3614b8f8d3286bb1c24806832d102e013cb4285432a5612ec343835c902f3f24384900d0f561fb43fac0c11b351eaeb8e96390f565c7ccd68e6e8f573c5498a894f23f21b3c2a3954125a248c419485a7231a094c343809924b63db2384c80f201a5c7440b905e8d1b13742a9d8d52019137606a907a83d312f438497bf09ba629c4a640d581e6154c7e487ab01aa07a4067882d1b3636fcb42992b09763584c3e9523326107a605681e90be34cb483341e9b362366a06acfc9201a018c25e99b301aa033c3848db30a4e1fd206ac4bd1f92018ccd9900d09e6035428886e1067a1c2426e85270d0e1fd438b85f11b05035625e80633366122427986e1067a36f4865940900861d2cbcd979501aa600418e97b2804712f403199b300825c8cac9802303d2253c4a6893521f224f4247849121fa56fc34682d121d6460c35c47ab8aa602b42798fc9201a00cc3d58855068620b43708857009e150c90d9399273e1fd434d85052606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x351a165c0cd03aa3c540ea8d4f0a162544447818b201909662409560835f0cf44d483230036511413196b0816b142c1fb900c8053026c251802701a214bc16580290dda12240d78f6f016a144403195632d523e6a0d7c6ed02923b2c24481af0e3609620d7c1af0502414c1e7c03f01c6018c04c847f079d06be03186ed029207540d7842d1e89154e76580c91b5514be2a98028879f5efcab1977f270e253c4a6834b0d12629c00a90f9127a5c8c45693df2b7e25b41e742cb96ea075477680d100521bb40ea81491cce00a4297806308fe5efcab182cb129d14be5ba852e83fb537c87e86072b7e10c4168813103fa5534467452f83aa635477e43c5b1aa3502014c0d1005208b42448557078a052482a854109c90f1629780290aae063c7cb8345006a013404c80e30789155e01490bf03aa14bc014886509ea511c1a281a90186033469a8d811abe14440718daf0aae1b6c6d487232f6d21960668d4a90c309e4217485183aa3d3a165c2cb0e851fd604b87f48a5f00a47cb885100ba00a40c7847f013214bc2cd90268a5f2144014818f01c6026402e803509ea0cf429747f580ba11fc2cdc4232f7d063e0ea8f408053214401a87f50a66075477681d51e9e08b40ea84f50686063c01a80292bfa58c424886870ca611fc2cd87430d9a1c4c3aa8f528feb214401a8533045a07543fa8f1490bf0754737455780c6155a42dc1d51e2921460668dab16ea0bd66a781d585ea600c17a84f303aa216417a81d509e64a7c17a80c310a1216694f882090af4c846cf4855806a017498a9681270e5dfc4a6895105e61e3c49e888f2b6258dca78485189e6204a420c0cd1043128c40bc09b01e5204eba88fb324125fb23cbc9350f2d1fd601a968105de0e423f2d0f904e2300487e47db89ae564a17ac09b09460bd401380cd0976128cbc39a2485eb0bd43e7c09b09461f1e06880268f830ce413c929708b602f42744461816e037217ac46105ea026c2518027039e1f0480694a90df91f0606180cd1d4a5c7469c46fd81863ae2230c46105ea026c2518027210e073c27780cd01a236ac829971d253e4032230c09b0946009c066809b0946009c068809b0946009c0e787c105ea1bf480687c708c2142c4a690f913ce52a484c47c7839e52a482146fd839e012c37e8d8520ba410c27793bb24361a1c194918d07051bf637e850b129a254487c888f13ce57d46de46fd845a1c6c3e3850b0e3625341fb90f9127a36cc87e86fd0c0d1f1e11680632ac225341fb90f91b364f7c2a5817126be358238ec04b32325112384c0cd004d0bd617a84a7819a128c04d802685eb026c25182f5004d10160a484891b0234d46d685110f3636ba17ac0d105ea1f0485f8dab045a122407b814920a61c24765879b21810e66c3884a685eb034411687c10912052417a8ed91a723a9438e812c85eb073c11687c10912128c267847f012e1f1c01a82f50eb62f3cbdf96832abe5dfc9c385d7059a14a42ed9693073210143d842f5845a1f3c80682f50e3608b409647cf8e360fdcac984d731aa417226bc035241e135a3e3c0631b0a36ec28898d52ac636f4b54900c8f83128c04d9943004d1ec61fb83908f573a9c69d818b1d351ea669781491afd0ea669998d51a5904b6285894d127a56c4aaf8951111e253c49a80352e825a0409682f307510bd638d828105e91e6e38d86ed0f361184146479bb1aa5c746cb428d851a40523c2c5c509d10bd601a805d0982142cab1977f270e0bd44a698a72e451d76c29929e8e7f130482b8ecf1702422a38ec09b0946009c06184c10136128c01381cf045a03dc38483d308fe13042a6850b12a2223c4a7893500ba012c755910701d639da384c4c10a16253449e95b112a2223c4a789350ad23a8c75a8035091e1244ba096810f1e588409682f3317915a6260850b129a43e49b7835d207d1506260850b129a254487c888f13ce062c75d83911d99139601a955f2d020bbc3df448b9a6258e4733422f9e3658e46c5402781e6009c715822f1f92122c27245358e7e21c2245c48b2d4d139697f8eb085b34c8c73e422f9f920b6403184e509de14d425d90e32c861a7c35399ab045e42da29ac46105b11396272908688c3018c216d6a92ac50b6697f8eca851f00d416c40b59cf605247c14027816a009c7158fc91d62025c839865520fa4a34286894f129a094c87c85a729be07842b4828f1b22105eb1c8f2087273584b1c8eec862758e478a428faa760c4a12cd087218214441ae9053019e36aa0b4c03f16f5009e07980b51c563f2401384ef02d21ea48688ed900c61f949468fa520ba033caab8dbb039256ec7a78951111e5f3a0b4c027217e0d1435292f7099a12ec7e480dd0f62105cc3e87552185009e0b48259051e425c25e8026851f3f24140828f09821f6cce58eb084b305a47e48ecb216e61a484341699f9205a41c9828f21a2096476c928d019e4172147cfc9288e10b414780cf08c23ae4946904288c3033ca2384bd2ba6118494699d71e2a07247b84461819e511c1a2804d08c239ba147cfc91b3634e4d1295d3051d10b684c8edb097a574cceb8f5103923e9a12cc6551a763674b9184bd2ba6078412c953d1aa10e4e0b48ecb218236ac84380cf0a22414a0d7cf110a2239b20b4c60905023f2403b84c100ba05a4add838512a2) (q (ReplayFast.packedGroup 6 0x2b40ea81870a8240d47aa80b52139061e03e8007038a061a0a2c007038a5122040c007038a05140278080828b01f400381c5028a061c84b871b09c9061ea22801b13520d2487e88a3111e14ba0a2c07d0e3608b40a2904520aa1ec4285414580fa1c6c00384f50d62414c11690430f62558482c40b580c6025c23f855c80fb001c03e804f038a0206a22907a80fb033417a8d8500fa00fc9c3852d1b5501f605a8d96800f02040688fc900fa01dc00381d5072501f60038081019e358201ec0cd01a2355a003c03d00fa001c0a29639018a217a003c07d007a001c0ea831280fb01f40a286f280fb00f403e88c9028a001c01481870356030475241ab9a5e158c6c14187807a05a6116882080fb051403e86ed000e00a40ea8d431cca05249968f0c828b00f4c9890f9056d01f601e822d0052026c25180f300fa05a406280cf27ba21440a28ed882d301f401e822d0946026c0798007005214fc82e407d805200f404080c500fa3b6403e822d0946026c07980cf018a0a042e78eb91a7207b432c882d1db901f6067807d10a20516a348dba80fb64c445088c503ca13cc11684a3013603ccaab81a900fa128c116809b01e6033c14085cf03aa3cb46a781ed0cb220b47a94081800e40e203ec0e332d2061a01ecfc9000e034481c4007800e01f401e8029265a3f24b1c8d9080fb0754790403d807a001c7e4807d00ee58e4376837b03aa6264796407d9ef6001c01e850b129a43e403e8fc932621d6203ec6ed06f601f4c4c8d5a80fb3f241bd81d532621bb41178149091500f6014803d00fa14fc83d403d807a001c0a2803d00fa02041bd846e828b01dc083c37b01b9020603b800706f6118201ec029007a020403e853f265a358a040c07d007a3e940ea8d610182041c0408e60820f00a40038fc9020e3e9c2888f86820f15fc73e99cb1f3d00f6014803d00fa14fc9968dba80fb128c0038816807b001c01e807d10420dec08380b7018205246ce41079db2020619c82790dc2500475c8169094901f601e800706f600a427981d510420ce403e80b70182354203ec2791ce2349c96f88610dc2452422d84e92f6610fc39b877109c500f600384a31f920dec04d80ad00c664c40f288a1114643e44628941129a56fc2ac803d01c606aca659271030e03cc2d384110a4614243228339252a4b7c97084e10dce117c31d90ce807b001c7e4993121f225340ea97bf1e59001e01484f303a6001c01e929f2e3a07547718031128900f6003802901860b3c2858951111e074c06684f303aa051401e929f085900f61678007028a142c4a6893d2b621564b8e805d21f200a40e984f303aa148ca6f90d703c24a7c78493211e09001e014807d019a35840e984f3253e13cc06681d30186486c194804f03aa34e404c850b129a24f487c89551202253c470808108fe018cab1852329be181cadf93df06960d3c0f081f10ab20c8c07180071afa4c846bc4007807a21ec13986b9133a24641db82ed000e0e3434383f10942149c08343239aa64c846a6407d859e00a40e980cd09e60c8c1e2929f00ba142c4a8888f0dda0dec2408149006a1f3403e852316fd0f1619182cf0052074c06684f31ab6635494f8d5486470b3c01481d3019a08b427985cf03aa0f140a2929f06450516b8e81448647142c4a8888f10aa0c8a1e2c2cf0052074c06684f303aa4a7c1e283cf01860ea21e7c50b129a24f487c80630a46537cadf93df03c215641e788571b310f3e031852331aa0f3a1e2c3c51a8d157621187da859f00a4167907b018603341bd99b0859f00a40e984f3253e0b3a237c149212d0b3e83d80c30052074c0669445005a11bc1678e912e3634ca167c0292f7e4814167446f80520cf40e9944500361b845b042cfa88a006c016833d0dc25004c6640298136128c014802682970cf419c90268053033406882cb1f2e0b2c014814b059e11bc0a2c03100ba038c04c847f028911be6c08d770a16253406190f91a6a43f44f38349253236ba167cdab2e3a414a0a5c1d51e22352cb8e805d1e06030c73695630a460d2494c8f44805303441658f79029600a416590be831f13fc31686e708b500a601482cb0856030c75799e501c60264806803d1b5657bcbbe87e51115052e165818e828b4c544a7894d12a2557c00a893d111e56c403d814b0cf60b3c04c847f028a22b44b4899d0d721b3c12997c70b6e1572014c029210e0b2e3e7846f0596026c251802710d217bc7b848698bde030c73e80630a46558c1a492991efd17be23f85ef118a5a643a14763806219543b148678caa3f22432c1d9288911be23790388f9b39d4b8e8d288db3031c73e4557ae3a34ca237c2cb08de026c2518027019a4034061803d128a34e2237c46f1ef512ae3688ba08903356cb8e8f6088df026c251802705960334255846f090222342ab448188de018c291847f118a1d0c99187cd0902222c2abcdbb0a5f57d4806446f80c6148c23f846e8957018c23f86e1067a12aa240d0f9127a43f4303834b0cf21ae44cb86d888df142cab1894f129a0d2c1a788c50e8624f499186d30da2181c35c8883132902d603185230136128c013822d016a366a165c2cb08de075404d84a3004e030c737446f83aa3bb4031809708fe16bc285846f2ac50b2e04d84a30596009a216ce630316349a191ceff0316) (ReplayFast.packedGroup 6 0x12ec376822f16ba0124b778645288222544a7889b12020cac00384a302f6031c765966f2f623b4c76e814506e20d241c3838905ca113409287b90b4a118c21c840e845f40343769441112a253c96580071a7236acb3796a71b6608bc7e442b789820a3e0179880851b009c00384a301e637348068e230513031c139d71d1a4508be10786e725d200841a38768804f419c01380ad000e4cb406c41edae2e3f22013c02720e5062e32698d0804f40e407d802703164034a2081d5112607b484d908f0cc607aa0f6d00d2882224c0ea832b03da012487c94df03c2018c8848349201a00e404b847f099a08bc5ab84cd21a62d7433181fc845f133486486db28fa2d447a480e31f3d07b6806944111260cac01c96ef3102191425d81ec83fb207408541ed8dda2d7425197391f9243e40319109069224f483c84ff329a042c35a8683095a156493795bd21d107ae40e86e70215075619580390267194cc6840e38b5e04cc07184113175062e07d864702d356e4806414b865663420a2d94d0d065cea085c06321f224f488486f929bd03ee0038e2a816b194c286894f11622d3434381ea810300bc2609105262a54144a6837d196d009e00380ad01b1008e9d88498800f128c0138023016a0204026833f3002033cd12800681ab4dfca5340b58046009c0278081067e6004c9e80068103008c25180d1102d008e01184bd20ce008c25d9685004d008e00380231f92052c0b4402381aa008c0618ea48047009c00381cd0046033427988588047009c00381cd09e64a7c01180070136128c04080f3004e128c06181fc810302d404d84a301f6020205ac027000e0734279929f0946026c05a80fb818603ca05ac0b5265a009a011c027000e0734279929f004e128c07d80cd004503ee01384a301f6030c01140fb828a020406a802709e6001c2e081cd0136128c079866b0bfe149c0138007039a511401693871d71020606a8027000e07342e084f303aa026c25180fb0102149c2ff866b01e502060408ebb0f5600fc9db408181020ea40858e90828b009c9968027000e170427981450c0203720a2c0270316001a07dcd272e3a398a06ac027000e07340a2998d004e001c0e68145288e026c25180f301f6009c00385c109e6051406a8063039a0cf4a22922b005a20240f08257015e17fc4508527126a123c82140d583da05140138007039a511c37680ad0136128c06a81fd839a170419e86cb245664ec28241ed804e001c0e68145331a07f40a28007004e018c05681ed01b907f60a28007004e0734a2441ed839a1704a1580cd09e61b6c27486b1288e0cf4a22922b005a006c404971503c2095c39b80af0bfe527445088a321f2149c3438935111e253424981ed0a0e3664cc4901683db3684cc4901a828b009c00381cd09e64a7c4208144816b009c00381cd0b8202d20c5c1cd2685051601384f3000e073494f81448297601c013414581f6018c04b81d508fe05140a5818b200641142cd8d868317128c04d80f3031636742888dc1004e001c0e685c109e619ac2ff85270a721514afd861333fe36d20c5c4a3013603cc0138007039a1704279866b0bfe149c84b920f2bf5052e7838f2f1aa23c5c0c5961b09ae61620a2c027000e07342e080630a16253487c80af03c2068400c95890652068c49e86070d6a253c8fc84a3013603cc279866b0bfe180c2a287e1242a1bec34382892fd503ee0138007039a170405680b5a67e037203ec27922924b7c0c98419005300ac0348378804f129c0a280fb005202d403e804d0502075404d84a3004e08b40e280c301a2511c82a8f431b5a00c4a5490890a82483c8628491029609e494f875d0d0e0b0c26c837106da0afc1fe9736828b02d404d84a3004e03340f640fb8136128c3e3809b0946009c37680fb029202d476580cd01f602d43768149091210142b4873f0f36414a07dc09b0946009c01480c3038a02d403e80fb29523ad207dc0cd016a03ec6cb903f0ad21e6c84540fb80520714a54807c816b026c2518027019a026c2518027016a03ea07cc0f9002902d605a814481f702d403e82cb018603ec0fe8b750df907f60ea8d27051e39a207dc063038a558c1a4875c816b026c251870901f602d20f6c4c11b5506ae0638eb8828b128c25e89a2826316a432396972cdd04b60638e6e80fb026c2518027019a01f407dc4c11b2102d603e80070136128c01381c529510206c6a855680fb01f404d84a3004e03340618d3101860344806971d1d4901f604d84a3004e034405a808100fa03ec829822d025a417c1f7850a825b0f4c80240fb816a0204829871b000e08b480683f730d65584830935920b102d6040807d045a018cb8e8523016a40442779315129a24f4adf90f929be04c4aaf80632ac60d3c1a58951111e148cb8e800703aa11fc07d8f030c5200c481195ef0c2e222417984aa81f7001c98a894d21f224f4aaf80632ac60d2c4a8888f129e5c74291822d012e060c0ea847f03fa573436886b9132a22ac77e803101f6660400a80f927a902d603185232e3a01dc376828d025a401a040c0cd1b2101f60408007038a01f405a8145289241720a2c22d000e060c0a280630a4640d4862818b07ee222cab08187a1f224f40fe40b580fa02d40c3903f1ffa07543fa8f10830f410c42d80350a6502d603e8081045a))) (q (ReplayFast.packedGroup 6 0x4302072c15720ce0c8cb9c80e4846341ec5a88f7a81cb00e404f889321f2055c013906706da537c0f090fd06920c8cc54945d00c602b4116800708fe128c3748f9701ca2d4485f40e5899a42dc01c8095013e224c44a894f112e22cc44d89a70dda505c5ae90c32bc24304a2c850d0d0e08c490980e50a963d021c9c1391b790db6013832300725ce404f8895129e4c542a943239f9200e4013907301a60c8c1a8c895129e4c546c84323b22e56cc7bd999f1e410c4e0648eb085eb16bcbde80e282af009c0ab8fc905ea5bfc28b803928ba3e1c2e096ff1b36018c23f97771e5a06dc9128b4f28b622540f0894f0626425ca0b824b21350c4e9128895129e225c459889b134e423c44981b70b9e0254198941701ca426c32f909885eb055c013831305ea128c191835106523ac4b8f813920f90d46260964e86474cb42758fc90fda5c7c407850306d21d442bf86b329ea213c2e085bf0b7a202c3278d612976638492d8d4e8627009c0ab82f51f9200e4003932d0a860c4c76c8dbb2e3e63cc8688f4f06d2014c2e490c90c9e3694ce0900f1f490c4e0ab8fc9248e22544a79417004e0bd499684eb262a128c3f68dbf2e3e0d8c40785030ea61b9c2b0862d13561a0c9fc926e85eb128c7e48eb901925c7cd128d9b21320a9484b84f10d6615fc2e094e882af00e40ab906705ea0c8c11697170626145a191c027094613c41bd932d0a860a0cc728eb085eb419c260851685db0cdc20d8b6c82af055c176964e82af009c00384a30976130419182ed007211fc04f889321f20d4403194df244e13ac996866b2e2e36ec6a78d6105ea50ec0ab435181961fb2191d9fd212d0c4e2859681263a66044a681b1061343e48b542f58072027c44a894f112e22cc04a88931136269c44e85cf1296611428685a70fc2183430181a901c90bb6198907a804f009c81c42d9901653d2013c02701f50b3e25e97bf129a43e449e90fd0c0e0d2c1e1410986565412013c027097a00ec1849504820b5734bd340f3b22e3dc2013c02720710396af19459308a1f0c345869101e603940844027804e419a079c5132905009e079900d288222544a7889321f2226c4d3832b259600e401382cf2a0a279c28684bb020a4cb469c85431fee1a1ca2c8dbb0d521a8434d884f2606193429b8dbe820b0cac01c95050976510444990f913ce22544a792cb05da041417a82d91f910bd6bb59739216e3b2c85f850109da1b84c9942d9809222544a7889321ea031c76c8ecb09da51f437097e12e9a59bc9a9812d0a763b7476994bb29c61fc440d87df0822107416c410580920cac01c95050976510444a894f0a1a224c87c89e7112e22cc44d8901134e025423f85f52bc65164c228ecb0f861a1c3458691018e59b47e485270a965dac0828f4085db128c69c8dab0bea5ce4b378dbb1f9236cc27686e10a02502c30a94e3093a126400b801b276261e41a89920820b0cac01c8095036e0394084810500ae48ca167c02720f90a36b8b81b084e719540dd97a484a71b3c197809500c6279c1a999751142229cb4798ed112a47e412989010a1a0284c2287c907125adc41b8789125d03ce0038e3501e64034996800704e50a269968d2481e7001c71a900d094603cc0038289201a009c003847f1b9a396c724809700c6279c45090f90a4623144a684bb09825d34286966f1a4639747288049051a3964276947d0dc25f849a98de10a76538ca5d87f110361f7c208841d264637c2146d1f9065a1b3c2e9984483ff2254a9a4027804e419a0a2d7770fcd04d6493868d25d1009e1468027201a00e409a84eb265a05147528d8503fe41742bf86b320b217042df85bd1ee252ec92d8b791e2907fe26082a4828b4cb42a184eb0072001c965832b0fda05146dd86b30b7e16f4a5d8ff7097654120a2d4411136269c195932d0a8613ac01c96ef3102191425d8ff709361a1c00b86fb0fc24ba4596824901bd04d68068039026a414c7528503028a417427682cf009213340638359273a2d5c7e48f711e2a41640f381fe859f13b46c284c12a723f241678f1500a6152c9dd817126be492c7b89059322e47f4ab042cf837a4c720a2d00d0072491c1988893112a24f44a781451b0a031cb9c8fc8828b130402e95392e9a4fdc90095b12ac23f2483081030c8a15641079518826b403400394411126226487a9123028a04d402484cd059e3f24176850305ea1b6cbf0947d2816149c3e585a72e923d045ab8359216e532c7cb42f5a01a0cacb9c90be85db3b6476597e128fa19540dd85271cde178cb9f85a733aa3b4a167c4cd0092031c76c8ecb09da5f84a3e93530a4e14ec737973f29763b4c41184ff0cca1ac4a718e7d337618fa09ac145201a510444c91232596001c69c8dab1b76140c36d84ed2816169c17684bb28fa0b3c09a8fc9045e19546d985e3249665b2176d00d0656593a167c6db0a06502c2d384ed2596510444c9123000e51f409a822f1b66492c5ab801d0932005c00d93b10a4e61e434285e70e624f22117d7af288105168069441112e22cc44990f5113624044d3832b00721bb4b7798810c8a12ec117804916ba05147e486550c9e196476590b72186019440e99a11f2e48cc1658f410a96118c8ac966d26525674ca642cbb37e0124b36849b0d0e11a437a81e13055051680680393102) (q (ReplayFast.packedGroup 6 0x6b40e5c1a902ea04fc83297771ee904b608580fb01120cbccc880e300ee009c25183c5014212ec449889521f2253c286864502ea04b406381cb04a643f4a6f834903c207ac84390c1273a152c37392d309aa484cbac90e90d3e09343a641eb82ea054480081d1077209ba0e5c7ed1d9504b607180fb01120cbccc883c50976009c003817520ce4e742a580db09b6072c909410b81c603ec044832f2e723f240b68027021606a4096813f899a152c92284ab24260abc0a6412d81f60224197999120cd042e07d8089065e5ce47e4999108fe028444d8893112a031c4d3894f0a1a5d34b378645027e042c9ce907f20f241f426d81fd1d61042e75c909b211e07ac84c40e381f6135c071932d0c55038e81c80fb01120cbc050889321f204b4a6f81e104a622544a7850d0c8a135c01383f705964cb4839808901f60cbc0508895129e14343228037112643e487e834904a6018c49e86ed012a11fc9c7974d08f6038c17a8fa681c743e4a6f81e121fa0d2403180fb08fe12b40718667103a139c08540e3806e02540718f9e895b00dc04a8fa901c71b9c071447ba0f241f427f95bd0ab21b9c23d84ac85973d44165974d2cde3d4c3968f4887ef018c3228fc90caa66aca0b932d004e430485b872d21850b2e9968f40825b135c04480fb065e028444a894f0a1a224c87a889b134e0f1425d8027025a0b2c26e86d9265a03ec01b80890a1a19141978027018e3b2c9c785df2e9a4e4c7698edb07ee3b7226ec0890a1a191407d832f09ba13ac2e089d5038e5caa26ec089018e03ec01b832f1d964e3c2ef974d1da63b6c9ac8edc85970cbc0508895129e14341e284bb008e3f2432a94172ed64cb426e832f014222544a7976b0caa00dc32288971166224c87a889b1202269c8618ecb216e3e5c032923328ce0b2c293881d24264304343987a89bb430c76590b7334208642e384dd218104b60968fc9265a19547a044d7a0ce022407d84bd007612fec40903886bf12f41af43c5865e22021afc6ed00760524c408636835712f40d541cb80ca494493086972ef5022683d802701120d0418180e5008e09e48a4968b06c20d7c94997f7264a0f8c07486c28113039401381cb25ee09e419d842b323a022414e41cb81ca072c38d8027078a12ec0ba804704f2452496f833b0b165fdc21f99ed02490f161e2903901ca072c013850b129a43e44f3858b1d710f1607d803b01ca072c38d8027008e5414bc883290d0e09e48a492df0b16513415f40e5804e135c07283c501f6138c0db94e681cb009c26b84bf01ca4f7479644d7804e663c25f84d70a22419c07d81b71f9206c42e084f1097a5efcc06894e8a2312fc0e58f2d0e3603ec25e85ad0ff61d7c07d803b097a5414bc884e586521a1ca4e44d7897e03ec26b803701f6027444a894f112643e40e584a709e2410c4f38eb903563f240df976b2136423c3b385bb0e96140429c942509d112fe25f862b01f5138e01380fb000e067c27180370b320272271d3171e5912fe013998f09c63f2425384d7210e12fc0d544e381f6135c9128895129e5efcb53908689af3cb4253d31701f5072e26b81cb094e434226bc42d0395129e013998f085a039484c419f8192067c25e8eb88397072c253907a8957152c0ba811e894f663c0134493836e3c92245c1bb20ed0b3e0de81b520f2664c78d41cba0ce0b3c2458493097a03ec2d6803b20fa072c7e49991262e4e1c19484a6839708b407d8027000e12ac79081cb34524c5a0e5c6db09e218440e544ab81f606dc98b44a78a4e06a4253812d02da55f2253c52709e206c433595448917129c84b84a70916009c84c9087095612fe07d80270b3256ca255c3d31e59129e24582cfa07203ec01d802705020b3a250d9ff088d122e2458fc90942179484c80fb004e12f476d90c127c2162c7a844a1892606ac07d8027097a031c76593e107a639ba245c0fb0926122c860989d2131124e3b690968917009c24593ed1d71122e07d8027313a4fb47654481808e11c60758279005508a629c87668397014427885c1039649cc35994c9045209e436a446f8e461df2234c6630b3e1ee4a494461819201940238279303e49d4015813b25a9117e07589b688734bdc2c393c6885b56340134425a762208c5eb416389e21d3c0b143ef8dce0fba202c6470bc10fde0f0872c85c719bc83f424d849a0b8c59543ef8a06498a1e9c047067611c21e7c37933da0f6499543c58d4a5a2a1e1c6df0f090ede3378c6e875313b495a43939b964cb46e3436d9a4a03246e842899c9a0a2471b415789e21b6c3a88365066e500cb8a96df32361e74341827f02ad0d4627687fb0cda5f742a787148647364c0648eb2850f3becccf8f5c846319a4b0341dd89e2151c9f3881282af0d94cfd87650e8904e67b68f0d1afe5ddc81f412f83ba09ba073c66f1cb9009e01380fa81cb001c25e80c93409009e806802701ca12f4973803b012a11fc0ab989d01ce04e402e990f084a12fc3cc98f30952225449a864f2cae111c9d38695050e04bc44541579f92009c07284bd01964b9a09cc02701ca12f4c978d9081cb4034013803902ae419c19180e506520cc409c806328ba41cc0dd953528b6224c87c90fd06920d440f08230827308b42518139322a0c4c69c8dbb01ce0e4a09cc22d09463b2c85f80e70272) (ReplayFast.packedGroup 6 0x193c85643d18d0e5e22138c52d04e2510a1aec1b932a9019e0668066825f098c08f406780ce0d7449284f109f604bc03b80d307a253544098e2b07be403416f9429112a253c83f931120f10f7e5fd8f87109e16d4afc43d18116183a1e2c5a933e10ec67b89059072306d4b1f95ac86ff405c9c78efe86bb38ac033812f06ba3ac4035837f01a6132c21b91e30ad615941ad907329aa403416f942911260e447d481b507090e460ea9038870b3ea44ee90cc86ff01ac06984cb086e478c2b5856506b6421c806904303aa426a1aece2b00ce0dfc1ae438185be3a3a1bfc03b00d6535426584372862478c2b5856506b6034c1bf835f2186062c85b437fa01a0dfc296973f20f10dfe7a981d51e290d7e16f900a86bb38ac03384fb00d604bca6a84cb086e50c48f1856b0aca0d6cb2a822b17f6421c04f8895129e6344b37865321290d6e1d6874f0cde48fc1ad960084571d4419b99fb22e24a120fec2df2011019e033800701a604bc71f9081201a001c335803b05be07f485998d10c9a15fc85441fd8db61d3c3fd808b03f9019e00380d3025e38fc840900d000e428c826800703aa42cca208895129e1084337874f0db64f84ab08f37215213fc03392a5103a606491f88770f724b32097d32d06261324035898901a60c4c2769713099201ac8f197470d361a8427d83ad0db615e4cd3830b07b60f5c201857300ba08acacb812e8627001c83742f7ae7e3cda17ad04b2e7e3c3a16fc32b20710b660038e3e85af0124266853b2fc10b4636d84ff06fe13a2105c1b51ced019e1058066859f13b41e587a70d424c0215bc1b11ccd0abe16b830a8557189c8c3428d907a300a140c4f10b821aca138d78b0bd109360f782f683fb13c43878bab0bf906f633584f103a2061c2a384cf266e125c9b041878cd64004a1681710a8e1fecce3417d840609aa05cc50303c202e416c862082e7645ca9a8f5a8237011407581c32842046c1fd826e825b06ecb5d889b1132240446b810b88aa45ea07dd79b01c71dec2e687750d5d02c607680eb0b99021e075802a80c7189c1c0880280bb52f42744027b34a40e200ec6b3003a0b7a003c1730982021c058806309460174003922709d603ec0b98027056e0a0a058c0e3021602c475780cb2e3e41da085c42d016101760b984c1010e042c096817300ba03ec26093e51f92018c146931c825b02c409681bd1f9104b620b8172816303ec0b980b1004d042e07d862b030d009e013907a80f707440854027825a038c031802702fa41ec03180270d4a03ec0b9802f00ba1304013806300aa025423f9105263a142ca8282e5129e254419482bf111e09c403d417d9e824f747a740e382e6130404380fb02e6130407195391f9205f40658eb0837b032c737418785ea05ca0bec0fb016205ca043d565010d038e0be802701c6018a0bec0fb02e600bc2608063004e441498e950505ca06f4194997b1e9d05ce0038d90825b018c35b802682174d0492d9139267d03e6197903881c71adc83d40b1856e40e203dc0f900f5021e28580fb24d2130401382812b5d020636f91c080c7419c0318081010e0d74071408781f60204cf4835e8103018c04085cf0215018e04380b101f602b4baa8063097a038c291903881c703ec01d84bd004e0a04bdf93872f2225343c790f9127a43f4a6f860708620b449f582ab310205f2058c0fb097a001c05886eb007607f409640b1810202c425e80fb0b5a1fec01d8007004e0a0483f8d311b26142c8a486a9270e5e444aa834920f21e3c4d8864d265e203448984d10ab655b2058c007004e4fb4698408182e60c4c0719087010203ec2608027050266440588b930b1d020604080fa81c703ec0b9831305ea06f407184c12a723f2403182cf0c8e5584b22894d24be2542071c4c101f654e404a9317341a038c157824d07622e4c250818686270c4c0038d8e862705cc04380ad01f65d5407d9317055e43e487e8349097a00ec013914920720b2ec40907a855f12f407d8933129a595c2ed959282e70abc84382af1d5605cc16584c101f6094ea9c825285eb4c7407d42cb810e0abe0b980fb097a26fc15790bf02e612f407d92e72766009a157c4bd02e603ec4df824d055e001c69842af81f605ccc4e825381963f220b9d06701f612f401d84bf02e6042c126c0fb004e0a04c4e839082e705cc25341fdb1021ea20b9c0fb000e5c947e49705097a009c6c7803b036a35146ac817100a252249af412d829234ea085c05d01f600ec25e8095004e0a0423f850b270e5e44aaf894d32121e3c3df8673127a0e141e884a881c723ec2ed9202810f366c003c02701c603ec003810b025a07f4a7381a9008e08b40dd9a2920e603ac92d8551244e05cc08e8123010e1b0a0f1c1b71e4104b607194e7021607f412680fb0112038c0f180a11126225487c894f21fa537cc54834903c204b43678252825b505cb9c812c84a7028444d89a711021bd425d86870a9659b20f1c10b03fa093407180fb004e0ca413c97f704a63dec0f181ea84a74d3c992829c849b0c4c07141fd83fa034c07141fd821603ec7e48f21320e07ae9969072825b4cb4860932d216e0f7c861410b8112038c00384a333f9038e81c80fb01120cbccc880e3004e04b40d4810b02da04fc833410b81c6042c096802701f6022419799911f92)))) (q (q (ReplayFast.packedGroup 6 0x19c1b986470072471406f81e1040605cc25d95ff0ab25d844bd8895288203ca0b9c64700724804284832b129e64dc7b841398b52191c06580b912f625f444a89532a6e56ccaf28ef526fa3f4a081ce2b00720c4c03381030272495c6d9413989f61b6c3a88369019653d48e28db31ad618c431a86552a6a06eca0595ff113222546cd84bb0271040e1898e2b00ce05cc20b925706e6194c03391c501be0924101830d020643347cf874f036a2e3220bc3131c5605cc0339257062638ac0b98373082d0d6e2b2856b06b5105e03391c501be095c1248203061a040c7cf81b5171105ce06581730caa194c7f397cb1fe505ce27d83690ea253d48e281e1019600e420b82190c6a05ccaff88950976586220bc0391fce54d444c88d721fe3d249be908f0986627a011c4ed00ba172c01140b98ea20da405c91c48807156430e4127824e042a1e4c4fb07910f461f58732879313b436d8751250a0cdccfd940300ba43a2176d647098e005c5ab4243a1f2245c9b980b28463001c85141df800e369a09cc99f2246253c19b83d0825b45a4b87412783ee191ca93410b898611f40198059012e191cab09527129e254421181f903f624d44479659092257bc29482f105d20a14a8d4067a01a019c060806700ca032428181df062638ac121822d024e5354265843723c60eb42ac85650ad604e4a20832b1136224c44c88951202245c46b9123129e0f240d6847b025a42dc3288231219a196408542318a8a1b6c3a789ab0cd20894176412d80ca132c8f1856b075a140cb4494d5045a032436d86552fbe04b4c3987e1219a3d243a789ab20ea0f8c112840b080608c21e4c0c929aa019426591e30ab204e4a208895129e5dac7cf41399ee24164a639610824f38ac121822d00ce0c4c0ef850300ee1b6ca6a812728820cac44a894f2ed6213c84784a11eae42dc27697b92e25049e189806700ca077c71582430996478c2ac80390192140c36d83c90c9e049c04e8893122e5fd47b84127845a01dc0dd8127036206b499681388793132ca6a904109da5c4ca05932d28fa149c2d390511e261954aeb42438626535471580670626077c03280c90a06090ca20832b112a253c265843723c60eb42b2856b018e3d6c7f3966f1fbe19442a2977505da0784112921d07ae3bd4185907485db0194064927706ee0dd40b587b70b490a0625d95608487019c06480c71f7d08c629a927684574cb47ef412d8caa04b20efc067332a08ac02081df00ce0a041188243216e3924bb79440848738ac11dd441112a253cb37907884630324711905332ae4162115c067332a077c03382810192140c36d822b082e38d4843904306565ce2115c2810192140c00386db209a38fc85190a921020cac32a81bb0b5213b4024805d0bba544a0efc0670502665406380c91c023f7c7df822f1fcd062627d871f0455019e75881df06261b6c0c484f5267a169c0678067048624942bf822304624034cef9079008201ac11d84bb23c61564176897d0c6508eeb8697c9129e1a1c49a8163091e1fdc23a8527099608ea118c0670626090c0c4857f0db613d499e8fe7079219347f984373236029c11843c9808624947ad857f1fce49e4cf789dc84870f24121907313ae3dea121c3c9031213d4358847f216e5dac1e4818909ea1ac4189847f216e193c36d933d0086033c27d894d12ae43e448b88d9048511fe0c484f50d6241e41e483130312077c27d847f243e12eca6c89712fe2466c790447f929a255c46c83c90caa245c87c818909ea0c4c36d933d0086033c27d82428793077c18986db031213d499e806b00ce3f7ca6a84cb1fce478c32385590792093431243c98c8e169c021966f129e25cccf784870bc6120c77a41df8be20624189806703be419a176c1ef0c9e187a121c5a703de02cc3108349101653d43a7824283bf1b6c27a933d03be010c264978710c9077ea5e974683130c4c03381df03120bb41e489251d0e13ec0358e7d2c22224c44a8917129e11ec3178ed288f7193cb8697f5097615648f143c983123732176c2ed0313077c2bf847f07920c4c0ef806708f62494cef803b09f668a4ad5945b1126003487a97711f3e06242d3860e88ff077c2bf831303be019c7008e51124a37c4d1489dd08fd0f260ef857f0792125c18981df124a4034cef8039265a423c7c386c9035a0034a2d44a98072537404e43c983be01dc1e4449783be0c4c27d862f092e0c4c0ef892500ce3d6c7f38fd3049a16d4a5191e11de9125e0ef8067265a37e20efc31329aa125c0ef80671d0e12a476595c3095722544a7976b1da512a60ef8dcc892f077c176c2ed1d71077e18994d520e6077c23d83130caa125c0dd803b2f49129e0228086892f13ec2658e5129b211fe4a6976a85ff54d4aaa8893097653620efc31329aa077c84382ed862601ac26591e30ad610dc03384ed2e265d1c9d887a30af2669c06d839705da0bfa0efc47b062613ec03580670caa125c26591e30ab211fc0dd864b202e13b4b8994ab06b215cc0ef82230d323d9223fc47f1c15125e23d8655092e06ec01c97a48943423c20b8f9e892f11ec32a831309f601ac03384cb23c638d423fc4ed2e2652ac1ac85730f96077c111869916e607bc6f7447b80ce3f22216d66f1fcd105e276805d2e8d0feeb6b96c887ef07bc46a43df8cb2) (q (ReplayFast.packedGroup 6 0x332a031d46b255a0f8a00ec06704f613ec36d809109ea511c1a293fd003a033403186b105a2170c39181d9045e59e43be84a507821e7c155808d25f9018e0488067003a0334a2384f527fa018c0ec819513a1018e03380c1019a13d49fe8345288e13ec36d81730aae088c031808f2aba40ec1bb883b099613ec0359689075a4984398844b28da1572047c4fb00d64ff4313843b2cf20a9c2a0851f011e478a031c34509ea1b6c25280630e25007603386db01220d1427a93fd288e00740e2855725c1007603382d50d46024427a93fd068a511c13d84fb026e0374038801d02c60764150874f0e0220ec1b3854f0ce20d6c83f8fc706210d9e39a8d1b25e50d6eae596bf0f7600644db42a189ea019c00e807127fa01341a284fb0db61c5422286270162135c9b182a10cae5f4a09bc06705aa1a8c048944709ea09ec27d81370c4e058c3be919f03b203b41ad83bf0cae0d9ca35435b80ce013435184f509f604dc313827b0efa03b49b193fd0a360d14090835b0bf610f40b2435b89f61d440268345004201cc15d965d072e207ca7a42d5812213d4033804d068a13ec36d84a50e26189c3a791870585024629a80670a6e0b54352847f0122156c3a78b2f08ea099c136835a8ab70244033853705aa11fc27d86db189e2d1c265855c887701ac023802b08764ff21adc06b099616948f185192705024629a853705aa0244033806b0d460f1c1ed82b5054e1b6c32b835b00ce1cf42ce435b81ea1de4bd940918a6e019c02382d506b6156c27d80908ab71c0c949806686b714dc033804706b6023419d929286b7156c27d853700d6019c02382d504f6132c8f180930ad615941ad981d2cf25afc412907f1c321c2c313455d80d6011c04991e30546050cc0e4541808e03b42a081208ab7019c23f93ed01b514d629a85368aaf1f74bdb410d821a00622a7c10d0cad006600c98108a83146c37244e3906a33fa241c3ad09050b562a084e305aa019c29b8047060a46b416142ab8e0e1c1415582bc8a7f644c01544e38a7e13ec29b80670a82024604884e32d11150629b8067008e4fea29fc06706761c42222c4fb088a4aca29ed91323c514de033847f27da0362271c73122910f4e25c857b09690dde27d872f1861085e10b837685ab019c1e982d4862333446678d011072333216ac06709c60efc23f853706220b548a4453780ce01449fd453587a6019a05cc0710172642a161c27906760b0a297ce2b0a2f3dec0da90728763414c711904307623a92222c449088a1d22271c06700a2138cb1245118f3e458a271c33b00cd13769f781a089af14f4b3c425984b24f547ba852d1dcd12fe6c78f1f1c5243cc7bc4417882e364225eccff19f620f466543678ea20d9ca7a881f22b912b672e8dbf23fe426a250ceaf1d56399ca218dc4887b1d441b394f5087a0eca24bc64f0c8e3f12241d79928d6478a23fd58d00cd11ee85e85b2882f130c83341eda4564c6a033c00700ce41ba071d77f1ff102e62ba84b880cf1b6c05c80e3082e07b403384f527fa523c19e845b003666ba20bc4f527fa13ec2bf86db0ea20d0cb6f991b25f21afc8dd40e381c640320d7d0a91f224b0479b418f9e82053c7ef40e381c60c4a0abc0593365018e3a7806281c7019c0718d90821701c4c85857b0971038e07180b909ea4ff427d80670db6042c0f681570e460cf40c780dd00365114131824905a208bc2b399b9035d0f2610888270c790c2602599192451055e05c84f527fa042c3bd81ed01c613ec033830907921d3c03180dd061a131cb2190e327621c0c3ec921b04c2098c013907f2626055c63243c981720c2408584f527fa1b6c19e845b09f60084bee86270b9a147c26391e28613042c05c84f527fa13ec184874f00c603ec19e97aa8613042c05c84f527fa03ec3a0422f8e26467cbee4183a436071406e410b8172042c27a84fb0db601749da410b817213d49fe80e300ce07b483385c70306042a0b9c04b039248a2085c4c30066042ccf181728217130c019810b05de07feb418eb083db587405c4173ad063b2a085cea502164162071c0b902e613ec36d875109ea0d0c9fe97dd0c4e1c4c3ce880305a207b41e480e283db13d4bee87130f3a4e820c4c6551ad105ce27a80d482c74fbc9fe415798e620e463a413980e24fc406f40b981724032084c5bf0b7a062205cc0b900ce3642081d3031bc902e67158103017213c40338007021212ecd1292271e6e150c2bf8ff721521a8434d93030d663b0c02c90f3169e07b47c84109820602e4003803302ae04248264103817204e41178173124a040c25d84c31bca058c0ff90f321ae228444a94412086489c78a41ff8b7a16fc0c48f8682c716f42df81891d71040e0ff89251bca0b7c2de85bf006649a408192011126058c32690f91dba435c7d4422f89f602e427886db0272019c11784bb2cc64be403892e901be095c1248eea845f0b7c019950482071a1ca5d810305de410a0ffc2df014905ce0b980b8831352ec5ac41738afe41e209cc57f0311040e9f993f68153016401780a90c8e130c9f095e52c8a253418496828173403405c907281e711b4bdd40b980ce364471580b90626019c06c91ff0792419a05cce2b0626040c0798067007202e41178d84817316a432380cb017235ac0ff897a81e70c4c71581030272) (ReplayFast.packedGroup 6 0x3346c744d7a0ca59bc4a680cd21f24dbc6c54495815220cc00c84bf003a125406684d71d7a3a7469e85db8082176a26bc01d019a177484c81dd09ae364a2eed0191afa00d42edc4c30efe5dfa24ac0a91066006400e8edb2022125483545d389ea0cf437087410e2a0a5c3ea919e892b41dc09380cd1b2502a683c80a9092a09aa2e5ccff3096332a24ac64d2b7238aa1e2ccff236a5da2054c01d097e20cc00c80a9092a19342e585d31b8603641a9850d000e25544a68e0d1362245c1e245d38c9a14344a788950ba63a441c094288ba71934286894d122e43e44aa89b1129e225400384f101b20d4c88990d5265e000419486cd0e262fec0fe86870ede12ecbbf45cb892a203432684f110663fe4703803b0b96634224ad0110c9a417c146d5b91cb502a60549078831b0754764414ba0b640c472a81d5217502a632684bf031a02a481c95b91b9902a60c6828d008212fc419801901522034326826b06a6052c003850d129e25544a68973126a24044d890f9122e375499794d7222619e426881fb03f2018430e86bb133626744b58e290723001c8e68405092a1f8434389190e220ca4b5b426b897e40e20c6c83300323a3c25f883300320a34054864d003a03641c883530a1a25544a689b121f2245ca6b9113286600040308e0903f20784326839106a62034c68835f2cee174c0b6818d277e09ac7af418d845a33fc5b2826d031a335a2e9c0070c9a59dc78083c589961dba1c8cffd1c0e16a401d97a533e2001c0da8efb1ff650c47ae40a98c9a007405483911d5256e46e84391878a00742e98e5b008219340a5800720ae413ca1883911ee5174e020864d0ba6052c72681271a49174e82b81271b110f1600e8e2d008219340a59057078a3c6226bc0970c9a11f426180592bca1ffc2118f188153193470b90291d3a02a401d96771afa001cbd28f09204206d4a188f68851b12fc1468833003214344a78895200e2feccb28e24897f034426b801d097e20cc00c84f110661724728864d1cb62034c6c41dd8cd607722e5c329175a636226bc0d309ae419a2e4d9f3105246d4ca245b7a36a33fa25fc0d3097d167686b96bd2b8112fe419801920ce135c25f8d2289af105c97344bfa01a47fc6e68e51024e392225ecc672286320a217c15b17cd0b6e00e8e1901b220bccf9882900920f741eb87d90616502c1888504857b4f1cc0487d127350ae667f8c390c3633c2113c4bd0572211c41f8d0e803312fc00e801904f24b7c19d91490faa10fccf6837907c20f6415e949d085e089c2ce82da857b4b7c3ea82bd233e135a15ed2df0faa0cec8cf91ad0579058e3ca816289af014426b44bf897e13c42cd81c70682527433593e885430a849c34537998e339441e8ce8897f006496f87d52292461c8cf839726690a36329864d210906ce5ff828d178d006600c84f100cf1b8419d8714803300640338261288d019e00c806718220074bb2914880cf06cc1a087110d4a019a1e9c0072165019e069806680330f4c19d801889434524158c6f133d9006600e87110d461a9400c93bf2f2900660d985370e221a94bee917f2d7e006400e87110d461eec1eb83d90561006600c80d3344a133c949805120fe1284131825727962f3a250ccdd198e211467341b383660f4e27a83452ec506ce19d83d3003a06ccbc0871101a630448968c3087a703640d9839b229106ce19d81b286cf0ab41884301905e20a41eb87710f750a8e1b392f684b31354cb741b3803a5e04388869d03660a8c86f8c308367036438886a30d3a1a9434397dd2f020074069830121be47b40cc81b320fe38649df844920f2119420b974304c60f4c13481a3003e57cc2508de904b212fa180c01d0e221a741d9959f2dba1a8cbc083010a6f386483f43018f76100494980170972160425a426584ca4b7a158c37922910a8e023831083670a8c18090df2cba0ac40a18b28836306cc29b81b11e690b7e16f8efc8b675c146a245ad89861fe22cdc33b10c110be278842e8b3365646de43eb84720faa2c7c77932b9122e2458fcc889714042254195906606522bfc073275104fe0ba813e88b7139c22d410b89fa042a2b8c4f10e95056e266815a872b0e5433a4569812e5b82176c2ed27990e763c1839c87d70fac5694563803a50222aec04d1bd9156e1f58bb68aaf025c4a5454fb04a3f4a1c7c4c9071d15068508f8d13ba3afa29bc1b3036a06c47744497892e41e229ac66b02f647042d244e38ee61ddc40144d7a5be3064161427b806a2e72033c27b000e019a252c4f532ed11fe2fc867088f7389c7bb81b520d9112e1079368887b389c836906327c23c7221dc647215104960b587b9024906ce71d8ddb036637aa17ace1d05ea4122132c26525250f063ec877d0a3e146c2d043778842418a1b3c58d278d007600e831284f712ec97b9a248207050c2b840679c7e4b9c840401d80ce040c19d8067003a1b6c278827b09f64be438b410380ce1a8c00e827b02050d6e6e991e2862301ac265915e85ab065423d42d185a23adc7e881e51f090b461268e8303ce39e20bcc06b075a05e404942ab99f6138c67e42a787ae0f64265816b0ab90a8601a803f00763452117c4fb2be1065632c8fed0c9a3f720b1d17f23da0af209bc6471cad0246329864d20a1023e5be864f3045023667f8cfd1072))) (q (q (ReplayFast.packedGroup 6 0x94429b8079097909c601a827084ef00ec0df427189865dfa0fcc1bb2b864494138406780ce41e20f4c1cd0b8209dc91580dd101202ec36541e78ab21ad425b40a99066172c67f844d236a5b74ba18b310765019e01e8833003a02a41bd806709ea07e422a81e9101a11d40f341e9815207e4003806706f6193401e8833003a07a4168845120e213f427a86e1067a17dc38a42d1815207e41bd864d007a0936419867108a107a605481f908aa019c1bd864d007a007406e80432ed6255c46c81e903de3aca119d9f310521f6427441f9807a3f220f6c955129a26c448b876e83cf335c19e8bac80cf02a41bd864d007a20cc00e81e709e23f2422a976b12aa25bc0f6880d10961f8403384750b92335a0f6c37b01b6193400e8e2d000e13c4adc907103da40420f3c0a906f6193401e8833003a19c406d8fc92ed608cc4a7880d01be22540f38e5b2b724894ae190290b163d120f3ce37211656e4ad990190b163cc2054d039049a031401e80a903f2079c1268fc906da5c7c326859d1c4d09360f381f909e200f4419801d05a2033c1a19541175a0fec126864d101a33fc2298d311cce130c0a78ce90b2a2d92126c64d101a0d0caa080cf1d02359477880350986549c08a9387049a03fc0e68c0287f70d0caa080cf09e219341fd850d129a43e475997271b250fee7458ef9082a35ba168c1f9015200f400e8e2d1c020cdc16842338c9a20cc11942d189e220cc00e8bad08a637120f3c1f90152193401e8833003a41ac40684a51c363ee41fd82d108ea1fdc66b93bf0bda30bcbf781e71ed90fee7dc801d1d3e07bc23a87f708a230bc2f683fa894b007401e80a920d61294b8f80c50c9a167471744a5803a00f405481f920d6203427888331c4a033c1a19541175a3f247558d8b1e3607bc0a78c4716ca5b5cc4843fb988e0fec66b436d815a13c400e836d28c616b220ac4c308fa025c02c95270a12093421181cd2aae3eda0fcc0a90c9a00f4419801d0ce207e420a8fc908a311d43fb8cca882b19344198fc908a2135a168c64d10660b447dc9047101a1fdc2e542d18c9a20cc168841508a32034119ccff0b9620bc9df984b105246d42288449197a1ef4ba18233187110560628e3685a320cc7ea8df9101a13d41a18bad19fd07e6326883305a2133c0fc423383ce08cc20a800716b6247c2c2859112ce33c48e68cec83f340e43268aff15fa07e47028fe31d16033c6b780350986049c082977f1f6e1b3434384a485a31934419906b101a33fc41793bf10525b7422487710eee30e416894a5004a163a26bc0c51c5907e60fc8d930807033c71641f98c9a57944a690f92e4e3aca054c03d0806135c0549039015a193400e80c903f25c7c7e4850d064613946c6459d8a1a0c8e27e8071101a19342ed41f983f20c8c272d8c30b5907e601d8d6f098607e4272977e8153135c326801d0152411c40680070a1a40f44a6807109fa16c2054c64d007a0074835880d2e3e14344a6891720c601c427e80a90b3a59d22edc94d0b6302a4b3a89170b3b0d2435a91c52bbe12e226bc40309e2026c326803d1066007426b859d00763f24c7781bf0a1a253c44a942906522eb406b84531cee5ddcc5144538c9a14344a6891721f2001c4068833335607bcb488061188e02cc31086232dae5b241ab85b10abe335c4b684531231167601e840309ae193401e8fc30a1a253c4a6889521f2245c9128eab2e4e57046c58f750a0f5ddc78d44d7803a41ac01d864d003a3fc428697a5129a06b487c84931d663dfcb9397771b25100e326803d106600743388403099f203425fccff309646d424ac3012e85100e326803d003a100c25f803b0c9a125225fcfd5208e422c06481bb1b3e00bcbd24403807a193400e84030076125624597a488073f5475e908b2cde07bc0dd95b4872306ec4bb82ff0fc25e02146cedb13ba3e9a01ec03d20f109660da97a483bf0d2409c40a989fa01c4326880d12aa2534b3a89b1122e1ad499784b909a2100a01ec391007a20cc00e80a9105e4efccf991b52dba031c10691c503be00d4261977f0d0e096495c40a9872202a4326880d007a1254063880d0c9a33fc0ef828d0a19125667f807709865794674828d099d0e4601e8833003a0e4441796dd041a47141e2c00720c50e46054803d0c9a203467f80070a1a418c146d6750d6a042a135c0c9208502a6054803d003a09ac00e80c30c9a0a32135d06b0c9a09ac0618e2c84d700ec00397a5202241c427e9a0709b213c4b29907726d659dc79241f98986480a0f6c4fd340d02a601e801d0196417a01ed079015220cc00c849503f2033401e81ed1d563a3c2ed8d3083db19341a980e30a1a253487c94d72866078406681d31ab20cf40f640e3ac5e4dba01ec833003202a406684bf007a3a7c7468d2f0082130c2838797129d00f625f8833003202a40fc8495003a0e4406681d3101a193427a88330a1a253448b95c101c6176c135803c81c735c401a84c30efe038a1c8c4bf106602a40fc80cd03a61254406864d09ea00746bf859d1eda09ae19e83c5245607ee12b931a83f31254054826b03f23aac7578741019a1a1c37f8d3083f320343268353000e135c286894f12aa25344b98935120226c487c89171baa1ca4a6b936f222619e426881fb03f20004030861d0d76266c4ce896b0722) (ReplayFast.packedGroup 6 0x18e03180d88177191c839406380aa131c27e8071321609d426d80bb00c605c42a58641225e4f0408f82b5228d02eec8580bb2bfd09d62638055093a126c35380a8817715ac27e866f017604e4170923f04ea1ee49088bc106ea2d5213ac87904ea21da05dc07101750b3e035851d0a3211dc01540678366019c27d843723c61ee43a485650a22169207bc4c9321601ac8ac80f70a965d4c909406389f6131c33794ab0a9605c41d684db0b4a26ac3dc8062859b13bc19c82790c5a060c22d42c58eea65e2097d213099a012424d84d5249e19f40bd959705461e940978462815313f403895ff3216572c2b985790cfa02a419342bd8e7212e215cc13b00550aae48b894726c90a9e40f923a85470124b89849f09aa4ca49274251862a0944049428b833a00aa134c4fd00e21b9c49382690c5a11149794269a4ea249c1b992e925aa20649f892ea84cf0d1c62641f3a89e06fe27097d1249d06ce26684fb0dce10dc117924f16a648ea05fc6e7259a02fa0aec4c721c6590cc85867d26f1016e18d831700b613a20acc06b0af2644c2fd99a682ab15cc2bc8b5a821745dc5ac40fdb0423f9a07bc06b099a478c2b5856501ee15242bc92bb334e1114c0e40f7899a13ec1d697132426136c153844500c502f61a99876817709e429f40a98c4e15cc43787d7078213a203cd4d71152155a033c4c92c01006605d80671066006403c80a90e1a486c131847e8153013c0f9858721c501e600c88330152019c0ae8019000e007441980bb236a02a403384ed045a02f4406826304d2095c6018b65188e04ac21c80f7273a01e41678d0f07a232d207bc01d106646d4136806709da10e41868079004e12f205ec0190152019c33580070c9a007421c80bd216238b49be82df2cee0d7a00cc01d106602a432680f7101a03f40aa801d0186033400c830d021503f600e864d01ee203441980a901fa05562288fcc81fb007432680f7101a20440038833017646d4054806701fa4cb44198159036633ec113869b04aa099c89b8cf518722d6c637812b20be0e746de40fd803a019c32680a9017620cc8da800701ee2034116881109c606cc03b80c7003206fc67d822704c209541338c112eca5b945f58c3916b61b1464f8cb101fa04ac1fc8cf7109222dc0aa41bf8092001c8de8e2d062207f41f841b39066056467d822704aa099c608913718722d6c3628c6f02560fe467b82cd277a1af20b3c2d729760ea20acc2a3237a042e637859920bd02ee00e864d0176203407b80a900ce13b441980070216059c23a86710a86056470c8bad0466029c709416780ce00740ac966110660c04417984b07ba0f5c18580cd004e319c63f88431901042e033883302160576338932d01bd042e03384ed1066007421c80790602612cb6e85ed05b64714837408d906603dc046880b085e0aaa05dc0a90c9a019c419801d000e02ec0858671265a037c02794ad20e1042e00e80670c9a02a405d810b0cd6019c419801d02b20c04b6e85d282b316242c9964282170074033864d015202ec1688329017b10e41fd40bb9066023423a84ed106633f407b808d106a202c12a8cfb05722c9c5f385810d421262054c0a90c9a019c419801d0176203407b86710a8602f42f585f9058a019c99680d7000e41bc5ac84fd0dc902f603388330ce2150c996843909da007405e882f33e620a45d683dd0e1e1f641a1912d0c0a035c08581a92e3e3f247139009007206fa05ec067106613b400e8d1102ce101c70c40bb815219340338833003a05748da81590ce217ac2fc85f308724cb416280bd057a06cc06b87fd09da500cc7197c30c1e1a6c0129a15017613720d9c067265a00740d9828b01ad0af600383290e1a0fc45ac8e4285174cb400398e306c6183cb2f8025076613f418792451f92124c72140bd89da46f41dc841501ae1c3437280bd0765056632681590516089c1d283ab191a31bc2a193c72dca2fa4658428b8b9e1224419917f22ca32c41f2840d0a862d6c6768793020214c44b0888707750566326883302b2089c1d283ab191a0af463796e519620a2c80841598fc245941dc840d19962d6c7e6815920ed057600e80670152001c32684ed106605743388439265a0db441799f3175a0f743878329068644b41f880d70216390a1b6c8330c9a05741b68e1909da101e1d2976286db150c27684150afa164c34d86a12c86126c98187bb002e00b430283d9000e06a489697a5096e390a0aec83301ee023440582ab080e0db40ae40a98472203432680a883471a94bce4167891245fc2cb85890b2615f403c8cb516ca33bc6748cf309821e343b540f7906612fa054c37b106600740548167236a032c00c826d01ed059e00e80a90cd6007405480d3000e019c06884ed106610e403c8301277e20a42f687d90196098c11981a30a0a4df46f481672f4a38aa180c26d1c3101e6180917f0b2e16242c984150afa32d45b28cef19d25afc6798c8300f2156a054c833015216dc1b644158b12164c24c408d906602321fdc64d003a38b41f8c0070a1a253c44a809f29fe00e4784937d20410db641983a5011b125404642d189da5d8a11cc01d20f905765f391650d421c420acc239026103de66b822d04c609a412b8c0316ca311c1f884270256115c49688bb02ba056407b80fd01fe32d467784670b0e)) (q (ReplayFast.packedGroup 6 0x59bc4a689170b52191c03591e30ab2187440584fb008e1b9c188856b0e920dc4c0e4009800a043c83c801f065e00ecb7795050c8e193c25d8009065e11e4c448914801305247ef8009008e0c4417282d08013011c03584fb23c6430c188856b060a02fcc0e4005803e38d40879079003e13dc00290870c8e56e4803400580d600248468005018e3ad402384cb06220b94182821d211613ec37382a7045d00167e79a192ed65bbc4a78005006e23141a68f2909023e0a004c32f012a191c2d4966f2e725bbc0048003339a1b34097906b09f63aacc7683490e92274492a862d033a43a2097c0c71f85043eca4801f1c6a41e400f810f025e191c843412fab725bbc0178d74821f652406c801f1c6a41e400f84f7021e04bcd0c82b51b2d04be19786472e725bbc0178d66821f421c04a86470b525bbc004802f339a09a46cf40ed89f60eb48f184b506160f6c1fe840b0242047c0768263095d0416323864f1fc1019e2939954803f41ec033932d020a019c00f907909de4ddc9ce8527019a3f2400390a3000e65540dc8f1c820b007c02794ad003e13bc03397472e261e8c264806b094601dc0278489020a043c355867d2956619c12885730aee32c466e8cfb098a534a087c4ef2e265d1c3d180cd13a24a7c19c810f03b211740c992e10dce06fa082c0cd092d019e003806720dd000e0018009020903de00381ae80cf007c02794ad01ee019c06e4111b2aa41ca033c06720f241cc323830d004e0edc83f40f780ce057400f4067803e019c26396430a76438c35384ef29560ce413c818308b64af49ad99eb2586301c970927d08360f1c078c3d906f1019e00f806701ee4d0403884fd009e13bc1de833904f25504c00802b0aba1f04c89869f258612e436280f10e72302207bc01f09de019c07b90790a1a253427780f709fa09d4a5584c70ce2438cb21990b2bfe1a7c2bb93b10d6a15640aa8f5319f61ef431383f919fa1e043d789c123de04447f2814f1b61044648b85a92ec20aac30e8435102903de13a82d480cf030c00fc0f705b2007c02494ad00ce03dc724406780ce036c83c85a90c8e04bc00f84c900d603dc088990b0ab21ad4b378955129a240448b82ab00c604fc19681351c2d04fe088856b06920e1c172817f334d04be00f80f700ce41e40978049295a3922097c0db0b52191c26481113216156435a966f129a0aac2308e2c81ef019c00f9079065e001c07b812f1f92193cbb597392b725bbc4a7901d000a00dc462834d1e0252847b1412f803e0124a56907900ce03dc097813f112a5104805413f929e5dac7ef412f865e191cb9c95b91f5903de003832f00ce007c83c80f71f92193cbb597392dde253c0028037112a23141a680a109124cb40e58f3481ef019c06d801f0992019c83c81110ab204bc09f850d129e225419780a1265a03dc3e5413f8c9e08aa097d90b0d6a0cbc04a86470b525ce4b3796ef129e25544a680092b9a240448b82ab0da61874bb08063086a0d24494881480cf41e400f812f00ce0b62097c12f00ce04fc8e880e7036507ce27d824283670d1c646413f80920c440bd932d025e132403386450c8e0b74727813f07ae11ac20487b90aca169443c8877278a10dc288412f80ce031c024831105fa0c1416d812f065209e40f981b320fd04be024850d12aa2404188830505ca4cb4063807709120e1c0978e4f07260d4c0d98288825f0124286895512020c44172838706920e341708527025e6552170d7132426136cbbd42db80920c4418282fd265a031c3238e4f027e0ca413c81b303e504fe06384890726025c996804906220b940d98e4d0d9e2e7c1a98011070e53f447e860d09a5019e003832f018e019c16d95b90a1a5bbc4a7894d000200dc44a90f9014206a409f8e931e024f7c2a597591ec504fe003813f1e390b6e033932d000e0ab632390a280cf4cb4197804906220b9403395b90a1a5bbc4a78955129a000401b8895120243e4050838d0352113409782ad20563c2c0da94311ed50ab6063866f238601ec0f080af1cc504be0bd82e3191a2d6c15682a919ea32c43c883ea80cf191c16d8647265a01ec03390c280f7152c0974067899a2d74024832f0c8e0c4417280c7265a01ec44d8901070e0e341a4844d00ce0b8410e90c085c34cb476540678c8a01ac0bd84cd00cd0b6e322804906220bf418282db273a118c2a584d502b6484c92791ed036644b216dd32d018e0124188830505ca133419782db1da23d1c10e943b218e3e7411783710832496216dd32d018e0124188830505ca06cc168d0c1043a3b2a00fc01f01bd0ad601796ee803f007c83f4063abfe61d48e2401fa0f2007c031830d000e0d1c8e892a11899007e83c8063003d01eea2094ff1e05007e263866f061a007cb8b854326762d641a391d1189a0364cac82b532165d3c994925d1731007e33784c700f6014c0b894ab0a96169426a849f265212d400f98a080f719bc168832f061a01eccf2826685a30c3415a8c6f0c8e392215ad9591a4501ee32396772b7231bccac8d4080c7018c15a9717261612ec03d80070a16253c44a8e3f065e49a4ba780a0856b19bc15a805502e2152c9af80072146001c323966f08f62bf457f894f0262041444a86ef0142389a15ac0072146001c323966f129e225415a8d1d2cee352215ac16f1c7d) (ReplayFast.packedGroup 6 0x1ec1988039000e04cc8244247800e383203dc08902a21334996807b048e383c8e880b4848f01ec0a8932d099a022419680b51c9101ee0a8932d099a0224197824704a2535403d825520463c0c01b96fa84ab0cbc05a4251800e02d480e4247a65a00e4bd896fb316e001c121d32d214505460668150843b1f8c7574151a072054483d41ed8c9a43220ccc35303d905460cc8e35000e066483480891066418ca6a846531a2143401b894f1e362254a188151043a02820ccc19901f303e471541999c5600ec044950531a2193421094d520f1058e83694d508ca63420a8c66b099641d4800942d02a206643f799f902c508be0038eac835706ac761409386a65104895889305ca43e404980572225003625d80071f2256b40da889321f243d48898057001a45649d782e5082259fc96f81fc8403535482641b1a9aa3912044c089030f001ca6a906e82ab12ccb46853e811303340444135800e41c2044c12f011241fc02484cd2fc2149c276939d018e4cb400e81350a0a055400383591c760bd46e48ddb1c7a390c6f583532481055600e850500921334bf0852707521a8434d84ed273a0b5c996800706b21df4a1281b10fe21c5419480a11126150417b90a8826b13340bd866f00925f841d486a10d360b5c06399a700d65d4c25b96890ad615dc270877d0fe221e44378395247e4efcc5f4089a0fe022471540bb9cb639447248dcd079a37c2044c12f0112132c0bd866f017604d427887fb030e5f34bb480c70d0e080429385390a8a509438a832916ee41047868e9f28763db209ad043026a055482c4135818e04d205dc12f0112132c0bd866f003a08b403b80bb0b9e13c43fd81872f9a5da406386870402149c29c8545284a1c541948b77193a028444d8893112a240487c894f045e143412182471f0a196c1a9911329ae07c44c283892d6e018421388dc8487028444990f51e5a1fb4a0e8f86845f3af48498f3128763e2a100c7fb09e2132c2fe85a509be16f43da96890cfa194205dc66f018e022409780bb045e090c100908e848768bc832420182f601dc100422f82f601dca18821d040241e210ecbb120c90806832864716b62fac13082491996459c61c40bb803a080483c803b346202ecbd242058e561ca446f867913321aea100d43103b7046c0ed907883e759fc76941db8076070e297809d2f4a224c32390f91f2e50fc765411b8076594c04e8893051a432a072c04709420c42044c3d3011204ba051ce491be2230c6f04089878a02243fd9001014638fc37680e4814719bc21080a28113046c71f86ed0111046e37680892146070c08d843b2cee3c720e1d0a3007642a4323847b2f49046e337817b2eba5d6407580452f82007406385050236095410093c50802163499283e301260b4c015411b838644fc26c9a070235072e003804f295a41320e3d9c332aa0ca4ce841bf83a656220d9c0071ff506be0a49042800706ec32797392f4a04c43778002832747f4923417f800e38720bcc3311929055682985a90c8e67c478a4135a8620ec2097c0052071043e003904c81cf0dccc328926814f60740bc4079808e043c1884005800a029a021c5b503ee01e2013d0d71ecd007e32783f6800b001483d40098c9e039a002c0050012010c00f99833131007e00f8043004d049686b8f68804f11e4c44830d004e31e2021c04301df05247584043a0fe41e400281490086002204ad2992161010e33480cd008613cc042864f03de5daccd58c39129a015c11190f90b820734c0089790166180c3cf853906924d34015813b24a502160668fc880130ffc04281490012373419780a51a7100260428149000a007c83c81251dba05246e6803b065e027cc4084bb1126001c04a847d001203bc36c8ec30b6a01acaf1835b1db504960978e8e810b652409a9079000a021483f9a111c56001c01d9881097603bc09281f7243a3c82092c0471f2201ac18882e5043a274429e8fa681df19b40e8810f28c1021609a8005001241fa034c17b0cd6071c98d923523864a3c0a64009808e001c004832f1c4e03bc188400982aa4c6c102817b0cd6011c13c89d101de00ac0348085024a00220aac007027e12ec265850b129e2254a148e3e827f05ec077814c826b007c806812fa3a21a4c23c891481df0bf433681c70b8203bcc0e923f040a470a087c27903a25ddca1690010a8e0aa4aa1940081cf076c2864005a0f60014053c01f20cd001683c80050292029c073810f1d963f7cbb581ef129a43e4d0180b32d524302087c0e7014e052400280cd1d9636ac081c03504e2130cc20968281cf039c00280a720f20524758847d2cde25342d488890d9a59bc4a690f9252e0d2488480591b21039e83c80050292033418984cb1f923ac4b37894d0b5215a4055d4d909f641f2053c0a70156039c6bb988904e1039ec698daa8157029c0a49079000a0334806832d0d26001c8518fdf1d96193cbb581ef2c0a02ac4a684d10d9a07cc86040a7a0f2007c002847931124034b37832d129e323c8fc8935014e1bec2dc94e0801316942d1851902050016002801f00120f1205fc0071c5d002683c800505b200ec00382ad2ddd00160048e49017e00240029079003e191c1ff84793112039c67a40bf801239240878009000a052483c83ff2cde25342d480bf1b9a15a472d40bf8996))))) (q (q (q (ReplayFast.packedGroup 6 0x396277876301ca053c756907100b252fc3f440e5829e13bc26390e32c861e8c29d80e500b252fc83c80f98b8e13e496240e59d664af419a93a101a903367d38f9f26f21afcb5040c7800e3e440a784ef1f4e39f402c84c7297e438cb218f9f0d4e1a7c29d846e814f4204bd4908e812716a4ccc4089ab1a403203ec2c1308d01e619b829680530d14a238047229209e403e82b10de20764086802880d325cc8fc864907424e02022c0c7008a40e202fc4f90c290116006932d099a01240348313019a0c44a6a8045003a663c1d4937d2fc2059c1c787030a4e017c714907932aa06a46f4944f004a501a02fc17b20f2017cb9f8f2080bf402c83b80931d5d0116006804906260c4406684cd00d201ec3ad83ad022e13ec2b5924f247e1cc402f80a701f2011202fc4fb249e13341d6932d019a0124188866f02f60d1c18587b90b4a04642a4880725b9011692c89d10832644a006d039018e00340348045008e017c034800d008a01ec04483c5018e00340348045008e01e408d805e80f303940638045008e0034034807900bd04de197907a80f301a401d801d059612ec022800d00f60c4c33684fb13a201ac8f19689027a1cc496980a7083201e2053c047014d017e13c807b0eb619b402f411b80d201ec044c66d13a2022403cc9d100f2644c08b4089899604fa02fc4f10dc20cec8a487fb0ac6513c37883790d461a7494983d926061ceca0c4045818e01a400680cd008a02241e2807b0eb620cc33687fb09e25dccbb48e351d7203342e781dd1bb2017c80640898112033471540e5819a0b62044c00d01120394bb9804500d201ec80681dd09e219b43fd9769106600ec2e78eb100bf510444990f521f2226c480832b045a634407683532e7a444ca6b83892d6e0b9c02f81e1089a109c8e181a92e5227747bd40ed9ea23e9ca0e90ca81cb0224022800d00d213c4003807b106619b43fd976903fa173c11680ed20020392076c03b203e5412072c03b013e224c87c889b1202001c76190b11f223cdcc6894d706a65cf4a1d81f103ea5adc173972881130224022c069001a0074189807b019a0d1c33684fb0dce045c26584370ad60eb4b44923f0e5e1cc4190801b06220c2c20585350fe621ca006c0cd018e00340229086812353547194083acde16a42b4894c808b0034712800d1d56003404880ed008a0f1407294d506fe020cadc404581da024400683c502da0114a6a943120ea128484c835301263d84b6a901681db0224048c069001a007427b809101da0f1427d84cb022e5a2439889d10c5a49640ce991281db425c6ec96ef0c8e0f14a6a908e8123003400e84f701da02441e240ed82da0f14035804529aa132c188943101da2ec42939955211d003600690728163194c09b400d8162003416c8de10a5a5354d1899551ca102c608d80b1003a039418940b1801a02c4a6a803b0c5602ecbd240b18076001c05883772a09046e18994d50476403205dc64720f102263ad8068801b00347148007001a022400e90a3008a50c418894d505ca046c0a884a106bd0036044801d001a50c4a6a81db0175054601d852f038607ca006c007003a011416c803b001a0ca40fe86e104f21084a278162801b00eca148895129e59bc0a591412a0a06ac00698e68297001c85440b1a0f60cbc7134089811201a43ad84f7062602463738045267a0c44a6a811713a20c142b580b1259a1f749694089812201a43ad86e700f613dc04483128123001ca18906e81134cf427d806b02da011433783110996535408b80ed0a360eb4b4485770b9a50dc313811880f71d8400e875e80d30544996815100f601a427697470d361a849e880cd02960224a6a95970032024471090512cee3c4a0a5c151265a054403d806909da5d1c34d86a1003a02249e880c7019a0124a6a83112b2e00640a582e51ca2056c1a9818d1d2d056e8958f052d5e408a0a8c07b00d20224a6a803c80d3043c03d8069331e022403480cd265a001c8518e3f03aa4032034c07b003a022401e8151018e001c761866109e220cc09a815b0b36081caa29235034a01a42ba863c82b7001c0668e2706a6001c0fe98ed0a1a5d44b2a809f1136224c48089b121f20e24b5b9113089e20fc030805f0409054603d801d011200f4066815102b5058ebbf868727f5054602380c702a1056e0038089018e056c6e48e9303aa3afa0adc007011201ec01e801d02b6389c003906d000e194cb3b81d51e01056e022816d22820b64003815b01264074809803b02c5024e195964f0976024a0b1c0070ca60754bd281b51ec5056e81081d5214d0546419914925be09e419d86650562110c15d826522fe089a05ac6530c9a42e203dd07b019a0544996903902a201ec04480b50fc6001c063804910660874714906d065e0c440b182e5000200dca7d8f1f069203e62a582e0816b02240a88833000e05ec05a815b23da669c83740b580f602240a88833100a343407c8833100a01dc244800702f62d8c2668ce702fe34240248c9306ce02d20bfc4c5148102d600380b5214501ee0668151265a05440bf84c9011201ec0bd94d5012206cc70f8e210fc614342d4894f129a25cc48b84050a4e484cb8982a30b4213542d285592d1209b430e867d293233520d9c1791ffa3ffc3f181312cee06d4143417f80f606cc03d817f0112) (q (ReplayFast.packedGroup 6 0x3cda09ad0f31e7103b600390af2e2e001c0de8f9121e63cda066c0b1019a41cc09a84c716b24c2c0768edb0d0e3a64b5940ed83ee03b486584c726160814934889321f25c9c7f840ed83ee131c985933b2e2e0814934889321ea03b2102c331202107de5ac8687098e4c2c36788e3066207dc83c805933563eb20fbc4c726164cecb8b8f5f20f243cc77e41f5836e5e9209ad0731b8a394409a8e2d16b2131cb8b868726162d7c6f8945923f6435a0f9c331201507462a194ad098e2d64335852503a1075e26384ed0932504c38b41d18d361a842a184ed2a0252ea066c1f3019a41ec27683370dc241cc2a1933b295a075c00d81f4819b07cc0e880cd03ee4cec7d290c91e9e43cc76c41f7805e3b3485c8f7d1f3201640fb945a819b0cdc066907308ca1d541a840cd866e00bcbd2850d129a43e483980cd056e0164884834927ea006ca5641d19cb213b419b86e11c92150ca56866b0036500422d85fc819b1b84276855103a2033401281f5af665004ba541f381ae5c5c83941c389fa01c409c81c301bd07c627e82190b8e471432183492ce10776191941683b713f403884c701be013cbc3815483b3013ca22833d0dc21b2c9cf93a083ab63ec3bd85cd2b3e1f7412f41c382fa0c7414e41b9890a435a0d9c6472cde06cc4a640b1816240e20dac33d02c506ce87c8917221218741a4982c82b701548a486a5067609e460382be824743e409140f989fa03e44d740b181623642098c15b026106ae6b281b91a89048e0f781230125068e3238db2832f1b84c624123aebe02ca066c05316d253bc0d181228163419c05880cd018a419c05880cd032e0c4a0d2d1d7018d067627693ac832f173c0cb8013098e5304c8581a5019606ac3e5819d092e14320cec94f112a06720d5c0cb098e57fc2b5990b29821c6c029854b093e06ac11283dd225906ae26384fd00e21c6c34041a58d6a4714065834930ee26c44aa842c833b4afc6fb4197819606744d781e1034a39647a781971fdd069627e80f880bb13b4350805c833b131caff856b3216530438d80530a96127c33e89af1b4608941ee86c4832f19540c6c14f11a903e6be1819b31f50336066831301a203e402784ef0b9e0634a5340f98626033402784ef294e06a4263964301f2149c3c3418da956076209fc4c7027e591a0bfd9df272105ee29399551fcd05b67f7921f12a2223cc678f4e82cf3fbcceb8fa482c7013c370939f09de13e4a0586150b86446422d40f384e63a02066c0f3019904d602c810db3563802079c3130e3604d4715802f01e604c40b140f3805e1c6c02c84c7026241e4b378167129a43e405781e1005e191cbd281a92cde173c199810d20fe03cc0b8862a82cf191c11e98d12f4a59dc19881a9266504d67158eb106261c6c263813120f651f419b84ed0e36173c31592bf1126225487c894f23be5d341a493f5052e008400d86ad04fe5a34bf0849d096e084c3ea841d2f021d541c24131898e13e4b2385670cca5a8400b8075225a1b1424e877709b24ce431c8211105657a4a98924c821b25544d8894f23f225cc367864931e24cbc293868706924d72072c4ed05d90176a12805c8163419c058810d0262135c06580e51fe2530400190ca81cb135c7f894c1026a03948674135af5e54da098c135021b419c05880cb021a0c4c09880c51c5504c60178369238a078428184c7298257fcb31856502621954a9b81bb113204f42d588d7048243fc0a38f49219a014ca55854b0ea6136c24f84450e9240b440c976d024104c6a608fe706d204f49238088821b00740628e5906d2032c086801d026204f4a60801d219104f63238893112a245c4a7828100c504c62e78fcb257d0436003813c818f191cbb040b1a0ce059c058907c803341fc00c907881630544ac680b1021a001c837802f09f6131c1d6900d0662031c3a9846d0cde04c2063c13320fd02c600e810d018e05b472c8007016238fc3a9846d0cde13ec26383ad026358042b092850d7e207c40c884d27625aaa058c0b10b9e394472e87e3026214340d4894d21f2435c6f89243346105b608680c7000e056c71f4167a0ce04340638edb000e3734761802f02b6058e7698647271e39bc02981710a964d7c12c8e7c82b7131c1d684fb0cca159cb5083c90d7e54c4212867681cb13b4072410d818e0336715952d1f91031e06880c7021a033209fd6a100ea44b2086d5511f91033627780cd1d16001c763810d295639ca086c0071d8e1954018814f098e590c2939805292a519a066c0cd000e3b0c27794ab1cdd03562aa8edc819b03347e487631d85033674392c109de3b4c26396a10e46438cca59642818f031c0668fa7003a3e92066c13f019a3f243b1813d2161033606680d5021a3fc206ac059006213bc32a814f2c6652fc25d80d501c904fe003813f02a242d4aee8f3a82a3007483d413f827e4344aee8f50827f13bc00e94ab1e9d04f600e90ae82373b1c00e8ec4821b00747f740e5a1a20bb486540d5a1c6590c3d184ef003a432429d8612819b3b6c00e8ed8818f03540038f91018e13bca558eec818f3d6c0038f91018e053c01886550dda39f402c9633297e12ec87180cd2c85035602784ef01ca001c06a87c51e39035602784ef01aa529c0e48f5081ab13bc06a40e581ca3f2206ac3350dce67ec06a81972679) (ReplayFast.packedGroup 6 0x584c86181471302256422d407d8206409a036d8d31d96040c8064013802e130c009806d25ce094c91e801d217d01b600b801300fa01b4724801d019901b600e8e59000e38fc72480cb0a060da4c0791c5308e1b0403685670432078401a84c31c02028c6f88f570caa05dc2d789390a4e11a472e986b24da4a1a03ec013003a005c03e8e49019b396401a84c31ca25e3cac6988880fb004c00b8e49003a00d426184892b1a155449d8491126e2544c3584ac802704a40098017019a01f4261825280fb42fc00390a3019600d403e84fd00e226bcbe198e3066e597c220813b00361ab4b4680b9097215ac2b295670b0215ec112814b03220b5408e87cb2f4903360948013002e3924066818d000e38fc27e807100fa6374af2894d122e39444d798e303c21ab4b4d80c680fb13f403e418d819604a2066c007006a130c72080cb1c06574490f8de3129e24d4248868712760144066805105f64d1a094c01709864b9c094418b82e2014401a84c30a164e1c4a78527112a4d7c10595aa8253062c72d401580b2025c01a84c308fa142cbbf827b022a253c4a682f105d20a1449a90f9002a47ac884812902c9062e00b84c325ce373400b80131c92062c02c8035098611f4285977f270e09ec08a894f129a14ac296852907ea43e48f5910902560d5402c80971c020b2443e80148317373411680590986142c13d8115129e25341fa893521f247ac884843102560d54096418180b2223445095ef316244220b2cb9107e5057601a84c308fa001c7218dc90a16025c0aad77f270e253cb5c8b9323f26442009c01702aa004c91e8e5a802748f400980cb1c01055600b923d1cb6005c91e8155098611f42858951111e05742a684c3006a4e1c296977f0d0e09e419992cf1be23784028808682bb1b3c261850b129a43e44a791f9006a5dfc344868f270e11f46e5809700b209ec08a8b9323d64424b5c83f50dee10c409583550f8661420aac01702aa48f42618e5b302a004c0658df282ab005c91e8e5b006a130c23e98150d9e142c7078dc32efe4e1c4a78097172647e426985d50ded044e0d487f7048902c627c949b03a602ba00bc017208602c400b8112821b013c370833d03b2183c9cf939708b5017602e815482171bb40ae40b1802e0434058810b021e022e27580710dce0dcc30092e901be022c03d83a68217005c08780b12e8a042a09ac33b0ac5042e058810d002e043c27e84eb16b2042c2638139238a642c0ed8257049219f40e894991dd504861988ffe821b005c0868113839602c2086c01701b102c600b80b120a503de0e69556815f03dc0574017802e364206bc1ad0565005e00b80b101ae0f14277823105065a1206bc0170162035c83340f7839a5a7427984f90ace1974b9895a929a20b1a057c4f309f2159c2dd8413015e13a48f88449165208841f097d081af013ca56907280e700cc0188f02802f419c0588073021a005c06580d7046213ac08994f3031a03dc7e440d78196035c0fb801d098e598c1d68071042e0da436b80532982032c7ef81210c9e42da090cfdf06d247140f08f41031e2352029c0530a9605940758181093e04843d286aa81af0da48e280d709d6081206bd4c11fbe42dc6d28f96802f419c08680730162035c0c58017045e005c003801d03e60ca40de97171f260d9437383212faa009400d90ab137204d20f9d269112643e48f5971709d6001c30c88f8802f19ac00e84fb098e2d6400b94ac831708c400e90bf031656340f9418b898e04c4017801d216e062c86184fb075a1d4c236866f2c02158494292a710022d4c40c9531091906f6ac681bc821b02c40398e35021a392416c84eb06d24714102d4ad00360da4300926f2c1a4fe20fbc4eb031b170430041818a96117a086c2d91c920604c9c8dcd00b2043472841579b9a39440ab8e00830313ec724801d295a131c5ac866b002f005c02a84b5228a1afc9949499064e096c596414189fa26bcbe1819b0c1d03e627884fd0b7615c420980af078613a4a12821f045220aa076c7fb0eaa065a057c65d2d3d01ce833831300e602c405780ed028203e401780cb267652b42638b590a86042c02a990b2652471489683d9312216943228f232f49050607c8e5881db02bc0a094c101da53044d780cb03c206047f881f70976489c8658f510c9e06320fbc02f2196193c102920083032d6434397572d650506a6080ed2982032c37684eb06c626bc99d94ad098e2d642a1801b321657fc34391450cfa4ca4a4c912d0282554c1ec83dd030208942d285c10c8a19a4c1c956f08e61d5c18f8e190652670c72f410b898e042a057c0af01f242fa0a5c755302d02be8608013015d03b602a80cd80e20d8c4d780cb04f20ae4d1640af81963f7a039c31301620334c9c807301ca42fa039c07332723b2a039d939015e015426396472d4201d4039813f2fa24d1cb1d934a815f0164076814b20522fe4449889521f2253c05781e102623f8ca5794171f36624c863414b8262052c25d900d0d9e01640178bf90662226c44998d1136243e432288c68297142c15298951f5d03b6c9c8e48819b02c4066823105b2001c0768ec3029601640fb99ab1f9107de27599032e2e001c7c890d711422254923900c837b0cc480440ed800e3b0c16c8007046201640a580ed1f922d3ccd984bb244e))) (q (ReplayFast.packedGroup 6 0x224093837b006a130c00e850b32025414138894f06521a1c8ee87fd07021b848a382790de20f3a044c0130016007427e8089014a03e483c814102763f220a0c32b065213c401a84c3003a19ac2859387129e149c8ee92e32a8a139ccb390108277369430785c11efd022600980350986142ca82894f065247743fd907f064662e2009c00b003a004c0448127814a3acc07fc4c30a1609ec4a6837d315d02261bd80350986142cc809505129e225495f84c31d5e0e04b8593e10316399a009c09b00160dec06f801d011241f403884fd0136130c285894f112a41e495f8323035241fc07f93f1002668c207fc4c30a16253c44a8517257d022603884fd006a130c00e820f311a159c044844b0972171435697b30652541207bcdab1a7236cc6b08d4f0c8e097206ac00b1b21034601d87fb0a16340ca8240c5a456006ca0080af83f65512044c50100e2159c15e91c48103007403885010ace12e435684f507860cf4c60406d80a2452416183bf0d2d002e00590388027080c337817102fa03ac13783170afe597c91f400b8026031400540158eaa1fecc7f86690e2a5f742fe867f0101002e009800b002a001c0a0906e802b005c83d923d1c55004e758801300da002c00b84c300b200541a19541011266cc06a8f488113040c1a1954101a23bd40688343006a130c04485c1039a6004125922b003620244d496d72d920e7cc5a940f030102260688059012e00d4261847d1eb604542859387129a108c07f89dd1f610056009806d0016005c044833500b2130ccd99541002a0134c0080af28d23e7a057c059098666cc7a4401580b2130ccd98035015e053cc6794692c6622343228935091e149c4bc8fa1002a3d92057c059098666cc7a580151e09022603680d11f91004e009800b00da03442dd84f30112001c07b862d015e3b1a07bc4ff09f23b1a044c0d10e3602bc1174013802e002c0368013003a03442dd865d015e3f241a19541006a130c1258089039a60040d3801b0a4e26a4b2c839b073e24d40c04089811203560a781148113001c7748f3d0cb26672009c06d066a005c005806d002616ec27995410e32001c06884f3098602bc7e490b51e760054a34902101ee3e52009c013066a034401a84c301122234450894f28aa47ac28482351f910226aa0871b000e034401a84c3126a123c29380af0cba3f2479c897928d23e4a036c01709864b9c6e6806d002e130c0ab806d0016005c04484f100b200d4261866b0a164e1c4a6852721f2551406a8e50819713c40764089802e032c72d84c30706022206ad3df1be1032e0098e5880db005c26192e700da002c0038e3f2ee63962051c01d1cb501b600b806d247a3732036c06d002e48f4051958d1cb5028e00b806d09860e0c806406d802e48f46e680138986142c4a690f9302a016413d81152ac647ac09583f506ae0d54880400b80260314051806d0016007438d80170912032c06a985f0631035601a84c32f1e3b4a065d58d002e130c01a8489003a0c64248893712a261ac06a40a380da002c00980170146032c00e803509861224afe92f1091d032e00e80d12b1a01642618155019666cc86440cb806a130c2448fe90a9e5e3a051c0170016634c044401589861a4c8908b85126624dc87c89513035002e0368013002e00540938edb001604ec068814a8017034405180cb20f600d4261847d0a9a4e1c73b84c30a16255c46c8951111e253c49a8527129a1b3c23e81c9019a0f54aab800b2b22051c26c97090ba2175c89f94c31d09032e01a84c30912032c90f894f126a0c642484167898611f42a698150d9e3a5c73a970900160332093c1271db504b623e95e5025a253a093c0d1024e052e73788b51d0d049e093813b868613d4068804b2bba4f8c0d48035098611f47438655243e253c49a84910d0e39f4096c9730b5e53343a1412781461224138868706320cfca028ed90096001c261847d0a9a3b0c73e953d01d6085410d95d481973a24c0a8e7e814700d426185331cdd00560368013002e130c02c80d1002a028c0658feb037255847ad894f12a224d444793cf019a3be2065c05909865744ceb921f33663e8c4a7895123e63d32051c059002e130c05180cb2ba266cc7a495dd02fd032e02c8035098610a44a7894d12a224d487c888f23d64424a2a95ef06ae0d5409583f50259028e05180590986032cceb921f33663e844a78951126a223c06695d11e95033602594ec8197028c7f48127020604ea00ac017002601b4068814b006a130c00a804d0196059c7e4921f129e24d4066849082cf130c7f795d11e9d032e0268035098657f42488687019605562618154802b005c009806d01a2052c8068007098600540b684f502ce4d247e441679dea3cdcceb86e12e623bb200ac007006a130cafe848f0922149c343815509ea0d0caee80150caa675cb198f91028e1b844c0805f0e2e5ecc8c3962882ab059c7f7953d03c24e420a5c4c301463fc4ae8955127223d44ccd8fa68277025c01a84c308fa40bcbc7938731926432094d3cf1ea1028e04b8035098611f40aa850a80db3b2c0368013002e034405140cd8d0e032a051c05909861ecc7ef406d802e004c068806d217e028c76540cb8dc20612051c103000e428c27c834309ea130c2448fdf0dc21b2cb988f97333a51a40f286591e82) (q (ReplayFast.packedGroup 6 0x12cac7994880a300d426180ff2a09012e304822d0016010c90796590a4e00d4261849100b2004c1bd8149000e000402598d33102558c13d81150a160d241a5834f05e6253487c91eb02562f640e0805100da00fc0409299203902060958164807f004c01f800a80db130c01a988131a6001c81090a702060572028c4c30a16253487c91eb03c204540a380592ac60d2433285670b3e4864c4480510c1601ec8bf8cae80a34a5c72d404b800e42bc332920f2cb2149c244856700a243441e493ff217e54c4978859f039e012c08e811f01d210041f14051a41e596485f8e590a5a03fc97d40438026002c1bd80ee8003004c06a837b3132014404c84f303a64a7c06a80810d9e026400080510cd625e4293815f00da35ca000c0d501120004040806d08fa35640219078813302240368dab01aa0004040808320f1000606a8089000e020403680010976363404bc9892d42015c35a9113296202f2000c0d500020202044c01301aa0dec0a4806d1a7102060098dbb00db0144009800b06f662642618035270e149c1bd8149320241ecc69806d03a613cc9ec85a70b8211f4b5c8099253e39d2036c06d32023b2c2618035270e142c4a8888f129e24d44a699010a5a399c261804b019a03ac8a08057005609e40b3406d8986640423e8eaf0a9a39da000c353012e001c23e850b0a465ae4a838955000201844d8977f270e0c1c34786892cce144c9b640518026035401fc37b329100660db82768027001c00c80131b4d006600e8051010203541bd80dd09fa020406a837b00da0064009801d067a050409a860f2a8207a4343845b2d1a12ecbbf8041007e3502040c01900da074c27a84890dc20cf4a22922b005a006c19289a9087e4fe404080af0a4e105c9c34081a8024e12036c01300da36aa03ac1a52ac101b603a80d500260204036801901aa01d40409943011212ec1bd8013003a1b8419e802101720714a22922b00360c944d484192d8212d425b84df0ab206840f080c5129a43e448b94d7018e34da062c0132cde36ca05cd943002603da044c01330da142a040c075002602040c4850d129e25cc0448013035601d40c484fd00321b2c2d384871a9d022603a8019091213f419e86cb2336029405b80fa8103030c00c407581aa01d408395d90976006428584f900e2159c25c86b512aa26c40f8808080eb03541bd8019003a030c03a84bb1312008619e802080eb62342b38019018613d427c83c301aa004c00e8075017234d4291805709721b8404440b98a16253c49a8567003213d427c83c30026007423e93cf1a4e34fc291874300ae1b3425c8089867a021e35697b280eb650c00c406d9aca41e40048d30803303541bd801901bd01460098dbc8033004c691805101aa569c1bd80d12ee601ec00c40218dc2008403a832528965c52028d5a700260354285894f112a01b41bd805101b101b6150806d1a3e14b468a406d8b6656aa028c07109fa142c4a78935118a004c00e808925be09e48a4806d00a2104421f802b010e0dac343869d01c21b140b0844701720e6468f8d1703524eba044c0d50a16253c44a8d23288235ca009c1570112002c0098129018a0dec06e82710986142c4ab88d90d0e3f24278800706f61b84354833d29d604ecaa081e90ffa1feca0083cb08ea4bd41ef801b2b1217e40898c871956053c1498f00818b031416c41298112055c09484c31f92001c11888672ba23c74138868709ea001c19e9947233606a40968f768253055c061812902ae0224005800706f6130c00e90a7241e4f3c38e8f3a8253002c04481570186001c01a84c332024e1c75f852d328639aa044c08900160dec09480dc82771b84cc34129827604a4062c0350986142c9c3894f0a4e24d40e984f10dc20cf4a2280c53199050696f91490c1e10fc9fc413b8026028c0a0800b027604a20a0c0890016004c0a54089801604a4044813b86f609c434381358dc20cf42b14089801609c4343812906f6022437081348113002c138868702520dec09d8329011104ee261850b12a2223c4a788e1006a4e1c0098e090a4e002c1bd82ef3312499c03f800f0692051c14a91c5076a040406f8249023e375a094c16d027605540a0801d00160ca4009837b0986028c184812882ab004c0058035098664049c3985b06520dec0aa8dc482db09c4343817729d6002c09d816d02ee030c261850b12a2223c194817d02e63c7c80596491f8905f61388687065202920bbc16d002639220b6c4c3006a4e1c2968f210276055c1388687065205cc052c4f509fa007437080810d96029438b4157802638aa09dc13b0026002c00e815702da3b3c726801d04f60bbc0b8c103205105b6005837b01ba05b4261801d328604a6907812882db004c05141578276002cc808ecb0016130c01a9387320204ec009837b0a5a371419e8155861239ba0a5d9011b99050600e90c08277130c005850b12aa2404138868700260decc37812706920e1c1778e2b29d64032093c4fd238a037c19e86cb03360a5a052c7d300e213f422d85cd0a3e5212009c00b00260294194837b04e21a1c044c6e10ac5004e0058013011103e619d92df22924fec161965f087e4f0a044c00706f600d426184890a165414138894f12a21a1c44a888f257e0ca404d843d03fa11ec02892cf08e1004e005801d0026) (ReplayFast.packedGroup 6 0x401a802d0086421c000801700263ae402c83530106558c84784bb012d00b601a80130dda000400b837b0eb6013c27784c7093a04fc097907d005a000400b90b71d961934071402d805a41e201ac0130dda000400b837b006a009a025c0710002005c003837b00261bb4bd480a7004604ba021c001213100d627e80710eb6013c27794c1098e126c24e812f2bfe642cae585490ae602a4897912d046647141ec80c32d92089a016d6430a4e438c34380130c8e071a011c3232621004e1898023002636ea011c023002600b401a8001002e0deccd88042806b007401180130002005c1bd804302b6004c01680432ee6000400b801d006a34946be8db7288222544a7801d2ed607446b740358026008c016803500865dcc6d98001002e00240e88d6a806b010cbb98001002e34b469b8d132b72193c0e88d2a805b00d4009804b005a363c02794450352131cb21852732aa36ca025c04309ea1b84b9881b4806b007401180130002005c1bd803502b6010a01ac0130046012c00e8001002e0dec01a81a31a4600040b480168097039402140359a6a347c6bb99e52e7a36ba011c0130002008c01a8d9d009e52b401a80131b5a00046ce8023018635b4a6084c72f0e36d4b218d510a4e0d7201ac023005a0074027803c805b004c0214023802636ec27e80710086008c01a98fa8047010c27e98fb0212010c27e98fb0dc200740388001002e0deca6084c726fa642caff856b0aca0c3401e968d005a075409c94bd00460d240ce92ef0ee6572c2bc83cb081e113402583290002005c1c488fd120222544aa809f1a3e59bc690404b83ae551c43184e2808700046c5403f9cb242fcb3b8f4e807b131caff856526fa13b403884fd00ba1272018d66f12aa25344808917070e0d240314013802641ea00dc4fd00b5004e0098001002e0dec00e833d007e0c2400d804d004309e48a482b10de203c4a0c401b80425dcc000801706f666c419e86e10ac65e6c00e801b039a07a42e0942b0ebe00f4025909e8037000400b837b2f66037400d81be8043000400b995906f60cf418486e1003a008490d804f030603740d4826304b6058c028803109765f842938111216e010c86540318062547c02f8073113e40a202fc0590372148c7b44031aa3e40c47828031113d0146000801706f60c34cac805109763b2cbf080671da501469cf83cb20f23abc9ea864718b62cec0808e668043000400b801d00423ae484c8043210d00860008017003a0dec19e802109ea1b8427c805f2e62159c04384b880973aac23280e2808702ec071403f80260cf4000801706f613f436580c3016e00fc09a810d32b2597c00e912d321601c427e84b90ad61604bb985830976000400b837b061a1704093845b06924bbc9cb87a5081e11341c5890112aa01bc287403f8026030c27e801d0002005c1bd803f03b2076a01fc03f082e000400b80b732b2030c19e804302e6142c4a8888f00fe3f0c0a78f1a808702dc27e86cb067a03ec052403f89fa13d419e86e1003a611c02f9731010d004e0098e590002005c1bd80d9007e004c000801706f613f4038804306e64ba406f99a90272305cb39820d0412014402592d307de039c874942f0d8201ec96b83e280a3000400b837b0115012e85f90c9201a04f4a20404389fa00fc0098001002e0dec3ad805109d6010c0028833046601b4ba2804a80db07b4adc40518002005c009837b0eb6010c00280b50a1a253c44a813724d1012e1bd9959061a40bcc5590348087530401fc0130002425a009c001002e0dec00e8013015a00fc0ad8e2b003a4034a20889321f24dbc83e403f8002005c00e80592132105c2914013804e004c6e686e109fa502c0848001002e0dec03886e109fa502c01a830d32b200740728043007e0ca4b2f850b098e4df44a8990b2bfe31a4b46888f0d8a44b42b5875f01be5c5403f877303ae48fc97781470796217420740438dc213f4a058001002e00741bd84bb321657fcb468e491ca24df428f9a3103aa655409c8527033900fe000801706f601c437084fd281600d4186801d09da131c9be990b2bfe31a4625968d0a3e15ac3af80df0e06075424c81390a92572c2bc836b25de0f2c91f840e8027000400b837b01b21b8427e940b021201c437084fd281600d400980710dc213f4a0580350002005c1bd99a9069263f48064035a5be09e402a828b0855004e37084fd28160074000801706f6004c25d968d321657fc806851f31fa077c0ea4013805e000400b837b0a162e5c009894f06560d7c44a991703863d7a013c00120cd004e5cb837b06be41e41f382de801713ec27986e70c5a09e419c948f08b500066c8801300160decc4c800b0086483cb2c852700260dec0a4800709860004025850b129a43e48f58051007e009c335897911f1009e261850b129a43e402c9109069209ec1778035241e1244b2c85270cd625e403692993112009a036c4c30a16253487c8103024a40c2013d2990dce40bca47802680a3002c02180130002130c285894d21f247ac02c9109069209ec17982eb05de04541168051006a483c248808100da01f494c988880fb0454261850b129a43e48f5812b00b244241f6970f00f901b6261850b129a43e48f5805922120454036817081033924036c12b09860592025c00b241e5964293801306f6)))) (q (q (ReplayFast.packedGroup 6 0x1a9c1678213046e010a02bc0ad000200c402ac04501b501460189038809f4cb4824404b80960002026c0010062012e0228fc880875e1c0ac403d802e000427d924f0d7e13240188045003a012411f84ef01b500c60188151002d00c600080c91d6200b400b83132b1a403401c809b16be00cc27d8133006a3f2483f82ff006100d60698000806707ac00040318aaa41e2017c00704860002016c1530001005e000932d002d00ae1979738804f001c00080cf1c7d005e00b8312804b048c2ec401780020124015803d0046005c7ef80172182004c00b8025216e002476540258056000426484ed26a61a8434d802300d60124ce7802701b60b3c3be93d1071e004c00b8ea3011e41440f7802d11a651f47889445067a06a4120814724a25d4ca279867004a09f42ac82af11960f5cb6b8f6f06f22d42016d0f901660d24a22833d052e06a420e89dd1edd00ae0168017804e008c0008049005e026c00b803d01b5005e015802f0136008c0138013002e0004264806b1fd23f0408296770a1a56e477b894d1f6a036c93089170d2e018a017c001009200ac017803d000200ac0178023004e036c02499ef005600bc0008023339e004c0bd402f8046009c0098017000213247f48e031f823fd408280c10eb6143400281991d1100ae0008049005600f400080230092673c01380db0026149ca2281a90f0d00ae00980230caa009c3ad824d025d009e000802b004e00b60118017217d009e00080270057132427693530d421a6cce7806b071e012419b82cf005e1df4c33857924a20e5c1d780790faa065a013c0270046005c7f74027804e008c00080c9019e01ac264802b201a00e413940278002033c0118e01002600040678023002e396400084c9339e149ca3e8e510f9652e2011c00101a6011200bc0230026005c3768027011e14344a7897323f2036c3ad812f005a20cc82b90511d463eec338880d03de30e420f8cfe805b1bb43ad812f00021324b218527005a192482d402d8dda000426490e30eb61a1cc78812e804f008c000806b0992033c0188027005a00ac814402d8062004c01390bb1fc6193c00080cf02f23932013c001019e008c264806b004e00aea37802b066600ca013c0311fbe00d40188013005a408c3278026805b0cc485b864f005900d601887ad000100c601180311fe2012c00084c900d6033ca378043005600d4b9c404b80863fc4bab97388087100c00040318002033c011801300d61324018946f092e0004015802d006b0ca4019c30300d6012413c92930d8e6212018c00100261bb42648b5d006a00b41948031006500d632380fc80671324035943506420d840b5839724a100c6264827f2d1a1354c9a402f8d5a50d4896402d800201ac26499c30d0e4d4cb36802b09aa149c92884b307460ebc645402b80d6132495540278a1a253c44a92472015008e00b8001019240e200bc37b002e036c1bd802300261bb400084c921c61d6c343812f10660654338850d129e47e4c2a87e10119008e00b837b01b6004c1bd86ed0002132487196430d0e149c3ad812f10660654338802308a23f8a011c8b10fc65d34194894f243625cccb9401780261bb41bd875b025e0654286894f112a005c19780a10916008c83c401780261bb41bd875b025e000406080171c9a37f40ee8e46802f0004264990b0d6a0304c6e850d12aa25344d889171c5a1b3c393834900c641e2009d4d5000336440008007005642040138001002e0dec06c802d09fa004c0008017006205bc44a894f005e0cbc015802706f61bb4019908f2df659bcbb59505213604bc8438fd3097657fcc8583ad0ad6159439891c502720784911824f1f0e48743dc91291e5900ce03880130002005c018802f065e5ea4a82402d8002005c009802b06f61bb43ad9099006200bc000801700260cbc015804b2a0900ae18980270002005c1bd80d9005a00ac0138001002e0dec00986ed098e4c2c5af8347061a6564625402d8056000400b8013051e00ac038802700263924a6084c71ca257fcc8586472ac2156435a8955129a01d44d8891703c2018c1a4987725d2396a015c4bb00564c2c038802b006212ecc8595ff09fa00b401380130002005c1bd86ed32b240348958349238a66a4b398209049e150c5ac8565265212ba018c0271c5500ae25d95ff09fa01c401680270002005c1bd803100aa09e401581430a4200cc1b983ad25d204e49e0820d049e03d42a58398806700cc0178001002e0dec00986ed0eb6530409797b12df642da019c4bb32161ad401380131c92530472886472cde25544a689b1122e018c1a4987706e6396a018c4bb321613f4038802d004e000400b801306f61bb41869959201a0cb4018912b0692471460b9673041a093c019875b00f6120c3dc840f023249643d088068067004c000801706f61bb413340318026000400b900d065a656425d80271c9253047288647006100b60138001002e0dec06f40278626009c02794ad006a00b427d8001002e0dec1668043006a000400b9959201a00cc0ff4043806a00b427d8001002e0dec16684bb2c86438c3d1802d09f6010c277803500261bb416293790cfa1b8c95e84b50962169c02b85591f9213ec8398eb1036604c483c40438002005c1bd8035045a037201ac027005a4bfc0858012805b0c4c00090673346) (q (ReplayFast.packedGroup 6 0x19a439080332f8e1faa012c20100010046005800d002200c401240118006386c0018005003a02b4003903d016241040f7864f0002132c035976b33562534009801121f2203405990610e421fec33497c700663db2012c00920f1008e72880091c45002e0068005003a002c0118025007609cc860800b005600960118001000a033c0514023801a002c0118049004a01041399072804b00340118001019e009ca6a8e51004a3922024c02300160034024803b04e6402a024c0230002033c0068e0f048e5a9c4a6812329aa3842011c023001600ae006803b0002033c189802b2f4a00e6000802f845a68a4bbb81e280570004a6a800509e203b44294023800a13c400080cf001a001c07680230a1a25544a689b1122e009c035977309963974728800f83de20340074023800219640d882908017001400e800320d60034001800b009a00e41399065000a13c401c800701da005c28697a5129e06dc44a80030002141c25440178006000432786592106535484a400b801a00040678003001638e432c801700d653542658e3303de2034a0b801392aa25344d88917001f637c025400b800600040678017001638c4b53894d02460242006c0231f91002e0658005a0f6002c0098005001a0004c7a800f013600ac035802f29aa132ca3781751cde12ac912402f800200ac0058013000a63d4007900d29aa12ac923402b800e001400098f5001e3b0a009c0010016001400698f5001e3a1a006c0030002620c0064005801600bc009800106f6011404d8049005653542308005009d01260248001000600aca6a805300a20124005802f065e003c00180012882571cb5d9015028a3bfa029c00b0092000401594d500064894028c895129e1162002c001001600bc0098049005653541bd80030e361d6c00281dd211d0126024802e8027004c000404f800641aa017c003000200bc06481ae805f000c0078eb88027026c1bd8054801f02b4005809b001e0dec017400f801602b404d800100aa00040078303008e0c4c199968b13a24a4c2659075310a0532007c313001e0004022800b201a3efc923889529aa253cbb59058801f0c4c005803f310600ec000800700ee62248068331248e226c44988e521f2245c7e49691002641e4a1381ef0c9e003c03080b305320a6c1f482f911ce4534b0586230c4214542af404d8006401a019c4f30b8200ca025c72503ce188a005c001007e63d4758804f007a00fc715804d20f2012cbb5894d21f207bc05983490016014c004805125324302029d05300a360fc049400b809a41e4bb5894d21f207bc0598349000e012c81c8009012a002c83e404f9c560214000404b800263d4758804d20f2622480680412efe12ec025976b129a013c003903920e641bc00480aa809f4034000804d008a63d483c804b2ed6253c49a94e10a4e253448b91f90c9e001cc4485cf09e64d14ce186fb0fc25fec111804f1d863b6c73e984d022d013ebb5894f126a5384c4491f90df61e2cb0284d10c9e670c4a6891721f2000c23c81ef187e02cc310807b086620ccb04404d819e0002024c00100060dec0228fc2807f000c833403d830e0002019c1cd0c0500c600094d50057000c1e24017817e000e00b801d000200c40228057009e00ac04d84610066013432a80170b9e0074015809b000600fc000805700ca00f4264801723c60074027856b0092598c281924f075a00cc2e780510062011483a81750a960c2c20584af07ae014c338822510664714398800480af00c40158043813600be02a80008057013c0018001002e0074017802b00ca016c26491e301821564729874700c500ae00380430055013e009803d802e00740038003215d00be0018001002e0074003803d005e010e00180570002005c00e871b1b9e010c08d403d8006005c00e8001005600be99680c11c9500ae0018057002e1c6c01e811a800700040188045002e007402780c100da118402e800100620114017801700da1324001805f0056013c03591e30ab2607c0f08fe700c70694b37405f80024cb402f900b00ba000c0368001265a510444a894f2ed642da02fc001006201141154003802e0074018806d0002013c060804508c200c4036805d00024cb402f80632e72000c0904063800201147de8fab032659ba02fc001008a41447dd8ffd03265daa02ec001009e030400b8031008a007402e8461000200bc027805d002e01ac26491e3075a5ffc2b6856f07c649844e8999501e9017602f8001005e013c060801709f6493c35f84c90062011400e806700da637402e8e51201a5dac196894f129a01a448b8063000901760008031008a00bc02780c100ce01b4c6e8017099201746ff406d8002535401740678002013c99680c11c9101262648049058a0b3cb364063ab42018a02fc001009e03040188e2280bb59bc4a6891706e6018a027c00100ae4cb4027805d00be00ac757405f800200c402280571d010176000802f007a005c02180571b89013e01880571d4900be000805b006201147e4804f005600ba027c03100b6001c00080451f92015c00b8ea1009e0a7cb9c404f8062001c027800080b7000416c80c1000e015c761404389f6493c35f806b0992478c024804280b3026c06d4057802e0c4c00084fb249e1afc056803d00d613248f1804900ae010e27790e32c86) (ReplayFast.packedGroup 4 0x4200ad541001e00040048047015a001400e8020801f00b4004800106060034056800f00760054973801720ea09ccbed4017801e02b401692e709760054002800906820004067800d045a1f2c13b801700d651bc002800122920d84c634017800e08b400297db10ce3cdc859875503f10056007802d000a00241a08001019e0c0c006800709e2005400b9075005e09dc8594017801e02b401692e70976001427880090682005400080cf001a001c116801300d65354a378147002e00e413b40179ea6007c86640139e6e0064859400f805a0014004834100020c0c00680070006003c0128013282e4204843909b29aa41d43aa908f1e5a00dc1c84013805a00240098004801f0034003800509e200241a08015002e00b40008303000614344a78955129a035c44a89b1122e489400790752eee3e02007c00d000e005c00180011e4e3ccc03594d50996003c7954013a74a004a012c00303764192009c94f129a225487c89e90139004600e802880130024005c239000900260068009001a0044005822d0026023c286894d004a048c829402580164164009c0070049004600880ad0016010a008c00d00220026004803d20f10046008847d000a002c00680070002388c012810f00d6132c82c864f03de5dac009894d101a43e483080b30ff6))) (q (q (ReplayFast.packedGroup 3 0xe2441892368013000c00895b9001e001c000837b008a00147e4864f0d5242a2001c011000a007400080170076000c03280c9008a3efc003904d29aa132c27e90592d1a193cc778f71094e07d478a4003802e002400080771d4a000c2a980350012004401d80f2800700d400480010022026c001819f1d865354769803b1d0e193cc778e7d2eee07d473740178012000c000826b1d7100560008047000a00748a4912f01f1004600097e3001f0024758400b89fa050400240098016003c006822d015a016400b8011000a002400a8017801e003400082d929aa008a00ac345002900460028009001e00341168001015a) (ReplayFast.packedGroup 2 0xdec0228fc9000a13c4007803f0a0216ec94e83c309d2004c36e91c10ecd0026008800300024034adc800929aa682480680090006004401f803b0656541425d800f2bfe15ac002801d09fa5a3400094d52882226c48095b90c8a13c41bd80451fce183c32685c10b7e116c7f9801b0ff6097c1a4836f25de)) (q (ReplayFast.packedGroup 1 0x9cc85b864f002a05a2002c00f0012002c008803f0076000c003800106f601147e480052152193cc7797a51f2206dcbbb8f36800b004400180070002) (ReplayFast.packedGroup 0 0x10022000c01f803b001e001418994d5099657fcc85856b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43438 : (runProg 6 (evenMask 217) (s43438,get4 s43438 0) p43438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h39 h52 h56 h72 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6517 u30 30) u52 52) u94 94) u116 116)
  have u89 := (R (R (R (R Z6518 u30 30) u52 52) u94 94) u116 116)
  have u59 := (R (R (R (R Z6519 u30 30) u52 52) u94 94) u116 116)
  have u123 := (R (R (R (R Z6520 u30 30) u52 52) u94 94) u116 116)
  have u40 := (R (R (R (R (R Z7708 u30 30) u52 52) u94 94) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s43438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3206 u94 94),(R (R Z7508 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z751,Z4092,Z751,Z751⟩,⟨(R u91 Z1424 91),(R Z5188 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,(R (R Z6942 u52 52) u116 116),Z2378,Z2378⟩⟩,⟨⟨(R Z167 u8 8),Z3322,(R (R Z7737 u52 52) u116 116),(R Z167 u8 8)⟩,⟨Z883,Z4396,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5413 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2525 121),(R (R Z7071 u30 30) u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z475,Z3550,Z475,Z475⟩,⟨Z1026,(R Z4660 u56 56),Z1026,Z1026⟩,⟨(R u101 Z1999 101),Z5850,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2790,Z7206,Z2790,Z2790⟩⟩,⟨⟨Z612,Z3757,Z612,Z612⟩,⟨Z1206,Z5075,Z1206,Z1206⟩,⟨(R u108 Z2257 108),Z6823,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2947 57),Z7353,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3247,Z7537,(R u65 Z26 65)⟩,⟨Z771,Z4156,Z771,Z771⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R Z2406 u39 39),Z6977,(R Z2406 u39 39),(R Z2406 u39 39)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3384,Z7782,(R (R Z271 u8 8) u38 38)⟩,⟨Z911,Z4488,Z911,Z911⟩,⟨Z1763,Z5572,Z1763,Z1763⟩,⟨Z2584,Z7109,Z2584,Z2584⟩⟩,⟨⟨Z509,Z3594,Z509,Z509⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4724,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2106 121),Z6726,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2821,(R (R (R (R Z7244 u30 30) u52 52) u94 94) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R Z666 u69 69),Z3810,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1238,Z5103,Z1238,Z1238⟩,⟨(R u108 Z2273 108),Z6847,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2979 121),Z7389,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3276,Z7647,(R u1 Z45 1)⟩,⟨(R Z799 u8 8),Z4236,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z5300,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2433,Z7006,Z2433,Z2433⟩⟩,⟨⟨(R u72 Z380 72),Z3439,(R (R Z7838 u52 52) u116 116),(R u72 Z380 72)⟩,⟨Z933,Z4556,Z933,Z933⟩,⟨(R u40 Z1825 40),Z5695,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2639,Z7140,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z557 91),Z3645,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1134,Z4967,Z1134,Z1134⟩,⟨Z2150,Z6750,Z2150,Z2150⟩,⟨Z2852,(R (R Z7279 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R Z695 u30 30),Z3858,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1353,Z5135,Z1353,Z1353⟩,⟨(R u101 Z2311 101),Z6881,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3110 57),Z7431,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3304,(R (R Z7684 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R u72 Z817 72),Z4312,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1632 u30 30),Z5358,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2465,Z7037,Z2465,Z2465⟩⟩,⟨⟨Z406,Z3489,Z406,Z406⟩,⟨(R u91 Z980 91),(R Z4605 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z5778,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7173,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z592,Z3715,Z592,Z592⟩,⟨(R u85 Z1176 85),Z5049,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6775 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7310,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z724,Z3883,Z724,Z724⟩,⟨(R u91 Z1390 91),Z5164,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),(R (R Z6913 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,Z7476,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3210 u94 94),(R (R Z7513 u30 30) u94 94),(R u1 Z7 1)⟩,⟨Z755,(R Z4108 u56 56),Z755,Z755⟩,⟨(R u91 Z1428 91),Z5192,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R (R Z6948 u30 30) u94 94),Z2382,Z2382⟩⟩,⟨⟨Z177,Z3341,Z7756,Z177⟩,⟨Z892,Z4416,Z892,Z892⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨Z2547,Z7079,Z2547,Z2547⟩⟩,⟨⟨Z484,Z3568,Z484,Z484⟩,⟨Z1036,Z4676,Z1036,Z1036⟩,⟨(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R Z5858 u56 56),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40)⟩,⟨Z2795,Z7213,Z2795,Z2795⟩⟩,⟨⟨Z640,Z3763,Z640,Z640⟩,⟨(R (R Z1225 u8 8) u56 56),Z5081,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),Z6827,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2951 57),Z7359,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3258 u123 123),Z7555,(R u65 Z33 65)⟩,⟨Z775,(R Z4176 u56 56),Z775,Z775⟩,⟨(R u27 Z1560 27),Z5258,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2416,(R (R Z6986 u30 30) u94 94),Z2416,Z2416⟩⟩,⟨⟨(R u72 Z289 72),Z3390,(R (R Z7787 u52 52) u116 116),(R u72 Z289 72)⟩,⟨Z920,Z4512,Z920,Z920⟩,⟨(R Z1787 u39 39),Z5593,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2588 u116 116),Z7116,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3614,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1095,Z4913,Z1095,Z1095⟩,⟨Z2122,Z6732,Z2122,Z2122⟩,⟨(R (R Z2830 u39 39) u56 56),Z7251,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨(R u72 Z1243 72),Z5109,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z2278 37),Z6869,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,(R (R Z7394 u52 52) u116 116),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3286 u56 56),Z7654,(R u65 Z65 65)⟩,⟨(R u72 Z805 72),Z4252,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1598 91),Z5310,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2438,(R (R Z7023 u52 52) u116 116),Z2438,Z2438⟩⟩,⟨⟨(R u72 Z385 72),Z3446,(R (R Z7843 u52 52) u116 116),(R u72 Z385 72)⟩,⟨(R u27 Z938 27),Z4572,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1848,Z5716,Z1848,Z1848⟩,⟨(R (R Z2645 u116 116) u123 123),Z7158,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨(R u108 Z2157 108),Z6755,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2856,(R (R Z7283 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z702,Z3862,Z702,Z702⟩,⟨(R Z1357 u89 89),Z5148,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2320 101),Z6892,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3117 57),(R (R (R (R Z7440 u30 30) u52 52) u94 94) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3308,(R (R Z7694 u30 30) u94 94),(R u65 Z117 65)⟩,⟨(R u72 Z821 72),Z4332,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1650,(R Z5378 u56 56),Z1650,Z1650⟩,⟨(R u108 Z2473 108),Z7043,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3509,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z992,Z4620,Z992,Z992⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5785 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7179,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3721,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1184,Z5059,Z1184,Z1184⟩,⟨(R u108 Z2203 108),Z6788,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2923 57),Z7318,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z729,Z3891,Z729,Z729⟩,⟨(R u27 Z1396 27),Z5173,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),(R (R Z6921 u30 30) u94 94),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3181 u30 30),Z7480,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3221,(R (R Z7520 u30 30) u94 94),(R u1 Z11 1)⟩,⟨Z760,Z4124,Z760,Z760⟩,⟨Z1447,Z5205,Z1447,Z1447⟩,⟨Z2389,Z6954,Z2389,Z2389⟩⟩,⟨⟨(R u72 Z186 72),Z3359,Z7760,(R u72 Z186 72)⟩,⟨Z899,Z4444,Z899,Z899⟩,⟨(R Z1735 u38 38),(R Z5503 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2559,Z7085,Z2559,Z2559⟩⟩,⟨⟨Z497,Z3574,Z497,Z497⟩,⟨(R Z1040 u116 116),Z4692,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R Z5871 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2801,Z7232,Z2801,Z2801⟩⟩,⟨⟨Z647,Z3783,Z647,Z647⟩,⟨(R u72 Z1230 72),Z5087,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2265 108),(R (R (R (R Z6835 u30 30) u52 52) u94 94) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2955 57),(R (R Z7366 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3263 u123 123),Z7559,(R u1 Z37 1)⟩,⟨Z781,Z4192,Z781,Z781⟩,⟨(R u27 Z1570 27),(R Z5273 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2424,Z6995,Z2424,Z2424⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3413,(R (R Z7792 u52 52) u116 116),(R (R Z323 u8 8) u39 39)⟩,⟨Z925,Z4528,Z925,Z925⟩,⟨Z1812,(R Z5634 u56 56),Z1812,Z1812⟩,⟨Z2592,(R (R (R (R Z7124 u30 30) u52 52) u94 94) u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u27 Z531 27),Z3620,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨(R Z2139 u44 44),(R (R Z6737 u30 30) u94 94),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2839,Z7255,Z2839,Z2839⟩⟩,⟨⟨Z676,Z3824,Z676,Z676⟩,⟨(R u72 Z1247 72),Z5117,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z2287 37),Z6873,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7406,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3294,Z7673,(R u65 Z69 65)⟩,⟨Z809,Z4276,Z809,Z809⟩,⟨Z1616,Z5328,Z1616,Z1616⟩,⟨Z2445,(R (R Z7027 u52 52) u116 116),Z2445,Z2445⟩⟩,⟨⟨(R u72 Z393 72),Z3465,(R (R Z7849 u52 52) u116 116),(R u72 Z393 72)⟩,⟨(R u27 Z954 27),Z4584,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z5737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),Z7162,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z577,Z3691,Z577,Z577⟩,⟨Z1157,Z4999,Z1157,Z1157⟩,⟨Z2161,Z6761,Z2161,Z2161⟩,⟨Z2889,(R (R Z7288 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z710,Z3868,Z710,Z710⟩,⟨(R u27 Z1372 27),Z5154,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2330,Z6899,Z2330,Z2330⟩,⟨(R u121 Z3136 121),Z7448,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3312,(R (R Z7703 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z830,(R Z4356 u56 56),Z830,Z830⟩,⟨(R Z1654 u94 94),Z5400,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2485 u104 104),Z7050,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3515,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1003,(R Z4636 u56 56),Z1003,Z1003⟩,⟨(R u101 Z1939 101),(R Z5819 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,(R (R Z7191 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u108 Z604 108),Z3742,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u85 Z1189 85),Z5065,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2222 u123 123),Z6794,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2931 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z735,Z4052,Z735,Z735⟩,⟨(R u27 Z1400 27),Z5177,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2365,(R (R Z6928 u52 52) u116 116),Z2365,Z2365⟩,⟨Z3186,(R (R Z7484 u52 52) u116 116),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3239,Z7529,(R u65 Z21 65)⟩,⟨Z765,Z4140,Z765,Z765⟩,⟨(R u85 Z1487 85),Z5240,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2398,(R (R Z6971 u30 30) u94 94),Z2398,Z2398⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3376,(R (R Z7764 u52 52) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z906,Z4464,Z906,Z906⟩,⟨Z1759,Z5526,Z1759,Z1759⟩,⟨(R Z2565 u52 52),(R (R Z7091 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z504,Z3579,Z504,Z504⟩,⟨(R u85 Z1073 85),(R Z4709 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2093 121),(R (R Z6720 u30 30) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2805,Z7236,Z2805,Z2805⟩⟩,⟨⟨Z656,Z3789,Z656,Z656⟩,⟨Z1234,(R Z5098 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2269 108),Z6843,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2975 121),Z7385,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3268,(R (R (R (R Z7639 u30 30) u52 52) u94 94) u116 116),(R u1 Z41 1)⟩,⟨Z789,Z4220,Z789,Z789⟩,⟨(R u91 Z1584 91),(R Z5294 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z7000,Z2429,Z2429⟩⟩,⟨⟨(R u72 Z334 72),Z3433,Z7834,(R u72 Z334 72)⟩,⟨Z929,(R Z4540 u56 56),Z929,Z929⟩,⟨Z1817,Z5671,Z1817,Z1817⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7133 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z548 91),Z3637,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1127 85),Z4940,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2144 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2845,Z7262,Z2845,Z2845⟩⟩,⟨⟨Z684,Z3839,Z684,Z684⟩,⟨(R (R Z1329 u25 25) u30 30),Z5131,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨Z2299,Z6877,Z2299,Z2299⟩,⟨(R u108 Z3097 108),Z7424,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3299,(R (R Z7678 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z813,Z4292,Z813,Z813⟩,⟨(R Z1628 u30 30),Z5341,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u40 Z2455 40),(R (R Z7031 u52 52) u116 116),(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3475,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u91 Z971 91),Z4592,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z5760,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2722 u21 21),(R (R Z7167 u52 52) u116 116),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z588 u44 44),Z3707,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1169 u21 21),Z5030,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2170,(R (R Z6768 u30 30) u94 94),Z2170,Z2170⟩,⟨(R Z2907 u116 116),Z7301,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z720 u94 94),Z3879,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1380 91),Z5159,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,Z6907,Z2341,Z2341⟩,⟨(R u121 Z3143 121),Z7456,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z161,Z3316,(R (R (R (R Z7723 u30 30) u52 52) u94 94) u116 116),Z161⟩,⟨(R u85 (R u65 Z862 65) 85),Z4380,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1658 u94 94),(R Z5404 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2499 57),Z7058,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z460,Z3543,Z460,Z460⟩,⟨(R Z1014 u52 52),Z4652,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1995 101),Z5844,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),Z7200,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z608,Z3750,Z608,Z608⟩,⟨Z1199,Z5070,Z1199,Z1199⟩,⟨(R u108 Z2253 108),Z6801,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2940 121),(R (R Z7347 u30 30) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,Z4076,Z742,Z742⟩,⟨(R u27 Z1404 27),Z5182,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,Z6936,Z2371,Z2371⟩,⟨Z3196,Z7502,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3207 u94 94),Z7509,(R u1 Z4 1)⟩,⟨Z752,Z4096,Z752,Z752⟩,⟨(R u91 Z1425 91),(R Z5189 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,Z6943,Z2379,Z2379⟩⟩,⟨⟨(R u72 Z172 72),Z3331,Z7740,(R u72 Z172 72)⟩,⟨Z884,Z4400,Z884,Z884⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5414 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2529 121),Z7072,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z478,Z3551,Z478,Z478⟩,⟨Z1027,Z4664,Z1027,Z1027⟩,⟨(R u101 Z2000 101),Z5851,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2792,Z7209,Z2792,Z2792⟩⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,⟨Z1212,Z5076,Z1212,Z1212⟩,⟨(R u108 Z2258 108),Z6824,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2948 57),Z7356,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3251,Z7552,(R u65 Z27 65)⟩,⟨Z772,Z4160,Z772,Z772⟩,⟨(R u27 Z1554 27),Z5252,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2407 u39 39),(R (R Z6978 u52 52) u116 116),(R Z2407 u39 39),(R Z2407 u39 39)⟩⟩,⟨⟨(R Z272 u38 38),Z3385,(R (R Z7783 u52 52) u116 116),(R Z272 u38 38)⟩,⟨Z913,(R Z4500 u56 56),Z913,Z913⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨Z2585,Z7112,Z2585,Z2585⟩⟩,⟨⟨Z510,Z3595,Z510,Z510⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4728,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R (R Z6727 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2824,(R (R Z7245 u30 30) u94 94),Z2824,Z2824⟩⟩,⟨⟨(R Z668 u69 69),Z3811,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u72 Z1239 72),Z5106,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2274 108),Z6850,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2980 121),Z7390,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3277,(R (R Z7648 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R Z801 u8 8),(R Z4240 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z5304,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2434,Z7007,Z2434,Z2434⟩⟩,⟨⟨(R u72 Z381 72),Z3441,(R (R Z7839 u52 52) u116 116),(R u72 Z381 72)⟩,⟨Z934,Z4560,Z934,Z934⟩,⟨(R u40 Z1831 40),Z5699,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7141 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u91 Z558 91),Z3651,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1137,Z4983,Z1137,Z1137⟩,⟨(R u108 Z2154 108),Z6752,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2853,Z7280,Z2853,Z2853⟩⟩,⟨⟨Z698,Z3859,Z698,Z698⟩,⟨(R (R Z1354 u89 89) u94 94),Z5136,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u101 Z2313 101),Z6887,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),(R (R Z7434 u30 30) u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3305,(R (R Z7688 u30 30) u94 94),(R u1 Z101 1)⟩,⟨(R u72 Z818 72),Z4320,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1640,Z5360,Z1640,Z1640⟩,⟨(R u108 Z2467 108),Z7039,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3491,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z982 91),(R Z4608 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5782,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z7174,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z593,Z3716,Z593,Z593⟩,⟨(R u85 Z1177 85),(R Z5052 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2197 108),Z6776,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2915 57),Z7311,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z725,Z3885,Z725,Z725⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5165,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2351 u38 38),Z6914,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3172,Z7477,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3211,(R (R Z7516 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z757,Z4112,Z757,Z757⟩,⟨(R u91 Z1429 91),Z5195,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2385,Z6949,Z2385,Z2385⟩⟩,⟨⟨(R u72 Z180 72),Z3351,Z7757,(R u72 Z180 72)⟩,⟨Z894,Z4428,Z894,Z894⟩,⟨Z1726,(R Z5477 u56 56),Z1726,Z1726⟩,⟨Z2548,Z7080,Z2548,Z2548⟩⟩,⟨⟨Z488,Z3569,Z488,Z488⟩,⟨(R Z1037 u116 116),(R Z4680 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z5866,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨Z2796,Z7214,Z2796,Z2796⟩⟩,⟨⟨Z642,Z3775,Z642,Z642⟩,⟨(R (R Z1226 u8 8) u56 56),Z5083,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R (R Z6829 u30 30) u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2952 57),Z7360,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3259 u123 123),Z7556,(R (R u65 Z34 65) u69 69)⟩,⟨Z776,Z4180,Z776,Z776⟩,⟨(R u27 Z1564 27),Z5259,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2417,(R (R (R (R Z6988 u30 30) u52 52) u94 94) u116 116),Z2417,Z2417⟩⟩,⟨⟨(R Z298 u69 69),Z3401,Z7788,(R Z298 u69 69)⟩,⟨Z921,Z4516,Z921,Z921⟩,⟨(R Z1788 u39 39),Z5601,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2589 u116 116),(R (R Z7118 u30 30) u94 94),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3615,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1107,Z4921,Z1107,Z1107⟩,⟨Z2134,Z6733,Z2134,Z2134⟩,⟨(R (R Z2831 u39 39) u56 56),Z7252,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z672,Z3818,Z672,Z672⟩,⟨(R u72 Z1244 72),Z5112,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2281 37),(R (R Z6870 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3052,Z7399,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3288 u56 56),Z7655,(R u65 Z66 65)⟩,⟨Z806,Z4256,Z806,Z806⟩,⟨Z1603,Z5317,Z1603,Z1603⟩,⟨Z2439,Z7024,Z2439,Z2439⟩⟩,⟨⟨(R u72 Z387 72),Z3449,(R (R Z7844 u52 52) u116 116),(R u72 Z387 72)⟩,⟨(R u27 Z941 27),(R Z4573 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1853 108),(R Z5734 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2646 u123 123),(R (R Z7159 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z567,Z3670,Z567,Z567⟩,⟨Z1154,Z4994,Z1154,Z1154⟩,⟨(R u108 Z2158 108),Z6758,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2857,Z7284,Z2857,Z2857⟩⟩,⟨⟨Z704,Z3863,Z704,Z704⟩,⟨(R (R Z1358 u89 89) u94 94),Z5149,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u101 Z2322 101),Z6895,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R (R Z7441 u30 30) u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3309,(R (R Z7695 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z822,Z4336,Z822,Z822⟩,⟨Z1651,Z5381,Z1651,Z1651⟩,⟨(R u108 Z2474 108),Z7044,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3510,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z995,Z4624,Z995,Z995⟩,⟨(R u101 Z1936 101),Z5788,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7182,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 Z600 108),Z3722,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1186 85),Z5061,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2205 108),(R (R Z6789 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2924 57),Z7319,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z731,Z3902,Z731,Z731⟩,⟨(R u27 Z1397 27),(R Z5174 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2358,Z6923,Z2358,Z2358⟩,⟨(R Z3182 u30 30),Z7481,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3232 u59 59),Z7522,(R u1 Z16 1)⟩,⟨Z761,Z4128,Z761,Z761⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z5228,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨Z2392,(R (R Z6955 u52 52) u116 116),Z2392,Z2392⟩⟩,⟨⟨Z191,Z3372,Z7761,Z191⟩,⟨Z901,Z4448,Z901,Z901⟩,⟨Z1736,(R Z5504 u56 56),Z1736,Z1736⟩,⟨Z2560,Z7086,Z2560,Z2560⟩⟩,⟨⟨Z498,Z3575,Z498,Z498⟩,⟨(R Z1041 u116 116),(R Z4696 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2070 57),Z6713,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2802,Z7233,Z2802,Z2802⟩⟩,⟨⟨Z650,Z3784,Z650,Z650⟩,⟨Z1231,Z5090,Z1231,Z1231⟩,⟨(R u108 Z2266 108),(R (R Z6837 u30 30) u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2956 57),Z7367,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3264,(R (R Z7563 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z783,Z4196,Z783,Z783⟩,⟨(R u27 Z1571 27),Z5276,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2425,Z6996,Z2425,Z2425⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3415,(R (R Z7793 u52 52) u116 116),(R (R Z324 u8 8) u39 39)⟩,⟨Z926,Z4532,Z926,Z926⟩,⟨Z1813,Z5644,Z1813,Z1813⟩,⟨(R Z2593 u116 116),(R (R Z7126 u30 30) u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3632,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1122 85),Z4934,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2140 u44 44),Z6738,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2840,Z7256,Z2840,Z2840⟩⟩,⟨⟨Z678,Z3830,Z678,Z678⟩,⟨Z1249,Z5119,Z1249,Z1249⟩,⟨(R u37 Z2290 37),(R (R Z6874 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7407 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3295,(R (R Z7674 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z810,Z4280,Z810,Z810⟩,⟨Z1625,Z5333,Z1625,Z1625⟩,⟨(R u40 Z2449 40),Z7028,(R u40 Z2449 40),(R u40 Z2449 40)⟩⟩,⟨⟨(R u72 Z396 72),Z3469,(R (R Z7850 u52 52) u116 116),(R u72 Z396 72)⟩,⟨(R u91 Z964 91),Z4585,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z5747 u56 56),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u37 Z2708 37),(R (R Z7163 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z582,Z3692,Z582,Z582⟩,⟨Z1158,Z5020,Z1158,Z1158⟩,⟨Z2162,Z6762,Z2162,Z2162⟩,⟨Z2894,(R (R Z7289 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z712,Z3873,Z712,Z712⟩,⟨(R u27 Z1374 27),Z5155,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2332,Z6901,Z2332,Z2332⟩,⟨(R u121 Z3137 121),(R (R Z7449 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3313,(R (R (R (R Z7719 u30 30) u52 52) u94 94) u116 116),(R u65 Z129 65)⟩,⟨(R u1 Z840 1),Z4360,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1655 u94 94),Z5401,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2490 57),Z7051,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z450 65),Z3538,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1006,Z4640,Z1006,Z1006⟩,⟨(R u101 Z1940 101),(R Z5834 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7196,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z605,Z3743,Z605,Z605⟩,⟨(R u85 Z1190 85),Z5066,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2250 108),(R (R Z6795 u30 30) u94 94),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2932 121),Z7341,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z737,Z4056,Z737,Z737⟩,⟨(R u27 Z1401 27),Z5178,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,Z6932,Z2367,Z2367⟩,⟨Z3187,(R (R Z7485 u52 52) u116 116),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3240,Z7530,(R u65 Z22 65)⟩,⟨Z766,Z4144,Z766,Z766⟩,⟨(R u85 Z1488 85),Z5241,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2401,Z6972,Z2401,Z2401⟩⟩,⟨⟨Z247,Z3378,(R (R Z7765 u52 52) u116 116),Z247⟩,⟨Z908,Z4468,Z908,Z908⟩,⟨Z1760,Z5529,Z1760,Z1760⟩,⟨Z2573,Z7092,Z2573,Z2573⟩⟩,⟨⟨Z506,Z3589,Z506,Z506⟩,⟨(R u85 Z1077 85),(R Z4712 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2096 121),Z6721,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2806,(R (R Z7238 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨Z660,Z3791,Z660,Z660⟩,⟨(R u72 Z1235 72),Z5099,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2270 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2976 121),Z7386,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3270,(R (R Z7640 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z790,Z4224,Z790,Z790⟩,⟨(R u91 Z1585 91),Z5296,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,Z7003,Z2430,Z2430⟩⟩,⟨⟨(R u72 Z335 72),Z3434,Z7835,(R u72 Z335 72)⟩,⟨Z930,Z4544,Z930,Z930⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨(R (R Z2618 u52 52) u59 59),Z7134,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z550 91),Z3641,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1128 85),Z4945,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2145 108),Z6745,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2847,Z7263,Z2847,Z2847⟩⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,⟨(R (R Z1330 u25 25) u30 30),Z5132,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u101 Z2304 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7428,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3300,Z7680,(R u1 Z91 1)⟩,⟨(R u72 Z814 72),(R Z4300 u56 56),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1629 u30 30),Z5345,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2458 u44 44),(R (R Z7032 u52 52) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3479,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R u91 Z973 91),Z4596,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z5767,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),(R (R Z7168 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z589 u44 44),Z3708,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1170 u21 21),(R Z5038 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2181,Z6769,Z2181,Z2181⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7303 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z721 u94 94),Z3880,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1381 91),(R Z5161 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z6908,Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R (R Z7457 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3317,(R (R (R (R Z7727 u30 30) u52 52) u94 94) u116 116),(R Z163 u8 8)⟩,⟨(R u65 Z866 65),Z4384,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨(R u57 Z2503 57),Z7062,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z463,Z3545,Z463,Z463⟩,⟨Z1016,Z4656,Z1016,Z1016⟩,⟨(R u101 Z1996 101),(R Z5847 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7203,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z609 108),Z3752,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨(R u108 Z2254 108),(R (R Z6802 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7349 u30 30) u52 52) u94 94) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,Z4080,Z744,Z744⟩,⟨(R u91 Z1421 91),Z5184,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6937,Z2374,Z2374⟩,⟨Z3198,Z7503,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3208 u94 94),Z7510,(R u1 Z5 1)⟩,⟨Z753,Z4100,Z753,Z753⟩,⟨(R u91 Z1426 91),Z5190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z6944,Z2380,Z2380⟩⟩,⟨⟨(R u72 Z174 72),Z3337,Z7754,(R u72 Z174 72)⟩,⟨Z887,(R Z4408 u56 56),Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5433,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2537,Z7077,Z2537,Z2537⟩⟩,⟨⟨Z481,Z3563,Z481,Z481⟩,⟨Z1029,Z4668,Z1029,Z1029⟩,⟨(R Z2009 u104 104),Z5852,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2793,Z7210,Z2793,Z2793⟩⟩,⟨⟨Z621,Z3760,Z621,Z621⟩,⟨(R Z1222 u8 8),Z5078,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2259 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2949 57),Z7357,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3252,(R (R Z7553 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z773,Z4164,Z773,Z773⟩,⟨(R u27 Z1558 27),Z5253,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2411,(R (R Z6982 u30 30) u94 94),Z2411,Z2411⟩⟩,⟨⟨(R u72 Z285 72),Z3386,Z7784,(R u72 Z285 72)⟩,⟨Z914,Z4504,Z914,Z914⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨Z2586,(R (R Z7114 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨Z511,Z3596,Z511,Z511⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4732,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2112,Z6729,Z2112,Z2112⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R Z7246 u30 30) u94 94),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3813,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u72 Z1241 72),Z5107,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2275 108),Z6851,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2981 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3280,Z7649,(R u65 Z63 65)⟩,⟨(R Z803 u8 8),Z4244,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z5305,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2435,Z7008,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z382 72),Z3443,Z7840,(R u72 Z382 72)⟩,⟨Z935,Z4564,Z935,Z935⟩,⟨(R (R Z1842 u44 44) u52 52),Z5700,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7142,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z560,Z3658,Z560,Z560⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨(R u108 Z2155 108),(R (R Z6753 u30 30) u94 94),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2854,Z7281,Z2854,Z2854⟩⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨(R (R Z1355 u89 89) u94 94),Z5137,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u101 Z2316 101),(R (R Z6890 u30 30) u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R Z7438 u30 30) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3306,(R (R Z7691 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z819,Z4328,Z819,Z819⟩,⟨Z1641,Z5366,Z1641,Z1641⟩,⟨(R u108 Z2468 108),Z7041,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u1 Z415 1),Z3495,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z989,Z4612,Z989,Z989⟩,⟨(R u101 Z1899 101),(R Z5783 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z7176,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z595 108),Z3718,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u85 Z1178 85),(R Z5053 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2198 108),(R (R Z6782 u30 30) u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2916 57),Z7315,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z726,Z3886,Z726,Z726⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z6916,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3179,Z7478,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3219,(R (R (R (R Z7518 u30 30) u52 52) u94 94) u116 116),(R u1 Z9 1)⟩,⟨Z758,Z4116,Z758,Z758⟩,⟨(R u91 Z1430 91),Z5196,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2386,Z6950,Z2386,Z2386⟩⟩,⟨⟨(R u72 Z184 72),Z3352,Z7758,(R u72 Z184 72)⟩,⟨Z896,Z4432,Z896,Z896⟩,⟨(R Z1733 u38 38),(R Z5490 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2551,Z7083,Z2551,Z2551⟩⟩,⟨⟨Z491,Z3570,Z491,Z491⟩,⟨(R Z1038 u116 116),Z4684,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R Z5869 u56 56),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨Z2797,Z7228,Z2797,Z2797⟩⟩,⟨⟨Z643,Z3776,Z643,Z643⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5084 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),(R (R Z6830 u30 30) u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2953 57),Z7364,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z3260 u123 123),(R (R Z7557 u52 52) u116 116),Z35⟩,⟨Z777,Z4184,Z777,Z777⟩,⟨(R u27 Z1565 27),Z5262,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,(R (R Z6990 u30 30) u94 94),Z2418,Z2418⟩⟩,⟨⟨Z300,Z3403,Z7790,Z300⟩,⟨Z922,Z4520,Z922,Z922⟩,⟨(R Z1791 u39 39),Z5616,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2590 u116 116),(R (R Z7119 u30 30) u94 94),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3616,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨Z2135,Z6734,Z2135,Z2135⟩,⟨Z2834,(R (R Z7253 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z673,Z3820,Z673,Z673⟩,⟨Z1245,Z5113,Z1245,Z1245⟩,⟨(R u37 Z2284 37),Z6871,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7400 u30 30) u94 94),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3291,(R (R Z7656 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z807,Z4264,Z807,Z807⟩,⟨Z1606,(R Z5323 u56 56),Z1606,Z1606⟩,⟨(R u40 Z2443 40),Z7025,(R u40 Z2443 40),(R u40 Z2443 40)⟩⟩,⟨⟨(R u72 Z390 72),Z3456,(R (R Z7845 u52 52) u116 116),(R u72 Z390 72)⟩,⟨(R u27 Z945 27),(R Z4576 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1859 108),Z5735,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2700,Z7160,Z2700,Z2700⟩⟩,⟨⟨Z570,Z3689,Z570,Z570⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨(R u108 Z2159 108),Z6759,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2858,Z7285,Z2858,Z2858⟩⟩,⟨⟨Z706,Z3864,Z706,Z706⟩,⟨(R u27 Z1363 27),Z5150,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2325,(R (R Z6897 u52 52) u116 116),Z2325,Z2325⟩,⟨(R u57 Z3123 57),(R (R Z7442 u30 30) u94 94),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3310,(R (R Z7699 u30 30) u94 94),(R u65 Z125 65)⟩,⟨(R u72 Z823 72),Z4340,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1652,Z5398,Z1652,Z1652⟩,⟨Z2477,Z7047,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z441 65),Z3512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1000,Z4628,Z1000,Z1000⟩,⟨(R u101 Z1937 101),(R Z5798 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2753,(R (R Z7184 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨Z602,Z3724,Z602,Z602⟩,⟨(R u85 Z1187 85),Z5063,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2207,Z6790,Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z7333,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z732,Z3934,Z732,Z732⟩,⟨(R u27 Z1398 27),Z5175,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2361,Z6926,Z2361,Z2361⟩,⟨(R Z3183 u30 30),Z7482,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3233 u59 59),Z7525,(R u1 Z18 1)⟩,⟨Z763,Z4132,Z763,Z763⟩,⟨(R (R Z1470 u25 25) u30 30),Z5232,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2394,Z6956,Z2394,Z2394⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3373,Z7762,(R u37 (R u1 Z201 1) 37)⟩,⟨Z904,(R Z4456 u56 56),Z904,Z904⟩,⟨(R Z1737 u38 38),(R Z5505 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2561,Z7089,Z2561,Z2561⟩⟩,⟨⟨Z499,Z3577,Z499,Z499⟩,⟨(R u85 Z1069 85),Z4700,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u57 Z2076 57),Z6714,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2803,(R (R Z7234 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z651,Z3786,Z651,Z651⟩,⟨Z1232,Z5093,Z1232,Z1232⟩,⟨(R u108 Z2267 108),Z6839,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2973 121),Z7368,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3265,Z7564,(R u1 Z39 1)⟩,⟨Z784,Z4212,Z784,Z784⟩,⟨(R u27 Z1572 27),Z5292,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,(R (R Z6997 u52 52) u116 116),Z2427,Z2427⟩⟩,⟨⟨(R u72 Z331 72),Z3420,Z7794,(R u72 Z331 72)⟩,⟨Z927,Z4536,Z927,Z927⟩,⟨Z1814,(R Z5649 u56 56),Z1814,Z1814⟩,⟨Z2594,Z7131,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z544 91),Z3633,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1124 85),Z4935,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2141 u44 44),Z6742,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2841,Z7259,Z2841,Z2841⟩⟩,⟨⟨Z680,Z3833,Z680,Z680⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z6875,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u108 Z3090 108),Z7408,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3297,Z7675,(R u65 Z71 65)⟩,⟨(R u72 Z811 72),Z4284,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1626,Z5337,Z1626,Z1626⟩,⟨(R u40 Z2450 40),Z7029,(R u40 Z2450 40),(R u40 Z2450 40)⟩⟩,⟨⟨(R u72 Z400 72),Z3470,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u91 Z967 91),Z4587,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),(R Z5748 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2712 37),Z7165,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z586,Z3694,Z586,Z586⟩,⟨Z1167,Z5021,Z1167,Z1167⟩,⟨Z2163,Z6765,Z2163,Z2163⟩,⟨Z2900,Z7290,Z2900,Z2900⟩⟩,⟨⟨Z715,Z3874,Z715,Z715⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5156,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2335,Z6902,Z2335,Z2335⟩,⟨(R u121 Z3138 121),Z7451,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3314,(R (R Z7720 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R (R Z852 u21 21) u25 25),Z4364,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R Z1656 u94 94),Z5402,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2493 57),Z7054,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z455 u89 89),Z3539,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1011 u52 52),Z4644,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1941 101),(R Z5839 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7198 u52 52) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z606 108),Z3746,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨(R u108 Z2251 108),Z6796,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2933 121),(R (R Z7343 u30 30) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z738,Z4060,Z738,Z738⟩,⟨(R u27 Z1402 27),(R Z5179 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,Z6934,Z2368,Z2368⟩,⟨Z3192,Z7486,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,Z7533,(R u65 Z23 65)⟩,⟨Z768,Z4148,Z768,Z768⟩,⟨(R u85 Z1493 85),Z5242,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2403 u39 39),Z6973,(R Z2403 u39 39),(R Z2403 u39 39)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3380,Z7766,(R (R Z269 u8 8) u38 38)⟩,⟨Z909,Z4472,Z909,Z909⟩,⟨Z1761,Z5550,Z1761,Z1761⟩,⟨Z2574,Z7093,Z2574,Z2574⟩⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨(R u85 Z1079 85),(R Z4716 u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2100 121),Z6722,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2817,(R (R Z7239 u30 30) u94 94),Z2817,Z2817⟩⟩,⟨⟨Z663,Z3792,Z663,Z663⟩,⟨Z1236,Z5100,Z1236,Z1236⟩,⟨(R u108 Z2271 108),Z6845,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2977 121),Z7387,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3271,Z7643,(R u1 Z43 1)⟩,⟨Z793,Z4228,Z793,Z793⟩,⟨(R u91 Z1586 91),Z5298,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,Z7004,Z2431,Z2431⟩⟩,⟨⟨(R u72 Z336 72),Z3436,Z7836,(R u72 Z336 72)⟩,⟨Z931,Z4548,Z931,Z931⟩,⟨(R u40 Z1819 40),(R Z5689 u56 56),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2619 u52 52) u59 59),Z7135,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z554 91),Z3642,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1131 85),Z4947,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2147 108),Z6746,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2849,Z7264,Z2849,Z2849⟩⟩,⟨⟨Z689,Z3841,Z689,Z689⟩,⟨(R Z1331 u25 25),Z5133,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2307 101),(R (R Z6879 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,Z7429,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3301,(R (R Z7682 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z815,Z4304,Z815,Z815⟩,⟨(R Z1630 u30 30),Z5347,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u108 Z2462 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3483,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R u91 Z977 91),Z4600,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z5770 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),(R (R Z7169 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3712,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1173,Z5042,Z1173,Z1173⟩,⟨(R (R Z2193 u44 44) u59 59),Z6770,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R Z2909 u104 104),Z7308,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z722 u94 94),Z3881,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1387 91),Z5162,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6911,Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7474,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3319,(R (R (R (R Z7728 u30 30) u52 52) u94 94) u116 116),(R Z164 u8 8)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4388,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5409,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2516 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z471,Z3546,Z471,Z471⟩,⟨Z1018,(R Z4657 u56 56),Z1018,Z1018⟩,⟨(R u101 Z1997 101),(R Z5848 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2781,(R (R Z7204 u30 30) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z610 108),Z3754,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1202,Z5072,Z1202,Z1202⟩,⟨(R u108 Z2255 108),Z6804,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7350 u30 30) u94 94),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z747,Z4084,Z747,Z747⟩,⟨(R u91 Z1422 91),Z5185,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z6940,Z2376,Z2376⟩,⟨Z3201,Z7506,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3209 u94 94),(R (R Z7512 u30 30) u94 94),(R u1 Z6 1)⟩,⟨Z754,Z4104,Z754,Z754⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z6947,Z2381,Z2381⟩⟩,⟨⟨Z176,Z3339,(R (R Z7755 u52 52) u116 116),Z176⟩,⟨Z890,Z4412,Z890,Z890⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5457,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2541,(R (R Z7078 u52 52) u116 116),Z2541,Z2541⟩⟩,⟨⟨Z483,Z3564,Z483,Z483⟩,⟨Z1032,Z4672,Z1032,Z1032⟩,⟨(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z5854,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56)⟩,⟨Z2794,Z7212,Z2794,Z2794⟩⟩,⟨⟨Z639,Z3762,Z639,Z639⟩,⟨(R (R Z1224 u8 8) u56 56),Z5079,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),Z6826,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2950 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3257,Z7554,(R u65 Z32 65)⟩,⟨Z774,Z4168,Z774,Z774⟩,⟨(R u27 Z1559 27),Z5255,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2414,(R (R Z6983 u30 30) u94 94),Z2414,Z2414⟩⟩,⟨⟨(R u72 Z287 72),Z3388,Z7785,(R u72 Z287 72)⟩,⟨Z918,Z4508,Z918,Z918⟩,⟨(R Z1786 u39 39),Z5592,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2587,Z7115,Z2587,Z2587⟩⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4905,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2117,Z6731,Z2117,Z2117⟩,⟨(R (R Z2829 u39 39) u56 56),Z7248,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1242,Z5108,Z1242,Z1242⟩,⟨Z2276,(R (R Z6852 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u121 Z2982 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3283,Z7650,(R u65 Z64 65)⟩,⟨Z804,Z4248,Z804,Z804⟩,⟨(R u91 Z1597 91),(R Z5309 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u40 Z2437 40),Z7022,(R u40 Z2437 40),(R u40 Z2437 40)⟩⟩,⟨⟨(R u72 Z384 72),Z3445,Z7842,(R u72 Z384 72)⟩,⟨Z936,Z4568,Z936,Z936⟩,⟨(R u108 Z1846 108),(R Z5713 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7143,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨(R Z1147 u94 94),Z4986,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2156 108),Z6754,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2855,Z7282,Z2855,Z2855⟩⟩,⟨⟨Z701,Z3861,Z701,Z701⟩,⟨(R (R Z1356 u89 89) u94 94),(R Z5144 u56 56),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u101 Z2317 101),Z6891,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3116 57),(R (R Z7439 u30 30) u94 94),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3307,(R (R (R (R Z7693 u30 30) u52 52) u94 94) u116 116),(R u65 Z116 65)⟩,⟨(R u72 Z820 72),Z4329,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1642,(R Z5369 u56 56),Z1642,Z1642⟩,⟨Z2471,(R (R Z7042 u30 30) u94 94),Z2471,Z2471⟩⟩,⟨⟨(R Z429 u25 25),Z3508,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z990,Z4616,Z990,Z990⟩,⟨(R u101 Z1901 101),(R Z5784 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7177 u30 30) u94 94),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,⟨Z1183,Z5057,Z1183,Z1183⟩,⟨(R u108 Z2201 108),Z6783,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2917 57),Z7317,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z728,Z3890,Z728,Z728⟩,⟨(R u27 Z1395 27),Z5172,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),Z6917,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3180 u30 30),(R (R Z7479 u52 52) u116 116),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3220,(R (R Z7519 u30 30) u94 94),(R u1 Z10 1)⟩,⟨Z759,Z4120,Z759,Z759⟩,⟨Z1446,Z5203,Z1446,Z1446⟩,⟨Z2388,Z6953,Z2388,Z2388⟩⟩,⟨⟨(R u72 Z185 72),Z3353,(R (R Z7759 u52 52) u116 116),(R u72 Z185 72)⟩,⟨Z898,Z4436,Z898,Z898⟩,⟨(R Z1734 u38 38),(R Z5495 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2558,(R (R Z7084 u30 30) u94 94),Z2558,Z2558⟩⟩,⟨⟨Z492,Z3572,Z492,Z492⟩,⟨(R Z1039 u116 116),Z4688,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R Z5870 u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨Z2800,Z7229,Z2800,Z2800⟩⟩,⟨⟨Z644,Z3780,Z644,Z644⟩,⟨Z1229,Z5085,Z1229,Z1229⟩,⟨(R u108 Z2264 108),(R (R Z6833 u30 30) u94 94),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2954 57),Z7365,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3262 u123 123),Z7558,(R u1 Z36 1)⟩,⟨Z778,Z4188,Z778,Z778⟩,⟨(R u27 Z1566 27),(R Z5264 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,Z6992,Z2420,Z2420⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3412,(R (R Z7791 u52 52) u116 116),(R (R Z322 u8 8) u39 39)⟩,⟨Z924,Z4524,Z924,Z924⟩,⟨Z1799,(R Z5628 u56 56),Z1799,Z1799⟩,⟨(R Z2591 u116 116),(R (R Z7122 u30 30) u94 94),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3619,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1111,Z4930,Z1111,Z1111⟩,⟨(R Z2138 u44 44),Z6736,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2837,Z7254,Z2837,Z2837⟩⟩,⟨⟨Z675,Z3823,Z675,Z675⟩,⟨(R u72 Z1246 72),Z5114,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z2285 37),Z6872,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7405,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3292,Z7658,(R u65 Z68 65)⟩,⟨(R u72 Z808 72),Z4272,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1615,Z5327,Z1615,Z1615⟩,⟨(R u40 Z2444 40),Z7026,(R u40 Z2444 40),(R u40 Z2444 40)⟩⟩,⟨⟨(R u72 Z391 72),Z3463,Z7846,(R u72 Z391 72)⟩,⟨(R u27 Z951 27),Z4580,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5736,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u37 Z2703 37),Z7161,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,⟨Z1156,Z4997,Z1156,Z1156⟩,⟨Z2160,(R (R Z6760 u52 52) u116 116),Z2160,Z2160⟩,⟨Z2887,(R (R Z7287 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z708,Z3866,Z708,Z708⟩,⟨(R u27 Z1365 27),(R Z5153 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,Z6898,Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z7447,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3311,(R (R (R (R Z7701 u30 30) u52 52) u94 94) u116 116),(R u65 Z126 65)⟩,⟨Z826,Z4348,Z826,Z826⟩,⟨(R Z1653 u94 94),(R Z5399 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u108 Z2480 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3514,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1001,Z4632,Z1001,Z1001⟩,⟨(R u101 Z1938 101),(R Z5813 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2762,Z7190,Z2762,Z2762⟩⟩,⟨⟨Z603,Z3739,Z603,Z603⟩,⟨(R u85 Z1188 85),Z5064,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2214,Z6791,Z2214,Z2214⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7337,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z733,Z3966,Z733,Z733⟩,⟨(R u27 Z1399 27),Z5176,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2362,Z6927,Z2362,Z2362⟩,⟨(R Z3184 u30 30),(R (R Z7483 u52 52) u116 116),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u59 59),Z7526,(R u65 Z19 65)⟩,⟨Z764,Z4136,Z764,Z764⟩,⟨(R (R Z1473 u21 21) u25 25),Z5235,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2395,Z6957,Z2395,Z2395⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3375,(R (R Z7763 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z905,Z4460,Z905,Z905⟩,⟨Z1752,Z5516,Z1752,Z1752⟩,⟨(R Z2563 u52 52),Z7090,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z501,Z3578,Z501,Z501⟩,⟨(R u85 Z1070 85),Z4704,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2083 57),Z6715,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2804,Z7235,Z2804,Z2804⟩⟩,⟨⟨Z654,Z3787,Z654,Z654⟩,⟨(R u72 Z1233 72),Z5095,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2268 108),Z6842,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2974 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3267,(R (R Z7633 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z787,Z4216,Z787,Z787⟩,⟨(R u91 Z1580 91),Z5293,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2428,Z6999,Z2428,Z2428⟩⟩,⟨⟨(R u72 Z332 72),Z3432,(R (R Z7833 u52 52) u116 116),(R u72 Z332 72)⟩,⟨Z928,(R Z4539 u56 56),Z928,Z928⟩,⟨Z1815,(R Z5668 u56 56),Z1815,Z1815⟩,⟨Z2613,Z7132,Z2613,Z2613⟩⟩,⟨⟨(R u91 Z546 91),Z3635,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1125 85),Z4939,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2143 u44 44),Z6743,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2842,(R (R Z7261 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨(R u37 Z2294 37),Z6876,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u108 Z3094 108),Z7409,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z88,Z3298,Z7676,Z88⟩,⟨(R u72 Z812 72),Z4288,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1627 u30 30),Z5340,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2451,Z7030,Z2451,Z2451⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3472,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u91 Z970 91),Z4588,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),(R Z5749 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2714 37),Z7166,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z587 u44 44),Z3696,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1168,Z5029,Z1168,Z1168⟩,⟨Z2168,Z6767,Z2168,Z2168⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7296 u30 30) u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z718 u94 94),Z3875,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1379 91),Z5158,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,(R (R Z6906 u30 30) u94 94),Z2336,Z2336⟩,⟨(R u121 Z3142 121),Z7455,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z141,Z3315,(R (R Z7721 u30 30) u94 94),Z141⟩,⟨(R u65 Z859 65),Z4368,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1657,Z5403,Z1657,Z1657⟩,⟨(R u57 Z2497 57),(R (R Z7057 u30 30) u94 94),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z459,Z3540,Z459,Z459⟩,⟨(R Z1013 u52 52),Z4648,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1957 u104 104),(R Z5843 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7199,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z607 108),Z3749,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1194,(R Z5069 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2252 108),Z6800,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2939 121),(R (R Z7344 u30 30) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4072,Z739,Z739⟩,⟨(R u27 Z1403 27),Z5180,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2369,(R (R Z6935 u30 30) u94 94),Z2369,Z2369⟩,⟨Z3195,(R (R Z7501 u30 30) u94 94),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,(R (R Z7535 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z770,Z4152,Z770,Z770⟩,⟨(R (R Z1496 u89 89) u94 94),Z5244,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2404 u39 39),Z6976,(R Z2404 u39 39),(R Z2404 u39 39)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3382,Z7768,(R (R Z270 u8 8) u38 38)⟩,⟨Z910,Z4476,Z910,Z910⟩,⟨Z1762,(R Z5568 u56 56),Z1762,Z1762⟩,⟨Z2577,Z7108,Z2577,Z2577⟩⟩,⟨⟨Z508,Z3593,Z508,Z508⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4720 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z6725,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2819,(R (R Z7242 u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z665 u69 69),Z3805,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u72 Z1237 72),Z5101,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2272 108),Z6846,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2978 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3274,Z7646,(R u1 Z44 1)⟩,⟨Z796,Z4232,Z796,Z796⟩,⟨(R u91 Z1590 91),(R Z5299 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2432,(R (R Z7005 u52 52) u116 116),Z2432,Z2432⟩⟩,⟨⟨(R Z352 u69 69),Z3437,(R (R Z7837 u52 52) u116 116),(R Z352 u69 69)⟩,⟨Z932,Z4552,Z932,Z932⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨Z2632,Z7139,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z555 91),Z3644,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1133,Z4949,Z1133,Z1133⟩,⟨Z2148,Z6748,Z2148,Z2148⟩,⟨Z2850,Z7278,Z2850,Z2850⟩⟩,⟨⟨(R Z694 u30 30),Z3854,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1347,(R Z5134 u56 56),Z1347,Z1347⟩,⟨(R u101 Z2310 101),(R (R Z6880 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R (R Z7430 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3303,(R (R Z7683 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z816,Z4308,Z816,Z816⟩,⟨Z1631,Z5349,Z1631,Z1631⟩,⟨Z2464,Z7036,Z2464,Z2464⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3486,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u91 Z979 91),Z4604,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z5773,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),Z7170,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z591 u44 44),Z3713,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u85 Z1175 85),Z5048,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6773,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7309 u30 30) u94 94),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z723 u94 94),Z3882,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1388 91),Z5163,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6912,Z2348,Z2348⟩,⟨Z3155,(R (R Z7475 u52 52) u116 116),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3321,(R (R (R (R Z7729 u30 30) u52 52) u94 94) u116 116),(R Z166 u8 8)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4392,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5412 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2519 121),Z7068,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z472,Z3548,Z472,Z472⟩,⟨Z1021,(R Z4659 u56 56),Z1021,Z1021⟩,⟨(R u101 Z1998 101),(R Z5849 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2784,Z7205,Z2784,Z2784⟩⟩,⟨⟨(R u108 Z611 108),Z3756,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1203,Z5074,Z1203,Z1203⟩,⟨(R u108 Z2256 108),Z6819,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2946,(R (R Z7351 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,⟨(R u91 Z1423 91),(R Z5187 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6941,Z2377,Z2377⟩,⟨Z3205,Z7507,Z3205,Z3205⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43438 ok43438)
