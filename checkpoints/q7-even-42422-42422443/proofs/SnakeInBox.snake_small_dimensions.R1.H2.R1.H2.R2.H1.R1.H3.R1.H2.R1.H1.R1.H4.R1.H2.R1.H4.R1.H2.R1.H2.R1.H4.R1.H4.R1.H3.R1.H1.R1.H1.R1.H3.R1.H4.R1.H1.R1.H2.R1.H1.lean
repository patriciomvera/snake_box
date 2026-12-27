import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s41788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712114389) (lf 1071941381092147226) (lf 57349)) (node (lf 10625756967207516209176) (lf 3359091) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 2056379) (lf 7822122132363240767512) (lf 2056379) (lf 2056379)) (node (lf 122610245099679) (lf 1044933529370951694) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 756688309476966532) (lf 16980484317) (lf 13288210502) (lf 756688309476966532)) (node (lf 57727112241189) (lf 1080971123422527516) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526433) (lf 9372026939125384740892) (lf 12953526433) (lf 12953526433)) (node (lf 9003074085041039229092) (lf 15570108467) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822230220957885309060) (lf 9482770504547611443392) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11611185293) (lf 1135023667417153620) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 8486457131592242069548) (lf 5302181903) (lf 5302181903)) (node (lf 15906726115) (lf 130851011411976) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805813403) (lf 3522871) (lf 10805813403) (lf 10805813403)) (node (lf 483379) (lf 95668786282536) (lf 483379) (lf 483379)) (node (lf 794649) (lf 9298240000213807661152) (lf 794649) (lf 794649)) (node (lf 70926084202605) (lf 120955809267726) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1335429) (lf 8658034793) (lf 120957017227296) (lf 1335429)) (node (lf 1351843) (lf 3473789) (lf 1351843) (lf 1351843)) (node (lf 16980123829) (lf 9150539907251877609496) (lf 16980123829) (lf 16980123829)) (node (lf 6510338081) (lf 135800021450778) (lf 6510338081) (lf 6510338081))) (node (node (lf 1171471) (lf 9445881521099734106302) (lf 130856648556636) (lf 1171471)) (node (lf 128104447402149) (lf 963877533915988008) (lf 128104447402149) (lf 128104447402149)) (node (lf 1859779) (lf 9298194927933650157598) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 1044943977214443590) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524477583) (lf 1135032463510175844) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 8855392014166615818286) (lf 14295916691) (lf 14295916691)) (node (lf 13429788193594314407980) (lf 9445399575458545303564) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14832345237) (lf 3260747) (lf 14832345237) (lf 14832345237)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 806221308240166920) (lf 14832853147) (lf 14832853147)) (node (lf 70926084153393) (lf 6051252713483388846100) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 9463472261) (lf 16980599003) (lf 8117360116132747804708) (lf 9463472261)) (node (lf 95119098552483) (lf 13087703092) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 8486258964412544385052) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 12013830180) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10134659219) (lf 70926889590881) (lf 1071965570347958342) (lf 10134659219)) (node (lf 8560081976655523119240) (lf 1080971124496269356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 663561) (lf 9150422822457658785832) (lf 663561) (lf 663561)) (node (lf 7584161893) (lf 1071978769118249054) (lf 7584161893) (lf 7584161893))) (node (node (lf 828750302635278472) (lf 3277083) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62125695688749) (lf 116558433779736) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154714497172) (lf 9372026955618059157562) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298240007367613317292) (lf 9395896332) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122606352326811) (lf 3277149) (lf 122606352326811) (lf 122606352326811)) (node (lf 2023591) (lf 136352327729216) (lf 2023591) (lf 2023591)) (node (lf 121510733455517) (lf 1071955126732570632) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153054011731837104) (lf 130851816718356) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 11208302727) (lf 14020102025498824900700) (lf 120958090969136) (lf 11208302727)) (node (lf 1368103) (lf 878294296514854936) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 8265096193911231774748) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1112518862144634928) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237060) (lf 141304358904033) (lf 9445777921807710224476) (lf 83418980840616371656237060)) (node (lf 11879686309) (lf 1144021519816441908) (lf 11879686309) (lf 11879686309)) (node (lf 1925327) (lf 8855464068462118993960) (lf 1925327) (lf 1925327)) (node (lf 132506789388457) (lf 8117261021547782684680) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 981886983818403986) (lf 3359023) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030849709) (lf 136349911810076) (lf 132503030849709) (lf 132503030849709)) (node (lf 712789) (lf 8855446078252865290324) (lf 712789) (lf 712789)) (node (lf 132507192090799) (lf 8781650055176219508748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8191210140627843104910) (lf 3457383) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526441) (lf 139653010145376) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 1044933529236733964) (lf 69825498701911) (lf 69825498701911)) (node (lf 1859795) (lf 96767358402586) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 548869) (lf 16980549813) (lf 8781695098869074690074) (lf 548869)) (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953542837) (lf 6346436649659320827928) (lf 12953542837) (lf 12953542837)) (node (lf 8265145767599913156766) (lf 806234503185203220) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 122891) (lf 69827243663455) (lf 129755660517446) (lf 122891)) (node (lf 57727649128485) (lf 1008893184392585246) (lf 57727649128485) (lf 57727649128485)) (node (lf 17248559265) (lf 9150341752166807830558) (lf 17248559265) (lf 17248559265)) (node (lf 1099008067021611172) (lf 15838576691) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10268893319) (lf 3227907) (lf 10268893319) (lf 10268893319)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9371900847131911159852) (lf 14966972615) (lf 14966972615)) (node (lf 16846282987) (lf 999873890375827464) (lf 16846282987) (lf 16846282987))) (node (node (lf 121506572230805) (lf 3506491) (lf 121506572230805) (lf 121506572230805)) (node (lf 1466531) (lf 123156577386536) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 62129856913489) (lf 130851414065166) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597575) (lf 1153058410315284712) (lf 130852622024736) (lf 1597575)) (node (lf 1859747) (lf 3408255) (lf 1859747) (lf 1859747)) (node (lf 12148121757) (lf 9150548914451132366872) (lf 12148121757) (lf 12148121757)) (node (lf 6510321745) (lf 1071955127940530202) (lf 6510321745) (lf 6510321745))) (node (node (lf 9961593105864873598986) (lf 2105473) (lf 130856782774366) (lf 9961593105864873598986)) (node (lf 101716705222821) (lf 1080956277062393896) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575865442498) (lf 7822194198753371848744) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 1153030368271532102) (lf 1908841) (lf 1908841))) (node (node (lf 3825475609) (lf 3260687) (lf 3825475609) (lf 3825475609)) (node (lf 131403519221903) (lf 1135033563021803622) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 9298276001523035996206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639781) (lf 8117261023746805940236) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18144022454287) (lf 3211601) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515699) (lf 105564793733166) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 806241099449761800) (lf 14698569883) (lf 14698569883)) (node (lf 132507192107241) (lf 8117288049742616723476) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074117765) (lf 17114816699) (lf 122056797306916) (lf 11074117765)) (node (lf 99517413531813) (lf 14362894422) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 9371702679952213475356) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 90165322604580) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161207443) (lf 70926889394241) (lf 1044956066809086032) (lf 14161207443)) (node (lf 12550791341) (lf 878307492130979886) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 9150449844055423057960) (lf 745551) (lf 745551)) (node (lf 7047258153) (lf 1112519965682810988) (lf 7047258153) (lf 7047258153))) (node (node (lf 85231410240267290920763402) (lf 3440927) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737416605737) (lf 86871887822876) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054855) (lf 8855446067257749012544) (lf 6376054855) (lf 6376054855)) (node (lf 69826572574823) (lf 129751768203276) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122606352326799) (lf 3277151) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543157) (lf 125358553464916) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 1112477078286237708) (lf 139103322218653) (lf 139103322218653)) (node (lf 111830139851395718072385586) (lf 1044916484390387732) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 13355835527) (lf 139105067180253) (lf 130853695766576) (lf 13355835527)) (node (lf 11342766243) (lf 1008913529116033048) (lf 11342766243) (lf 11342766243)) (node (lf 70922862583841) (lf 8265105201110486532124) (lf 70922862583841) (lf 70922862583841)) (node (lf 64328745918501) (lf 16577511494) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 117110136283283) (lf 141304224751841) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417381) (lf 963877535526600768) (lf 1417381) (lf 1417381)) (node (lf 1053962173398220994) (lf 9150666016837537234984) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579048063144) (lf 7305649318299359805448) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 18143888236557) (lf 3309873) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751766697) (lf 94568603549726) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967255) (lf 9150621005030519259220) (lf 8120967255) (lf 8120967255)) (node (lf 140203907735727) (lf 84671925010446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18144022470681) (lf 3244397) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622825) (lf 131956831289446) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 806232303759261710) (lf 69825364418591) (lf 69825364418591)) (node (lf 2007157) (lf 108861986488346) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548871) (lf 9298276040562678857908) (lf 96767761055776) (lf 548871)) (node (lf 864779649745649816) (lf 3449251) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12550840493) (lf 8855211858086892765208) (lf 12550840493) (lf 12550840493)) (node (lf 9371950412022486253726) (lf 990890334245060628) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1206988890263601156) (lf 141304358985967) (lf 14898937936) (lf 1206988890263601156)) (node (lf 57727649128457) (lf 774711499381112872) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197630113) (lf 8265096195010743402526) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214755541699262988326) (lf 15973376110) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10671546503) (lf 3178761) (lf 10671546503) (lf 10671546503)) (node (lf 61026184060943) (lf 1080987063388209219) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 8855464070661142249516) (lf 14966972559) (lf 14966972559)) (node (lf 1941613) (lf 8560280116893024223240) (lf 1941613) (lf 1941613))) (node (node (lf 88521223348365) (lf 3408193) (lf 88521223348365) (lf 88521223348365)) (node (lf 11363716797751741530132) (lf 95669054717996) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6376087635) (lf 9150666050922397696102) (lf 6376087635) (lf 6376087635)) (node (lf 62129856716849) (lf 990869989521752078) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 873787397950718084) (lf 1153058410315186360) (lf 1153009474127659040) (lf 873787397950718084)) (node (lf 55528357437477) (lf 10469531676) (lf 55528357437477) (lf 55528357437477)) (node (lf 864793395117523100) (lf 7084261378811794538524) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332555735073) (lf 12013797408) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 113261375774854) (lf 70927023841345) (lf 140753058660456) (lf 113261375774854)) (node (lf 128105521160357) (lf 1116999921246863400) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 7084360464600666636328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 130853897093200) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 88520954912905) (lf 3195157) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040583343) (lf 1135039060579942512) (lf 16040583343) (lf 16040583343)) (node (lf 7852499029) (lf 9150539925943575281722) (lf 7852499029) (lf 7852499029)) (node (lf 139104396091565) (lf 720652911562194956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 52229017165847) (lf 3342673) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023609) (lf 123157382692916) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 16577003528) (lf 53332555767837) (lf 53332555767837)) (node (lf 132507192074417) (lf 96766955749396) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1006706695) (lf 70926889607277) (lf 140748495257636) (lf 1006706695)) (node (lf 125906229502117) (lf 15436636262) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 8855211860285916020764) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 1112510065246175268) (lf 6913040483) (lf 6913040483))) (node (node (lf 29139004497941) (lf 70926084087873) (lf 1062971565098647632) (lf 29139004497941)) (node (lf 128655344124076) (lf 878307492533633076) (lf 128655344124076) (lf 128655344124076)) (node (lf 876635) (lf 8486457129393218813992) (lf 876635) (lf 876635)) (node (lf 8121032745) (lf 78074452492296) (lf 8121032745) (lf 8121032745))) (node (node (lf 85232590957989897410068490) (lf 3277089) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11215908654132681343016) (lf 102265050841116) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 118211661586583) (lf 9150666030031676768320) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438291503) (lf 999876089399083020) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 105014032031887) (lf 3514795) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543145) (lf 138552693194836) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 16577036300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2007251) (lf 9445723839029763080212) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1122313) (lf 141304224719069) (lf 1044931877553176624) (lf 1122313)) (node (lf 11745419427) (lf 1144021517937393688) (lf 11745419427) (lf 11745419427)) (node (lf 11806492703664705568800) (lf 9150593952646429409308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 130307766132963) (lf 2023504) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 99516071190661) (lf 141303956250849) (lf 99516071190661) (lf 99516071190661)) (node (lf 1941677) (lf 1116999922857476160) (lf 1941677) (lf 1941677)) (node (lf 129757137707148) (lf 9372080988917983051816) (lf 129757137707148) (lf 129757137707148)) (node (lf 1117024664621449384) (lf 792708306576998408) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 51129237069837) (lf 3424565) (lf 51129237069837) (lf 51129237069837)) (node (lf 864788446912544936) (lf 116558836432926) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 9372026969911710318676) (lf 8120885273) (lf 8120885273)) (node (lf 9372026984762366017742) (lf 8781343811501069385742) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 53328528793625) (lf 3211631) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371814629402) (lf 138554572243056) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 12013649934) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8121131061) (lf 127553684439066) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 548899) (lf 2040055) (lf 8191147090228696973344) (lf 548899)) (node (lf 1008911880453062808) (lf 3375485) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 16980074669) (lf 8265006119719660945432) (lf 16980074669) (lf 16980074669)) (node (lf 70925010329693) (lf 12013748250) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 112160656171140) (lf 141304358756543) (lf 17180917840) (lf 112160656171140)) (node (lf 89464347826477860678582280) (lf 864783491928686632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 680003) (lf 8855446048566051340318) (lf 680003) (lf 680003)) (node (lf 131407277777063) (lf 108857020432435) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 1144037463741677664) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 9298276000423524368428) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930661) (lf 5903624713299868942348) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121506840682637) (lf 3162439) (lf 121506840682637) (lf 121506840682637)) (node (lf 134702591025317) (lf 116559775957036) (lf 134702591025317) (lf 134702591025317)) (node (lf 8255135771) (lf 9298276037806919712880) (lf 8255135771) (lf 8255135771)) (node (lf 70926084186193) (lf 84672327663636) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 2483101701) (lf 8523833435) (lf 9445723845626832846880) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 13087604776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1135009372759752860) (lf 6346436651858344083484) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 8657838113) (lf 98417028759584) (lf 8657838113) (lf 8657838113))) (node (node (lf 1543675923) (lf 70927023743073) (lf 990900775847329862) (lf 1543675923)) (node (lf 128104984289417) (lf 1026927928967725100) (lf 128104984289417) (lf 128104984289417)) (node (lf 860231) (lf 9371756729744811786280) (lf 860231) (lf 860231)) (node (lf 8121032807) (lf 1071977669606621276) (lf 8121032807) (lf 8121032807))) (node (node (lf 6789122479188201341064) (lf 3326229) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8781505959783715618958) (lf 1144052856904466556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206549) (lf 9150620990736868098106) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298240007368016167084) (lf 738667310071709708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86441664369572614550765582) (lf 3227993) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564839) (lf 136351925076026) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 999897532694511624) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303419347121) (lf 120956211920916) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4764852231) (lf 68727329366109) (lf 8191345250811324891172) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 16644595832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 8855274910680699322396) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 16577331248) (lf 15369789603) (lf 15369789603))) (node (node (lf 83418980732527781374738436) (lf 141304359002305) (lf 1071984262045827152) (lf 83418980732527781374738436)) (node (lf 26941055082509) (lf 1035935128759353396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794253) (lf 9371900844932887904296) (lf 1794253) (lf 1794253)) (node (lf 136905372803303) (lf 666607517010395144) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 102815008776339) (lf 3309861) (lf 102815008776339) (lf 102815008776339)) (node (lf 11216124835161333678120) (lf 123155772080156) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1108003719927611542) (lf 8265105231896812109908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110621361578709332567638062) (lf 1152998479011381260) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122608365592719) (lf 3539301) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526453) (lf 125359358771296) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 1112510063635562508) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023603) (lf 8707583863400931000346) (lf 2023603) (lf 2023603)))) (node (node (node (lf 92919001325701) (lf 17249050845) (lf 8707854091473201627184) (lf 92919001325701)) (node (lf 15503515783) (lf 954848888547205148) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 9150620974244193681436) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132901) (lf 16577691740) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7822122132367603810436) (lf 9482770506747171700960) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 9150449846254446313516) (lf 7449747535) (lf 7449747535)) (node (lf 8255283307) (lf 120955406614536) (lf 8255283307) (lf 8255283307))) (node (node (lf 51129237020685) (lf 3359031) (lf 51129237020685) (lf 51129237020685)) (node (lf 1080969475564880040) (lf 136350046027806) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 991317) (lf 8855446079352376918102) (lf 991317) (lf 991317)) (node (lf 9372026984762097385646) (lf 738668409583337486) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 53330676293657) (lf 3342703) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564859) (lf 139654889193596) (lf 1564859) (lf 1564859)) (node (lf 140202833862871) (lf 78070694699022) (lf 140202833862871) (lf 140202833862871)) (node (lf 7852564533) (lf 891797393983979546) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 90117) (lf 16712114357) (lf 8560280126788628873242) (lf 90117)) (node (lf 88521357631641) (lf 3391859) (lf 88521357631641) (lf 88521357631641)) (node (lf 16845856923) (lf 8264843990133075312664) (lf 16845856923) (lf 16845856923)) (node (lf 140202699579551) (lf 1062947927880466446) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 92369178402950) (lf 9445872513900345131228) (lf 120959567364166) (lf 92369178402950)) (node (lf 26940786663433) (lf 1116999920441557020) (lf 26940786663433) (lf 26940786663433)) (node (lf 17248559289) (lf 9298275991627431346204) (lf 17248559289) (lf 17248559289)) (node (lf 1062977070778040484) (lf 15570722920) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 84023517438318590189256710) (lf 9482761497348356702400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906218149) (lf 1144030866671910996) (lf 15906218149) (lf 15906218149)) (node (lf 7449862223) (lf 8855392013067104190508) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 140746616209416) (lf 16846266603) (lf 16846266603))) (node (node (lf 121506840682651) (lf 3359035) (lf 121506840682651) (lf 121506840682651)) (node (lf 417811) (lf 102265856147496) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 9372026976508780085344) (lf 8120967193) (lf 8120967193)) (node (lf 62129856946257) (lf 122055320911886) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597573) (lf 113643749955258445950943288) (lf 122056528871456) (lf 1597573)) (node (lf 15235063971) (lf 3539325) (lf 15235063971) (lf 15235063971)) (node (lf 12953428125) (lf 9298113859841822457880) (lf 12953428125) (lf 12953428125)) (node (lf 70925010329681) (lf 990890334647713818) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9961448981879698046982) (lf 9445881521099733975230) (lf 140752253354076) (lf 9961448981879698046982)) (node (lf 97318121824393) (lf 1008913530189774888) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912925767) (lf 9150666011339979096094) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266394278) (lf 1112516664597741638) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214797333) (lf 3162383) (lf 2214797333) (lf 2214797333)) (node (lf 131403519221927) (lf 1144039662764933220) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 9150539919346505515054) (lf 14698602707) (lf 14698602707)) (node (lf 13429788191944845590572) (lf 5903651734897633214476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14832345229) (lf 3293515) (lf 14832345229) (lf 14832345229)) (node (lf 516153) (lf 136350985551916) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 806222407751811080) (lf 14967070931) (lf 14967070931)) (node (lf 62129454063665) (lf 6493974571253223391252) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10000343173) (lf 16980598971) (lf 108862657576996) (lf 10000343173)) (node (lf 99517145063587) (lf 13087752250) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523358271) (lf 8855193845887406506012) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 11006828580) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403094675) (lf 70926889590849) (lf 1153030364848586822) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 1116999921515298860) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047094281) (lf 9297996775047603634216) (lf 7047094281) (lf 7047094281)) (node (lf 62129454227497) (lf 1153057309192093790) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 828750302635262088) (lf 3293467) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35737416622121) (lf 123155503644696) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 9298276008120105762874) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1957999) (lf 120955675049996) (lf 1957999) (lf 1957999))) (node (node (lf 88521357582479) (lf 3342685) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023575) (lf 138551351017536) (lf 2023575) (lf 2023575)) (node (lf 123709890928845) (lf 806222408020246540) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153054011731804336) (lf 140747421515796) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 13355786375) (lf 141304224768237) (lf 122057602613296) (lf 13355786375)) (node (lf 3154452519) (lf 878307490654584856) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 8855392004271011168284) (lf 1581121) (lf 1581121)) (node (lf 59930430972003) (lf 13288128563) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 86321931657363) (lf 141304358904001) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450157) (lf 1080971125435793466) (lf 1450157) (lf 1450157)) (node (lf 1794243) (lf 9150611973642008690728) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 87970057289736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 981886983952621714) (lf 3178801) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106114751783081) (lf 138548935098396) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 9150593983432754987092) (lf 8120885333) (lf 8120885333)) (node (lf 140203907735783) (lf 81373390077966) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8191210140627843072142) (lf 3539303) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526425) (lf 126459138850916) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 1062947927746248716) (lf 53332690001951) (lf 53332690001951)) (node (lf 1859763) (lf 792718202181648410) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 90119) (lf 16443547861) (lf 9445777885523826507802) (lf 90119)) (node (lf 123708011454623) (lf 3375481) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953542829) (lf 7822194189957278826520) (lf 12953542829) (lf 12953542829)) (node (lf 9371954918371161194654) (lf 1112485874916261908) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 221195) (lf 115457138711704186634747966) (lf 130855172161606) (lf 221195)) (node (lf 57728185999397) (lf 1080950779504255006) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115288670369) (lf 8264916051025648255006) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 15839158380) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 26941189316623) (lf 1135024766928781398) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 8855401020266358947884) (lf 16040714439) (lf 16040714439)) (node (lf 1958123) (lf 1044909887320621064) (lf 1958123) (lf 1958123))) (node (node (lf 10537361549) (lf 3522875) (lf 10537361549) (lf 10537361549)) (node (lf 1466515) (lf 131952670539816) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 8855473108646722584676) (lf 6376104027) (lf 6376104027)) (node (lf 62129856913457) (lf 140747018862606) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335443) (lf 9445854497302812360888) (lf 140748226822176) (lf 1335443)) (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (node (lf 16980025517) (lf 8855446045267516456984) (lf 16980025517) (lf 16980025517)) (node (lf 8657838173) (lf 1112519960179884058) (lf 8657838173) (lf 8657838173))) (node (node (lf 81605370723245044522893318) (lf 70927023841401) (lf 140752387571806) (lf 81605370723245044522893318)) (node (lf 97318121808009) (lf 1080971124227833896) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583311200390) (lf 7822203205952626606120) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243941) (lf 120958292295760) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 11745419407) (lf 1144040762276560998) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 9372080992216517935150) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 9445426597056309575692) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 34636831121435) (lf 3244369) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564857) (lf 116559910174766) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 9127223304) (lf 16846119067) (lf 16846119067)) (node (lf 141303419363565) (lf 8707583860102396117012) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074183301) (lf 16846119099) (lf 127554355527716) (lf 11074183301)) (node (lf 125905692598437) (lf 15033172035) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 8264916049926136627228) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 98417297195044) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161240211) (lf 70926621089889) (lf 1062970465587003472) (lf 14161240211)) (node (lf 12550774947) (lf 1080971124630487086) (lf 12550774947) (lf 12550774947)) (node (lf 876623) (lf 9298023796645367906344) (lf 876623) (lf 876623)) (node (lf 8121098345) (lf 76974940848136) (lf 8121098345) (lf 8121098345))) (node (node (lf 85232590831888008332066826) (lf 3490079) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 62125695672361) (lf 92369446043676) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856897071) (lf 130851279847436) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122608365609119) (lf 3293535) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825639465) (lf 126458065109076) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717709) (lf 806234502648332300) (lf 139103053717709) (lf 139103053717709)) (node (lf 2023669) (lf 1062930883168305172) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13355901063) (lf 16980599021) (lf 140749300564016) (lf 13355901063)) (node (lf 11745435815) (lf 1080971123154092056) (lf 11745435815) (lf 11745435815)) (node (lf 70922862534705) (lf 8855401011470265925660) (lf 70922862534705) (lf 70922862534705)) (node (lf 13134604257418583777378) (lf 655411) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 86321931657349) (lf 141304224751809) (lf 86321931657349) (lf 86321931657349)) (node (lf 11611185293) (lf 1008913531800387648) (lf 11611185293) (lf 11611185293)) (node (lf 15906611405) (lf 9298239969427482083368) (lf 15906611405) (lf 15906611405)) (node (lf 1080992019110461608) (lf 738665111048454152) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 51129505521691) (lf 3326257) (lf 51129505521691) (lf 51129505521691)) (node (lf 132503030833321) (lf 95668115193886) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 9298194957620464107604) (lf 6510272537) (lf 6510272537)) (node (lf 132507191861423) (lf 7305604285601620901902) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 35736342749213) (lf 3309933) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711622809) (lf 138553901154406) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 1112477078420455438) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389599349) (lf 10335420442) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 286731) (lf 991351) (lf 7305703374689027883040) (lf 286731)) (node (lf 8265006124671624773784) (lf 3473785) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12550840477) (lf 9297933715856727310360) (lf 12550840477) (lf 12550840477)) (node (lf 1843297) (lf 1071955127537877012) (lf 1843297) (lf 1843297))) (node (node (lf 1206988891270258698) (lf 141304358985951) (lf 15570108496) (lf 1206988891270258698)) (node (lf 89464347826477860678582308) (lf 878296496611885096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933327044768) (lf 8855392005370522796062) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777123) (lf 16577839214) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14429708439) (lf 3211529) (lf 14429708439) (lf 14429708439)) (node (lf 61027123585039) (lf 1080987068958376032) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714383) (lf 9150666019036560490540) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930667) (lf 78074720927756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10805813397) (lf 3440961) (lf 10805813397) (lf 10805813397)) (node (lf 12416622757) (lf 98967589650476) (lf 12416622757) (lf 12416622757)) (node (lf 8255168603) (lf 9298240003512342544486) (lf 8255168603) (lf 8255168603)) (node (lf 70926084186217) (lf 1062927584633421838) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1089541) (lf 2056315) (lf 8191345248612301635616) (lf 1089541)) (node (lf 55528894308389) (lf 13087506460) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135012671697354924) (lf 7895918118056491204636) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 70925010313249) (lf 10738393120) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 113261375897743) (lf 70927023808625) (lf 130857722298476) (lf 113261375897743)) (node (lf 128104447385737) (lf 1135014319756378152) (lf 128104447385737) (lf 128104447385737)) (node (lf 663623) (lf 8264952085320225423400) (lf 663623) (lf 663623)) (node (lf 66528037642343) (lf 140754065293392) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 101715631349909) (lf 3227925) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040452239) (lf 1144046259834699888) (lf 16040452239) (lf 16040452239)) (node (lf 6241820693) (lf 9298113878533520130106) (lf 6241820693) (lf 6241820693)) (node (lf 139104127590605) (lf 8117288045344570212364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 52229017165839) (lf 3162451) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564851) (lf 131953475846196) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 891811141637423112) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303419363505) (lf 792714903646765076) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4764803079) (lf 68727732019293) (lf 990882084149657636) (lf 4764803079)) (node (lf 125906229436549) (lf 16107044875) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 9297933718055750565916) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 1062947929356861476) (lf 6778806307) (lf 6778806307))) (node (node (lf 46732801155093) (lf 141304359002361) (lf 1071978764487606352) (lf 46732801155093)) (node (lf 128655344107682) (lf 963877534721294388) (lf 128655344107682) (lf 128655344107682)) (node (lf 12175328519692063621130) (lf 8855392010868080934952) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132506789404901) (lf 639585919246123016) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 102815008792731) (lf 3326241) (lf 102815008792731) (lf 102815008792731)) (node (lf 91882494649641645491191848) (lf 105563585773596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122609976533143) (lf 9298239982621621616704) (lf 122609976533143) (lf 122609976533143)) (node (lf 110621361578709332567834702) (lf 1044912086343876620) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 122606218076303) (lf 3375461) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362543129) (lf 139652204838996) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344028) (lf 891811141905858572) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2007219) (lf 6051252716781923729434) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2751668233) (lf 17249050869) (lf 1071953475720052784) (lf 2751668233)) (node (lf 15503515811) (lf 774704902311346204) (lf 15503515811) (lf 15503515811)) (node (lf 12953575601) (lf 9298167905236374257692) (lf 12953575601) (lf 12953575601)) (node (lf 128108474425509) (lf 14764703795) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 117108257235077) (lf 141303956250817) (lf 117108257235077) (lf 117108257235077)) (node (lf 15906218125) (lf 1135014321366990912) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 8855220876281263800364) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 8117360100739585015816) (lf 1925227) (lf 1925227))) (node (node (lf 18143888187405) (lf 3473717) (lf 18143888187405) (lf 18143888187405)) (node (lf 8855301943827497320616) (lf 117658348077086) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794709) (lf 9298276022413756923988) (lf 794709) (lf 794709)) (node (lf 9372026984762366017710) (lf 87970459942926) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 53330676293663) (lf 3260783) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414197357364863026) (lf 139654083887216) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123710025195735) (lf 9530433550) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389566565) (lf 129752707727386) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089207) (lf 8707655924293503942688) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 3391869) (lf 1335331) (lf 1335331)) (node (lf 16980074653) (lf 7896161310237346398232) (lf 16980074653) (lf 16980074653)) (node (lf 53332690051105) (lf 16577151002) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 112161729912964) (lf 140204578824415) (lf 122060555403356) (lf 112161729912964)) (node (lf 89464347826477860678565896) (lf 878307491728326696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 811075) (lf 9150593953745941037086) (lf 811075) (lf 811075)) (node (lf 128108608413863) (lf 108863664291910) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 18143619768341) (lf 3244301) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 1035953271707844708) (lf 12819243183) (lf 12819243183)) (node (lf 102157552558725185994768402) (lf 9372062976718496792620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727060930605) (lf 81373255860236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14832378013) (lf 3408201) (lf 14832378013) (lf 14832378013)) (node (lf 12148056213) (lf 117659287601196) (lf 12148056213) (lf 12148056213)) (node (lf 14967087323) (lf 9372063014101892137072) (lf 14967087323) (lf 14967087323)) (node (lf 70926084186161) (lf 693635711844433940) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1409392645) (lf 8523833403) (lf 9445732852826087604256) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 11543273516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671294636188) (lf 6641584557038233780252) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010214945) (lf 1112511164489383968) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1812111379) (lf 70927023743041) (lf 999907975236288582) (lf 1812111379)) (node (lf 128105521160329) (lf 1035935128222482476) (lf 128105521160329) (lf 128105521160329)) (node (lf 581641) (lf 7084387486198430908456) (lf 581641) (lf 581641)) (node (lf 66527500754985) (lf 1044957171353976926) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 720660063086346376) (lf 3227927) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1450033) (lf 85772107743256) (lf 1450033) (lf 1450033)) (node (lf 134155184283858) (lf 9298194943326812946490) (lf 134155184283858) (lf 134155184283858)) (node (lf 8855504637150434525356) (lf 8191093036038052151308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88521357615255) (lf 3178845) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564823) (lf 138550948364346) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 1044933528968298504) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303419314353) (lf 122055723565076) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4764917767) (lf 14020102025499227619436) (lf 8781650068370359042084) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 16913031292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 891811144321777712) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980840616371656237074) (lf 141304358969585) (lf 1071986461069115472) (lf 83418980840616371656237074)) (node (lf 59926672416805) (lf 1080971125033140276) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925325) (lf 8855446054063609479208) (lf 1925325) (lf 1925325)) (node (lf 132506789404841) (lf 8191020976244990836744) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 837756402579759250) (lf 3326245) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11216124835161333661736) (lf 125354795368476) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108007568553853078) (lf 8855401042256591503444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 110621361578709332299202606) (lf 8191345237617185357836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7010483411371519295630) (lf 3359079) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622761) (lf 131956428636256) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 999876089398845452) (lf 1826911) (lf 1826911)) (node (lf 2056419) (lf 6493992588950267789338) (lf 2056419) (lf 2056419)))) (node (node (node (lf 756688309476966532) (lf 139104664527069) (lf 8781641067768174051376) (lf 756688309476966532)) (node (lf 8486285992611741450374) (lf 954870333855924252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 9298194926834138529820) (lf 141300197744817) (lf 141300197744817)) (node (lf 134705812644005) (lf 14898937907) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7822230220957885309074) (lf 9482770506747171700928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686285) (lf 1026937276360065108) (lf 11879686285) (lf 11879686285)) (node (lf 5436465167) (lf 9298023798844391161900) (lf 5436465167) (lf 5436465167)) (node (lf 7449960547) (lf 122054918258696) (lf 7449960547) (lf 7449960547))) (node (node (lf 10478164982626875818004) (lf 3408183) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1080969475564863656) (lf 138549069316126) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 696345) (lf 9150593984532266614870) (lf 696345) (lf 696345)) (node (lf 9372022478413690945710) (lf 96766553096206) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10625612834976808796184) (lf 3441009) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325083) (lf 5829873772398985314328) (lf 12819325083) (lf 12819325083)) (node (lf 123710025162911) (lf 98415820800014) (lf 123710025162911) (lf 123710025162911)) (node (lf 7852433461) (lf 990876586591518746) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 155653) (lf 16980549861) (lf 9445723842328297963546) (lf 155653)) (node (lf 123705863954589) (lf 3424627) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325083) (lf 8855139800492854706200) (lf 12819325083) (lf 12819325083)) (node (lf 140202699514015) (lf 1071955127135223822) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 92369178402948) (lf 2089087) (lf 122059079008326) (lf 92369178402948)) (node (lf 31339370061861) (lf 1135014318951071772) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953460897) (lf 9372062967922403770396) (lf 12953460897) (lf 12953460897)) (node (lf 1099005867797004452) (lf 15570231400) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10268893331) (lf 3162371) (lf 10268893331) (lf 10268893331)) (node (lf 130303739076749) (lf 1026938375871692886) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 9150539918246993887276) (lf 6375989263) (lf 6375989263)) (node (lf 1941739) (lf 891787498379329544) (lf 1941739) (lf 1941739))) (node (node (lf 86322065875085) (lf 3391803) (lf 86322065875085) (lf 86322065875085)) (node (lf 1482931) (lf 105564391079976) (lf 1482931) (lf 1482931)) (node (lf 991257) (lf 9298276029010826690656) (lf 991257) (lf 991257)) (node (lf 62129856946225) (lf 127552879132686) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1204359) (lf 141303956283625) (lf 127554087092256) (lf 1204359)) (node (lf 1368227) (lf 3359103) (lf 1368227) (lf 1368227)) (node (lf 16980123821) (lf 9371900836136794882072) (lf 16980123821) (lf 16980123821)) (node (lf 53332689952801) (lf 1112511164086730778) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9961593097067773902854) (lf 9445881518900173848766) (lf 127558247841886) (lf 9961593097067773902854)) (node (lf 128104984289447) (lf 1026927928699289640) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217821735768159698950) (lf 9298239963929923944478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 1062958375723958342) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1677893641) (lf 3211535) (lf 1677893641) (lf 1677893641)) (node (lf 105015240155279) (lf 1080990367493259366) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 8855446057362144362542) (lf 14430134419) (lf 14430134419)) (node (lf 13429788193594314358828) (lf 84671790792716) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 8117288054694580748428) (lf 3342667) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 466983) (lf 138550008840236) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 806225706286743560) (lf 16846151899) (lf 16846151899)) (node (lf 70926083956785) (lf 87970862596116) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 11074084997) (lf 17114816747) (lf 11006509092) (lf 11074084997)) (node (lf 125905424130211) (lf 13087801408) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341807) (lf 9150341751067296202780) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668572) (lf 16577232932) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 14161191059) (lf 70926889525345) (lf 8781650087062056714310) (lf 14161191059)) (node (lf 8560118009301034107016) (lf 1135014320024813612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 860169) (lf 9371783751342576058408) (lf 860169) (lf 860169)) (node (lf 8121032805) (lf 1062977067421630568) (lf 8121032805) (lf 8121032805))) (node (node (lf 1269787) (lf 3326235) (lf 1269787) (lf 1269787)) (node (lf 62125695688745) (lf 131951596797976) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283796) (lf 9372062984415078187066) (lf 134155184283796) (lf 134155184283796)) (node (lf 69826572574827) (lf 122055186694156) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 122606352326807) (lf 3162463) (lf 122606352326807) (lf 122606352326807)) (node (lf 9076653869361316282518) (lf 139650862661696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 806229005090111500) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153054011597586608) (lf 891794095449096212) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 10134610055) (lf 141304224768221) (lf 127555160834096) (lf 10134610055)) (node (lf 6912548903) (lf 954870333587488792) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 9150539909450900865052) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520101) (lf 13289021510) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 99516071190675) (lf 141304358772929) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686285) (lf 1144021520219095098) (lf 11879686285) (lf 11879686285)) (node (lf 1925315) (lf 8855473075661373751336) (lf 1925315) (lf 1925315)) (node (lf 136905372803241) (lf 8117288043145546956808) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 132503030849705) (lf 139648446742556) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167513) (lf 9298167936022699835476) (lf 5839167513) (lf 5839167513)) (node (lf 132507192058031) (lf 666610815545278478) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191210140077751713934) (lf 3178861) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711688377) (lf 131956697071716) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1071955127001006092) (lf 69825498701855) (lf 69825498701855)) (node (lf 1728691) (lf 8117360110635189665818) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 155655) (lf 16443547829) (lf 90170691190816) (lf 155655)) (node (lf 123705863938201) (lf 3408249) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953542813) (lf 8264916047727113371672) (lf 12953542813) (lf 12953542813)) (node (lf 9371954918371161129118) (lf 12013699092) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155085) (lf 115457138711704186634616894) (lf 140750776959046) (lf 1155085)) (node (lf 57727112224777) (lf 1080971123556745246) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 9297942726354516951070) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 15838666860) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10671546515) (lf 3547567) (lf 10671546515) (lf 10671546515)) (node (lf 34637904994319) (lf 1026943873429831776) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 8855446056262632734764) (lf 13893165199) (lf 13893165199)) (node (lf 1925347) (lf 1062924286098538504) (lf 1925347) (lf 1925347))) (node (node (lf 121506572230797) (lf 3350935) (lf 121506572230797) (lf 121506572230797)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (node (lf 8255152219) (lf 9150621013826612281444) (lf 8255152219) (lf 8255152219)) (node (lf 70926084202577) (lf 891790796914212878) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1597587) (lf 1153058410315284664) (lf 990879885126402080) (lf 1597587)) (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (node (lf 16980025501) (lf 9150593950447406153752) (lf 16980025501) (lf 16980025501)) (node (lf 6510321697) (lf 1112485875721568288) (lf 6510321697) (lf 6510321697))) (node (node (lf 95668115988614) (lf 70927023841393) (lf 129757942218856) (lf 95668115988614)) (node (lf 128104984289445) (lf 1116985074618007563) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035941177349128326) (lf 9297942731852075089960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 127555362160720) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84122774184073) (lf 3326223) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452263) (lf 1117024657037197379) (lf 16040452263) (lf 16040452263)) (node (lf 6241820755) (lf 7896161328929044070458) (lf 6241820755) (lf 6241820755)) (node (lf 132507057823949) (lf 6493974566855176880140) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 52229017165851) (lf 3260753) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515687) (lf 123156980039726) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 12013600776) (lf 1810525) (lf 1810525)) (node (lf 132507192107185) (lf 90169885884436) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 738671712145571973) (lf 9372081034554964132026) (lf 129753378816036) (lf 738671712145571973)) (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 8412490002516081475612) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668512) (lf 90167940087844) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7748434236364146507923) (lf 70926621089857) (lf 1071977664975962192) (lf 7748434236364146507923)) (node (lf 102266259734690) (lf 1116999921649516590) (lf 102266259734690) (lf 102266259734690)) (node (lf 647179) (lf 9371810772940340330536) (lf 647179) (lf 647179)) (node (lf 66528037642281) (lf 630578719991365640) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85232590957989897477251082) (lf 3178785) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62126769446957) (lf 94568469331996) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 9298167925027583557696) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826572574767) (lf 140746884644876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421577519247) (lf 3318163) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825639449) (lf 131955623329876) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 9395658764) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056437) (lf 1071938082557263892) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13356032135) (lf 16980599005) (lf 990888681219424304) (lf 13356032135)) (node (lf 11342766215) (lf 1116999920173121560) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 9371909845535072895004) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304280612) (lf 1466448) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 1035935129564659776) (lf 15906218149) (lf 15906218149)) (node (lf 14832738445) (lf 9298275998224501112872) (lf 14832738445) (lf 14832738445)) (node (lf 1117020816129425576) (lf 8117306057544056471560) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 15944730714125) (lf 3375413) (lf 15944730714125) (lf 15944730714125)) (node (lf 132504104607917) (lf 98966650126366) (lf 132504104607917) (lf 132504104607917)) (node (lf 991319) (lf 9150666041026793046100) (lf 991319) (lf 991319)) (node (lf 131407411994799) (lf 693632413309550606) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 53328528793629) (lf 3342701) (lf 53328528793629) (lf 53328528793629)) (node (lf 9150449853405299277976) (lf 139653412798566) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 806234502782550030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8121131109) (lf 120956614574106) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 286739) (lf 1040503) (lf 792721500716531744) (lf 286739)) (node (lf 1008911880453079196) (lf 3187075) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16980074677) (lf 8855220865286147522584) (lf 16980074677) (lf 16980074677)) (node (lf 6510338141) (lf 806234503587856410) (lf 6510338141) (lf 6510338141))) (node (node (lf 9887652997285959254020) (lf 141304358887647) (lf 15838576720) (lf 9887652997285959254020)) (node (lf 89464347790445215167578120) (lf 878300894658461736) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1597507) (lf 9150539910550412492830) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 17180917811) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429642887) (lf 3227913) (lf 14429642887) (lf 14429642887)) (node (lf 11142112670088899641358) (lf 1117015865977405536) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1071978770998018190) (lf 9298239971626505338924) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792478821) (lf 8781289767206029213708) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 121506840682645) (lf 3522881) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622741) (lf 102266124582956) (lf 12416622741) (lf 12416622741)) (node (lf 6376087579) (lf 9298276032309361573990) (lf 6376087579) (lf 6376087579)) (node (lf 62129722695761) (lf 1071934784022380558) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 872488965) (lf 8523849851) (lf 8560280130087163756576) (lf 872488965)) (node (lf 55528894341157) (lf 10603749406) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135012671697354908) (lf 8264852999531353325596) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 8657838161) (lf 16577200160) (lf 8657838161) (lf 8657838161))) (node (node (lf 927837191354310790) (lf 70927023808609) (lf 140753327095916) (lf 927837191354310790)) (node (lf 101716705222793) (lf 1144021519011135528) (lf 101716705222793) (lf 101716705222793)) (node (lf 7047094343) (lf 9150395800859894513704) (lf 7047094343) (lf 7047094343)) (node (lf 7584161895) (lf 999920075568562268) (lf 7584161895) (lf 7584161895))) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 9371900854828492554298) (lf 7852433429) (lf 7852433429)) (node (lf 139104127590573) (lf 8560009903114404757516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044242358287) (lf 3277139) (lf 17044242358287) (lf 17044242358287)) (node (lf 1466535) (lf 123157785346106) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 98415418146824) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303419347177) (lf 108861583835156) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1543626759) (lf 70926889558125) (lf 1062939679261327396) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 16107044931) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 9371720694350722990108) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 1071955128611618852) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801187861) (lf 141304359002353) (lf 1153043558988234832) (lf 46732801187861)) (node (lf 128655344124066) (lf 1008913530995081268) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695949) (lf 9150539916047970631720) (lf 1695949) (lf 1695949)) (node (lf 136904835916005) (lf 8781289765007005958152) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 120407194837147) (lf 3195173) (lf 120407194837147) (lf 120407194837147)) (node (lf 11216124826914795126824) (lf 116558702215196) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553951430) (lf 9298276011418640646208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110621361578709332567834670) (lf 1062926485121794060) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 122608365592731) (lf 3391845) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120705081) (lf 123159664394326) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811278492) (lf 98415686582284) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023651) (lf 87971265249306) (lf 2023651) (lf 2023651)))) (node (node (node (lf 9740061028098481635332) (lf 141304224653533) (lf 8191345257408394657840) (lf 9740061028098481635332)) (node (lf 11745419399) (lf 878296495806578716) (lf 11745419399) (lf 11745419399)) (node (lf 12953575585) (lf 9371954881531346681884) (lf 12953575585) (lf 12953575585)) (node (lf 130307497681061) (lf 14765416540) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136316053) (lf 141303956119745) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 1144021520621748288) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 7822257251347178405932) (lf 5436465223) (lf 5436465223)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 51129505521685) (lf 3506485) (lf 51129505521685) (lf 51129505521685)) (node (lf 1080961229026328744) (lf 123155906297886) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8120967253) (lf 9372062998708729348180) (lf 8120967253) (lf 8120967253)) (node (lf 8855513644349823500462) (lf 720654011073822734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (node (lf 11585104751532957909018) (lf 138555109113976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 16577052686) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389566549) (lf 130852219371546) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1106053) (lf 2023655) (lf 108862389141536) (lf 1106053)) (node (lf 6644080675) (lf 3416479) (lf 6644080675) (lf 6644080675)) (node (lf 12953493677) (lf 8265096191712208519192) (lf 12953493677) (lf 12953493677)) (node (lf 6510338129) (lf 891811142845382682) (lf 6510338129) (lf 6510338129))) (node (node (lf 112161730035853) (lf 140203773386943) (lf 127558113624156) (lf 112161730035853)) (node (lf 97318121824421) (lf 954855485616971816) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 9298167906335885885470) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 108859637760070) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1677910037) (lf 3260685) (lf 1677910037) (lf 1677910037)) (node (lf 11879702671) (lf 1080989267981631588) (lf 11879702671) (lf 11879702671)) (node (lf 14430150867) (lf 9372080991117006307372) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 666609716033650700) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537312397) (lf 3162443) (lf 10537312397) (lf 10537312397)) (node (lf 16443154597) (lf 123156845821996) (lf 16443154597) (lf 16443154597)) (node (lf 14832853203) (lf 9372081028500401651824) (lf 14832853203) (lf 14832853203)) (node (lf 62129722499121) (lf 8117261028144852451348) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 2483134469) (lf 17114833147) (lf 96768029491236) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 13087637548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 6862945485923151052828) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 1062947929088426016) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5570207763) (lf 70927023611969) (lf 1044943972181082182) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 1080958476085461003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047012361) (lf 7822257249148155150376) (lf 7047012361) (lf 7047012361)) (node (lf 7047274537) (lf 1112516666208354398) (lf 7047274537) (lf 7047274537))) (node (node (lf 828750302635278484) (lf 3162395) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 26941189365801) (lf 86871619387416) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960574963860) (lf 9150666026733141884986) (lf 120960574963860) (lf 120960574963860)) (node (lf 9298240007368015970476) (lf 96766418878476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88521357615247) (lf 3195229) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023615) (lf 123158187999296) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 1112516660436992008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153054011731837160) (lf 127553281785876) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 9597689991) (lf 14020102025499227619420) (lf 108863462883376) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 17047249022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9297996768450533867548) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 98418102501424) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980840614172431630340) (lf 141304358969569) (lf 8781650099156684619868) (lf 83418980840614172431630340)) (node (lf 59926672416781) (lf 1116999922052169780) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695939) (lf 9150593959243499175976) (lf 1695939) (lf 1695939)) (node (lf 136904835915945) (lf 5903651732698609958920) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 981871590655615122) (lf 3375401) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97318524526761) (lf 126454307012636) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 9150548947436481200212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192090855) (lf 8560280119092047478796) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8191075032088930599054) (lf 3408231) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12416622745) (lf 136354475212896) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 999897532962947084) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403)))) (node (node (node (lf 83572078723204) (lf 16980549869) (lf 8781650074967428808752) (lf 83572078723204)) (node (lf 1384489) (lf 1008913529384468508) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 9150666010240467468316) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079461) (lf 14899634270) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822230218758660702340) (lf 9482770506747171569856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 1080980471888609364) (lf 15906250925) (lf 15906250925)) (node (lf 6375989319) (lf 9371810775139363586092) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 127552476479496) (lf 8255299691) (lf 8255299691))) (node (node (lf 88521223397525) (lf 3424567) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 9372081014206750490710) (lf 8120868889) (lf 8120868889)) (node (lf 1974385) (lf 108861181181966) (lf 1974385) (lf 1974385))) (node (node (lf 10625756950164884652056) (lf 3457393) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16845889723) (lf 6346382606463792283672) (lf 16845889723) (lf 16845889723)) (node (lf 140202833862815) (lf 78073312182286) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980582645) (lf 999883785980477466) (lf 16980582645) (lf 16980582645)))))) (node (node (node (node (node (lf 286725) (lf 16980549845) (lf 8560289133987883630618) (lf 286725)) (node (lf 106113677910169) (lf 3539315) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845856923) (lf 8264852997332330070040) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194702) (lf 1112477078823108628) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 106507) (lf 70927023726687) (lf 127556637229126) (lf 106507)) (node (lf 26940786647049) (lf 1144021518205829148) (lf 26940786647049) (lf 26940786647049)) (node (lf 17248559281) (lf 9372080982320913285148) (lf 17248559281) (lf 17248559281)) (node (lf 1099008066820260004) (lf 16577790056) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10671562903) (lf 3195139) (lf 10671562903) (lf 10671562903)) (node (lf 15906218125) (lf 1080981571400237142) (lf 15906218125) (lf 15906218125)) (node (lf 7449731087) (lf 9298113870836938735660) (lf 7449731087) (lf 7449731087)) (node (lf 16040943843) (lf 990866690986868744) (lf 16040943843) (lf 16040943843))) (node (node (lf 10537361557) (lf 3440955) (lf 10537361557) (lf 10537361557)) (node (lf 1532083) (lf 116559507521576) (lf 1532083) (lf 1532083)) (node (lf 12691900407449786155032) (lf 9372063005305799114848) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 70926084202601) (lf 129751902421006) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 1335431) (lf 141303956185273) (lf 129753110380576) (lf 1335431)) (node (lf 15235080355) (lf 3383707) (lf 15235080355) (lf 15235080355)) (node (lf 16980123805) (lf 8265105198911463276568) (lf 16980123805) (lf 16980123805)) (node (lf 70925010329633) (lf 1062947928685772826) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 9961593105863866925062) (lf 9408965512754617893054) (lf 129757271130206) (lf 9961593105863866925062)) (node (lf 128104447402121) (lf 1035935127954047016) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 9372080983420424912926) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870067985174806694) (lf 1112519963132674118) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214797321) (lf 3244303) (lf 2214797321) (lf 2214797321)) (node (lf 131404458762415) (lf 1117019164512288870) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 9298239972726016966702) (lf 14698569875) (lf 14698569875)) (node (lf 139104396091627) (lf 693631313797922828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 139649520484396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 806229004821676040) (lf 14967070875) (lf 14967070875)) (node (lf 111225898279995991999184944) (lf 720657309608706068) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 10000375941) (lf 17114816731) (lf 120957285662756) (lf 10000375941)) (node (lf 125906229436579) (lf 14228676692) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 9297915703657241051164) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095008) (lf 891811143516471332) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10403111059) (lf 70926889525313) (lf 999920069864292432) (lf 10403111059)) (node (lf 11745468579) (lf 1144021519279570988) (lf 11745468579) (lf 11745468579)) (node (lf 1477237857751449608) (lf 8265006128515753967656) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 66527500738601) (lf 1071986465699643500) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 32437673631771) (lf 3490077) (lf 32437673631771) (lf 32437673631771)) (node (lf 62126769446959) (lf 139648178307096) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 9372080998813587701818) (lf 1761367) (lf 1761367)) (node (lf 62129856929839) (lf 127552744914956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 105014166282383) (lf 3211615) (lf 105014166282383) (lf 105014166282383)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 806232303625043980) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007733) (lf 990873288056635412) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11208351879) (lf 17249050875) (lf 129754184122416) (lf 11208351879)) (node (lf 6912598055) (lf 1008889885857701912) (lf 6912598055) (lf 6912598055)) (node (lf 70922862583857) (lf 9298113862040845713436) (lf 70922862583857) (lf 70922862583857)) (node (lf 59930430971941) (lf 13288529990) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 117108257235091) (lf 141304224751857) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 954870336271843392) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 9150620980841263448104) (lf 1925339) (lf 1925339)) (node (lf 1117024664621465828) (lf 90169080578056) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 18143888236565) (lf 3260721) (lf 18143888236565) (lf 18143888236565)) (node (lf 132504104607919) (lf 92369580261406) (lf 132504104607919) (lf 132504104607919)) (node (lf 794711) (lf 8855473099850629562452) (lf 794711) (lf 794711)) (node (lf 140203907735759) (lf 6493947546356924235790) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1318945) (lf 3195245) (lf 1318945) (lf 1318945)) (node (lf 12416524441) (lf 136354743648356) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451359) (lf 806225706689396750) (lf 69825364451359) (lf 69825364451359)) (node (lf 9224480056518695862450) (lf 8781442897289941483546) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 286727) (lf 16443416757) (lf 8117306070738196004896) (lf 286727)) (node (lf 123708011454617) (lf 3424633) (lf 123708011454617) (lf 123708011454617)) (node (lf 16980123835) (lf 8412490000317058220056) (lf 16980123835) (lf 16980123835)) (node (lf 9371954918370892693662) (lf 16577101844) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1206980094170578948) (lf 115457138711701987074490430) (lf 14764703824) (lf 1206980094170578948)) (node (lf 31339370061833) (lf 774711497837576203) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695649) (lf 8265006123018195828766) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 16577822828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 61027123601455) (lf 1080987063388209163) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040845519) (lf 9371954890327439704108) (lf 16040845519) (lf 16040845519)) (node (lf 2056427) (lf 1071931485487497224) (lf 2056427) (lf 2056427))) (node (node (lf 14832345243) (lf 3375425) (lf 14832345243) (lf 14832345243)) (node (lf 11363716797751741530148) (lf 138549740404776) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241869851) (lf 9150666049822886068324) (lf 6241869851) (lf 6241869851)) (node (lf 70926084202545) (lf 8191246159524894654478) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1597603) (lf 1121531563521933496) (lf 999887084515360800) (lf 1597603)) (node (lf 29140078370853) (lf 13087473688) (lf 29140078370853) (lf 29140078370853)) (node (lf 16979959965) (lf 6346391615862070296604) (lf 16979959965) (lf 16979959965)) (node (lf 70925010313297) (lf 10737836064) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 113260302033030) (lf 70927023841377) (lf 130857453863016) (lf 113260302033030)) (node (lf 101716168319113) (lf 1116985074618228776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 6862999535715749363752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274597) (lf 135805524607056) (lf 7047274597) (lf 7047274597))) (node (node (lf 88520954929289) (lf 3178773) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819226767) (lf 1117024662070427760) (lf 12819226767) (lf 12819226767)) (node (lf 5704933397) (lf 8855392020763685584954) (lf 5704933397) (lf 5704933397)) (node (lf 132507057823917) (lf 87970325725196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 18144022421519) (lf 3293521) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515671) (lf 131953073193006) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 9127780360) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419363561) (lf 738671708118220820) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1105927) (lf 2072701) (lf 130852890460196) (lf 1105927)) (node (lf 125905424130181) (lf 15302418532) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575611) (lf 8486276978811053899804) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652128) (lf 990890335318802468) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 1220629) (lf 70926620958785) (lf 1153042459476590672) (lf 1220629)) (node (lf 128654538801314) (lf 1135014320159031342) (lf 128654538801314) (lf 128654538801314)) (node (lf 876611) (lf 8265096200508301541416) (lf 876611) (lf 876611)) (node (lf 7584161833) (lf 8559919828922833928200) (lf 7584161833) (lf 7584161833))) (node (node (lf 85232590957988797898440714) (lf 3211553) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 62126769446953) (lf 98966515908636) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 9371954901322555981888) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438324271) (lf 891789697402585100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122606218076311) (lf 3342687) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120639541) (lf 136353669906516) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 12013633548) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2007267) (lf 1153002877057892372) (lf 2007267) (lf 2007267)))) (node (node (node (lf 7305658333200028598407) (lf 141304224719085) (lf 999895880608383024) (lf 7305658333200028598407)) (node (lf 15503532199) (lf 1135014318682636312) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664705568816) (lf 8855446047466539712540) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13134604255219359170596) (lf 974928) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 117108525703317) (lf 141304224686273) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417357) (lf 1080971125838446656) (lf 1417357) (lf 1417357)) (node (lf 15906480269) (lf 9372062974519473537064) (lf 15906480269) (lf 15906480269)) (node (lf 1117024664621465768) (lf 96766150443016) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 51129237069845) (lf 3391797) (lf 51129237069845) (lf 51129237069845)) (node (lf 132504104607913) (lf 105563719991326) (lf 132504104607913) (lf 132504104607913)) (node (lf 712729) (lf 9298239993616737894484) (lf 712729) (lf 712729)) (node (lf 140203773452463) (lf 8559982882616152113166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 35736342749209) (lf 3162479) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 806241099852414990) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8121131093) (lf 122056126218266) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 548883) (lf 974951) (lf 8117360113933724549152) (lf 548883)) (node (lf 1008911880453079192) (lf 3219847) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12550774941) (lf 7822284261949826400280) (lf 12550774941) (lf 12550774941)) (node (lf 53332690051153) (lf 1112485875318915098) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 94568470126724) (lf 141304358887615) (lf 15972810832) (lf 94568470126724)) (node (lf 89464347826474012186542088) (lf 864783491727163403) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 581699) (lf 9298113863140357341214) (lf 581699) (lf 581699)) (node (lf 131407277777095) (lf 17181892736) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7895918115861830975622) (lf 3178765) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11142328850567662002214) (lf 1135030264486920288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513271053890756686) (lf 9372026947921477763116) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68726792478765) (lf 5682263784414951669772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805813389) (lf 3547567) (lf 10805813389) (lf 10805813389)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586587) (lf 9372081023002843512934) (lf 6107586587) (lf 6107586587)) (node (lf 62129722695729) (lf 5903651739295679725588) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1409359877) (lf 8389615675) (lf 8707854082677108604960) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 13087522846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135012671697289372) (lf 9371657643955939688476) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6510223393) (lf 1112497970349654048) (lf 6510223393) (lf 6510223393))) (node (node (lf 1204243) (lf 70927023808577) (lf 140753461313646) (lf 1204243)) (node (lf 128105521225897) (lf 878300894926897196) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436399625) (lf 9297969753449839362088) (lf 5436399625) (lf 5436399625)) (node (lf 62129454243881) (lf 1112511168515915868) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 101715631349897) (lf 3293461) (lf 101715631349897) (lf 101715631349897)) (node (lf 131404458745999) (lf 1144050657881211000) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785941) (lf 8855473085556978401338) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298240007368016167116) (lf 90169349013516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52228882915343) (lf 3342675) (lf 52228882915343) (lf 52228882915343)) (node (lf 1466519) (lf 131953878499386) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 990890333439754248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 132507057856689) (lf 9932767252) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617368583) (lf 70926889492573) (lf 1071946878650286116) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 16107724912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 8855220867485170778140) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 12013928496) (lf 15772459235) (lf 15772459235))) (node (node (lf 83417800140907063963435012) (lf 141304359002337) (lf 1062977062656868432) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 1026927929504596020) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 9298113868637915480104) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 81372987424776) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 120409073885339) (lf 3227941) (lf 120409073885339) (lf 120409073885339)) (node (lf 11216124835161333678124) (lf 117658213859356) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 9372062987713613070400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 110620845065368920025317422) (lf 1071933684510752780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 122606218043535) (lf 3457381) (lf 122606218043535) (lf 122606218043535)) (node (lf 8120639529) (lf 139652339056726) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 990890333708189708) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023635) (lf 8117288053041151606810) (lf 2023635) (lf 2023635)))) (node (node (node (lf 92919001325703) (lf 17249050861) (lf 8560280138883256778800) (lf 92919001325703)) (node (lf 15503581351) (lf 878300893853155356) (lf 15503581351) (lf 15503581351)) (node (lf 17248559295) (lf 8855473069064303984668) (lf 17248559295) (lf 17248559295)) (node (lf 134706081112293) (lf 14764925020) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 6641530511650192507012) (lf 141303419248833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318390243469) (lf 963886881576763476) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8855301941074556616748) (lf 6376005711) (lf 6376005711)) (node (lf 7315742819) (lf 9127460872) (lf 7315742819) (lf 7315742819))) (node (node (lf 51129505521677) (lf 3522869) (lf 51129505521677) (lf 51129505521677)) (node (lf 1080969475564880044) (lf 131951999451166) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510256153) (lf 9372081013107238862932) (lf 6510256153) (lf 6510256153)) (node (lf 9372026984762365821102) (lf 90169483231246) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 53330676293661) (lf 3309935) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414197357163462682) (lf 139654620758136) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 123710025162959) (lf 891811142040076302) (lf 123710025162959) (lf 123710025162959)) (node (lf 8389566517) (lf 140747824168986) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1204357) (lf 2023639) (lf 10738073632) (lf 1204357)) (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (node (lf 12953493661) (lf 8855392002071987912728) (lf 12953493661) (lf 12953493661)) (node (lf 8657838175) (lf 98416626106394) (lf 8657838175) (lf 8657838175))) (node (node (lf 918828892453707908) (lf 9445881521099734106334) (lf 129757136912476) (lf 918828892453707908)) (node (lf 92919941079177) (lf 954870334661230632) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 9371954882630858309662) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 999907980940656710) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214797335) (lf 3293453) (lf 2214797335) (lf 2214797335)) (node (lf 16040468655) (lf 1117018065000661092) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 9297996778346138517550) (lf 14698586323) (lf 14698586323)) (node (lf 13429734148749317144620) (lf 8117234002149041668108) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 121506572181645) (lf 3195211) (lf 121506572181645) (lf 121506572181645)) (node (lf 16443154581) (lf 125355869110316) (lf 16443154581) (lf 16443154581)) (node (lf 16846135515) (lf 9372081032898448162936) (lf 16846135515) (lf 16846135515)) (node (lf 70926084153425) (lf 9445426601454356086804) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 2483200005) (lf 16980599019) (lf 792723699739787300) (lf 2483200005)) (node (lf 88255274414894044227608580) (lf 13087653934) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592315) (lf 7822176177757792567324) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 1071955128343183392) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5570256915) (lf 70926889590897) (lf 1062958370958999622) (lf 5570256915)) (node (lf 8560118009301034123428) (lf 1080958476085649452) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 860241) (lf 8264979106917989695528) (lf 860241) (lf 860241)) (node (lf 66528037642341) (lf 1062971569863491678) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 828746454143238280) (lf 3195163) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737416622125) (lf 94568200896536) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 9298239979323086733370) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298226494919463764140) (lf 108861046964236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014166282395) (lf 3244381) (lf 105014166282395) (lf 105014166282395)) (node (lf 1368215) (lf 131954281152576) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 1062947927477813256) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1085498367919587504) (lf 129752305074196) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 10134560903) (lf 14020102025499227553884) (lf 11811815472) (lf 10134560903)) (node (lf 8412526040113757855876) (lf 878287699444989976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 8265006121918684200988) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 1112510066051481648) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83418980840616371454885892) (lf 141304358969537) (lf 9445732885811436437596) (lf 83418980840616371454885892)) (node (lf 59926403915789) (lf 1135014320561684532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 8486529186987256873000) (lf 1794255) (lf 1794255)) (node (lf 136905372803301) (lf 84671522357256) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 981886983952629915) (lf 3457321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751783085) (lf 131951865233436) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 8412724220483030745172) (lf 6510272597) (lf 6510272597)) (node (lf 140203907735787) (lf 9445723834631716569100) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 1112511163147206668) (lf 53332690034719) (lf 53332690034719)) (node (lf 2056371) (lf 738675006653104154) (lf 2056371) (lf 2056371)))) (node (node (node (lf 92368171745412) (lf 16980549853) (lf 8781695110963702595632) (lf 92368171745412)) (node (lf 26940786663461) (lf 1026927927893983260) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 9298239962830412316700) (lf 12953526449) (lf 12953526449)) (node (lf 1099008067021611234) (lf 16577708126) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7822230220957683957892) (lf 9482770506746634698944) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8265096202707324796972) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 88521223397517) (lf 3473719) (lf 88521223397517) (lf 88521223397517)) (node (lf 434227) (lf 94569274638376) (lf 434227) (lf 434227)) (node (lf 991329) (lf 9150666047623862812768) (lf 991329) (lf 991329)) (node (lf 62129856946281) (lf 9530114062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10625756967207516225564) (lf 3482023) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1532059) (lf 7084252369413516525592) (lf 1532059) (lf 1532059)) (node (lf 140202699612375) (lf 990890333842407438) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712114405) (lf 1062934181703188506) (lf 16712114405) (lf 16712114405)))))))
set_option maxRecDepth 524288 in
private def p41788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c05a5271a3de0f144138902a4df0fbc16a526d80860202935c35703fe0c240d380b4a177431486085032175431627c84f7218949a605d80d6a4cf18ac2db5265805a13a2931c11901f149862d3815ea4bf08a416a51fd8c8247f292ec89d0c19496e44a8776a4830124920525989421f9a92bc041013149563859250a4a7166c91b525185d64592927c221059949361108254a36705fc8d98098a49704d41e251b389b20572266c4cd099246ca924c01f02c1491e27382d4a46b01241109234a48b169c0b14921931a2482921c05d01614906175809e92a327d44a8523f942e26f291ec7af24771c2c3bb5239a442007405752378e1613a291ac2eb04a948ce2cd860ca45f166c44a922ea463166c917c63d0c1948b6199922b8e164592914c0c322b9489e38582d4a44b017405752238186169c0ae522189da066404c521f806a024290ec969135d486e26591f2a433207c40d8610a42f136426a9215903e206c303521389b60cac11282cea4230884018520f876a1f8c351520d855e0202905c19b0431482619480b0a40f0ffc0af520582d2475405d91b0928327d44a052038c6e3cba900c62923ff18dc81051fd912a1832433c86710e61f9a8fdc063095947e61449136a3ef136c26a87af0d2e1dc28fac2e9044209628f9d1e9012147c617a8370a3df11f424783c4a3db135c8f5c38b071200c28f4d0f70e41479e314863720653d6e3148f5aa26b00d41489134a3cb1a5c25651e392061da447e51e1866602c24b4c9cd12d1477e44a88f8a3bb47748ef861d0c52437a8efd1dd219e185486a51dd8c3e18d431590c6a3b713bc04f51d98576475e09a8080a25713ac89551d5810e00ec0b9808ea3a701fc03e83e7027947460e181c7078927ae01d809521ee1c7a307c9cd13d5182e30784df0c15473e27084e70c111d7e3b3875f09d147360878556a2f3206c22d91789147206c4514923906a2054456874d111524464918a151221472e1d783ab03c9472631f85d4934b26942695189924226344d8491594122452418c819106128968c48a24a38f285c4f3511b9032446a8bdd17b0721471637291b8a3871154471849287eb0e040a383f4a3830e041fa51bf875e0eac0ed51bd931e46ee5138a24a37320641f4882aa36f16540db814aa36b0eec24951b38176052a8d8c14b235f43ec48b51ad822646ae28e8558a353271450a89a6932b26544cb8a2292e328444b84983944e260a8d3c1711f31469636d91a29dbb05c476e51a384de1a928d0cfa51e3605a47cc519f8ce21f9a8cec0d31f79466e0f08390a2ef20641f49176a3332064371882aa32f20648bb5195900a1cac441519388a6124a8c8c81907d21ff4372882aa31f117c3ba518d8dc209724bbc7ad0d012436486897687230dfc1c8518b903620f444f5189944e282a485c90b130a0fca8c2d1850531257e4ff895ea30f264c507ca11141d46164af89ff142507864b78a0c83bb07741dd81e09e4705bc791518383fa460648c9035942e253a7aed0031eba05a481a49e193fe27828bfc8190ffe45f41d6882a9403206440183df1055243e4878a010f9145f632a86a4a2f726444b7ca1d12dd45e642488a293b7289c4ed51778ffa20aa4fec9ff13f93e5e0bb8f96a2eb20341d0517382e205a47d45171870e206c42487e687430e141d0516fa0ce215c830516d906e0fce1c083f2a2d720f445051698e0a45928b3c1950431459611082cea2c7041409f5161843e09ea49ac9f51269457e28e8540a2bb16840ae515b87aa0f3c6585159903e042c28e8556a2af20643ff8c28a27b20648ab4689903244f2341c81d04e6197435141438d061f3c344413b82860ebc09d515787d2200441751559a9e360c4668d869aa335446cc88b11b35454e0e09151818605728a7c8e508aa228a8a6c1912297011c04c514987c6081c0a0448d891a11ec1e25147860a13bc024809aa28b13b4023819f0131450e1f28830895b12742564c2d90320fa44184545903e1d7c27485230bfe211c2ab83bb114514f629e87d10a890b163e687dd0a750b0616083ad058930a61f4882e984f309c6108c290abe30b28a0c0f50a8144fe1f58830a27b0fac4174c279836309c2b18c1c983715a42ba8c1aa27709dc32a86a2a2731ffc4145137807a0b6489ac09122670d5448c8a1712c944c605780b100fe01f4089845d07ce43ca897c31f0ee944b648e89c193ea2702895c70509d144a637f84e8a24f0bcc39d5125826203da4acc9cd12b1448e2d187e6a2430fec0df815aa23f0c44053511d8b4e13a287ac03d21ea02460438090a2371ff441640a78112029a88cc31d0161445e0138021222b0ae403f511380fe01f4888c3e7057d443e50e8a02933328544cc510d8f0a1c7a4bcc3a712da289c4bc510b855601fa884c02f004e1a5c2565107824207f2882c059014d440e159807e81d7118441e80eaa203245c87fca15124543f609783c4a1f7285449e50f9927e285c49250f793d6273448f50f58476246c4abca0912ad03ae40d85fd11ae228a071c0e301d600c2879c81d04de0f12878c5130169093e122824f006143be40d876f21db09dc35346c3a1da36443618ce6a1db1aac3588ce8a1d709bc35150e98d56194433650e787920dfc11a838e856f042c2ab42a5856e0a941e250e5879211ba871c6510d1d) (q (ReplayFast.packedGroup 6 0x16e29a8d0f901554d3e0318030a69b215c3cd8720a4df086c937534580924d129a5c0d90b0216e29a4c9bb0b714d1e96b807aa68b0bac04b534385ca025a9a0c051223d085e2488216a67f05f48a8533d85724cee0988082a6730ae41bc533788e226144c8533580ba4b92999c77b0c164cc6345854709494cbe2868069061202d2996c21f00614cae2c7814c945b262c516532982f200ec04a532789a216ea92ec17d24b94c9601082cea647169c50a5321912a23fa98fc12f22614bbe02592eea63b018c03f5315a1f6163c98a814aa63724ec51553198a6616e298bd0fb0b1e053c98ac01712f54c4e2c793118176053a987c8850ea5122e23c848aa61b00d4047530b826249b2984c70b260f142c982c6970ee94c0e2ca8a1ca603014405252ff85ba487a97ec12b02660f12965c329256f144c05952b380a2029a955c4e1059d49de286806923c149ce28680690169497606180f8a45f142c25552058122000405351fd862244128f2c1b71412476600680a4a36f00ac07b51b18dea0c443ac517380d226828a0c08322630a8c15a83c4a1cb143403480aea1c7014448b90ff014d4316031849d25d142ee1f7851324e5306e18e80b48ecf017489845458ece1512513c08b240927ae04389ea943b00ec8d84a1b8a264aaa50bc04323b1285628791fc9423143c92e4a09811646da503c16d22e5281640791409407160c60d4823902e438a348c8170d211a3e40b868e87e30e041f848139026208a446c8151119223e40a888e9117205444544a5892e12921fbc38107ed054604581508293022c0a4414f8116053a0a6c08b0299052e045814a81530224054438f86fe0e3a051c089014502ae04480aa814b022405249ff887e4392047c087011d024e0438092812b021c04a49f582fa4aca4e8c9d1217527be289927693af144495b49d189ea43124d0c50b23c9265e287922e9317265c4c5498d9422268249dca111275256e4c6895a928b26344a24939931a24e2496c98d125925fe50b897e8037285c00d4955942e25524a3c9d1128d27564ff89d6938b287450149b9943a286a4dbca1d13a9261650e898492c3289c4b0499f93ea267a081ca09020524265048908936b28244dc499d942a26724bdca1512f5241650a8904936728544f749a3942a27123e4ca070f91268650287c88a3726dc28d499f936a146a4cec9b30a35134e4d084d292ff267c269497d9346134a4bdc99d09a50e9e4bf83a6927725f41d3490792f60e9a081c93b0205006e483801a9213242400d4905920a006a882c50101124412491c44b1245468e40e91a2a34b20748d251cd8a4a47328b5c81b22d546661f49198a2ff1b548bf517d903a45f28a7c81b229d456e1eb915aa27f206489f5139903244e28a1c819228530a640c8c28a277207489d44b1893a12c2254c49d0951227e40d889e914f206c45348a190362282294c49f0a5120be40c882e905720644154829903220a2452c81b114903361c580cc905b206441646a5903a1a92876c81d21d91a9e40e86a68d43207435050e78ff2439a875c81d21d51a8e40e86a2895f127425744ab893a12aa32fc4a10cbd44262859108856f207c15b4555903e15522aec81f0ab9155e40f85568ab7207c2ad520f8a264b2a3ecc7d9241d46464739190a2d30bb48b451578dc6455a97dc0690a1a44624f9c7590bde27cc4e4c9f5139146c6043816d017646c404a52f98d3e09ea97bc02b0596058297ac06325e7011488552f185c24592977c3c502660e5c07b52ed85c20962975c50b09d1434e2cf90d2a5d3011490852e780c64b9609892e3808601f296ec131255a0ad415191d125ba0842499ca0912660362970c4d509be17424fbc321078927364e689f6a5bf221c3ac422d845a035a904c51324114b768e8847906c60f1403280ac8917122c96bc05f25ad4b6e276819925b30b9404e52d780c20f1296ac50f0b3618fc30452d389da066492b52d183064572042c2b90107020c00e8084a59f1c2c18f82cea59b049c3168200a21f0e9c3e4910f12f5097e15883c484af097c0108256a597019c19a80b0a59307341e250d38b3a1f9a85dd0bb09fa13fc86952c785760f124c0c3a7132e260249fca17127d497e175922ca06b1c3492f49bda06a26f2962c6f10dde195435352c3904a240a960c0450566097a95bc5a703a64ada48cca1712314afe2368bbca57b127c27452bb95d62bd445a8af0a57315dc2de52b782ba4ad601280aea56706f491452b1908e228a957c32f07894ab602e926ca557225c19b8776a5530ccc87852a7978a2ef445a8bc0a54b18cc2dd52a386661c2c1674559903e1562950c7e70e0e1284274493d927a036450a892ea53f1c3c3f3529d85d64a6e11082d293bf28444ef52998e160b424b5c98d12d5475e15791d69407280c3e4523d912a48f294bc047030a030c07f5295804e0962939c3330e1649ca4a5c9d11295474e08391d2a52705a4948c1ad251f188409381fca51b048c01b80d8a51748fc4d4522383a6488a4f3c9e7142e26a2498ca17126145260839148a5132474943c951040146b640f91aca50b048c06c5283941224ca940c05d00f949fe387927d8e1a1f9a93dc1fb24f324f450a894ca4ef0ccc91d51c98b36472293ac04100fd254e4c68952a357207c8d547078e121c1c3f3527385aa) (ReplayFast.packedGroup 6 0x54562428376aa27169c0e08608aa234b5c03f53698b1e4da2a87c2f32a1b1c14169550b8a664d4aa84c4ef2295541e8c48516aa0b04d4a81c39501ed540648f892b012253fe00080a4a9fb136c26c83ff29f70584a7cc02b05a553de01d8179011d133609081670176036449790ff21f61332a7ac07d00fe041c89854f3818653c61ff8160a8ab13bca2a54ef84aa096436f8a008e83229444f83ab0f9a20b239cc73909b61d02a76c76504ee1a8a8a7c5f9229e1f7415b54eb806247ac13883c4a9d3112c44554e780c62682a72c4ed03321742a71c90111fe1ff46145491807a199ca4854e18e164bc2a6fc83d11ae220aa6ec83b2381536e3fa85b510b95366034850d0161535e41a888aa2d7235422f876922d5535645894d3888611c2a68c7631149533e37f873ca99b20f445154cb83324d62a64c59b0a1e13a2a63c03d05be0242a62c001011d530e33390f4a983118445354bf909e1cf2a5ec18d013952ee29493c2a97325ec4f28720a96f257c4b9545ba8b64542a5ac4e70e7552ce2d085d0a9630c2488254af89ce1742a56c63d26d552ae023819f013d52a62d3818522a1529e01a94a582ee023aa51c5a102c14dae287936aa2a705f48a9549f8306527aa50c8750c8617542738736a93f070410a549d824a0362a4dc49106f552660d49363134d525e49689b0a92b06a4052495b92b627b2a49d189011d524638f90f70121523e01d8090a91b0d54054948ba1fe258aa44c49d0cb2195401884af095a14248e654878c7a1752a42c69b0789520e28484aca90343fca36547f804a0202a3ec5a703c551ee37f8776a76f1c2c9db547981820f12a3bc1a703f551d608c80fca73b13bc9ce547185ca51c2a39c9f703af075c0575471863a026c05884db28df009c167544d8b4a51324bec60f12f951b602c8501014951ae4c183f2a81b049ca0654698bda151c2555467862202a23b3c50d00c612b43b384aaa88b0104a22511f8a0e447aa32c4ed031a0262a31c3cf102520fe2ea85d1100e20fc3f354618176507a22dc84908b62282a2fc1a7260151762318378a8b711640b054598a22074c91254579372216aa2ac2ff0135514e0d381fca8a3147429f540b8366186ca05544fa6ea4ff449689c2a89b1c3c274544b8352141c0548757139a24aa266c0510999474e8e9807ca89306a4980540d80a25032a23c2e5013d5116172809aa87b01744fb91312879510e275873aa88307340e89131287f0f14a1ec1352559443637a910ca233017488c52c7854e4b1a9a4c58f283e186c87d9348a8770c749cc54398b3644aaa1bc50312f527de05789f7016124e649c89c2a86b0cd419b83c4a86714dc9e153a984424ea2957c32b255d50c62b281fca85f075c0ec83c493ef11744fb510b808a017488553758c364dd2a16c00d01b150ae0c480c302c150a606294278a9a14a2a12c77d0ddd0e9e4ea83a6a847091c018542193161f22a0fc1ad0b2a052a116c22d1209507634184b0a5930744964541b8b1e06a40a59419a4f207f29b0c58f03524d840a55417826a4b5aa0ac2250789504e013825aa50b14cc94254118aa214a2a07c57b03f9040624e8100a81b06cc310940ba7fa50260fe940792a224a2a02c04500f9500e09683c4a80301b41e253fd8a0a4ff2266c1a9099a02929ffc0bb01b14ff60d980a4a7f7016428093f9835205a49fbc0a52202023a976c22125d921ee275887b0a72175a9fac3dd02814476385911ca7e70b3c169826b27e3115c19c53ef8c3216da9f4c4ef27d14fb61678021013d4fae27783050092027a9f4c2f3013d4f9e27782ff013924d649a891ca7cb1a6c25753e385b202429f0c6ef0e561bb29efc171029d4f76114865ea75b200c9d653db836e28729ecc319059d4f5e28281b701514f5606180f727a7090c01853d181ee203c07c53cf8392144491253cd8a26483c8e89224a79701748f0c51323c14f2632185d4a78f089401853c58d1612c29e1c7030e021f9a9d9c4eb27654f0605d816d14114efe1148684a77b1ee49ddc8750e790376862802b016e09541c680dca773434c3f3870309d14ede19982d4a76b25fc4e353b38e761cfc43a87c2a76316ac2038160a75f141495953058dfe142c3d4930492234d044888074a74314149d053ad87be20b29d5c02b04b1040637f92ea81f7040400f80faa7530bb412c53a78e0a0b9c16753a58b521f9a95ec4eb0e6e21a643d886921a64af43f353a382da4d7a9d0c1b701494e7e2778041273b0bcc04d539b8a2648929ccc2e705721edc1ba5397a20244129cac05d0406071c0e19393a26201ea437c86f0fcd4e46275938f90ea1cda9c6c9251232024a9c5c91701294e264818901107a229a9c3c45b1092229a8cfc677233d4e1632a86a293c327841d35383815e01941e253818a3a155a9a0c50726814dfe4a084d2a6fb1bfc3d4873aa6f702dc0a75379863a45a29bbc58f029d4dd62c585b8a1fb04dc87e53738aa6045a9a9c58b26a54dc6490808ea6df0c248b44217892219041bb837b063644c409781c5042d47de44a91f6a6db1484066536b912a181a9b4c0bb02de052a9b3c3c526cb04340888030a6c743fc0525361928224a4052535f8176052a9aec77d04fa0de29adc80b0a854d6617293570042025a9abc2e5259d4d5634b84a8a23b143c88e53538c2a))) (q (ReplayFast.packedGroup 6 0x47547df804b014a06a47f980c325e20884b1cc4e500614c961729324ac6f409c84a8f4923aa3efcb0d904d00963e1c27d8e8b1d1e58d40278001280a475c047812d02ca05a47f9839b018616840b091512bf611641e25635a7fa029485381a70352166c7f9818922a106be02a81af014958ce30e90a6a2bb030c99f85a922ba58c69e8853b01f14a5600e9294ac5f24ac4e68758ac5b009c34184acac570114976562984664132b10d6212129589e4e7892d01495896166802b02c1588e8bc877aac43568477f82b92c3f12fc856561d8b1e06a40a6561b807a023c8ea816502ee05a47df909f1fe60ffc06194a2ac33058c01582ccac2f017415a82a323a202b2b0ad1330125584e492891929ed482e242920aac23065c9a1560f89da063492b560d8c8242d2051c1a903fe253c4a6893f21fe02a405184c9001a052ab05c0c703760572b04c2ef2c0f065c04b560580860b5c16c904d04420accb01c39b04a958061749164abff061c91155fd8326122421d55fb853e087c12a55f9818204b407e55f782e2052aafad12d012557ce155837aabe30c0c38295c6abdf19f433a87e693e702bc05881a7061227caaf6c511015d57aea8394f6abd314344d789a7139a268c2f785eb034e151c05a84b106121a2c3ad4205840a4392af3c68b110a1d6aaf2c6172bc713dc28b55e1891212143e155df89f213dc85454b589b252d2aeec3dd01ea04faaedc2650d23194434855d989f21e0c28b55d787fe0b42932c5ab08064992aeac67d0cea434aae9c2ed2535574637f84eb29924ac4274547194562232182c67909de0c149be5325863a4c9404d801d00424aac0585325863a135426d932528e1573e12c825704460e743f355cd89de0c1c04e55cb8b1e05ac0a555c993ce1c7aa34c58b134643fc30d93fd0366013ca3455c7844257161ff82d28e4f13ac27387270bad570e16e8090ab4f11b4ad355c189960b7c38f55bf8a3a56f60898556ab7719e439c53718b764dc44e155b98b4e15340658528aa47548c04a55b783924392adad1af011d56ce43b8738ab63548c04955538056031caa981e2a7cb01b49f2540180d65002a59c18d296556be8f28916ab5b041c30455ab8056008407e55a984420972ad3c639040156962029346ab473bfcad0c4c121294bae24e92eaab3f01a428684aaa6ab142c9aa559d82161562acdc9b7141949969328160a8270074a09559980a62412acbc1b726015656024959385d6026aac8c4ed03320272ac7c1a101f556362e28807110556062fe957b88c22292abacf771f0e199c7c2548389da068c04f40f38ab2520c2ab40e781e6039c018555d817600ecaae814eaab70e1c1c29580a58721c49615559833610da8f1c4c10b8312ec840404d90f20132165c10703c9013626c804d2b0a1704aba958f248201bc244959080df03d4aac404dab1e5614abd806f2aea139c244890311fa478c3d587af1036225c3b1955b009a434cab193dd059e0ba40a1404d8b8216742d084e3101e14e421d82e90596013409790fd25ae033413d807900610136026958d027d556e2e08435101e556aac8c2ef0875563e2cd957500de0f8c48187af026e137c2ce82b711fa1d8c2548d7aab1b138c082c109020a00c2ac5d2d7006155eeabd9589898239b2abdc7d32aea1674abd81311b5955f627d80a6aaf33a0c2618dac8ae31d94256406faaea16742d0859b09c6137c40c83eb2af2558cabe8195026204ac41782b70f5e56242e980f301ce00c4ac5857126aa01ba2b8c4e70666286c2b883870789562e27384df0d320cb43ba55898f5e139c26f88eb11a627bc3bb833103ca0852ac3c32d06620f12ac2c19b2b0721e42e955818336122443c8434aaff0a24670557daaf21674abdc19b10f215042e9557990e22004abbc19b0ba555d60cd9556a5d3138c9745573934e145aab8c6671e8d55be25f8f84a3cb43ec87f850523c955b625f9064aad7418c0db8f7aaad31eaca67510f84fe443aab3c67121a555960878030aac70e2411490d2aab7556c2b855618d3a12c26bdcd7b2abf421c2599092aabb250448e8094aab7139c26f881d10361deaaacc80f0741555e2448218aaab21c440585d2aaa7117422c9226aaa320d4a6b954f90ba55364dc8a28aa9713ec05440ab80b214040555549897e3eda609d091036e3dfa607cc1318221c6460754638fe2518aaa3c90d144527ee50789fa98ef1aec63b4d378d7634da367c98314311ad635a86cb0d9e339aaa2c4b9097e3a6aaa1c4e709be550640e881b0ee154fe27384d9013e0084169553d80d612b2782c04b01ed387606080f69af712e425f84c51e0935762598e649ab312cc70e4c278cce3902504c0bb14074f5c87c8a088ae3489c81a838921a515966138571140615ac2b28d62940735742bb8d7a8ae315f450185711ab13a9670191051d4954ee2999524aa731bd427c897aaa6f1e7428b55358e2625ea9b1c05126c6245aa99c18129f954c60d385470be154be16e87850e4154b605d95252a57160406c5529a3b2052aa93c04100f954960bc94f72a4744b42dc552180c612aaa8fc58b09ee25fa2ecc6130ba7174c26c85d8a8970c44a25551d82d20b74049551b923243fca7f808eaa330444083807ca22301f403f826b222151560209454aa2f221c2f752d983464b628f4d1e90129) (q (ReplayFast.packedGroup 6 0xe0ab18c10b0aa258c2b87d3d10a755c36406867ea4bb0c7caeb4383808604c492e438187060e049bb518fa31e1dc2b85c1bf08f20852b84c6550dae43aab83d2fd2a055c1609180d6ac07012cb0157038c5e145ab80c39b265a4bf478256ff8c6216e2b7ec12101ad48a60c49228a63f16840c785d6a24306048905141a28201f498f807ea283018402f90fd22815be60e096f8adf70b8c1fc831b05995be62d3818102b95bde38283f905a15bd6310854909fa17b2b79c70522d2115cae956f1808a0acc11096ef8cf20962b76c311226d5bae1f5882cadd30b74b73d64323125682b72c6372c355b8e1888a02adc300bc16756df8c6e145ab6ec50909d1490eb3b9242adb7057426f80aeadb34404acb56d781ca00c2b6ac10f0961510e3829442ada7162c2dd56d18b225b3e4878a1910b9496624f9258a8c3059ca3056cd82424ffe0b393fead97200441456c980ea003c11d56c78e161ec489756c5892e162c27e897aa2a7169c8a956c38e0a0b3ab60c50528d152ce27694b2ac4f06cc282861b0b16589ab5fc50501495af628e8554a86f162ca1b520980ba4822b4ec2d901291de6224883b07e628b444547738ef213843b941e1ad3a0784a3156bb8186056a996c49d00da4cb2b5cc67f09d6150ab5bc10b02795ad6452917908aa10daa70c31f29c15a8641a96a129a95ace41b885cad631fcc41b871910b55abe133874b10455ab638e885aad570f5c40956a982260792b53c98322d95a963f586cd10255a8e3fb8390ad43265442d569f8dca30b2b4ec7f1071d23ae47583e522355a6e0cd9686ad3346eca6b569788be2292b4ac8b12d2720d44465393838a072c9c9536389f64d8c986569190ba5a3e4dc8a0ca493141c924568da92e4f5ab45c63f04255a2628b89a9134e246487f9204abef163cafb91af01255a1e43c85d4ad0b20ec446568387b6203412683a0ad03200cb40567facfe052a49dc05500ae24eab40c3df105d59fe26480a4acfb220439e567b893a127cace5679949a00c28d9c1bd02fe46cc04c802509aa02bab3bc45d00fa01fca8c91d3026a09ac1e2567580fe5464963567390422f72b38c8010d1159be13b8338accb22640e5860cac6744fc6168082ac4f589c2f65605925a273aaf4c3e70789579e30e8516ab4305dc04940dd81ba4254ad08eff09664224a73961ea6db14cc7df5275835205a40548925123224fc047800502913a360228393055e0952744c6130c1903b6020960681bb4254ad08eff01da419c3be8e8d1d1242cc3df87c109f222a4b3380632bd23e1c18880dd213e4db44d489af134e24644b489cd21fe447c054805500ae58148538509095a1a2c36d875b0eae113437e888d145624ec1e895e724ea3d221e8c35507a20d5ab02c0ed20ce447c00084f9062202a448c95a11dfe1df40d993d7204e3fccb02809106aa3d2413e9274ac0b568477f82d72bce3d24020817f012d579ead08eff01da419ca7b96051f7d4db63be966481bb03b483395a11dfe57a47c3831100c613e43be966f204e4b4c7a4936d0a2e579c48b892f27c6413402282b3010204640988fbf0ae600eca4782d701b9579e07690672b423bfcaf48f870622018c27c877d21fe26cc05481a72bce58ca9b6d5a11dfe4b4c7a4864301da419caf48f8700c626a44d3891921fe4f8c0549205209a069c02282b3010256148629605240e04bc9b6566f81da419cad08eff2bd23e1c188806309f21df431b8517135e269c4e690ff0152069c0d990a72bcf142491895e7095959b61779482acd7068c9205669831a027ab33d649212959963148516a7c700f49f1566385ae48b2b30c5a129e1597e43f87e6a40f16840c79206acb7596c89b565d878a4abc1fc82ccacb70c24058565986125362b2bc62f2bd559562d18606aca70a1c1aa54f3830e53cab28c393056209528a5c185229553f60c594fd0139593e9a083112915588eb119226ab2f1414acb5253893a494aa45d48b06a959360d184ed2c970bbc04e47078fce1c1c25094c8ac8718c428b52cd92a64b329bdc3ef26f5441e0ba9106ac7b0f9c15e563b90ca1f9ab1ad6350a2d58de034850d022612aab1ac9a92c5f246449f808f000a507ab10c51d01f9586e09181fca3af01148eb55e9a9b2439422e81a7061201a428680ed20ce1df474584ad0ece09dc0198041008601147a48fbf209a57a4041827d226d57a6076906705b23a2c747811921fa409c0b98095123a25440fe8637212903b684a80ed09664bec84455a580d226bcaf489cd09a21d4a076c0ed2b454926b1780a681db42547c384fb2c423a2c747964b1e92590c4d489a7123243fc924909f29ee3efc021963d204e586c0bb904d0126023c16b8001000a029405393fd26c2069c18490a71fe658ec2d380c3004e45440b1825501da0e5cad25249a12a3e1c27d964b1e92590c4d390ff13522464b108e8b1d1e58d4b1b963d1f7e00ec04784b302ca05b48448ff300c616841ff924900fd590e84a877d0a2e425425f86352c8642b2b1ac9a721fe26a448c90952c963d2427d962105ae0244a47808300023efc0989635204d592e84a9621008201fc031964989664222b23c405059959162a384b0ac871eec85a564189b60b4ab1fd28b0b7558f6021813100f6013c05380a50612069c245837104220b5c0b28092ac77) (ReplayFast.packedGroup 6 0x4da485d9312b027069c87256db8a8e069cb8d417f803a007c0de817f2db5581e1809606b023207c40d860ab01f143425690e50d36071cc06c1c330174b1c87e8082b01306f49035807837a4b42c02c43b059210d2c01c61d17b5600624e850d29b243940e391d129d609dc8e684b0a41b011409b920c921709ac15f49079216241a931c0b724c549ee0d6927b28c15ffe0158f04affb1bd427f897aa177069c85d57fb84fa5f124b3c95112cd21c622a88a48e0f21944388706aff306b42ca85eeafef1a7c25857f581825972bb6c513066627bcbb680b4af9f13dcbe757f3885603ea928c4db24a15f7602497dcafc7022cbf154878b36521abf8c69709615fbe37a8720af77213cbdd57ed91362132bf5c049060206741cd80ff00560972bf4c08b2efd51d60fe80b728e95f9e4878a0aadeb162cb7a53b581164ed2be5c1352f954ed62ca93b52f5d5f96214825aafc7163ca9c57e1818e00c2befc3850712096abeec3012fb141d63189074ab270104ac957db8f22295aac9c4ed2b255f660ce8096afaf010c09680c101f15f563d29722ab1f21e431e85d28a9704d41ca958e82070abc14f83c480b702e402d811b0a96040abe9c5390fcd5f460c38160af9f1bd4bbe57cd820e0f12be5c3971e095f1611097c4af9300c406092aeaf8f04b4060811682b302c426e84e10a2200c416a80ad021a0562be2c2e92c0548b6174922caf874b249145485942e521425657b1808a0abcbd8532f834e4cbaad4c2e92b515f060e99206af7f0e6cac757958a1a5e5295ac51103a64ad40b1535f82ce4d7abdbc58f2f6d484e90982bcaf7b22543d789eea9731bd43c294b8a7db13b40d182ef27d95eee180839b033a10e2bdcc39b08655ede0b585b8acd313b4b344337866e076487857b588da189c0ff57b384425eca12fc2a104bd3a26b219315134d1d6637a89a913e257643ac88851d115ece1ff82e90599458634c9160af630e5c12a493d824251840b380bb12795ebe0d685950bd9255e045859526fe5182009c957002608eaa7ec2ef29f95eb606181871e095df6045977caea3169cba857ab87fe10dabd4c67b0fcd5e9e25591cd21895e960c785d2af470ffc0ef415988b205640ef57a180ba0104921d24324495cae236835aab935724af1542b89da5caa7ebc9b312c53e762d0942a9f2f017402291ea940f281c7cb817302f23f5a7cbca071f2e3e72a11c25328454eae00f93aaaf3f0e141c4825caf3b2f8c5f286b317cd075e03281d6af37163c0b885baaf33121421d579789b2139c39e49f780d243940e189f6af2b207440f806909615e4e0de815e8e4f13ac39c87270e7d5e4628e853aaf1f0c940e380acaf1b5e14041578ba9b20c9419095b70a1a01a4bc284ad0956020c40e82b70fca43f2956c1312559510e17e9442a077185c317903aaf135e14a6c832506424394286849d00ba010cb9e92ad23d604d4a1e974b2f0f20742585785a9b20c94872850d2412017415c82b5095a12ac3ec811321e51d9e24e805d23d61d9abc1c2fd2cf94ee627593b8af0305dc9ba573389aa5ccabbfc4f72efb16544bd577b8f6e56eabbcc51100ba51ca0a6c595035a0532bbbc705063a0b42bbac705063a575abb9c385070e10e2807c38b070e05827e9d00f02e23f4a86fc6250c76437abb8c7050e6d5dbe379897aaedb069c44285eeaed714440e980aeaed31684a7957678186061c025839b01fd5d962d593a4abc71894af157198e0a5c62bb1c02b02b55d8626c975f89ce1cfabaec9a92bc95d6e31284f72a0d56a6025839b2b514cb60df932d25dd5d6627588810bad5d5ea83808eaeab144405a57538726095aba8c0c302c55d3e26a84e10e7d5d363e687db0d094e0e8e89382ae97207c08983c4ae9310cc0a9843aae8f1c1416995d3277d5d16275888103364722ba1c9b3134d5d060b68148a5bf140c96f573f900a1a12b9ec12d25595cee4438bf2ae73041c09e57378736095a3a7c4cb0e9d58c60879630ad4322c4b50515d82fa4572a44c7d529114d860b59360a7ab012c9ea541b82d6506a98bc08b262d4c560459314ad6b462cb5a57358fe65ab2902c4fb240957de0b895f6aaa7554c0ee53db8b2a4f6aaaec16d2ab9528627594a0a9230b7ca48534982d64d228d8c785236107861e781e0ac3b05acb0e56658c825992b52c8bf2d49133601b84ccaa0b010ca82404d8c8601329b9c06b26e5267624c899c8a37126428d499f8932267ab78c2ed2de15bde17896f6ad5f1aacb5755f9808657e2afdc0452bf55a562219694ad0b1124b4255db8d62576aae3c2e92b8d55862859560ab0b190cac252d989da4b62a6ec44929b94c8e0e09322a62705bc98954ab89da52aab35c4ed2cd5574e38295d2a7bb1c349ee406f87ba01ba8d5c10b2355473640f91cca3331ffc8cc573389c21cf2b98d0f902a15cbe4438bf997ee2f144618bf8acfb13acb3e572d890a0deab95c5a125d55ca608381e2ae4f142424e9438ae4b16840c185d484130824968572388da0d5ab90c45106714c7e440931eae3f1e143ab571d89d62204382873cae37162c2f6571987fe53e40ad5717922e268c2f757158e9a17ba3a7c58b0c2e1d1c3a795e5235217bab89c0c3224212140be94f307fe0b8c27396bb05a610c416881bb004e00841ca94eaae03012cb8057118a56)))) (q (q (ReplayFast.packedGroup 6 0x5e2abc6c2b90106143487294752f1a041c2ab83eb0fa261a2c33c0b109aa619acaac887114a19346c1591981224624aec588f8c6e5762bc5c2b901061e0cc8c988f0dd5597e31b965eaccf6554bc5943b2ccd655e2429884b26b0174bc790fd064264d2caad43b1f7e42548138f4902e6475448e8951024618dc0fe81a709664394844595389664072ca8d94f1e3600fc79b594f807a00ec7d6578da1ca5ce4bc6594d93ce61dabecc2fb2fb1652e28881d6b293144488c59478faa1a12ca2c31d274d5cfe25084d709ca1cf4b9f873ab2870114c6c5941927e271c2f753b58a924ed28e9c02123a564fe02e8325015a114c1bc593d8e7a1ce438086849fa705dc7e9574988765d240d2593b8572621618e9884b273070cc00593785ae4aaac9ac05d015a081c1bc573d8922190c10c543fae7a50fac99d1750865636e17e98dab17b0bf43dc98bcae8302ecba059318d0a203440595aaa557446418e92aab1b71ee4c6d592f825a01f2c96c88130cd64ae24387bcb25317ec2ab592580ba02b417397772d861164c92592785be1bd43bf89eab24b0084a7a565faa0e4752436c86d2cbd62be40c881d0f961f54c5750df8c62437ac91c633218d64860b9991f82ee3f1ac8ec2e3059d646ea838090b23301740568379020e0f8c09e59178a6e031407c4edd9dba05dc0b48ee0a65b06549965915a8fa0582c89c0b72df10a76154829d0789591e18d9646a3b306a48ec95cab223009cb7d5037aa6640dc39d490584362412a21c19b090a0bf4440843b28865a0cb96590f877e0eb409e590d9ac622fc6b0590b81960582b12c3ff2c4964261ff8162b20f069c903527d8b42066c1ff955902c221b443f802b019649f416950378e0a40da055c1a7015564160b891e4b2070e34ad5590185fa1c9ac7fc2e70e7963f615c87b705fa5cb2c7dc1ad1ed963e617e95b2b1ef139c2eb58f586d60d9416758f386de0862c78c22505a963be37e897aa06f0ffc39e887d2e8d05f6061817d01ed3f6681b81711fb163b618d96f6b1d7169ca7958e9825a4d1aa5ad4b50b52467ac69d0ff31a5639e44084eb0e7d63963eb853a9dcb1edc38297829dbb3b7477258e38e0a03ec20a82d30056638aa8bc5070b2a06dca8b58e3804203e2c70c8ff22e210da393c8810e4d505e021807f282e020ac6fc4550eed0c9e43288fe86470c8c193583f871660fac6ec81d10321bbac6dc48706f563661c2838904a9635e24398b6b1ab0c6c2398370a25f1c2c89758d3861202a2193c327078963463d8831f06e959860c79660b19f0b8cc6158cda23620b440085d6b0570e14c1558cb863e489ac64c89524770c7c91d58c7a59e009c87858c58f7662fac61d4f309ce575a8c0d181011d630618e9272a2c3019c8b058bf890e0dcac5ec48706ed4a9e44292a7116e22f45ee58bb89226212c5cc4910f764ce2c5bc2ad0f760dea8f8c48523e1625e17198969c5738a471583c4b16b14144bd58b390ae5fbac58c2e3259d62be34386ecb15b064cb80947985520a74a3c58ab938216f2c54c0870b2a4dfc9e058a7855a6296022931cb147018c25758a1882a0b4ac4fc69527b9627615697c4ac570aacb1540ab861202aa6decdbd1b760f12c4dd4010aa612c2c4cc29d312f0c641b8558d81f65634109589590361dcac49c2e31a215c4ea7984e32e2562461ca83c4b11f0c243459814b1070e6cc41588d8056008407f588b86320c6cc44d0fd0109621e26885b6b10b0b8c1b85883affe580ac40c2e105a561fe1cb9400b0fb19848fa57ef8f025fba996c5a12c164cb299fc2f52e6d4cb60ca804b0b424cfc061932cb0df1214c3758719032206c48052619d1a61c20e0c1c103020ffc930587b8432041c10a586d909e221447f586b8f76142c34b986d2a7a61ac15258798dea1e0c39058778dea1e0c38f586d8f7661b2c3ad76502c561ce2a983c4a2cf04c48b35871a1fa4d1ac37c2f506f561b6285869713421bbca9e806d104e0f14c35c327112e1dcac34c6f10dde195434356c78a161a5cb63547580d212aa952c8572549205ec1d81ad28e9205640a88170ea5619e2d0818f0ba95eb61cd97aca53f0b5481a929eb0cb05b404758638dc21efac30c169292558868e696210aad617ebe385550a3a064cbeb538b82da608c9c5580180ba483402293cf093a5e547cb9800b0bb0684beb54318abe50c2c2dc16903f95b4e30d96d2b0b3136cae357a590f25e92c2bc309226d615602e9102b0a701a424e920d1f2e4f32c28c63f2465613e02e920d2799488e0c49222ab1f0684ac755838342560ac26c88511f9612e2448181042561260ca85d2b08f05e442b91e8b08b16444bd55b582d256d4c1d584388da0802c20c4a1044600c2c1fc38501f95c8e3cd97228b271bf42c9897ab07b16840b1583b82d2507a2eec6f50f06021c048891f122e24644e6953913521d4c2ee8516b0731d142f55535aa6a16eac1bc8050d0d60d6512888aa26744ccae1581589f26052c19c5990b2e5b3ac18c68b0ead60be8c493e2b05b06f4c0d582b87b20f12c14c6db0f7d609e1c38389244d440e0229102b04b550c90c56078092581a8d9c39501f505fe0bf91b2b047140cbbe5821824a05bc06c581f818a14eac0ec63f0b362842c0dd5c707fe60660c084e702bd605e3b4876f0dd1605637a8756a177) (q (ReplayFast.packedGroup 6 0x3b72bc2d89d2f0a3f72911d2dd24464202947c951251d488e91181531ded53d64a681fca883005ca0f44038186100cbe85223a4463d0299fc1a100d25e54156933f05ea0e6ca7a86730a6e21b421d847f28816216bd6976722b2567ac34c86728e9488e60d9223211e049ca53817730d1488e9119788a8eb240c47f882711320f12911c035310a488c7f58169011e24744a880690a1a5e54a3a84ad0aa6153434d86953176049cc6787bb213218e4c0981fcb19f06845af58bb8efa1e047369099064f123431e92c30fce224c1935885806a5e147f58169011e245c37a90911fd643ecc118017283e3faa767c4bf1d9d4e069c085d68cb7196c35158698c5a24744a881fd30c3069cc60585fa19e186c86a565f897e3bf260dcc1b0f0613e40a9985f1d96597c76b585f8982306abc6c1751e85306e0a98ef718365e26262909298374b7484081531dee306c7a05785863a5dde1718be89837054cbbb8069183664847db9045211e048416f813b0a7a14cc88c8c0121225dac0d24c1b806a054c7db812102e6475448d891d2506254409d97791fd602ec06c80690a1a15cc0fe81a718355de60c78b3aaeef054c77b8f4123c60bd41568fb7024205cc8ea831d123a631493989512132069c31c81fc87330e6433d8256aacf19dcab35775863a633abadc1691fd95896bb48fdca9eb012c17a82ad073653d2b0bc4df0bad53d607f802b2c0546de8db9602a8e7011cbec537f8b2a4dfc0a6545d9df25f8c76f437b854a12341bd545383a602d2a20c51128e550fe31895eaa87b0bd4c6b543b89d664b2a12c31d05c60ffc16653c7835a51842ca9940a787074cc8453b58a2250e21b0c62506c14e5677384b720894e2e31d878d0a2d4b760a992ab897648262598ef6a3a70bf4bba510b81865f4274bc58f02d64a925f6c61328a50a4e1eb829297d316840c7962497c714cc5a0432189763bda0a9d10b02a505669e198e682a748240a98e9302a62f8c19081532f2a39a47388e4502b212d4743415985724ab470793cf1cfe5e54734849700ba0c74a1d80ad1d1e06f40ac8e1a8643054c71a832117c74c946e8432182a60c84ca48e7e8643054c73897951cd2391440d87d50f9620741908e870d0a1a343c48be317da2fa4333888701ba1ee474b4321807a0ae419089a91232024416f943b1d1d0c8640c881d284a578a0a9c32102a6482497d908a92b7256c38f4945928a518288cc17926520c96896950a864348240a984b3212d054e0a9832125f63992190c4b31cd9075e0de80af09be058a0acc03f0dea0b7c9c54153a64a054c192815903ae5e248428153064a0564bc483211e7d313e17397768643054c19281590642054c1929789203a410c7f4803d0c4242041b0c595035a05a404385032b6a023c00b89171232268cbbf89a90bde1d14af1432583ae010cbc4805d2f1e4ab496e9131272a617a0ebc51103ae5de41d5943c8643054c02e80c300860c8405880ad09ba4f1ca20415982a6017418e80ad00860564112944122321444270836108b20b4417384b309fe424484a86f506492ae6c3095e286c3017419080ad008653d2192c497203e3fac31093b48643010c02e8321064a50fcc97913082a7054c1b09209063a585c04198bb324a1ef4c9a49cf8cd21994b674153a64a054a4a2d7af128a273a0e8c63b0a2d054e0a982d700ba0c7405691d32555054e97d81532f0a0d840e88f1b1e8e3d2418e805d016214447a287891e5e578c4d4893f28c23c9402e80b109c20b9caeb41d182a613e41b0805d063a02c428881d10f1212d47da901d2eb642120e8c05d015a069c05885111f7a409455c90a502e647543be8625260624747f8895103a207340ff913128b9054e97d8f41203e3edc1b09785212a420418e805d0162144484880ad02e6069c849868d24124c0c7f582e72eee65140a98683189d4ef627084d527795d6ebad91d4af0b0d84c34992705ae1bd4bc684f932560b7cc428f1b1e5e0ad4bc29119063a5de479f84e11e8a125caeb89571e4964ae25a92fb2085621616b871124120c74c42992b06e9649e7a382df209561a697d83612f1a65243c184f9157261a4c3b8667096a410ac34c78313da183c49089af30d2578cc8cc4b5203961a67dd8f4523aa408a55ccf471f7a409485291d50c4a541a55bcab704662ae2c33c667324d5e368498f41203e41147db866702e6649a1b0d32506c1599e085855a9a1f5e2c7a0436186c20ae4cab436180ba0ae41b082d7063a4aacc4280ad004211fcb9c807a86c3599c687978d329201743dd8f4d1e823cbc31b8f450c9a221c2598f3f0a1a53641b084acaf1b5e34bbc847f32755e3615c993f1e823cbc31b878324123d14c9d848732aa3d32bc5c4b31e7d343eb3399511a1e41147db805d0dea0b7c80f8173012a247c88c85112122245c043850d21025b14847891d138243ec4e6978b0efa1eec8f4884f2132407c848864d28c24b7c7f5830930cd5e2ec9d847f090e42643c09779203e424431094612a163fac847818f0c9a31ba687d66732a2343c7d68fa50c6e0b7cc8c4d0fa22e64dcb3387832f161eecca484f90c9a597c68754d1923226a4b6f4d0f80ba654c81590230a1a536425688870c460d86192836129a2343abc5c7112f16654cca4978caf171e0c37a817323aa27ac48f8661139a) (ReplayFast.packedGroup 6 0xc449138de49ab336fc6ac8dc5096637da6e2c4bf09823aea6dfc4d31b723564701879d1bd2381427c94d109a60cec0f68d5927c60ba46f64d5983ee0c246dc84d307120e1c1888dbf0f3a0b749138e3f1b8a0244a8e8001001235647144dc589f653426dfc389070e489c76341f79b7228d4269833b03da0b5c6e28de31c7a380c27d81f70f221e8c7638ec51b7e249448c93e305d2394a6dfce031d4a4acca738dbe9b8f26a44d3891921fe48126e2ce310c6e371c269833b03da0b5c3ce8dc503ee145caec84f51c0a37dc75f896512324754ad0951d1bce633c6ff4ebf867607b416b835505d237b48fc82871d773804a738da29b8f134c19d81ed05ae1e746e281f7135226bc48c896927c647541aa8ded2ff6379a0fbc4fb03ee4814054891f123225a44d4835703e6145a0fbc925125643fc48c8969134e024c1ab81f70a2d3716269879d146a371c6e184fb1b8a02a487f89a72dbd37166e181a91b893ad618184329c8f01e403b80309c4f4874bea4e23896a3a0a70ac7a323f1374e51a8dce9b7b0b5c6db4db985e236de1c483872a1930261818679258128d651a84d30676302460cc2ef03d93026020805d23da0bbc04d4a3585de134c19d81ed146a0ea41da84d30676306415e8389076e0e2c7188e8b1c8236b416d8287152612dc73280690062011c09c8e0d0242302262fc2eb03d930660248301070e2ffe04d84db253907c60b396e483db0ed41d98389070e0b34169870b067107a60f681f103d2317a0f6cc1903da2ffa6d2cdc1050e395251ac389070e543a269ce57325e38c4ca28df109f6134c51a81a902d23694c9382d73276390416b8389070e00f4047891731a60b326d3c9a92a36269a6d2c4d3146a05a4049992709f606a448b90ff014a013c049891d12a218dc25f81fd0232374c74180430572020251ac4b31469356627d8089070e0e2ca3e81650126245c48e891921fe27044d480a527fa069c75f81631c8e388a51acd59146a356426984fb01120e1ca3e81651c2a245c48e891921fe25444e089a91b4e389c6d98db9009e004475a81a71b7a36dc7ce96e51b4936f627d83b507660ea41db86312c8657643ca8dc1134236f275ac38707163afc0b18db71c8f162431895352c8536e61c3838b1b71389e27d8387071601449b192b327fa069c18484c31d7e058c71184e70b4e18c4b218e9f1d7657643be93071d81369e6df805126c64ff40d38da69c2b05948ea930d030e36926acc4d31ab2245c70a947d02ca023c0498033007a0b5c9a7993b1c8d385671394c7328238526acc4fb21fe356475a924501493ad675a9245834e491275ac4d31d6a491670c8ebf870e0e2cc1e4eb580020ecc1db838703b651f47ce8165011e24744a88dd3adca38326d3c3870716389c9228ebe9ab3357474584d309f639d495a8e0d287e1e543c18e8329ce3a42269c4d31b9e369c6e98041269e356402c8e649ab313ec87f80a5034e35641c3838b02c61364a224dd39b4e13ec6e98eb500a236b275ad0ff07120e1c1c580a5014e069c184924702c5374e2698a349b4f369c6e784d3129a374c75a947d14693ad673a8a35030a38343188eb5220e36b26e9cdcf09a635640c5947c9ab301049a78d589b4f373c26998d7128228d62608da6928313b4a2247138966374a269c4fb035265542698dd702d6163c6ee8631129a26ec0fe857b0b71134e1d983b7028a076c0d484fb01123a2c51a8167017639d4318858f26c2572c008894121f626b426989bb0e26590a708c041269d28d674581a909f60e241c5983f008228dc51a8031009e029449290ff134e655cbec8e10b2af48fc27d80890c6205ac2c7964312fe1c4e38985bab07f60fc70899571b4960fe0d484fb008e13046db863102d6163c6ee894d137607f42dc81190a5660facabc4fb03524c0487f89a7124a48fc02880890c6205ac2c793612c8616ec00b871312fd655696c8dceb293269caec58cb87120e1cc655945b286395ac95c1a13255377687f90fb23b137160d383870716370c6e281b302c6169c6ee547d87660edc1c3838b02b651f480758cf870e3e7470c5481a902245a75ac3870716069c0d481b31c32491473e4db9a7fa0294c678db89c470e1c1c58e23248a3ad2ca1c389070e0b9ca86594185c264eac9fc309244d64ee1559942b25f64bc72b59379b5a64d625b8e64b25f054cc93592d909e16eac95c8812ee5649e2608dacb24b13ac08059218fca0edc2ab959ea69f0e241c5849d269d635e0c69884a56b12741c4838b00864d3a8bdc5a7256927fe1e4917b13fd633e0d39244b187063cc4258bb8fee5acac42c5a1201d5f4607c83dd01fd4ee617e82ad0cf25dec2168256a67f19dc9dc4c1ba5ba306c99f578585be531ca2ed0f730ed4cfe0a99223a3c63bd260dcc1b2446054c76ec4c12cbd3a260b58e889837306c9118edd267e054c765533f8982488a005c00b002254e276ec1532f0a130499f988f1352269c48c95ff1dba0024a2e533f8982054cc4789a91232531c6d6933f1dcd0c9e3dd85530a9a1a5434d8326af0b021c0a984c1311e26a44d389192f0a5f4476ec153063a3b72bc2d88f13522464a6389a7010e054cbc280092a723bec7738595310a3b7abc2d88f13522464a63808f02d25e12be8c0092a723bec2c58ef89dbb024404782d73186))) (q (ReplayFast.packedGroup 6 0x66ae41d888ab353409c333900cb34f1b748d159a58e8643b2cd1d1cd0062129c08a855ab3431b24ccfc233209554260ce9508b33b0ee41d582bcb3370bcca5552538a12494acccc1bd24494a3e947891cae034484b805949aa72652287cd3c121f2565accbc1a72dc966560d39908b3271984ca6d94d2bb166460d9961ab31f1c34436598d82464ffa0b1c02b02c5662e290851f02c156be89281712b5d47060139179244d2656463846f132a5ac2430c83710b61b3c8e0485f90be1f1c43054ed8db253b2cc4c38507b60f12cc3c44722d9466e3f8919b28c566162379187a30e518acc1d3fd292e578a2dbc52b0b6d63e60318080b1ab0a1cc32c291209550660d694189a2f221468b53c989d64f228b0c03b30c90a861509160b18f0cccc63589985c663520d8c2e13131016e0d8805a927b00dc49e571985e25c6281dc631207527debca89f6a363141c8d842238cea088aae5c3e52b95370e0cb8dc2a8b7030ca2d524588924912be4c4ef2f910e661588398a853168ca1458818f7263e2c12c221310160760e5981cafbf143cc1257c780be5f1a92ec70b24b95dee17c977aad4b0f5cb524e3983ee38e24f9c50313e508b601f822ca667143c999570183265c02ad2c5032b49573ebef95ce907f139c41f59818ec6181ac6bc92512324f8ab1ec12131ad50b648d8915250650b403a496392c60d52960d2c12c7965fe31695b0a98b030ca2d8d56a63318a498c5469a8d2589c48b94c4b2fb06f487253438322011c9a1597b86124c22cbcd101294d65de282808921fe25ec00893fca8335184312816702425062c0ac783302952160319484ae3f1bd4281971eaffb125cbfe575182e2141c0d49315122e5294000800526c107560ea84052ea165d619981d328a14a160ba9284b07b018c881533f935260f44d347018ce24cfa34ec2f30e7d088e111869d0e0165ce2768199248125f637a897d221965c616d823aaa5f1bd4a97596f8f1665b618891f8ae571e84b9554678a0e519a92ec2e324b94a6e174929ab2d70e141ed91d0b2cf04c4cb35969a2323ef2cb3c1930421659601e8090b2c7108ccb0c40d05a5657e0bc9614b2bb3ec42999060aad755ac7f057e5afca0962cadc76908be2282cacd5711e6d655600f802500fd651622e82cab283009c010807eb2774e5c9f14d55b26e03726a9cf430a663c6a6a8cbf91a2f35546a88d171aa5355645988bb115a355268bc8cd116e345a6a9c8b31156354a68bc8c31b39345667b8d151162345ac9bc2df05ba40f2c97c0dd1e7a0b6c79b548ba916029a485c36512156396021915cac371884b0d58d782ea502aabdc1b726d243e4a364325a9ee05e4192476d8c4e221c5ba957b17c1196e3b682770cb5513ebc08177289e270c00089212949100e2d58402b1a700ec9d191af30c9633e0d681f124f25182c64c173230647529e4c875279126b60d986170b1616e44dd89c3138243fc4a989ad015207fc1a395e4b10b143c3bd8775112a1f12b6ec5a7093a5b72c21c307290560fe4d39642b07b24fc87f91d8b04f1c143868680ac97065cb2557fb8c6a145abecc1d30c195f5628798c8af97190499057c9860e5d5643b9568a61b05c498656df8f2213e428b56bf8cc20bc439c56b7806a0252a28c05d2ea91976139865d0d494c9e0d4946c8e47024c48f891d0c1e2704993872292eb0884be44947900251420bdc39102f6251c4ba55cb91e61b7c41555358d9a518aa8dc2730061543e46181e0a96f083c1f196b6852f0e3ca5b8296aa1b1b7c89c5211ae661dda6abc53d01865f2c6c38d57058a011496b921101ea04b41e28103043e096c018880b24b1484629e80c31b0e355c16293d124b248426c3c7cb31c9355e3f287d30a7522e6a8688b91a9622ec6c348b9917223446ab550d919a232c4598d4ea9a3012c1cd825c8213041c08480aea88b47745ea8bdd0ac62f1a9b5c8ab17851c06380865ea5830efc1d6813ea35b166c9b591ad132d491e058845d015d491641d83f2a43b011412c83db02064b5cbf0514d89d621d4ab449f78a1a27da892c171011d3b1e31998429d8b149408780cc9d830144b5f4b85900220b25c0cb8b170a0d1c5c04ebf83ee39b26f1c1f71be212fc7418ec11b5a3afc4928919261a05946f14ebf897e3a0c7608dad09f63afc9594ec1b14e357275fc30907120e1c17082cc9d7738fc38881f70fbe1f4c1c38385090a378c17a819b110610ca752c0690a1a12b2729c93f029538fe6dc8e8a9c7b065c9f54e318fa61f941c2838b0a7603fa714c4fb2565388e02191249c0b143c92d4e0385f20ab433c82569bff13bc8a64ded832e57326f4c1833109379e37f84eb2991378e1c38385090a0bd42184dc3870e0e1417d8dc29ba7523c0498e0902ca44926e2c3872ba5370e24284309b7f0c24c134d59850e615a269c4c31bc1075e1c3838b03ad07de6dc8e8b1ba6134c0fb8389070a0b746ac8dc31c823e5c022849d1cca371448f860f1c460acc12d866130ee36fa6e2c1f71b8635642698e411f2e138c7188dd305ba024ca8e8165201e38626e1c4d31ba60b743ce81f7326e127403494d90a1a12b48f583090d1600cc048891f139a60546dfca351d2135660fb8a351ba6134c71893e3123226a4c478e90946b0e241c393b683ef28d42698389070e07dc1848d591b86) (q (ReplayFast.packedGroup 6 0x5d2c30381de8bc7108420e82691b223b0cbaf85e316aa60aa2f1c81f0bc6377c75b81711c493b0e1c284210812107c20e82691b222e345c7873911ee193a5e8c3dd01ea04f25ddc50531512ee6159929522052e3ebb0820f040e11d487e848902be5d7c5c34b8d84d23644210841d2ec2107c20493f5041e081c23a848902be5d7cc158b879032207c2f18e251d862eec5dc4b8389262d5622896f684d3108420e82690e7210241b3823e8fbb5d6c81047d1b23e3e9a363cf5d1fe205ac0b88f3484d309a4210841d2a225d3c39c841f08120f743e899af17a23d7c39386c701e203941cd8b553386019e03387dc96ab1ce41dc99d90e222f547768b4b171e2e1c5c68b8917062d9c3f788c1088e051c43046c78e4e573439c83b933b25d8409c82070912057c3638b5517ab2f54c104b559dc2400c8028fe505222e3c5c688c117111b1e5dc8bbb1e422d2c5aa8b5916c62d6c36385af21c13d7eaee8bd184d210745e8806f043e011412c4bd18842107439c87d1335e107cae683dd07726764204872733b61eac37f84930e7e081c09884d902be2f42790cf5f02e205bc7904bd197a22ee45dd99d517aa3d7e7af816d1fa12eeecef8bbb028e2d644608b6297772eec4608bb4b3bf2dd44608b7a97732d845dc814716f12f467fb8fed17aa2f445ac88c116c1676e210841d07ba0ee413487d133b60f04ceec385282e04f23eec3b907821f72cedd5e10e71544626b84e50e7d1f76a7580b08fa30f741dc826907820e143e89511083a1084ba787dd00da1a6c25659c5a9d60b423eec421083a1ce420f974f07ba0ee43da8493040e09a43e899b900de1c9c3d499d933b603949d686ed04e609e4b3c91dd2ebe228442387dd3389676e1ee813eaebf5d3c5b9975f0c191f4620495d30fa124d60bc94f7126a03823e8c421083a0f741dc87390f6a124c10380f10f52107ccec826900de0e8439387d10f9a200c45086ed0d365674a22c60b288909a620e826b04d2102416659d9841e23dc24943f5888e0fd253fca7f0061675e02e80aca9d31d34a7459d596b215d45aa5079847e41e2ce9c7ef0fea320ace8c6cd2d55673e01582d4b39b186c30b9014b3972d645a485e516c9585e8108625211d479e5129684986f1354b0b4bff8c3a479a5ebc04917fd2f560b28c3717a12dce26a84d90c19178e5ea85e316fa17845b945e38bc617945eb59c9840e114c0ef59c788a209d4c1559c5ab3a1822ce1c2071b15670618c82252c720b52bfbc06d0a165fdacdfc8c118fd31ce45f8c72b37b083c09e59b9843e0962cd7c8f31401655eca082ccb1ef136cc7b59159dba424ac72c14131a744c4a0b4bd597c22f542f48b74af3b628c255850b0d0523ae41688eb11ea174a674c819103623e2672c6790de131ce64188cb18e51ad667486b50d721b446724c77af3a31dc62086b3188531de3668c76af3b311463e86b718f152ee39e97972975362e2298d8a8a5314a442687e69b23206c22a982a9b1b114440e8277305533a635a8d910d7a33a26c5cd8b03b5339e107814099c70f7409e4cdf99be1abc36486c519cd337e66f86b90d7a338a66fccdf0da23632360d79d0d5e1b043628d90b0cb05a45a64d8bb22a056a636c27318d91b0e6c586c31b1e66bc6c64c6d84f25ae261bc5b50b662f1a619cc33186e31a42f48c74986f17942f18c6c986730d461985e1186d60865e88b590b5e2d525e8cb6317a216c45ef5715adae41a43c1905eadaf1e743c29096ad7303c4b6b553584da54d2b29c0370a666082af4c59531a553fe09898e4a9eb059c0d491e529e951ae0d9858b09f618c449289a9138e02a4b8a964283ab018c255855303aa5212a34d2c7268d4ae62c792b92f354d8631588572f354d5e0d494fea5131414a34520f905244e43fe873696bb529c0bb928896af00849ab497789f606a49b080a5002e249487f89a732ad241616d96528ebb010404d46cb8366519a2fbc51300ba483c03e807f248e0424af444a7920a0b52128c31f2531039e5b080e716b61fb4362881281cf2d8412886cb169e518c4bb98650d5228cc405856d0b0a15fc36886b916ae2cec5ac8b4b16ba14748ac91ab048a5c2432a85f70be6129c3ae84e901ce5ae24bbcb610d962d3ca3189770da22d2a4bbcb610d962d3ca31825130ca1aa440585850d722cec5ae83e704de5c2432a8977057d1b2e5b086cb28d666de5b098658af22d52a9ac26900611b2e4068b61049a2d2c36588130fd61fbc5b18b55336e15b42bf8b5716b214742e2853e8d971b445b0425196c22d7c3658b4b2d4a54d43668b63169e204c3e387ef16aa0944a35c06f30c909461288b4b16be2d341a5842116a610545a8843f08de51ac4c746cb96c266e45a786cb28c566e6b4186cb337166ee3f686bf102566e640987ef16aa66de07a98658b0a2cea5ffc2eb17fd2116422889ea95f09ac19c545d901e0972894c5132251515ea2e8092a0ef136ca57504187ca6332788c7f128c63bcea2b8a0c847f1c141684239807201d2003c23f000e08e2776cef3208261947764ef39de641dc1438f109de70a241468ef2b36b199c84e59a9b3524092cd9c7cd0fb61a1a646cca5191a1d3465359b18fc21f3c29d59af8d6e338acd6c1b30352401a6c5d9ad1b1633843568ce49b171b1c35d8d8ab35b1b3435986bf19bd) (ReplayFast.packedGroup 6 0xfd4a6e9685173232526ecc8a90fd65acc50f8a0f19ab1b44b554c8984da239447b88a9041e2f4441684090842322466a8cd919a632f466b84490fd655443a4874d19a23634655426d8fb611dc2438067083a107c20483dd049a5a0c07880e50a5209b45dc82753056394472f82d91bb132262108409105a3c64644857919813c662bc8cec9913239445487f5106e5acc50c898323760fd42bc8cef19123c5ea6e9685173305142ed99c8970f5a3c42f47db841e0f745c3813c8a530e6c47288f708ee083c5e88067101a107420f842107ba63dc31e81412cfa14a43ea86868a53108420f8c3731ee0e6c07280f100ce20341ee83850fb6434c2948680970f039407888e511ee083c5e8882d083a102421083dd170e28f45d18b9917ce158c40f8b9a9ddb59ec5ea4c53aa121a1a3eec7dd1e852f9e22899c729d52f5625084d729761a1a475cc6318de16bc63f48478dfe48423ebcb8f1e5e5e3478d45e3940e3c5c7948f1f02ce3cca29fc847224503d67928f4302de3c6a033c0672bba1074033806f01ea203c2f183dd070a0a7c09e847521fa1f5c29f429f808a0a7a134c4770c9d019e78c80f1083a107c04b8be711d610840338f2f041e2f52033c8eb1e3203c420e841f012e37445f3842107ba0e140f38bd500ce121c23b88f511ee3bb4c1581411e8e505c13786c080cf0f742108409083e107413488eb1e320e6c0788be7012e37440f3838501ca019c629847331c9314e79b8f251e923d3479e816b05b6215c6294067ad76442cce192c909be138c0334f1987ba3cd409e4f179e2e3c8c78c4f1782ea05ac78b4f35883e10841078bd517cf23ac2f1841d083e10247a1809717ce02725dcc041012d09ce40e8d8d305609cc1664b8f971e3ee40b99020971f05dc0bc8fa496ab0b648254935807624d2475c3dd11d6083c0a08421083e10745aa8f5d11d6083c309882d04d2118c08c8f35171e3d7c5dc8fa116c62d6c5b0871d0d8a42b27d0c17702f23e8c16e8faa9ebf653c7af817702f23e8416f8faa9ebf2d8c5ad808f0e3a24749439026971f108420f841d16aa3d74475820f105a178c134840907ba0e1407880e507362e3cce196bb336e05dc7e982df1fb13d765d28b4d0b6a2e6279ac20f0bc6121c3274b8f82a6017403f864f08ee23dc5c79111057e02c426e95349ddb67645c74b5587ba107441688eb16aa083c2f1813d07363bb416f90469ddb178c134909e96ab2e8c2bc8b9891d720b420e88eb083e10845ea8b5497cf0084b204b55905a178c1348421213e2d5438e8bdf0afe2fd25aacbd916aa2f9a5e4c0f1179120b6401881907ba0e14b40882d091211dc09e814130560a9ca0b4ee188921d24aa84eb784ea60aa5e4c0e504e92d562ba8bc884eb2d541128275059909b615e826d16a92e566c8872730552e46885840327492d56112963905a523ae5ce8ba30aea2e62426c39f01ca03c42048421070a2074c1582730d8658e4426925918d91b0e27180308bc7107c1ee838516aa083c5e885e3172a0e7c47586c311ee11dc5c7c6f121e61b9a361c3dd16aa083c5e88b8f172a107c1cf88eb01ca1b0c27185e3083a1084c7b840917220ae47238493077a558a5cac3dd337a2d525c8cb950dd91b0e5aa820f08120f74361910b02791b0e2108b55041e2f4420f85d709ae2e3c61b98f7083a10241ee8b910c7a04f407880e50d86486475b80771dc11b0e22986c303b53ade5aa820f172218f49d6842117a2107c2f198f71d6e1bb2770c2d108a253aa75bc41d08122e566c682d0972310845aa820f17a2107c2f18b8f186e63dc1ee813d0c9a239447b847711ea14a440e86e68a530e7c07280f1081210841ee83850fb65214b338528970f2e1c5c884451729178e20e8b55041e2f44210841f31ee1024a7c85e28d87054c24945e387ba108420f8b55041e2f442f1881f2cf652dc0788409083a2e3cc7b86c31d6e599c326806308ee671275bc20f0c7a3ada5c3cb9117422e945d18ba70e9a1fac45695508d870f745aa85e3103e52dc0788409171e0e14239982b25ae67022f1cb8f0842107c5aa820f17a230dc20485e310363b8426c86c302a62e1cce186108d870f745aa820f10320f041de881d0d853b861ee842116aa083c5e8841f0bc620641e083bd103a175c2cd8b870d87676409e839b057e1b0c7434b87841e121c32645e396aa083c2f18455171e0f744728493070a44c45c34ec38966421a5c3c3dd33b9178e5aa820f07ba2e1c2f14eb79bbe124a712c04129052e1e1cf813c8bc7108420f8b55041e2f445c798f7083a10241ee8385170e178c1d080f10fb6377e22882d08fb712841c2982b25ae089c01845e38fb612843f080450bc6573a5c7cb55171b083c9fa4b87a1a614a25aac41f0842174c037841f084210245a885d509b64a6a5a8c4e725350a7e14f99b88e4f60445c345e3808a01dc9e94269883a107c2048421070a09a46c88b8d171e178c5e887268bc7107c20e8b8d16aa2d442f14b558082476a5a8c3dd0842102420f841d04d25d84885815f08a660ac3e595d30741178e761838507ba1084204841f083a09a46c88b8d171e5d84ba78b550bc62d24ce58b6316a22d6c5a68b6516b220dc22387f3115e5ab4aa6888c8bc7108420e82691b223b0c1c283dd2e9e5d84204841f171a2e3c2f18b5588a6))))) (q (q (q (ReplayFast.packedGroup 6 0x391c239999c84d3108420f841d041e2f441ee806704c209cc1268299062a1024134849306c608fa14cc36f0dc2124c1dc82be84e70f74107826104e609b420e840932ae2e3213cc5a7221509ce1ee820f027a0e6c1398261041e2f444168067101a107420f840908420f7418b82790926114414c86550d0e019c1ee8261041e1084204841f083a20344168bd104e60e6c18b827917050c5e40e87d531ba1ad462983170d0109e6072838507ba083c210841d00ce20345e8839b08e609e4078982b17aa2f9c636829884f3207c13c43f589ae1cf434343d7adee1a1a14cc273041e2f444168067083a107c204842107ba1bbc35a813d101a0e6c14c8317206a1a0218bd79722161b1c18ad8f72cf90a66a84814284f3639409e426d88a20d9c2494261841e2f44416841d081222a424388f711ca09b41398279062a16d418b8261103a0a646548d091a0a33d468096a508921d24b4c8a0a853316d420e840908421c6c2948e2d1cc21d340ba97971c2e442c7054261862e09b413983150b6a09e44728477090e22a41078bd1105a1074204982b04c22e3403882990e3614a43a683f5197a34c4b5283d70d9a46121fac7db0fd635d41fa94dd1ad226146c68a291246348a3edc83710b6218450f8449141e35d4b528cd88e9b05ac0b8816f1e5a406ca848fa28a530d2c1a08cd9197a32ac6c687790e92334214ccca91a12341467a96a507ae1b3441a87eb0892282c5098a0d2376257c4dc888b05321e1442d4317841e0f740a083dd08ee0e14879826d04e60c542da820f17a22f2c20f841d00ce5a0c07280f1049a11dc1c2826d04e60c5413c88e511ee22a41078bd1105a20342048421062e60ac7769534862f2ee42da881f062e2f4c1fa8d2d0ada34c21fac4490e92537451694d6862f05ac0b88dc8862b09e447284771152083c5e8840908420f741c283151a6635dc18b8cd721e635ac3a48778862f10841078bd1115209cc18a84091a6623946bb8b9912ba20b46b9841d1a0e09e423b83dd06960f5c366814100e20a641308265305620746b543158842102418a882d0af2350a18ac8e508ee083c4168421062a367c18b982b103e158c6be431787ba04f420e840917910c5613c827311ca23dc23b88a9062a282c3bc882d08421d343a48317192a34a46c68d94862f10841ee8beb070a36348798cac862b260c8dd8c8c84f309cc13688e511ee22a41078bd1105a1024210831504f2282c4c191bb062e16d46ce8c8d1a7d0c5e6b88d2f10765374b4283f5028a176cce48c92862b36642da8d6c84f309cc13688e511ee11dc454820f17a2102421083dd070a09e418a83170b6a334c135982b103e15b46ad431791ee15e46b74315862e16d46758d271b3a34fc87983151b250c5e6698d211ae234bc8798d67062b1d443bc42798842083c5e888f704f222a466a42798fde1fac6b74273883e20b41078bd1336d09b647b88a9105a107c20484210fb609b413c827318b2317462d8c3d0e362e1cb52427388ee10742048273062e261c507827904da23dc454820f17a220b420f8c77062a31f46318c430fde5aaa18bc27904da23dc454820f17a220b420f8421062e31f46318c7f18861fbc41b96b312c2287c62b8a0f1b1a31dcb55431788ee10742048273062b09e413688e51152083c5e8882d083e108418a8c45188230fc6248c470fde3b8218ac27911ca22a41078bd1105a107c210831533a631946ec8c66862b0c54ce88a0b141a46ec4dc96b318f6321c3a4844933550c5663c8c831dc2321213cc26d0fb611dc24388a9083a1024644885f062a1fd413c88372d66287c50c8a0f130646ec1fa8529109a0d2c64b8316909b239447b88a9105a21346518f171b3521366c688f7115220b435a96aa8a5309e418a88a910be1fd4b598a191306287c5078c8911ca23dc416852919aa21324b0c44507e521369228d9a8a530c5464487db090e1074204834b0e360c5c2949078862f083c671427990be0c5464487db11ca23dc23b88a9041e20b420483dd062e2074c158279109a04f218bc7f512c235146a083170e362e1a4b0c7f5106a536c50f8a21141e27f418b8d391a7a1adc3a4834b0e361e9a18bd6a51a6e5aaa18ac85f19121f6c47288f7115220b4204842107ba0c5469f8d431a8e0d2c36683d7192a282c509896112be0c5c68f8d8d1a76099414c807119cd0c5e1a5874d04c6112c18b431590be32243ed88e511ee11dc454820f105a108469a8983237625846468d9f1b3a32541a58a1312be32846958263088a0c541f880a1028a051c0ed8ca6994320b421088e51b3e23dc6ce86cd0fb60d2c59c848700ce0f746c68d9704ca0a4c115917501e203942948e5f17cd3236210844910760fd4a6e9685111605142ed99c9191a32946c68749194134d642f8c890fb623dc454820f105a10841ee8a0b192a36641a5813d083a11dc2438409192f03c407285291cbe3ada64ac7ef19a9217e64487db11ca23dc23b84871152083c5e8882d081210841ee885f1ade34cc6bb8d7306961b341eb8b9912ba04f40a0852900e2397c14c826130552e6641d898323760fd4a6e96851732325a42fcc8911ca23dc454820f17a220b4204885f1a6234bc69a87eb2d4a20d4b48485f99121f6c47288f71152083c5e8882d106e37646b68d750e36217c50c89832376) (q (ReplayFast.packedGroup 6 0x179c49d9470889338446ae43f7862238fc1c4838721fe26cc88f91fd302a013c6d9868b05aa138425643a3abb60dbe32889dd136e19ba1a9ce6d1cae0d4c13081f71c7e1c443e0836f0746065470643a383ee3834222992686df38340fb8193074607dc1b7844507ee3692222c3850716388a1fbce3f03ee1114427987913da24841fb8dd727c6393a222c387070a122421a43f79c7e183c4d786292bb10e8e0fb8191008e38c21b7c04b1c610d4e72b836f04c21df47368e3f0e221efc1a981f707120e1c1d183f70612065c244844508920b341748dca8893059471f8387070a024c48f860f0e42213c21982e91c8111160fb81930302065caad83a302ca0ed41d983a9076e11146f28eb91c56384c9f1858f123a270498c444589f208ac0fb81930302065c71f87d30fca39d46e799511c3238342a1858f010e4f8caf591f3122e16bc54e953887ef0fdc71f81f7070e0e14aad81970302064c244844505d239d47488e1915222a3c219858f09f2213ca5c44459c9e372ccaf8e0887ef44dc0fb81971b9d0e8e71f81f707120e1c37986f5032e4a6c16a8de530ae39521a9ce3f04c21df41c4838706a61bcc37a929b05aa0b4c72a830905de44dc6f243538d5222a41c3838508e20d4c65d8caf187a238c47988ef11ee33146608cc3197e20d43f894630b665a421a9c4710d5238fc454877d0caa1b1c36684d30d860e8c222844708920d4c4b291c7127e1c841fb8cc911c633ba1fbc83728c6466c50689b907ee4da4c5d46cd91521df442788ef11aa239c3908a99152e333466489e529ba518cbbf91e68d8711c432a86c70d8645b466546c391c649148b68cf089a722a447988db11e2333466384d30d862862363c6a91152261c4c58a0f1446518c2698cc911de1b1a269c8a911e623c42698cc70c5262ea363c8a91992311467688f7317616cc66e465591520e146588c3b11c623cc47788f7197232d465b8cb3107611243f585b307e61b3c42e447183ee079c4548387070a118c32a8caf087e1b1c65b883707e62614514899108e2456c65a88db11e232e4659861d2d291b1e21f88a911da23544738cb3197232d41ea8471131e1b0e8dd861d2d09195623186a903ee079c71f88a90efa0f2432a843f08e2264c4c78a0f130646eca3186c3109e23544738721155a2abc67789e529ba5dfcb4246c3870e0e1421a465588c61aa40fb81e7070e0e1421a83c9115223544738cc51982461ca6944d391e6239c665436f84c236e43e0426186de0984abc8e6c86df19541b7826109a636e43f187d30cfe028419d83b507521b0c62f82be8d871f8c1da8e110d4a1f4c1d4882f19be3a0a269ca351be10dbe1308e8306de0e241c392270eca1dac8fd954486df09841b78dd509a636821b7ce3f0caa09843be836f1d5a36fc89a8db486df098451a865507120e1c25f8dbb1c024bfc028836f122d1956c658e568bff659472045b5946a07b2294c6b9163d11de6e18ebe84c3098420fd9271cd90fd627d948a87af13dc3118517235217b21b7d0ff327e55f213acdad326a39b2130c261008a0acc1c4838505d20952130c7b104c2010460c805d27363afc8f6807d0406495a130c7b10f5e0984a738e3f07120e1c9138a3506121dac3b482750e260f5c48b90ff06de37bc8828e5a86df24644d4891721fe0e241c5836f1d5237dc27d957d015254dc02781a70c26188c361860d1d3d0f5e0fb83850716531c6e9436f922e43fc8828df084eb39746ea8e9b1c9664ec6fd4261a9ce38fc1c483870066489c51a83091aba39746ea8e9b1bf64e5cae140f18bfe4ac2072cbdd17be22ac5f04067891211d4103806704c2107420f840908420f7409f80f101ca5aec13a8b9484d3094cb41807e80ef3184634856318e1019e033826100ee122409883dd22ea094cb418475040e107c2048421070a01fccaa806125ae056c6c8872680ef0f741348076862f4064ce6901684e73efc7a48173204d01de03b8477090e09844168067101a1074204842107ba0e1414c8273004e018402e92d71b221f5447c86850f5e0ce416642998942139434286870f6a0fd2139c06707ba45d407280f100621964406868500ce0f748ba80e501e200c41308077105a1074204842104e623e413a8d9084e71b84ca0407787ba01dc134c39b027901e603c8c7118e631ba03cc0791906231463e4079919666fa03bc07732820f742048079083a09b4166407987ba019c8ba80e501e201bc03b882d101a10742048421070a01e423982690dde6374c158eed25ae546a134c409083e0f74033917501ca108420e880d105a098403b806f01e201e40a999c308e645d41c282690782634a134c80d083a107c20484211b2260ac40f881d30220c5c61986b51d7901e6249845508a201e4c138dde80f30ee41de86ef0caa1a1c423931d258901de033880d083a102421083dd049a5a0c03b85290532039403c82690dae0ae4249845107ae114c20f842104c201bc2e98d91105a1f84079944484d364f40a1407980ee01e426b84db0062377c32c849305721a12130c067101a107420f840908420f741078bd104c209cc126968301e20394134836f171a01dc2da84db1bbe135c01884930cb2445c34045b58bae193a294c3b90546124a1b7c26900ce09ccb4180e501e2093440684e32a6a1a1c3ea86593056) (ReplayFast.packedGroup 6 0x43fc37a897b0022447a638c2e9245531b638282f12cf931a60b684c11fd512a640f881d0951319e0b68fea98bf213ca974c5d85e21c14895870131cd316e0b681791fd931667f987831fe9315e3d694ce98a721dc3da873898930ebc1d581e28e531ca439984e8988f311c67d88ab19f1311e45b88b11a31311668e8cfd1186346a380c59d09be1c02621c87705e255a2620c19d248130f6cb0809e9877113c22892269867114416a4c2797a21cf260cc41305a52faebf3881297cf0c0ca684bd5879e466a5e9c8070a752f46435887d24b12f2e2c5885727dd2f26112832b2d852ece1dc83ab058526262cb93108c0313b404f42938c0256f2131c263068a0a4a133c2670ea2208a4a5c94b13112e6622981e2972b0604b8c4b91910e4b7c3ad84d10d1617ac2a398a2971b166cb4d4b8785fe476a5c1c2b913db0b94c68477f8dea1dfa4f2c2dd221a27944f690ff1242447c00095c296cb185caf54b6383121684914945b03c52d862f78309110a1dda5a7c2db050e25aa557c70509de13a2556c3e104d60af254ec1b72b2e1654b984a99ab2e06dc2ca80bb1ca6249254bcec50955039e16e80e7204d2a4608a97c6951f5f140608102940f1c3c200929a81cf0b6416b8a0701cd287e0628a1e946b15342584a2d9bd65e5471b4a079b6e1c1480f900d1c6a19e4ae9867d0cea571c200902507de3f54af792590f46281c51a80b7018a3e940b69161122e43ec0a793130b2a40845169022946b130c25a8ee3218a4072516d12b0a12646250fc04b03420e6c29b80fe940f38d42d190d30a4e147c81190212bca462411094f7224a3e9401980352f8a0e6c07e8e471dc5039e07382d9201909861ff82d304522e42073c2d705b2287c382808d0676459411095a92ba657c450381a5145a095c12e826b008a28d42078a8f22d6464413082c3078e2d6c5a98b61169e2d9487388b712de28340734a8f96be0d345a942618d5245ac8c88b4f16ca2d4c1308b60946b09ac39c843b07c209b43da82c2945b023416b82dd143e56a4af881a51faa574c200870522ca115c5038db706760e4c20a84092a221ce45168b5b16c62d4c3f98349169609ac16187b50f521b944508b6116ca0f54b504a2daba60fbc110804520423e9451691af22c128b698993771c0e02dcac54a1f8e0a639a509d51903c527f6273887b286526e62828311110e1d6a4d2d24703bd2646036869f0959261617996c292eb1ed49dd496b8f0a593a4b0c3110f3a27944f6860f001626cc4b589af23620d5c45e95d892bb041409e48f5890e23ea479c6ff0f5a5e0a477c2df243d1dfe3bf949091c759dc05748d58dfe191c32788d38a1e1eac92d4861811262d242fc04b12e9213646994cc908f0f94415483987ca23d45c2482d88ba4d9a40ac45d2f991fd63fb838e87bf2004b7543a190060f7c1d04115822a55923f2c9d512e51f8e400915e81e7147407947df908a462c39e47db89f21e34b8147d985724c723b5c1a32b991d3600f815c8e4f0e6c07e47138e26018402f980a8e2701f403f82a721f91b3e27d84f91e29107e269841e8d9b171429d46c78176506a2ffc6f50a0e2692269ce570d8e39b471f87110d9a1e0c72b815303ae1f8c3e98385011a378c2ff868717ca2ecc269823305722e2a366ce5731963a42340c68b302919562c5861726e116d601a9125123611de94183b58176594a13ac20b015d075e13a8e57076a075c71f82db1c810ed60eb82d71b6e075c1da82dd01b90ed62da83b503ae0b5c1c483850caa1b8423b825c8cab075c16b8389070a095423bc0491b9d0ed613a81d705ae0ed41d482c308ed16d60eb82d7008a6364159865503ae09d416b85b50f7d19566de81d688ef1f8c3e983850cfe095a13ad94308ee19543e987e30d9e1a0471f81d705ae0e241c383850d9a07dc13a84850f6610cc3ec88e70e4e1c4c825472783ae195471f86cd03ee0e1c16b8385090a09d421988e70d9e1ecc3ec87d30fc61a041c482df1bc21c4e166836519bd1b3e71f865503ae0b5c3dd847704ea07dc366ce4b05be375213ac48504e91b1e23b8dce8cab19543dd8ebb1cd91956ca181d705ae1f8c3e98389070e0e1433f865504ad09d63ef87d3070e0e1421984310336220a130c8b703c1075e0eb826102a609d40eb92fb04c11b0e871921e8cab0d9416642619cda075c1308dc303ed098613081d70efa17fc6e78e3f007a1bd48f9884f03ee0e1c1c2848505c610ca2ffcdcf1bc639022d9cdad0b6612ec75045b3897a3992269cc271d0511264b489cd06ae22c48d8426184c23a421fbc265052d0df618885072915075e0eb8e6c86a71cc44558af283af0d4c13e82610efa38fc38887bf3052075c1be8ea504e90df61be8e571d2237c427c831100a2522a1bec3b507660ce46e08da91b460c441fb896283af38fc13e82b31d221bd427c81f70892075c72b8df11c825bb46e741d780ba4f3c7528dcf0bfe39940eb8e7d122e125cbbe8e1886a709843be8e5706a639b471f87110f8222a420f8e9103ee0df49e799211ab90df671f837d09a637c4005c4f90dea27944d9881513da25ac87f83112362447c054835707a2110c00585e7127620e4a3844d39c7e0df4c3c84491b9e523c48f891712d227346f8847189f21bd440a90ff062246c488f80a906ae0f4441a84430016))) (q (ReplayFast.packedGroup 6 0x311435482c1157603b435c84b515e211b480f4abb957612d47a04abb85b212d4822468da3321cbc0eb868b0b661394017849f093a2aec6b58cbb1ace0b6416984011ade57bc821868d209d35be24e8e690d1a3a4a65dc02327392b2665d8ac89ad71274834868d20b935a66138ab29acf127479f868d1e95356e250802f004653bc6a3c7ff0d0934f635786bd15492b3e8cc82548d771aec5554acb95962b3445f8ace95db139426b919710561ffc39b45b39a7a34a427284dd0b663a1c5768e930f5a5502576c49d1cd2206c40c83c3103a138c26e802d0d1a2c9c59588ab116e221c5948aed1cfe1214207842724324b746c545b39a7a139401785b331ea351a55dcac30d722aea6a3c49d004600a403f8d7a984f2a6c4618ab08b670cec24e8c2709a616ca69ecd290f6e34f46dc8c269a7b139426b82fd0e7a206440d8d3d1a722ccc59788b715dd34f62078d3c9a8b069c9fb4d439a6a2cc459788c315dd2a0e6a18b15162e22fc5894a81950a2a0445f8a829a87350c59888cb1669350e46288c1165d35068f192091de934fe69c8b33116e2cba69ec4e5005e0b9c1694d399a7222ec4668b369a7734ec45d88c7167134ee59988b1166134e657a88b315e134de0398a6e9a6b34d457988bf15e134d646688c7166934ce4668b149a6334a4697ca59117e296a696d73f107a57ba695c1b327ed34a624e8d219a424232693d1a314a1160e24f849d14b2160c2b48a2f2b3a2922691c4e309ba59ec3084d218966426268fc58f2ff9347635986b71561346e13786a69a3329443a48a5c9a2f106c1694d0998320952077c5c701de14f2683c4d70046026c21180989a0b18c464b4c2789ca135c17e8c269a0312cc8464cfd897e42c267dc49d1af52bde57c8aff14cb127c24e85830ad22994ace8af699a7005400790fb21fe334a67cc12d26e533d61d791b499e3143c91e4cef8b426492676c58f02de4c62673c63f22cd338e0d38b9482c71c141ff82f102c60b4a66fc181037a5c6266ec3ff05e253ea66cc0fb303e03da66bc04b07360c0c0c991b699ab151cacf4cd3835259fa1c5c38b019657ba668c79f20d5316e62d91a71f71332e33c8ccb212619e40228edc9997011433c8cca999b1694af74ccb9dba131477b4cc98956148c0804cc7b39e0582662c78505ba0df418880012265330e198870b07f20b52660d1c7247e18bc42b98872699319e1f38c66997f118c3be834f1701002e3c2800b30f132f611082e91d1932ee56788c3159932e61578045010665041ee8254996f017cbf04cb58b4e1444bec451f8a3e14ea659c3e308a220541e2810b0c212ab61b18aac8fcb0e3c3f290e89963044cc944caf879208cc3fa4cadad4e282a655d1990e7132a63ff95ca994f166c2ea4ca589ee579a651d401096132861e696a282f746840b68f2f02ce3c92068c0d10fee05ea13bc81d04ee0f123a3c77104ee1dda3a2c65d0d4a128401845ef8b1613ec044863128d6547c3a38745015258142f74c9789f64cfc28b4c938dfe1ea43b84c7d8a6e14e49504c47a13e66d48234c45988e311263dd68d2bc931e618f991c98ef1c048944c6990ee0e6c18195fc98cf09ac40a49fd85e21cf218ac881062905661818158862b59f44fe831498b318a462bc4fb32352e361cd82e92bf906c650395ee82db05b463481b11dbd1ef617195588edf35fc6c088c31a910b2e321968684d34f243da8c7c8363319c5c6833b083e05cc0b68fd502a6316c01d80cf02ca315c13488791fe6386c7b48ff70f32121427d86350a2e26a448c8091298e0b5c7ee8045055606c4110989924c109a60b280cf02da05cc7ea8c5b171a0cec20f8153090a1dbc321973d042a04dc70d8c5909aa1364165966525ae43f43de85d300de0bd4134829e859708540a99945059662e422c8461086a5a0447e4c598ba647242ea82cb0b3a116450284348edf05b47fb816502da05cc7ea8c5b171a033c62b848500761dbc0b280cf02da05cc7ea8c5b171a315c0a9803b0c6a31dc62c8c790f323fca63cc091123226a428b84b318f213eca738f6a98ef4eb416b979898b3054c63d8091123226a462c85168f7b0b8cbcc476f98ee1dbc0a98c7b0c6a2f7c31f9697192e1ef46498bef10423fc264bc2b926720dc43be82d732351dbe31a8bdf0c7e325c15c87b106f21dbc3774bdf97be2f744618bbc992f18d40a99179192631e44d4891901220b5c1284c938f3e3fc263cc51709f612fc7b74c7797f2345c63c87b118ee3fc263ccbf9254e18fc63c4c7b89f613e47b84c799fea5cbc7f74c5789d62204ba29443090a63f417e8c57087655643dc93872d0231e480390092e5e402a63ccff718ef20845fc8bf511622f025c6cc7718f2316c0b9816d1faa00ec0678c7b171a324a64ad50727c5324e7f995c3123226a47fb863509665b7c7f494e71fe92e367f995c3123e27343ce8643171a12cc26a8fe929ce018cac2887909123fd48fd84ab09f21bd434587e3309a1d4a5c6c6432b8624644d484b31fd2539c7fa8b8d2dbe18747f74c7b82da31ea646c61d190932263b188fc990f13dc3118c85ab864624a9b4c8389125f2a63ed567294131e60b681731faa316c63b82f111025d147f78c7918f712fc7f84c7989d631e47fa861d2dbe26a448c93e32de23f7263cc7a9299d31de0b68fe098e7) (q (ReplayFast.packedGroup 6 0x1f5a346c0d106da1b4469484e3005a1a342118a6286db0344272802f07ca09b435b836d059d1ade06883e504da139401786b709250a5e011802900fd034653880d1005e0d9c36f80230dca107412d84250db21aa451c8297149d29c613a8a7106cd034613a836701a229c61058485147a2306272802f004620c494d8409231a09523f6c83114791a3627296e08417135c011809a81a30db40f3827501ba34a420e8423081610943e0868d0416083c52c8a3314b6290c5208a2f146e215c1e7814701a11a36205842509ca00bc3f6876905a90d9e13a868d06ce12143e2436789ca00bccb1868d09ca00bc46083673239230613a868d2286341c69484e514e228f4418929b2b8e102420788c094e3341c271802d14c71074530c40b084a0584460c023005a296452d8a33115605ec52e80f707c6470a457c5fd22f120c66aa992e8f2700bc011825d09ca1c747a4904d140a0b6411a9067152a0d8cc8e46d186da13940178367059d1a36694827514ae16ce2d987930f32424a2d9d0ad0f3e42521e5cab31642668456f435398b603d219ec40f05a509d6418833d0b66127c1a981d70f521a3413a86d108a20ce417888af07822304a8842758d1a0f2c1a981d7067a16cc69484a1093e22bc205844f2a2219dc8b887ed04ea124c1d888c18802467a457c4e5005e0bc416947ed8fda22bc58c88ab162d22be45a88c116711fb659a8b37115e2c5213ac02909ba09d2397c40905a512de19c82ce87970d4c0eb881917a20f2a14bca5b14822944132829687970d4c19e8ca90fd90d4e27284d706a627f21d2c0f702f62a021a9c35304fa0f2c1d2833d08421cbc1a984b715822b6c1178e411c8a2f4225bc34b14790f2e212833c852f12741e587f70466410c82284b7052d0e9601780232ddd0cf619e8a448537128424e876521d90a5614d83a50529281655b822f04622b5a465c4b320bd1cbe2d9872e867b16cc19e872fa0be1274294c4b320b90cf61a9834f14ae14a419e872f0dbe1fb617895108e5f34a45668a5a867b34a41a983430a52118c2d9872f067a2b246a187690f851cee55a8b35119e2c5a19eca01227e290450096cb067a008c01680fd1f7a291c0698a2e8e5f0cf46948353069e0d242948023005a34ec39d87cd14021cbc4588ae12d9644fc07e8b03233a29c2397cac515be1cbc181999f164114a619e868d0a511cee45b8b33158d1cd6272802f0d9b10acc50468d8d9a0d4c346827d103a4f82398d1531fc11a366dc8bd086a70d4c34686cd9032446c1d48bd08d1b0d4c368883109421274366868d22d643bc373456f8ade2bf2346cd290e220cf4418868d0d9a356c69c873506a61cc425086d1093a1ea4876873b164e075c5e8849d103e39a42518b088e77127c45b8b23158e2cac3f686510cd6276448690e70b0a2b845388579140a2c0a39ac4e509ae1cec5998b2e8d9b1a341a98d5b1a521cac69f83530e6a20c433b84e5094200bc24f917105a51a366ad883115361a3468e8af1093e12742c28a632b3a2982346cd5b15360d4c694873115de1a343668d388d1b356c1a98a9b0e622bbc3688d2908be53343468af10d9b0fa488d468d893e232c57585f915d2158c573856f900e1b321a9c6d11ab620c4694856f1a7a359c6a187a90d1a2bc41a98af32d2e230457585f914c315b4574468d9a52356c418856f1ace34d469e868d16661f3659b88b116691a362b788311a52356c6b38d430dc2075c40d868c8adf1b446ad88311a522a6c5598d691976231c4648aab15461ea4cad96970f9a17e4b758aa10ade29821a9caf11a722bd41a98aee9667230c45b8b390e622cca6b3c4e509ae1b9437187369ab720c451c8d2d05e234f627284d70e7a1b84a884d2d89ca00bc207842505a5347627284d70dca1b8c39d4aed94ae29644598a5c959b230c52c4ab59186232458a4831867a424c24e8ec28da3139401786c585e20b3a35bc44f05a914a67418e8717a10cf62d986a90a521adc41886d10e621cac19e86c515690cf6250802f004612745938b1f15861a848d18765156209645668231067a40f255ac72b03ae2c6c40e8bd08da320c455a8aed0d921b4458f4aed89ca00bc24e86a9094214a435b8831156a2bb435087650e5e0b3a576c6d1164d2ad641886b70a521aa46948a510942127435084a1093a468c3b18ab1156622ac55a48318d52128424e8aed0d4a0eb44184cbb956622c455a4aed8a5229423fac5f90aa91afe59386bf16351ade2d98d290d6e295a294cd290b6614a435bc7a10f3e417a294cd290a521fd435b8821165d1aee68e86bb165d1ade3548aed1a5a0f9457786b715351fd629486a909ca135c90785290fea1ab43558b2e8feb118c2d98d290fea32ea696c3e915d932ee354849f165e350c58f87a11a721cd472b8e591a591fd64108d288d7b206c41e92588d5f0f243fa468d89ca135c5e882f10e7d14a634686bd0d5e14a235ed69f1a7a1a36397868d0d52356c35e8d2910422ac255dc4092ba51a3655d868d23321cac6948cbb14ba296c4558a5899771da48b44abb8d1a1cbc2d984e5005e127455d905d19761274821827d0efa1a2c27284d7004613743bd8309226e026c79f4cbb8ed20b3a622ca5b14b2230c5224abb8b661a348cc8d290d521cac39784e5005e0b3c3b4890b07c22aec25a905e9577) (ReplayFast.packedGroup 6 0x34413a8d290942127c19e866104c60f2c6a1873b01ba171c4088519166a2b743e6871d22e22b0c1b4849d033606840c781a332a20dac6138233208640347ee8f3727f63dda1b5c4e5005e0daa28cc3cb1a520db44618a5a86d70dac21382d48797098c1b6820f146634a42e483cb092a34cc589449591a2233c59743cb9a520db41318a33041e17241d4881b0942127c10543a987522c6445b8b148753233c45e8b3684c7098c1bfc819041e0d7e250849f10da0ea488d42958942127c4364263867a19841b682751a520a5456f83c90ff2098c55983cb04661b24826835f0db22ca4328866f13b224341c7435f956608cc59887992089098e1b6820f146634a41bf85c716025a7c69d826306bd0dfe69484e309ae2c5c2e788d1100247145984295867a0db41078a3304ea34a4346837f1a5209d406e833d0e3a0db41078a330d9229043f98495093a08cc82186af033606840c781a312e640347d68fdd32a23cdc4ea895f08da022c05d80950cde0a5448b86532b310dfe3f988c9118e127469d8adb1626098c1bf82330b8e2c1c8268e4320861abc57e851910a2066c4b68973121e40344af866308da12ec14a468d86da34a446488c7041e28cc3468d3b0da32c4c13185c7160e158457e468d86da34a4464820f14665a7c5518cbb0b8e098c54f856115410cf61b6820f146609d4694833d0d191ade3708142867b12842e4833d306e2c344678b1e867b128424f8819067a2c34468820b16391a361b6820f146634a43468b21119222c45868b230b8e098c57d856116091a3613a833d14b234a413a836d09421a1c4058649918615e4580442788be1da4a5743cf846230b21d8c57915cd0e96209929a841f083c1b6c0d1148908c601780230dbe1b94bf2420f94660e941078429082e0db4174823086db2b3469442319a5209d4213836d1192231c42784a1093a0cf41188d3b16262c7456d8263160e08cc55583cf23460ec2213d04d10ae411a1e7c6dd0763128c592436d893a422442b908284c7127c24e87f4846309d419e8d2911622324427849f093a037442b9083208e08c41318c470db20db41198cbb15462a9c25187f515410db624f849d15aa2b8456c84a30fea2b4a131c49d2106127c5868b23154a098c36c8b1b09461fd45824263804600a484e913f051a01ec77c423189ca0dac1f486e5057e242cc78420f9a52231c13a84e5005e0ec41b6823107d2083c372890b059d083e19e8ac1163a098c38e820f15b508c613a833d079e2aac5608b1d0e3a08c482643cf84ea0cf469480dd10ae411c1e782630e3a281455243cfa08e09d419e8a93275a28121d8c4e5005e008c68484e5005e008c1b69199183209721b6cd291186213c06884e5005e350c1b687cc874b139452d8a33085e00bc68b436d859e1394017995b10920b4a1b4c02909ba02bc05887692b010d7e2b08b0a867b128419e425b84ea1284011802904b646643ff8ab30cfe1b7c598834f2dd634dc04082f51ddd096e017802316424eb456f825b07d22e14580835f0af629ba1afc7f9079208ac694849f093a44fc37282ad0dba56745988b2916161f94251879b20b90cf63ff868684c713940178c18841f037482682351581082e0eb886c81a7201c2a040d184c6034413a8d2909c600b4242835f04161074211840b084a05841b48d0709c6135c19e820f01a6175c41c8d2e81a70cf41a98a85150229dc52f916f10721e6c53d80d31f7d0cf627184d70baa0d4c54288c514f9082e272802f32c20db4131847501a234a4271802309ba00b424e820b01ee03fc1b4820f040e0f7c8d58609299a2bb2105c4e5005e0cf410543679c1a21b2105c36d04c6082c1af848506ce09d46948a3d2ee610e420083910f361c6c79e8fb1150a0ffc0b64391805e008c74790671e92496416c904d0cf609721b6c4e5005e1cba1b4cd29004600b407b80ff041e0f7c541426384c60d7e0688a5684c734b413193ad1a6109b622898de84c7098c13a8d290536108c136802f259d0a6e14d87990f02425a14dd0950f1a42ca131c29b04da03441b386a904ea34a42508023093e00b41b680cf01fe0f7c1d2853904c622fc4568add166e45c421c836905ea2ac43438b1f0e3258a2131cd290942127c56f8b35079e22cc3f88b3922e210e41b4835f05ea0e445598acb0d0e25cc590895f0466098a1d2c26d1a52034414d8023005a0db407f83df15060d9c272802f00520b143248473222a45246918c7911410db61368367004600a488a813a85370a6c13a8d2909c6135c011802d01ee34c41b6817b150a29dc52f88c514fa20e42eb8a7b01a63ee442b8fbe86db206414d827509ca138c26b802f004600a426e802d201e0584932840b24b21ffc82087d7150a29d43c98a7e8537135c011809884db034469484e3004600b41368423083a102c21281610536124c1f283e3150203dc683817a853713940178c3284db1394017826d09261144167426d84da1394017833c84db008c01783d907c60f940688d2909ca135c61e84e5005e008c01682d3081a0ffc1d240d19a0e0db40688d2909c600b4368868d04da0f6414d842314c10a6e068868d04da0f641f183e107620a6c13a836706da1b440eb8d29005e008c46096511586109c56288ab158e656ccd986ec884f1284011849f005a109c4368a7501ee)))) (q (q (ReplayFast.packedGroup 6 0xa6229dc6e30a7d03be03980ef11ca237c2e444418942127468d40ef94b601cc133835d09ca00bc011802909ba00b45228a3f14ae0d1c29d80ef0882034c46e877514a259e43a590730c4a41f2220ca3f14ae0d1c22080731152139425084dd093a29643f583d50aba1dd413786a50d521b5c40989fb0b2515761ea87eb00e622a49c38a43132a11bc52789932e12283c52886b3102503be1ae8a4504ce295c1a38e5700e6206c2508023093e00a444a88930fce157446e85fd0bf2296451b8a490af207ac03e8a3301de158c523453b86ba28fc522826714ae0d1c72b8a5b00e6206c250849f0a76225444987e70aba1904808455d948a099c52b834700e60d7427184d7005e008c014802d120659e4069880114a2173c523874b0b5e41ea29dca3f148a099c52b834700e61374014835d09ca138c26b802f004600b429d855d120659e4069877514a21d2c839907d0c2e0b2c83d455d80e6127c24e88dd0aaa29642b68a488a770d7480a849d0966404a161c3af077e0b0a25acaf7096a15f42bb8b14896b29a429d8a6c856f127c24e81130ab9099e3248267094212748d281d7056d128e22b95d2856f221427280230052137424e8a5119f601f433682b718ce1dec51f8751215e422c25a9096856f2944442849f093a28dc69182b71492128c2f490848cdb127440f88191492296425186b91d45194e13597208baf00bc0118029005a175a324ca5d00e6238446d85c88baf2914b3c81f9145d099e372826700e623dc2e4c02f004600a4016858284cf0d7426b802300e61ed42e4826701361fb2133c5c900e61ed445486e500521374522826701620b2452d86a90aea0f2a2e6c837087e0fca1e5ca5914860f54409843f1959099e52285c900e61ebc3da88a90dc21b9435484a1093a46941ae802f004600a40168a5b14a22964527857507aa204c50589db13060f2c51f826714ba23842c1c5832cf10f2e13583cb0672115c52e92451485172637286a90b9209245228a5b148208aca878a588b9308ac37086e50d52128424e91a50b8f01cc4548a5b14a229645278a45147a1fac1ea871d0ca2204cacd866c8b8b12e4840453f89ca135c250853f0ffe092c39e867e86bb0a5c1ae82b90af1164e3548a5700e622a4250849d149e1b9c38c86a70e861e9a1aeccfb093a128414b91a314a2164c52b82ab06ba1acc3558a590a7e293a1aec297093a12848d18a5b0b26295c27284d70b8a0d7451e873d0e3642b22e2ca5114ae139426e8a3f0eea1d2c857459389ca00bcc7a4297852e15e624e8d408aeb12843f487f30fd61a1c58f4569820e2e6229fc4a11a8d0d9e1db83668a7715d4532451982d2334a24ac0c119f110b63828cdc8597066c165442787c667621fbc81b0a7d0cd6031979c85430cd415042938a460a4a1e7c50b13210f2e1b28426876305a440b43a9870a48721d2c7830eb10dfec38947486db022c9bf436b9bd249f21b4c03b308d0d9e1d7989a86bf136c41f433d8c7a46b214ac0372df909d627c938a84c7079c60d425b8cb264c2107cde92659082e2818592828f059c93d40d389421274cd340d1836e3f52039c0d304c601cc0b2825b041e082c068843507fe051a131c26301a620641af426381a61ff412d820b00e60594068827509ca135c26e888324ca210c21882ef06a5096e10580d300e60594011802d01fe0f7c07b420f89c6135c24f85d710021502105d3ad01a503ae1d492ba81a734a406980d11889034e105873500e605940688d29004600b424e80d301fe03dc40391ab01d6171410788cf119a0ea45898231903620f40eb9258841f2ba42b48aea81d701cc0b28023005a03fc06ac807093e14ea069c0d101a62b4406a853d07610356694827501a201cc10780eb15ea22d457585c515ce0354118420f83ae3a2c577879b083d03ae40d829481a734a424f88b7119a034c075807302ca135c011820f00e60594271802d29e1051e0b284d70046083a075c07309c6135c0b285d10942127c016887f046208d440d80eb22e221b40ae81d71c322a340a38ae2846b2c0c06a8ae08463128424f8234841701cc0b280d11a521284011849f005a2bc410582310b8a2bfc39a8add01fe035411ace0f06cd08c624f8bd304ea34a403980d115e2082c0b284e309ae008c0168235165e34e4a6f80eb1012057407f823106a6106404f423580e613940178235108608c421582d284630594011802d01fe08c211acaff04ea01cc0b2802f004600b4441919510122c7c56e80ff01aa08c420c825d158608d47d6423182ca138c26b8023005a0584107c09906a5082e0b284e309ae008c01683a9162a206c41e849503ae496440388090ba203fc57f8add0b6203547dc40739a52128424f8a33041e0db403982310b920ea440d825b162a082c24a425b9a5228cc107836d00e608c42e485cd119e15e457c42318e76171c3248a5880e70db4694837f00e60dacb4f8d3a80e70db46948a3306fe098c19e836904b6231c1158275094200bc011849d2fca1ffc8bf867f2dd61aa41188a6b15b62aac592807307a61fdc1fb436b84c628cc1e7836d1a5228cc1bf8263067a0da412d88c9118e1b441074369805e008c567825c867b28cc13184e50749098e1078a3304c60cf40d083a0867b098c1b68a331a522964461842d14b5098e1b6820f1466) (q (ReplayFast.packedGroup 6 0xffcbc944c9ae3e3f5c1aa44b589763b320f7c26f0dae45f20f5c1b70a0a05c49fb41e983d207cc0f781eb180512862c78a26893f57ac2649524893b008c061804702ba516c0f192f726c911be45888b717e903862ed81b30ed9036e070800501b51146a9c89168883525c365443fa92609d220ec169271a4c9a1eacc8912050f2e48b94c687230ffc0c0976305a90e1616a8411059d0d761e496a2868f0b3c8b293be858b1e2485642b78912240a14cc15320b90a5e176873e84cf4214259909084971bd44b0871e84935d0cc0a40eb8fd603aa11ac4b3210908c60bb8d2a82c312fc2e240d58a920352083c1b30bdd03be42e95472d4503ae1ea8813144a5a5206ac0592c4d034e449919e813310140b0407383164fa2017d1bf2e7100b63f583d51de6204a014c1070101008e039802301a622a447688e911ae0f2c014802d07aa0264404802f01d6297422180d508dd03ae34584a10d521aec2b6824d0d0903564c791bb1326283c1e58443005a0f5401480d3004623b445488130f8e1fbc4458749056d00be04c83cb01a6008c476802e8133008c06988d714ba00b4014868b0796008c06988d711da22a4221809901d60d1c41d8a57148234643598298813329041e58443005a0f54014802301a623b44548a570d666612016c02301a623a452c40298046034c4748a590052034c01188ed14ad00a60148a51005a026440e80d30942127c12540998796008c06988d711da22a414b80ef01d611041a38a5d14821d0c21f853e805f10ac075402d8046034c46b83cb103a2024250849f070a1f9c421835d106622a424e802d141646ec52e94e91116669451f402d81a6207440484a1093e0e143f3886507960f5445488130fde0b1452340298046034c46b88ed0d5209245284023852e29140178023005200b4b3c809901a608c44678266813334a4069887901a6008c26b80d5013610bc04c40d581a6128424f80d50676172440c87fd046a34a4125c41f10cd035614b8a4501aa034c217824a868f290c52b82c9068e28fa125c297049634a41c8987101a6128424f80eb1cae219a1c8c24b1a52034c47385c886bb110c21f8ae484970a5c1258a4506ba2932125c0d30ffa08d61188a4c81d728f41a68a5681ab034c06a80eb100e1ff425a40eb81d60a5c06a85d7043238e406984e309ba1af45268a5d046a092c90a8e3a846b128424f886681d72934694829701aa08642eb80d3004600b41e588cf083a03e413388bd052e03ac71c80d30d7a11445438b03046a0e42228c4e509ae128424f84dd070a1af43f392650bc62a1a20ecd2901a6201c11843cb852e29121c8c5b11f5103ae40c881b01d508c614b8a4501a6234445e8a57046229721aec8cf14b10356069802f004600a401696792cf60354524855f148d0ade24f856e8493128424e82490d41099e3fe8a588497099c12542979a5a034a133c5db0bc20adc524424b8bca28da124c4e5004600a426e802d093a1d1c3a2877081df28e452b834f1489034e14b826714b6034c077824b01a6296c13382488497092c2d741e1887e4cdc2e640ef81a61c4452d8267094203bc3e986870b5d03be0f080ef155a341c039848904d60d741f082bf08a2034c388826709ca138c26b84a1004600a426e802d07221a1c36b880b0f9601f4b3a88e3258e04b4b90877111ca173cc8481a50ac50e4652d82670b5e034a0f0c0d314b6099c0f0853b0b5d07861c8849d14b601cc13380ef11f6128487780d30e2215d40f0439181de099c52d80d30592092652b871b1479034e13384e509ae27f406941e194ae296452886b30491034e13381e106ba034c52b8a45147a0d3483340d383c2034c52d8073115203bc13382c914ae291452188370b9a262c51196b110b6293c29d8574849301cc45483cb14890786077826b06ba034c1f082bf0d52296c03988a904ce139426b81e10e7a359c52c841d1482102c78888371485078613583e1057e341c35480731152078420e840b1482290c3fb883710b63c4450c8a591306237c9228a5c83c338fc272802f147a0b4c20084090721034e03988a904ce128424e822b01a614ec1268a5714b229040f086a90d66349a069ca5b00e603bc13384a1093a38fc2c185790492034c87788fa87a7206440d88fa849308ac03988a90942127c52b8a2f148a293c52883d30fe643a44ec89b713aa24345068a210d5e66ec5208a591006092440c87e7147a20ccb9a457989ca099c26b873706ba15e483390b32fb642522bcc0ef04d6099c250849d0af1160e272826709ae1cdc077826b06ba128401484dd093a164c2e380af2e4215e62c185790d49160e03984e5005e008c01484dd005a1dc446f88e50b05171e71f84e509ba319c40e881b2a823b2468c8a568b27164c2bcc2b30af1164e2c9802f00465a04174825c8b27099c71f807301de128401484dd093a23ec40d90ef18ce02bc360826714b601cc47d881b1c7e128424f835d01de117ca5788910fce1fa424e90ef0456171c522807311520b241e5456d8ada164c59745af949e1c6452b45938ada2c943568b1c8adb1afc35586b3163d158e2f18a328abb5c54833453f90760a66c1a946281df099c26e84e501de1ddc2208a5b14ba28fc52b8a5100e622b44918a2b13be283cb578a4f0a7623ec52c86b328c62904126880d083a) (ReplayFast.packedGroup 6 0x69cb7a856d2122234c84c46bf8966423a00dc4b3211e12cc82f84b31442006c35f94f7122e43fc88283090076016404386ff092e45a482282d9094e28bc7f54a2194424aaa548c6792089288600d86bf29ee245c87d84b31efe288485d8fea944312cc53f8a21203e0174a7b891713461ea4cba909109fa162c30d976c803712cc847801b0e9212d454884b329fa2a4c848957b1fd52a4e2778a7f0f521bfc259850f0e3a550427485a315251d269cf85a88d7f12cc7db456d88da18cc0ff4305830210b200dc4b3060a15b454a8a9b15221afc2598497272a00fc77b8feb20be014c04580bb050e006c4898075024237b480f401b807e1bfc00d821b05e61d2254dc4b5152b12cc9e58f7e8b5312cc7a0456d8ada12d425985a90d7f12ec76945a989de29fc3d486ff0966144c35f95410b5216ac549ce6d233e1d6225ac4b309692a4625984bb1db115b62598f7f096615b47a0430594fe12cc1828f40951f00f49fd4a8da24a52947ea4a8798263faa542c05909664ff49938ffc95073edc77b901f2c7a4242540c19727cd29fe2598a7d8972424a53dd04521321e848fc4a7788da49aa53ac17732fd29c6061803094df235ca664a6d89663dfa534ca691e1629a477882891dd5033629380cc94d700940ad4a69b1aa41c4146903e94cb19141094a6382e23b7a1fbc3f70c15298615591f094bf0e6c0c98f0494bb139c38c4a5bb11a580a52cc2ab2675295e85081791f8129460c98be7073604c4bff49b7826226da527c1312f59293602280c3044200c2524c4070715291e275931e948b14e4a194a43943e5d9c20197d2948308843724a3f8606639a371c39b0096088438582e9253632f4b0095fb07f2561c37192d7151e041408a8116947b0c0c4244a39af8e0f12467c7ad055661ba419c4eb0f5620ca2bac04505da15d2381c703119d28de298852d138928ce3828a2f85e2575a515cf13279e3d12512c6352ce528860de939a91473eb47ee91532091053e2c7814f000a4492424c7ab2b6519763d6831f05ce4b3c12883770cba11e4248912f0ee6143c42488a29433419c41d8fe0941f37d47c0912529ee3da4b898f6293b30b9c4ec4a0d863e4e62505d50525ad28162428ce693fb18bc3cc8c5693f7064c10949e78b4e058a4efced72e263b7a4edc6e503c5276618e951493ab190cc0149b78a76265c0ca9917038a15624cac1930ea1264ea8f975c93233e1c9e790a690c7218c47d498f907605b24c1c63102ee5d5a2aad6bd0aaa16742e74973865e25b60e399d683a31e640e8466b8cd608f22f8c9ef0be24aa24afc7a52e052576287805921fe2664053946d0612069c3ba933125a9256e0d392071e49248e2608eca92171e643118c5691a71bfc46948e9a5165e6a473c2d9007a1e943178c56894f163caae80bb07de129a38cc05921fe2664053871928d923965ab944691c71a4c9ee48df912a3c0a46ec58b0c2e58fcaf246638cc65b3a46dc7bb293520de31f8836833f067c0238b871ddd234643a8ce904d10aee9e682bb2559233e2d284e89193494492048c18a22514a45ec3032e6d22d627886a491631c2cae348a1808a088465e97b300464aba445c30318a521fe3da93ac90cb13bc84f485fa1421e44830485d87860ef40ed92188be3069c44285f090b7144c35344e38a261bfc3d4954109c520ee2d0883a9087168432f483f8e0a0bc4c73483b831e10b241cc5a10d4d1fb63f68efe906f143c2cd921509da1a34384819f18fa41da419c6ff271d20b692b8ed6903713b42cd86a6902f3b5ca308ede90271c2c346480b850a0d6a401c2ef1c491fe636f807a8feb13b42cd851109d11fc617183ff2c311fbe7bb815320790bee17d818b17711fb67c3815320cd1f9602e92428f9b1c2c3a2c50f0cfe1d123e3c6471a191e9e287954324291e4e00f947e8f03069c9cd476d8b1a3c423b4c04300ba030c01882250e0a0bc42f481870ea11d7e01f998c8eb313bc38291268ea35f5c1e2813523651d2e0d381628e930ccc16747458a1e550489184e88e7753f476f473590ee1ed439e45f7808217da397c7990c6a315a394c3fb2d751c76287867e8e370b9c8a64719834e0c249994023804632da380c02318b91b9e01187288dcb008c9b246e3804620b208ac02302291b7e011895c8da3008c55746c9804654d2082c02302091b0601196b88d7f008c89446bd8046668a35dc02327690ea601183a88d73008c42f46b38046508a357c0231f2d1ab601194388d57008cae846a7804648da352c02322391a8601191ea8d1b008ca644687804653aa33fc023289919b601193d48cbf008c895464980461d7a2a2c0230a89093e011824e89d3008c27440e38046038a018c023006117f60b88fd48bdf225432345e987f20cbc16845e5b166279c3ed45e1a07640e22ebd6f12019173618195ba8b93008c02e822105da45a4bd8885e89c7008c3d486ff09d644a427187010f9e1a4cab1865e8b8f008c6f345b185f62ee41558bd7082648d22d7c7b32fa9164e1778096899f0064267895b0475160e1f792988af3168c8cf4575804645a411097b1065a561c4168a908adf26ec676456d80464e6c277912902aa495a2b1c7b52721157e29395ee8a7f2074c4a453b8b3652b2272c6232055138e01186ff0a2613ac63b92bc89bb218c43744d78302))) (q (ReplayFast.packedGroup 6 0xa44f38cef0b0623cc7bd8f731eee3da47c187a3007a2ae22a7c9e70b8e21242a784fb0052279c67794e7097e412ccd6803d214a3fc4ada8169001a4fda562c2d918ad279e4f38ab700512b0e0218a7093cf00a4a738aad0052153c56284fb29ce142c0318631109205dc91784bf209600f4a529757122e1df487f90fb158647644f38ff0958b539c55694e70a162b145514ac7a94a5b0448b4ac582ee12fc852944f0ac24a22561c1a70c06552c184947a954f539c55649ad897e4292424caa500511b56c6d915711f5153e2c180290a7f539c23fc4bf204900a6014840180364202014c01b00523df20f7cc9919160d3464740298b0600a427787111c7e2a7c3d487590cee19c43e6804132a6515400d905d27d2059427d90852cda542484189ad1f6900a600d8583153e410c00d99530e2238fc3d486ff154e00a4178967d20ba0b648418631173a193c46a8647188622544248877065a143c26c8c9303de1b5447d95411966020a014c7111c7e1ea437f831f05ce094415c853f274e0dcc0138021044a113cbc198bf0802103c23f88d50e725e5cb9983c5233e1eb42a780290c112a9e00d8f3e9523389c4af4a2f808201ca4d6c533135928360ba89ac8d1350c4b8d4583a73e160a32ec21b05e257122c1c6890cba539c0318a0d19de23cc2c19745208a3dfc7a090931fd6426482f909118261e8414482d90a0a4c0ca468fb7061204c4178883f04b65b0a506c6891efe1a2432e94e70dfe41147a090931ce2423c736803d152242643158a0d20be0a2416c809114f6247c1848959145e5bdc1788feb059e05c42c7821b044a56c4a9d823721fa14acc818fb695231a247a09045007a39b4847865d0e924244506905f05b2024419289171f6e2ad4c828fea8d131a2455b865c8d13197455394e700c623cc2c18aa32e8a12fc8259065214a42c401e8a908b0722040cd974519de20cc3d586430912555447f89030d0a1a2444b95612d52084a0a8c58302a12b060e29372954f19745538ab7a9ce55ba55ac181008604c48ae817d0706030c9e881bf03760e546c3979115575fdc1e24aa7954e1974a738a0d15552ace8248b651f592aae5568aab097e412c8328ff127c6239c0b88917216247943a490a495572ab425f904b20ca239c55590b095634b947de4aaf8f463342556c4bf21392aae178953318851eb63d682e704a245e491d4aa7954a1972506c48514192a96a738aa3897e3d1a506c7ad063e0b9c1bb465d8036420454f8a0d0036197479f8f7d208641749f18917123226a42e390851cd21c4471f8ca50f4a42341348165030647947f44aa189f6188c8f29572953f006c840801b152b12fc8434a0d8036420400d865d141a3cfc3888e3f1efa410c734908320ba239c16c93e3211a245c48e89c1152a05940bc81711f6a3fa4021813101864574a829121037651a254ac629152a3fa42c78ced23ca56c47da90850af604c43208b42952b4c8c842832526a65c447da4a0d8036420400d865d1e7e1bfc7be90872086420c82e88e7007a0b6470a87a3211a0c2462b87ab1c0a185c842465d941a1972548c61d05b21e9462b4a8f8c3a315a546c4bf20952a1e27b84fb1f1d04ae025839b032604ac70e4a8580960e6c0c992fd1c3929b68a98f6c8f971f2cca34a398dca0f12471d2d7019200c2465c58f2ab91dd624486448e931eac43b8c828e3b1b2415f46c586065d4a2d5c58f02e2548a2d4c04331d10c862d594b480370c8400d945525550c8600d94e10b52006c92e801b0dfe1eb4bc182fd09660c8436292dd1efd1b1653f801b0676107c3d684b30dfe140402c86c5208a00f4546891721fe2664a3691050e3a069c184850f2fbe23543ba868b094a151c30484d90b4616da190c01b14fe12ccc7e83208e3b51b406884b3150a40ba362c4b3205a414c5478ffa896b245c04a803d2089017e33e87e6803712d400d950900be16a22dbc71d233e4df2271c84f0b6e638a25ac05f0d8a12d427187a914fd1b1602f87488aeb0c1cb3e44e385e65c72068c1b301a1017e955805f0aea138c3628a7f096642447bf84fd0a9201643888e3f212239c437f87a9119628e47db804302620654c8b82692132187c5368feb0b423e7443d84070fce467c4714a6d9efe42446098595274258142f64a39944220ec7f54a21a122304c98148cb85ae59f22baca7f09c6232c955805f096615d47bf80590b8e635c54944e389664aac02f8a7d0e2238fc27146c5a556171c02f469982e24ae22bac4eb0dfe1ea454888810e6d156e08a855a80bf12cc82f805f1b72006c2598e710ae90aeead0901e80bf0aec00d804314fe1ea437f93e3122e43fc536910528da0c246df81a700be04c48ae8a212fbe1a6401386c4944312cc5434699a1fe51b40d391050612016428089990f521bfc287877528f61a2c34c889d094a285c2a38a3880bf43fc53f8a6d28da069c882830900b214044cc801b0f521bfc46a8a9530224ccc510889d00be2a6e9639416952b01642598a93a03e4ff48484a21a1fe51b40d391050612016428089990086143c9998775113a1a6403e8a172805234e0e58a108577006c53f82bb09661ea437f85132a82010c02e86a10aeb15d482242bb94fe006c021805d0d421ea437f85132a820aec35f84b327c6245c48e89a312a2407c0bb83332736) (q (ReplayFast.packedGroup 6 0x11403191ed09b2142c437874911a6181c89c889b2bde1534bfb860921fa094c0e28103078a12041f64077912e01dc3ba864680ef00a433e83e315b620bc37f850b0e5a225c136804500c647b4399886f036201dc24988f91556224410f95ef078a154419a407783620f8c37f850b0e5a225c136802915b6011403191ed0cfa21bc1818153055601dc1cd829d2c0657ec1e28575025a045cbd681dc80ef00a456d83e3112e121c8ee8153036219f4417804500c647b427784d90a1621bc111853d119e15a436f813d0056042c56b815d0bc601da467c02915b60aac02298f8836300a433e83e315b620bc37f850b0e5a225c136804500c647b4399886f0606233c24491dd00ce15f41278103019206c22beccd70af9019e09780672bf643f22bec48915aa14f4579995d15ea15f46bf4af58f421e9484943e3912e00a456d8063008a0abc1f180808afb15f46154af3b21a359244bc02915b6011403191ed0e661cb426c867d0a1621bc466882f15e6191432388fb18d22aac44888970a7a00ac10f95ef28220f12579c0290cfa2334417872d0e66240c8ee8af18ede2b5667e9098919b00a465e8ada917f2b5445f88c7119a2fd245fcbc1117e2f0a577c6ff25d62bb62d18ccc94730f843624a01940230b412b42538726091c1298a388c0f485c26c850b0c0e15340d84aeb881e574a574cbe1176a03943bc423b8476617c81846198c4e18648164ae78c7640ec311903295cb423c30c909095c728048dc82568bc3178484c4ae19e423cac0b68f9e9557224444b95ef280200c4064852515550c5e18b862520e92b7eae381a495bb2fbc5f988ab17e12b6e76e87aa95b304542554ad7834a1034c3a455f8a16018c4378045269e00c42af8100819b1acc0668100959b011492648bb8a16018c4378045010248bc1228115020517be48185ef11f51d8e285806310de4d3c566434b969a2d7c1a58b4a8a8b018c28587630a8a12c2459c8b315ae233445d8bf695af2fbc45b8bf295ab2fc45f788c3177d231617682568edf1dbc4628d85119a3532462c8c7118a22fc6a548ad915a23146a745e18bc242c2237cbf908de4dac5e046118a1615342d184b10ec618422d2c5a52fd921be40f978690c7218c43788fa95a7429431190b091672efc5e088b317892b46481889110dd2b0611082ed04b922e6230845d0eed1eb6bb2815c822f5e4408b46efa5fa2b02305c8950c822402191c8b922aa35fc45b8d48853b012c012802b01820a7412a8397078a0c8c97c45e189863c0a2c2c2a92802093a2bad5ab2bf2492a2b8c0c30096531407f43d9a9c200a211dd0df0bc100a600d857100524202078c439086e0f648ba4029847613bc080850b0dfe00a43d486971926463cbe480f126a900a601485711dee00a426299148ae300a42b8801b1dea478c2b8c23b0b0a1bfc2858307290615d400e80210ae226122dbc87d0fcd16163888e3f0c1608ec183858509de1bfc28784e90b461ea4aa085b68c1700a400d84c11dea00a42608ef9005208ec30584c12f9254247778f031df61bbc6f68ee28ddf1e94af289a9127e3b5ca30873a8d5753f47f4460b8a165f243d6458580523b72200c63520d50f960e5889d0c15026e02384ef013508ee11d90450476100411d8f410d5608ecb6383e505b2417a1f2c7a90a161bfc34b918f2a82417c6dc82f10d2e2e844d094010b0a09f41a786ef07ca2e5a2c2cb7f07ce0fa459f858517452b3e4548644959b5d940804ac9898a3b324a7c1932e0d1eaebc48ef68d5708ec0148ef704765e222e3c5c72b3d08ee014801b04761aac2608ee88d57142c3d587111c7e1bfc355823b00523b9c4a7823b8052006c2608ef50f561c4471f86ff0a161aac01484c11d9e142c3d587111c7e1bfc35584c1005208ec1608eef1dfa0b64144883385e22dfa11dc23b0f551aae3d486971926463c37f87a92a8213ac27486ab2ace20ca2e3c293255108ee2e3823a93cf58dc0ef47ab805213043d58ee6929f130c82547ab80521eac46fc4c11df11eae25f84c11592253c3d5850b00522b3476888df0c2e162c77e86971dde324c44289e691bf142c77e86971df63bbc64988e711bd2b3626087ab00525b1c77e49e789ee4f8c48b89a313cd2b2e30184b0959349dc3d54ab98a8e17aa4f3c5eb134b151c9aa494f898200a476548f389f643fc4d18b612a951eae014801b0ef7130477a423180a208c238dc2d92231160e0a9956c8a7f26940574029a7964e7c01444b59ea620847ac423b8a161c6c3d64029847600a42e384b48053160c014823b19de14fc7f581691e8112d629f90450a7e3dfc014823b19de14fc4798feb1e82424482f91e505b212d232ec6030ef508ee2c1853f00521bfc11d84ef28aa4bac82f8f7f211e16245178feb035205aca8497c91f6e42649af92790ad908ee29f802929ce424c2c1853f04763d047bf8feb208a423c0d48177007a529448e8951138218b4a0797b6847714fc82286ff0a7e3d048478583007a529448f896912b2497482f82d905125cac84c87ab10ee5afc32e823a8b0714fc2c1901e8a9f253c4a6893f21fe54a229fc029156e153c02098430a9e515401494e70b0614fc25f909d20ca18c45178ff1192e1e94be490b0909313dc31297af0a8e48ba2a7c54f0052539c7c280290a16279c35688490a9e) (ReplayFast.packedGroup 6 0x5cccbcb86d0822f00a4126801b04ae22fc4388add05e2045c12782531ea62d54832425780520934178801b0e721ffc342882b0cb2195c1d683ab096d093600d82fd090a1ce4ba6889f22723542014ce3d049a006c014918b2ba60bb48b48457295e0ce41d6840f04ae22cc835971d2f8a0bb4ae995f108362b841a5425785da574c8cb8679082a095a2bec1813215057e0c0815e849b15f4014824d1c05169601a8ef68afb15f417c84852be617822bec01b0052462c24282f91166088438286cd10fa45dc5718ccb249915a673c8dd12bd6383a2b2d0930f0e425a191d1dd0c8a0c8a2afc62f0c46426a014c5cd005109b65c0855f197e09b22afcbbf06862eba254c4eb09ce167c2ce95ef0e6d0d8e38282ed0e79094e3c387a120e5093e3d28aaf0f1a41fa111d16900cf128ca5740298036019c014836322d100a603383030052094c6bd41b18362574a033d6f300cd01de0c981313105019e014801b114a019c6a88ad480cf0c0c6bd87390cfa32f4415402986065ccc25483032f2e5ccc32f83030e7219f433a9733003600a403b8847090221c423a940123ba191411180670afa43ac12796d50205088e07285e080ef0c0c39c867d105247743228af080530c0c39c867d00361214af998ed114a20a46a885e08037088c014801b00ee5bc49114551b186290a2a2c6af0b9100b6461802c862b64ac18a4115870e0452293d139140113d646388ac890713ac4ba40eb916e03aa1b3c50906cd11c6357984e88ab13d4543442189da2192103c2070ad10d8e1b1865287fb1e1423843f78a062e421f6c4f70bb90e9627c83a487c733a493843d9811231ca1d7c04b0e4d0c560d083148753088cc42434584464eca19acdb90e010abe3c789b8853b02242ff4297a5ae440a106c20d010509b61a28ba884bf1b940f2424d882a574a121c2432bdd091657684e884870114157824511c6040a120c04500fe32e496b410980ba02bc9238045075e0f0c08486e504824d1a111c077153d06c6204924c822f2e8c5d288ab174d045642585270fcd040654a908080ef00a403b81011b8a142c34b8c93107a1ea437f918f2a8219e4111811506ce225412f86e9275a1ff4a098a350fcd04563d4850b0dfe1a5c8c78c932a8219e49828223299a29bc42688d9302e2b44158825f0aa2328a080c0770f521734014407780522b6c022934f00ed033630e906280ef142c56d806310de00a403b84eb04461bfc43492eb0b3e1674af7829680fb59142f540778052088c28586ff06062b6c022806310de01dc51e979f00fa040432781151472045c155849308aa114c13680cd2ebe18442db411786061bfc12b88bd27561084204853d2ec21694a1395ce822b00a451e864f008a0c0cbcf850b00c621bc1118115113a033408b87e70a9a595208bc303073a21f421984592ebd04560148a3d0c9e045c157804506065e7c14f850b00c621bc11183c50aa60d9c0d8887d10d604543f341b1aec2660439c411780520114181979f0a16018c11186c504ae22f41ce807b027a5ce42a983f7036104060148adb0a16018cbd340cd8dfe21ac1fe85a480fb00a456d8077008a0c0cbcf850b00c621bc03e810108ea040c0668063008a090c56c41018052088c56d850b00c621bc03b807d022e29440804117808a0c0cbcf8181022e0e74121976507520fec0df815e822f060402283032f3e097421d8431005621f41fd87ad0376040a080c07d00522b6c022850b00c603341218a97006103360148adb008a01dc560407d80522b6c02291f500ef2b6c03b811700fa00a456d867d00ee0c0cbaa850b0dfe1d0c3258101108e08ec06682ab055e124c227845504da1cac574423b84762b9c30c9923205d034606898fb1ee9091e1238f83204606a47f7424781a23dcc0d68f68843f327c64e88ab1935040603b8adb019a00a4122810100520c0c12640cd80520c0c56d807700fa5d5489c80cc822b032486240cd8052088c33e80450ec632f418197550c96018c10f839b048e033408a853d0dbe159203ecadb00ee01f408bc0291b72142c031886f15dd0406435855e80fb00a418180772eaa19f456d807d1056045c3228029066a0c0cbaa829d0a8a00a4181975523ba091419a872b0e860404574433586061bfc575873c853b00a4181825395762b3208bc029060601dcbaa864504a636e408b425380520c0c03b8adb0e56094c126c24d048a10cc080c1011096157a129c029060601dcbaa8adb0cfa01f4415804500c6088c33e8763043e0e6c29e86b3019a47340978564843f0c0c926415d8a16018c43783cf21fa020208bc029060601dc56d850b00c621bc37f873d10d657bc03b8adb0a16018c664407da272057203bc0290cfa142c56d806310de011437f84d90e5a1ccc8f68077022e01f446a864f112a1d1c10f882f0bde09b465988ba843f2b6c08b80290e5a1ccc022806323da01f432783ab090617bc1f588ba80fb142c031886f008a0c0c37f821f04da019c03e421f80c60114c52824d0876083403e415d855e0e4c240813707d9045e56d80770e661cb4014867d0a161bfc08b88cd105e057413683d923be124a0aec029008a018c8f6873309de19f4285886f0606088cc52824d049e10cc0ae80c5018257bc1fe81028363154cad6415d887610cc29e9749034a2dccadc9170822f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a616d84fb0f3a177428b8ddb001726bc00589a68fbf3d8486e87638c5217723a4d063214e408c84882670e921f7c3b18829228a1e7409d8b45024e048c76d4829a9ce20a4b359048905342a431b83fc8e931d2485347fd862260521fec2db2bb226a44d789a7238e25a44e68f831cf60ff4c3c47df8ec642443d6c4b3210a1dbc27a47a9a9fa3fba3b7c0410ecd1d8e83190ab214e42443a48763046a1dbc27a4775922e002e0058969139a0ff23b7d4e7307a1e74824887917e23d1416e93e3123e27344b489171cf63e0c1fe90a88ec71e748118f4505ba12cc84287631df62e84a6c92ff0612247c4b48355050e0ba4824476389664214286879d29ce5484aef84b3210a473431b90c50abd1d2684887378f3a0992399c03d0c6e2b12226c637192909963238bff17b5015616e87850dea0c4428389e5198a447c8d891fd28ce0f443ab82652bb6015422689e08e4f088435e47018a1601343534627a8ce17fe496829c8acb05c4628455f9e8a418c64a904889eb130477d442d8a0e512218acc6d062a424408b88a90c9608ec18a801b0abe42a2206c18d09d6027218ac3150e0210b408b801b1152193427a4315885a1c0445481170c4e103400d9097110e006c84b85031ce20bf418a8fb7278e3fac326943a881b045c454864b0e0210b400d840d09eb189c454905f212e1e3c23688870bfd103608b88a90c961c04313842d00360bf420684f5110e425a27ac8a90bfe360c231918b2d2e1dbc6558372881b0bf408b88a90c961c04313842d0036425c84788870a06103427795090fbe3edc0ba93c718ea062c7f5440d8036425c28188870aca423c454864b0c4e3d040bb98ed114a31d49dc9045007a1c9c627840d083613d46c447279e82162c7bf81b32e2e5292380c42d022e407a37fd7951d4d0fde4d783f7134d1b9600d9028885b045c21687a50dc91ba6b1b853e885b10b408b86e591521934374442d8dca10b408b801b0f1a13ac7a5902920d2515417f8f0129563f04a0c94bd1fe91b9608b88a90c961b94374c62317b51b9608b842d00361b943c68f4b264a41a2372c78d09ee188c7c48f4b214240a483481b328aa3c04980892912a2441c342d5091f8109362868069110e13dc31189a7049a56944d183090d1649cca9884b08cab210c7fa442d98da045c454864b085a188c2afc78d17b510b6216801b20d2054c207442d822e006c21684f720523e2485095e5036605dc6d3442d822e1e7c00d90291f1241a485090af096606cc17e817721164d8c78082b9038e0004019940b023263e20e3c1770caa2b1c4279732822f31b408b81c71cfe095e3888e3f096d045e0e39091038e37b47a281c70036045c3d295df0abe426c7f795eb02e23eec0c98b5e822f045c0e389d920c5093e0b89756838f10b40e3878f110e045c454801b0e0a0bc42f488a517e5071e0e3811713b2417a126c50d00d21e343118503110e26bc4d395a5139a268c34592df0962134455c41c7849e10b43c686230a06045c454801b04ae13ac12688a52d2e1f7c0e39273096637b41818f3f192a410a126c24d0859095e454801b04ae2294b4b96f684af095c216424f9152045c21688870c461e343428c6d0036093c4529697038e49cc29446cd914a5a5c4b6442d803610b484b46c580620314af7442d885a1e9427b8623003637b43628c951e951b1600d8117085a188c27b87a5209e0c0c362971d21411b166f68f4b0a2e26a448c84b32116143403483031d261c4471f95eb1f820e6c3628f01241a4894afd91d08d8b4c34af88ff48d0b276408b442d822e006c4ec9068822f10b48488ded0d0a045c21688a90e2238fc7a08f7f00520c4482293e31ce21c4471f891721fe4f5c25b8fea822f10b408b905e8d0b10b432cc01b212d194e17980ec885b37b4636842c8c331e94303c6350bb917fe6c188711a911786188862309ee1e3464a8517134e43fca3393d712b50fde4e689a307ed177601e8ac48b9318bc64a442d91521c4471f8029022e006c2af95df075a1e3428b89a9123210b48318f4527c64122216c55f0036045c45487111c7e00a41d6878d2bbe221c178842d03265ad4127442d8e2238fcca88569096e0d4c216975715423c4a25bc2f10e0a0c8c81b442d86a65d5c79243ada0d23d2c7c490a111ce413a08bcded00360eb408b440f89823c021d6c8a911025e0c0cd82fd090a5e6442293ad1aa10d2e78084c3215d09363c6973a822f093419d841f115263f408b43238302094a190d6052a2d094e190842c849b09348478f411dee2b948488f7f0b16169402881eb05fa094c3828feb2a6652fc9b8424d890a093212bc78d1152188c443824f8c8a360a126c01b2bbe157c1268517134e43fc1278ecb1e263d14acb8ec119c63c92127c01b11520cec20f80290abe577c1268517135224644d390ff04ae26ac48a803d2eae283c1918ef9049e36c4af597131dad0c8e454801b05fa0594aef80511c52029418481a706e609f411c811914c9095e72290471e6e3b9caf5930d1f5a5c4c7ee424d8036577c454833b083e00a43c690a921423e247808f4b1d26413c01c805103d63fd40c097132e32295c6a241178036045c8c58485049a0c8a129d08f1e8239c40bc81711f6e5c4c7f5424f9dce3b2c77c8edf007a4492126c11710fa20a208bc117060e) (q (ReplayFast.packedGroup 6 0xf1c41393890c2627cc442888911f6213ca5c849917d62cb229fd1e1003a58220f7c0d51dee423c15d82671efe01440f7853f2fba2a0a29fc26705760354b0381ef91663dfc77b908f00a2411416d828712d6425c38585050b16170434b850b260e1dc41848885014e24a44e493550a8e18542f540d58576099c06a960703de3dfc02e80410602565404b84d503164894520853e83df423c80f861b0b16028428281b3060253f47f581dd02d6153c0ff84630c8e07ba06ad08f0b16411416d884b203e233c06a908129ce1dbc84b96d71efe140c37a86cb011224944bf82ef157d0356847901f0c360b6c06a8f7f0c8e4f2c17796d71a19035606a901e919f411416d909302861e5c33382ef1a21212e020960887633104be286e309b64fca15dc26707620aec425978b09ee12cc8418ef50c2e227a425c2bb0762099cbc588458f3a13dc16e84b32106185caf296e72bd6325464289a932a63ed48218033123204c41cd817d0f57024c0b88fe88bff17fc8fe42bb8f560ec4133908f1e820b7484088451efe01644258a9322020aea425cf41210221147bf82dd109641149f18843122d212e8408843122e53dc0498fb702e204c44254843810e43fcc8296c5220a51b47f586f31085212ebd68fea908b13f42c582dd010e0174422901f0576186c48b89a32ffa5db484b484580ba021c425904527c6245c42291e1212d212e16e8e7108e25b5c45e47ab876217062e08ef687eb64e487243b187ea0ec43ce826709ee1eac7a1858b2bca269c4678f3710963c4c1ec8f4b29ce050cab88be491c70ffc21a484b8f3a3d0caf289a71346162c30b806309ee1434bb68f4b2a42212c75248cf8f3a3d0caf289a70b16185c27b88cf1e260f647a5850b0e1623cc0db95c71e49233e3ce8f432bca269c30b88cf245a3d2c37a864716222c3c4c948d9957e2af4ca448cf9ba2614c7a58a5310891eae1fa83b10f3a099c27b87ab119e227482348cf85ba021c3ce84f70c2e162caf296e72bd6325464289a9201a3eb4720800912326524049904f02e22ad47ee47ab85ba018c3ce84f70f5639d446781091f02431430e8ca5190a269c000803b21fe3ee49d080c31fd9233e3ce84f72042585caf18c851352001401d893f30763ee45268fec8f570b74043879d09ee185c2c595e52dce57ac64289a90012000c48c99490de6024c0b887ab04ca233c7e08a4f1fe9233e2859541119e23566e388d3861231c2467cf631be21b8a3d5c6af021248b481443f58f560ec43ce826711a6294c52a88cf1e6e3d0c7898ecb05b60a1c4c9805109860fd44b586f31e8e0c249838f4a919f099c1d887ab119d234e3ce84f7119e3cdc7a18ecb05b60a1c30b95e5135e269c4b489a306aa0c2444d48cf89ee233630e88c78f3a325464280351dcd1eae1d8879d04ce1eac5298a5511863d0c7898ecb0c2e162caf2899300a265244d386f31e9643fcabe8309260e3b72461c79d117f0b7445ec2e917411eae1d8892304ce0ec427b87ab1df200d464647ab810e13dc30b858b190a002401a9949245a3c021d8c7ab04ce0ec48478f41208a4f8c48b80871176539c4229096917741140a190930f2e199c5f243b18f56018c88183b08bcf179c1ec484b8d16151c42543b18f56099c0228f41211e424c16e87971176407c15d861b109a245c48e852b21f625441d888bd1f6d0ec6bb3839b07623faa45ec3251e8122ee7a082dd1cda011403181091efe088445d891729ee024c7db817114e23faa45dcf410442018cc828feb158622b61928fb68f57099c3d588b31e823bdc45690450a1a01a414391732dae596a459c2c1108f050c84990450f2e21923d5c7ab04ce211c45690e51e82423c77b901f034e0b7415d8177251d211e3d58267108e22b67a0908f1dee3dfc2d295c30b16141448b90ff07b24acccbd9096908f099c7a0908f064a3edc025839b0326211cacf415f87fe06040af815b09be22ae8e69520846300d41184003800600244c945e7a362179ca3348a58512199ccb8489f806a321244ec61d1929226eacf96db24e5225ea97884f07c5224664a8a8c828f04840a348718c86066c24482b72b0a59c410c486ba4fe4fca434d3870869211e8e6884701fd0b0e1f79316856f190c43c82b683bf0b0c0ef48658cce55fa267c3251f91004e3c282870072133c009484d8b1629d2425c503134626cc2f6932f2e3d211e8ac80f6908b1e1437a8a55286d210e18481a70721004e886897d002627a211dc23b17b520f641491e113de0ccc8e048298e1647841998a1b004e019495b97a3244d1eb662497388e93273498744f5a14a199c82441098a1a60040848ba084cf424413389ac87fb0b7414494c284cf418c853909104ce1d241fe92d309e90ff684883fd09ea08d4a738f451f0620ac85443fda12212cc3a49085105213d2133d0a704ce1d2484883fd09e9150e9ad945d0a850ff63ce823500c6539cc1e92e52152412429e83fd0d0315cc5e64267a1221eb484884f5214e42443a4826710521a047c1482b998a09f44154681a9ce1a0415990a91e8a20ae18882dd13ca1984375868b302a27c44fc8919125a4812414d4d921ca5e5473e832f06566032340c4fb0f3a1a0479d905920b60b743efc62906225a22340c79d0fbe0c444148f5b27c62794662891f0cc209f44e686810dd5) (ReplayFast.packedGroup 6 0x54dc4d390ff11863c4c79293d706120c446388f4a8ab7078c068826709ee004c527861d2a6e26a448c855b0ace3d346e8848905d20daa2b3c2dd291d156e2d085671f850576081815c88a313dca9b89a721fe26a448c8c85291e00047d293fd1ec510f64ea908c83c7004c40181e287e31dbcca941e383c6034400982670f3a13dc25983f108a210f431295e31352269c48c89a30ab63cfc7928cd52f5d156e3ce8c952a3a3f7221ec79d09ee187421e445187e2168425984f729e65984ca884510c4a321479f850d11551146b30801f03ee38d4ca9850d0fc910f67978c9520190fc63ce8a5314aa4f2cc0483a120a23d347fb90b727c6165422843a18336190c43c8489056e459c47f83a110d1078e068801303c64b4c3ce873703c6583c00941e381a21e7400985ad04ce19a42ad81f717421cdc0a285a1031e4bdc90383ff2cc22edc06580c703c60ef421e845d07e240d494f898b10da1fa451196b317e11cde0ee824716ed16a639b92068ab712cc3ce84f70b52156c2f890511e9a3fdc7c590b727c616541ec89168be3066c27b86432b0a21e424488ff270e10d4037821308c25aa4a60859f05961354a9087c71e7d156e2d4866909ee641c2ad8e9520a23d347c590b727c61dd4a8045a989661e742f885a910c3066c321958509120adc40082152396218479f8889a9ce20ba430c4f7105e539c3e3c89d208519a616d82dd1e6d17c62ad85a989664234a738cfc8ab716840cd887909120adc27ed4f30b51034600984fd2b2613f40228267002642640688f7f0ab6407c02e8f41245a425cb6b85030dea17c47f581692a3a245c87d94412ef917c616e8e71031e15447db817305d231422a8c0c33082154227ec0131006411416d8267002603447bf8e6b1cde16b47a0808727c6247c48b860f139a13f445d94e7212e5b5c75285030dea4434a97868b0cd219943a988892d9e1264c224591a9ce5c5227ed0451e82099c009909901a23dfc2ad93e3122e268c48f860f203e01747358e6f0b5a420427e8591212e18842a485f08b23125c04382db2ffa082c886952f0b22273a2add2d31e820b740afd2d31e82190c0cd848922ce08547db81a7037a4c0c7f540d18026099c0af855b119e420443080d10f2e1f1cb8a4861a03e06cc2828e6b1cde3d0443082dd2a02245c4b489cd21fe015405488d3212d233e80f81b328da249448c966b10c1034627680a101a24902430d01f01423d048ea951d1f6e3fac220c221088248a22add01f03661414822855b10060b6c7358e6f1e824f8ca80891712d2273487f8a9300aa003c84b83fd0f8f539c849455ba08a407c0d9908128da249448c94c710063d020afc2672132004c3e3886125a63d0416e86430ab6539cb6b82e902bd156e9698f410442011416e90810ab615241748b9a90c34264430909290d715ac63548618c8612e484080632b0a21e424482b7171a0ba43f188ff2ab248bc9c347c784ce004c9698f411cd639bc82293e3123e245c4b489cd21fe015484b88bb29ce420402c946d27421dde0d392071fd51cdeaa996608e4f1894076471580a2660a355d7bf0a725f1411082e90dc621aa2d4c3a111c5159ec2c82ca88831684025818928b6276a086d20708820434b30444183c62e64cce84408a9f0accc7c444188ba09b21e1c3c30b510aee021915128b6284a068c18d01a207745bb415f9a1a16042b385731822342c8ac8d028027099c00995a3213e425430b84f7096642240af8f870a1a0aec8138441215a1dbca7395211e9242cc75281770f225d5c64a80330e4e4132220c4bf21290aee84a84b3211238fc0af8f870a1a018c747909f244a491c0e184bf215a1dbca428f49064a3efa0afc4b32112427c30b84f70b16057c81381b301da42cca73850b215a1e8c28b89a70a9e65da0afc4b32112427c30b84bf215a539c859879106225b7c63d89a71fe643fca3381a702bd03b622096de80fb000488f40138576004c03e87370d560bac07688de8d571e7482382db05de2e822f5cd050d5507be259810080fb01f4133801305761e7452a81ee80fb004c03e87368b8353f47fa454f8de623ca29fc4b31ef901f6133858b0026185c3ce82bb2bca26bc4d3896900fa212c2a7879d0b8217ac29f94d914aa294c18499491e02241482745eb8f3a3b447bb82db050e0d5418493091f120bbc46c45c189663df40bf853f1fd22954bf1908a8a9f0b040a1854f31aa2e2a1a5c34b081f1dbca738f888697422c9e58f7c80fb004c25982bb1096488c133879d2bca269c2c584f707b2268c87f834b081e162c30b84f70e164c1c34b850b06121dc4abe8885009e01f21a5c79d2bca269c2c584f707b243fc30b82c10696050c3858d7b0a16153cc6a805119c2336c55480a710c20c2438a87770b82235c67545c1898642c22a7cee710ca3bf21b6d0ff0d9507be529899305d64d145d081650e2e237206ac50b2fe1004e15d8267211e07bc0099607203e497c84b96d714aa1bd428194fd1fd605acc11895706da26ec7db83ef2f765b4a009c1ef01aa3bdc84782bb04ce41144598013211e407c30d82db097642041e396d705de1f1a1e3c70b06664c1a009c17f1fd6022c35482db0b1642647368e711cd639bc29f90972dae1bd425d85030026420433286690a1a53648728069248e0cac0e1938323de))) (q (ReplayFast.packedGroup 6 0x428221ec4f70c3a10f42b4c7912dbe32544d396f10c2910f6098804309663a4c7c4908b2142153cc7c904f054e4f8c48b990503763fd212bc4f700360d8c38a843d0c3a32942b489a721fe095c1a99757000200ec88f8f628e2b006c1b184f70e2238fc30e8ca5192a269c30a8c69005118563888e3f1eee411c722855db20a12dc7ee43638f221e8c85741bba9fe05f40df81bb3311081682f8019040a0d8c3888e3f213239c43744363a1220d8c84793351159133e43b85cc840b424400c836300360814275909910ea424c25c855d2101081600c83630cb2424c847878b266a18547db853d02f214cc63184b91ac2081484043638032426482f8363099e190c43a8ce90e2238fc374c19b04d1133e32c8f7f2de242448479045064a4f8c7db891721fe6414a338feb034e53fa1b1c01b099e425c7bf90910c8613ac43a972521260d8c3c583110a0e41147f582d9051206dca4644cf9efe424400d9097211e133c2d4cc691159133e18884cf2192414c3c591f8899f0c442d484cf0f1647e482245a9a08a04c402193e3122e43fcc829467034e45747f545a58972040221ed5df215e42a47e0843d2141164611193a88abb5364752913b2ee113f617897470e7112be2599085210e420c7da843d8f462d921e9d05f23fa3dfa133d48101250996bd7962f138d006600c801320cd013693c91068033004c00c905f078e01343b78392809b0994009906104ce0064026905f202218741e38f7b072602240d983d303ba3f842ca956d29ce5c548348a8b32910f4eb07839284cb013400983c720be16b41328392870753f47f04265a0be0e0c13243c78a52417a026c01320be0e4c425801980263cf421e80130726006421e82670026187427b841f09660134220901120ba0e0c28b89a912324754a638fb10ab640f2026c61d0a520f1c026956d29ce60f4ca78f7b2e2a64dc62b404d8a5218740d083d329ce60f480882bb03ba01340d6816916910f4e832879505761cda1e3c2650f061e541d0d06529ce41a21c1c795078e1572001c1770c4a13dcb73975711ba1c5c0014019803210f400983928033099c21e801320d63cf420f80190c86122443c88ff07a60fb415b95850a520e0c1fa887129ce0e821c1c0631002066c1c184618fc612aa1c1c0430262084c2308383290a044ca904383ad0220bc0be91ca819b05e498c404d9ece3f6c7f382df007a013200cc0cd008604c49408018819b41841928fb0803313dc29490611ef603342c580191fc255ac0b88da7097e41942c895e48033064c0988043083e293c1c18019156a05f4c9b998b20d25c5420888d88577063c2d082ba88a3064c10c443d8026417a1f6c4d509be0b2a1e3d4e720c90e4e2608eee83c72074257404d8f06315a00cc0c3008604c4b8783828027099c0098019216a42540f1804d204e53f47f9966d008e01047df94191dfd078e84a84f71e9212cc84481e3204e18941c98ff3098205a477f810d2c690e4e813862509ee409c7a484b32112481cbb481a71f7e09cc01d98c92eae04843c887a301a23bfa0f1d09503c612cc84483930f221e8c85990ad078e07921c9d09503c638fcad19585056e200443c8643091223fc0cd8f49096642241f682d705b2556421d904d270e0e4c44443ed896642241f6810927960e821f6cff310f23d242598f8727b63efc5c688610be1078e15b84890336190c43c85a12e4a136cae384fc821b1e443d180d1a166539c85640198026593400c404d8c8621e424488ff09da0b2c0cc82ef009a4e1ca9f401981a2006449182670026034400c81e3021a10f4286806921ca1ba413380d10032078c1f68012887b12cc27b99531dea189444f43ed85ba04343ce8a5509ee22f4bb488c7107a6544312902932a60fb43458ea4821b1e7421e879d0e6e0b745d082e9021910f67978ecb0e2a3c4a0f1c01904ce034400981e3087a1304781443d924621e4321848911fe56140cd843d270e556421a82e900de086221ec4f7245a23321f5cfe92f9e422a0f1c01901a2004c13381e303ca3c0c7a68ff71f165b6497f41e58336190c43c8489042a61ec47f846103c9078e27b81e31e063d347c592ff122e43fca2f920683c716840cd960b0c86122415b88710432209cbb4813e81db25a44e690ff00a90066068801304ce426477b8f4105ba487c48e89510032407c07692931fd503b606882670026426400c80ed031e407c7a088292ed25b5c7db817316bd00660768ef71e820b7490f8917010e00640f18feb0b2a48b4174843c83c7190c0f180ec8033190c0768ef71e820b7490f891f12b2245c2d28087208a22cc14383eb1fd616540cd8879091223fc25d9081078e425c9c385030dea10d44bd838d003208da21ed0972dae140c37a8abf12f50fae32181e393ea06f4c0382b730960fac8b140ed9dee3d0416e921f122e43fc7bf85052602565c3bb40d180260344ac981e281a3078c068826709ee004c259843d03ee1874a9b89a9127e03b422084510b523c9479794610ab63c6a2d4c4b3088213dca9b89a9123207dc16e809302f6156e1cd805d008a08841748cbd006257ecbfa4451896611040fb88a088835e5473440ed8f3a1cdc22084511e263cbc07685a91e95114616e8450887b034425981e30f3a004c133855b07ea10f22adc1e304ce034427b855b0c3a) (q (ReplayFast.packedGroup 6 0x69c25984fb2a022734841856910f223fc44291b12115090e0dd8205048616b409886410326122410981cb30e211142b59648848716b40dd81310c82064c244821303960714c388445008608149e7855f2f16018c2848243290a240c480860b10e6180c66c84b108561054341966f0599157e2d681bb026219040c984890426072cc3884450abe15ae03185090486240430184aa8abf08143ce81bb0c82064c25991531fd205c43148c6e89fb06ec32082050f3a18a45ed44dd89663fa2257c64102620644aab42059096081223ed31d0e2647ec44c847d0dba2402102c20520bd0e1ea9084dd23f508161028f4084871424021813104260714a42968101f6200466c4205840a06ecba290990abe06ec1028243211e4f3c00d864110ee33a4244890311fe070428488930e223edc71f8feb29ee12bc1788917034e1ce4bcb90fb0ffe1824989854d07de467c27e4243a79e21dc320848911fe2264449890319d221dc00d82430b9a1552121c01b2d02155475a804506060e1c39c82432499157e0dd820510ee190424488ff00364f3c098819318d2084c30186052a4215562aa93e3208913762a9854d08c31a5434d91ef09ba0dfa1e6c5331f6d0f2e44c8862840b417c7a09099040a4252153d66f23f508160dd85f103760f2c10282a700c614241e69097198a09f40e0816d094e3f1cac28461056d129e021813131f10f3624482dd0c82024c48f860f139a129c84b42a78a124f3c1538f950abe12243c293cf1bf237f416e86410bb6079c049891f122e246c48e860f21f64a0ca97910d109e216442988ff120617fc7b6858f0c2a3d9401d853301764da4989953b01be036422383cd0ad604740dc899f129225c44c68665071d1856098819304263014637860310d517fe2d691530302544c4a388ea854f0a9c0bc817103823e6c80080430262331413e98f8854f122416e86410126247c30789cd03820a9c253d52f30da46c2153c2dd0126246c94184890c8240042c782a71f9a00ec299952c854f3ac4031850910de0b7409881930426069c0e281cb2bee521405b801521b2297c1fe9056840b4f3c10281c11efe122416e8641094e05940b682a710f223fc4428fb702625a2c0d390970a0e46c44e69500854f433415390b8894f122416e86410126129c1538267219a069c2cd83ed2b0a066cb4591ab0c1117c69e78f7e8aab245c87f8576894f245c87f891f139a25a42aa4205a79e129c102855f82f205c45368f64894f1224320820502e2070480082a71ff1081632093cf03820b7404984890abe129c10281a7026227ea2bbd09707a642022aad0c11d323a7402a43cba12a0f2c0dd855529ce06ec32087a7211e39b445d8997303a07140aec04502b9155616e9323112a19043d393cf09125f2c43c8eab21723e4428085550e1605b438c8fc7122e1b8ca6390528ad3010c4db43cb8376225432083cb29ce122430597cb29c621cc4179095197a211a1e5d095264619043d382dd09125f2c427856907963fe42c78171012624744e086990b7a14ac2998fc50262064cbf98bfc8ad30b742b44451826211422b4d323279e3db40b8858f1bf61224be5884f112a19043d3850f0e1638143a383310ad216f44e189212652080c7b286e31ef115a66fd852b0a6626547b243cb85ba4c8c44a86410a0215540b681711c3e3e6c38586e30e320f2c7ef4555912a190428082670126069c48b8a5d14290a9e18886f50f0a01648fe9249124a22148e38c5f11fd08162aa820529ee245c87f82a70abf247c4e6860f122e021ca97884f11fe22148d88f8d1a3e3db2102c03b010e436c8608f9520020b7404a84970a02163c102976f122d15567cd8fcd1f8a3d947e5858f092e17fa257d4f7122e43fc87d93692002519c7b644a7a182099c7ca42a79f2647f485f4205a652245c87f803b010e43047ca9001092e0164a5884a6837700646f681ba840700f4b4e41bb84063cf425782030032006c38882051c7e06ec2758f4d1ba23d2c7a282690c8621d43c8861d02ca06540c18f1b1e4a02ec153843d1e7e15242aa8d78854f5b8c78941bb8406006400d8205095e3d2c7a18791037614f46a98bcc83773d1499a813100861e446e88f1309660c4479f8c7b31f23c9415381ba895f080c551820484af21d4b9242059e82080e00c8711040a38fc12b8203087a14a400c801b0e22081471f8257040610f44e884b3211642143c8861d192a12a6b789042887b0174bca980e84070814ab680190406081400d836319fa27544d6420384ae081400c956d00364cd429e95df06c612bc5e6850d21ca0fd4ccc994f06a62d7cbab82030aee2d1212bc0190e22081471f825709d610f4835864310ea5c94ab688d1032a418cab58fe12bd23ec221ec25700321c4471f84a9087a39fc37490aa887b081400c801b0e2238fc12b84a90abe1e4421e455fa16e3a4c37444a9840a006412b801b06c626b421ec01b2bbe1c4471f861d192a12a40cd843c895300a4828443d896613ac3888e3f0c8621d49e48ce92e4a12a42f84257840a095c21e906320c23dec72c84b3064a41747d88043026263e42a782a7207a00f40dd95af1fc106ee0988043037510f612b956d0409095e10280190036095c4d6909b2bbe42a431487912de2157a12bc2050032006c27b8257087a18742b48fc1064a) (ReplayFast.packedGroup 6 0x65641f2436986220fda084c07903761e9416e84b306d211840228559088a539c084854f0c6a3e2409884f91ec600ec642455988c20acc02282dd095e539c2a7882b02623f0401d872e895f12cc16e872f08e35f1401d8fb488c311c423094e708fa4f3cc90843c88fb1e947bb8f890c6a13e464a44718f4a0f2ca73882b0c0e413a1e5c4b30f4a181c821436980f212cc16e81bb0f4a11c41e5836908890426357810887970f2c9e7956e8797118403187a5135a0f2c27b8623192a145c12691e1209d11c616e807903761e9445e807903761864546446189663df482193cf007a321c8424445915239a47be93cf08e24214366973b21150f2e7bb8f83007a321a1b4c4bf1f0a3a0c08442058c4654da03cc07920bd05f60bc885726520da448e84d1315501e6425909503761e6c03c8f4105ba05f47bf8fb7279e424488c908f03364f3c848805d11524784c0490970d9a05b44438c8082fb01e499a8f7e80f33d040dd82dd040a213c42b817d211e39ac7378fb7291e247c48b8969139a43fc02a909721fe066c05088a90e16100c7f5816d14420f2c31f90812aee01e4a7396ca8807066c0e081c50a0a42420bec1bb040a215c84781bb008604c40be8feb1ce239bc7358193322e1114050879b11521aac82294c7123e245c4b489cd21fe015484b870b07964204a7390930286199c1f2c82110ca30b46c743cba1fe028428083ca840b0b7405081bb0f3608140cd83e51f6e00eca4791f32436245c26886f321fe43ec0e28feb02da28849d18c7f18a218fc0d38425042907162d081c5240d0f960cd82dd014206ec3cd804302621114c8b817d1ce23fac3559045007a531c1f291f3123e420437a860f212e1c94a73866721250f9628080a1007a531c8f989170de61bd487f9097079751b44ae8c12840b0b743cd8205211e0ade7db862b06d21344a9d420585ba1e6c4548043026208148478feb02e257d49b042058326454c061840323ba19149e888831b0105f645491531f3a05f48bc93ad082a10246a841c5834e0ffc0548309198d06ee0dd906b038a4b4c1028d010abe14f48518fc30a662f343c8879d021a006c85b41bb837619040e28041056e3844031850910de11f40dd81c5056e018c284886f1c22190402091fb2a4e01fc09b812f04de0afc08191ef1132538a15bc205038a4b4c0dd84af0c8201040f7853d0a52357425982b721161e443408bda856f1e9c38983bb039628441f285a30ab1071610281bb038a0adc1c3cf4d0036340428486ad279e3e2c83583870f2242da1c3ccfd21465bc431485dd20a10ade15b8205038a1c4471f81bb0a520e1cab642b78376071410287111c7e0adc1c38aa3056e071400d820503760f2c230438780c614244378641070d1186031850910de19043888e3f23f612ac2a9854d08c213f43c884bf1f7a090c356909c89fb12fc85743cb856e04c402180630376142443781c50e2238fc8fd8081095609bc2a9854d23de13f4a4286950dba0f2a27ec1bb00c61424255855310de07143888e3f23f6010c098808104de47bc2a6801b0c824f3cb1690eb29c61f3c44c8603185259bc109890308364a7a15bc20509663cfc10281c503760adc259801b21161e442598fb504865d1484142b7840a06ec0e293cf008604c415b84b30036422c7be84b3093f12a41f1c3110f224f8c89b891704fa43fc040804f223d0ade0f78204838b071410281bb20d614a4031850910de190472b956d2a4247ec2a9854d0d361a548f7856a848714cc314849e838b08140dd8243038a38fc259909f211242d403185090b36599431f8e8f097e12ac25690ad0aa615341f141c5840a06ec9e782b703761904102879d04864f3c25981c51e863cfc6e78dd11e26166c03185092cca12fc7a394e7095a3d2cb37869b0622349487e85811829071610284b30376190412181c5279e15a42cd85cd00c61424b3285f11ec637c42b3891f0c1e12fc7c2952129ce12b42a984fd1f1117c62cd85092cca018c43786410be25484a73882b095a154c2a68e9107c71a6c34a83e28be317fc2f88567123e245c25f8969139a43fc8578e811d0a01522ffc4fb05ba1e749918997034e17c401d856702da315c9fb891b0b0215cc00689328be312fc7de45cd85ba1e749e78fb51cca3df4734803b18ae04042c085731056422c2878895303a0cf4385874721fa307a2b4c4b31f72420c73b8e731f02159c48f8917097e25a44e690ff213a0154a7390a089fb1a6c44b43e3a3de0f8c961963a8487071410281bb09fa42d42d6936d0a7a12cc3209089021a090a27ec1c5040a06ec9e784fd1e9a1e7416e8fc30ad23e2a2b5d87130d115a601d8c58848718a46b041c58376090c8358205026219040c984890426072c0e298711cae14a428494852ad911d624084750789157e25992e72119090e10281bb048642d49e782b79e9a12cc8468f8b19fa20aca7390b6848708140dd82430abe190424498712c9204c40c98213039611140e28509290a018c02182b7213d157e2af8641091261c4098819304265e2c0e58445038a1424a42806300860adc7a1455f8abe190424498710262064c10981cb088a0714284948500c6010c2b482b7ab0a0adc89e80808ad31904c3881310426072c22281c50a125214556455f89664f3c7be82dd026219040c984890426)))) (q (q (ReplayFast.packedGroup 6 0x13ec2598f3f0efa3d241428f450a1247ec314868b0492145a142c4fb2bca162c1ec89a684b3045403e824589662a9479f407d822a01e43be828500fa3e24122832109f212cc7be80790efa010c098956f0f6a153c7c585c91eed091608a80790efa1efc19084b31efa06ee0c981ba80fb0a1408a8079079a096412296f100f21df408a8285079a096412287b509f60a9c03e9051070e47742ee42a789663ed4b2b908c848b1df41538369075a0c441e980630a1221bc0eb870522d20bb4862806727561cb412243d38486383c7dd916905da574c8628c7b00ce4eac5248f98875b090c7e04369856e13f4cb682431f5909661e68285022a01e43be8043026209643da83d30a9e01f485b83e320a101f627d862f12be0eb41b4807c87a712cc24f908a84b3045403c877d022e31a412c43cd822a13ec14280790efa03743df82dd079a0f4c01d87df1f810f4e16e8c58879b1df40218131079a129c2a7827d0db6331482785dd0c2e47ec28490a8879b0b74259908b1cc6399c422908501da454c3d54285822a12cc1428ab71ef90c861218f62850b01e400d80dd09e2045425984fb050a539c3d78845210a4234352862f10ae257c4748fe8850b01e408a877d050a12fc15bc2431f790a9e25982431f690a1603c81150966075c142810100c6142c43786e2850b1df412cc4bf0ec6412a0dfc2dd01da02420ddc1310086018c25386db23f6628c2849631239a03cc07c414fa7a2147c07c4115909601e408a88a9022e423c7a0814f279e4cd48488fb703765bc438d9044837701e499a8fb70efa425416e81be829f3d04043908f1cde39ac03c81151152045c3be8f7f0376006c84b850706225bc482282d92dda4f8c13e8285123e245c4b490ff21f60d5c2bb911f08ce053c253800d002224ec7f5835326ee261c2c798ef07e506ee7bf8f41211e39c403c81151152045c0eb877d0f824254a7382dd0376411437182b6837f0f340be41bba1024f8c48b891d10862704848936103823faa0d8c32127ad053e5ca8305146606fc26f82a6822f1f1400d87c2822b01e484c908f1e8204543da87af212a425c16e814f279e045c848414f9e820b747378e6b1efe279433080ed27c64ca482295a91f6d03b648f80ed122d04567a0908f212604540a783f50b89053e9e79091208a0b6408bd119266a3eda08ad0931e82423c738909900f21df47bf81170036425c25c996d2102411411091692ba60bb438290c5008a019c12c867d0cea1cb408a84e90a1216a48484117a1263d04847909900f2075c3be87bf212a0b7408b814f1f6e4ca41928917212243ec2878641112a4c8c7f5858f262628741f781a716a218320a7ce710dc5045e84a8f7f1e824114a4894c723f20ff426584d10de6245c184800f002a086c16a90ff21f602941f781a707224f7c7f54079829e01e40dd81170a121ab403c8ded00f206ec08b93cf003606c41e98f3d08be01e40dd83d3003610043c6906888030f4c0dd88a900f2045c22f8401003641a4830903d09f2090c01e97571f6205c4398445fa0be0f4e0a780790376045c28486ad00f237b40dd83d3029e01e408b93cf0036117c0d8c045115245a4ae9822105da5bc4033845b04aa149c0d884151aa1117e22f85db08fa28ac2848f430c5e1f6c4d489a7247e43fca3381a7172a0bc4792858f19da3c6c02181310326138c39c84bf1e8e63e436b91fa88fb4f3c23e87a50bb601f42aac607208d01f627c87a50c5e239c3ed95eb1352269c451891921fe01f4892445fa79e0eb47a580450f4a42841218fc10262153c27e43d3829e01e40dd81170a121ab403c8ded00f206ec08b83d300f24f3c02281bb029e018c284886f1152117c60482b3275a339222fc303003622a42938303115236e48b495d30442019c22d82590362354457686e687a706ec03c8117279e3dfc7a083d30622141c0a781bb00f2006c08b93cf0aaa14248fd869b0d1654842a9878f00c621bc454855f1d56414c23a82d927c60bc467b891f19e62734b37875b0756117c45b8d152236344a2afc3d3029e01e40dd81170a121e3c031886f0e2238fc822862b05b25bb42af82f1096e09f410685651fd515567a08f7f062222a453d909287a7196403c414f829e14a482f814f837601e408b97450376053c03c8117279e12cc7be8079003606ec08b814f096637b479f84b307a6420c27d84b30f4a18bcaf58fb487a70f4c2599153210612cc3ed89a9134e246487f911f000244947f443d38966422a0a7c0790aaa451c0dd8117029e3d049e78659211e42041e996131f6d053e03c8555228e3d0403c81bb022e454c2aa93cf0cb2423c84083d31fd624940b895d3123224fc1f7814e8aab01e40dd811700364f3c2b485551e8115a66f680788abf0b641788d0c8ab300f416f94c72436541a084d83d2ad901e6425810920ce042403c85592ada0acc02284b3263a41722acc0790376042472b8f3d207a64dc01e872f1ef61126ab6843d0a51042603c81090892118602284b32112587c159931c8893042403c81bb1e921e94826803d0c6a325456284f713210f96ac38c70821301e408483e5088b011455182b3263a5e2a1f2c1bb00f2042431a8dcd1b9e1e9433483e5088a3cfc21e94e71e261b3c7a5851706222584c3c8449135d1116259807887cb3cdc4548f470286) (q (ReplayFast.packedGroup 6 0x5ecc92786f305863fd2127c88713e508ee27c85ad03ce1f5c01d943f087e1e243c1823b049e092c781943d1df9093e7c2943d1f1508ee05084c10fda3c0c11d8efc849718c40908b5d08c653dc48c89a91236245448b90ff0076014427d8e2900ea590c184935c849353dc48e89510942441c76f423b90ee5dea0dac39b06065d9c0c381b51aae66c4bb283fb10fa10e210ec2f10e0a1cd2104c4ef05e21c143ac873f10ee045a0f6c3ff0186061cb5d9505259107566dc82f10e0a28cc1ff82d30056089411483392e420ef41d5845d02c661d426c887d32661cfa0ddc22103da0ec20dac39b0ae1057e08b864b0475057645487af0031043e28481d482070884ae98045080e008c1c58103275103be314824e80fb142433f407981da159a003c00720be01f403c81d7089103a6022810300f501f6074865300fa001c82f80e90966417403c8f3d036a043a074c07d00f203bc0748041049103a603c807d01de539c3e08489000e419c83486f520be3dec27d877d1e7a043c321887907da03a48fd903d0d161b64a6388fd0e92247a087c77d20c2090c0dd8fb081df001c1e340e980f2539c10487c080fb001cab6905e800f03a4003985501d2001c02e91e100fa01e408b815d0f7d03a603e92d3021e12cc00380ef01d260f479f40e980f201f400380ef2de2043c259815f0f8203a4c1e8f7c81d35bc406e82dd09660acc022877d05d247d407486611cc6092c845415f80f2001c07796f101ba043c25982b329ce1ebc7be84af2119043e077807d25a6001c03c8f7f021e425c7a082b3008a5bc406e987d13c9043e738800701de01e40eb870b18e232f494d8457052d03be03e8079000e03bc03c807d000e043c0f7807d00f2001c077815f00f201f4087800681e7018c8fd98a301e64b820aec4eb10ea190c0eb83032e8a57841659559270e167c2ce976111fa2064af7410fa18a018c0eb922f021e0574c0e91cc82bb018c285886f02b9082617480e881df075c08b87bf09d61c141769169068a128c19c867d0cea0f0486982ca81d3190c0cd83ed2b0a122443c952123f61474aac843b0db21a54407917111f9001e03e807903ae001c02e93cf23c225cc074979529b210f4286832b022e1efc32f938321fa190c43a859f091e0872074c0e900fa4b4c68740e9800e25cc02e91e1279e01f403c81d701de03a425984410412536421e850d21ca0cac08b865f038643f48e8864310ea167c8f7821d914e23f41f480828413001c07484b300ba47849e795df00f21df4821889d210903a6077800700fa01e40eb8209087a03a408b4209a08a0b64003805d23c2425c9e7909101de01f403c815f266a1ed47db90990d9a221c0cd883b05e205b462a415f94fa4202077c00700ba47849e7807d25a601e40eb87bf0f82037421e933513a265440778c850966187484240ef80fa4b4c03c8831279e057c848400780f201f49698007043a03bc10481b500f201f49698007043a03bc104806303ae1f04321819b07da5614244887910de54848fd851d0db21b6c34d88fd094e1504407843507f24e1c87e86030425082603c807d25a6001c10e80ef022e1efc074c06301d103be259877d1e7e3df484590431cc6399c734820932da03bc8434259a9f24ec210ec00700fa4b4c03c90451cd639bc7a08f7f212e0b64104821d036a39c4077421d89d63dfc18885070efa045c849864310ea0a24b92837d291a3fac02c8c132e4e4202104c0dd01da4f8a0f0c08332aa08220dac881033620fc37086770da6129cc5191fb22be30da077d7450a2a0cd2074c4eb10ea190c0cd883f05e20b2cac284890f9655542ce843b0a82558c07480430061001e03e92d300f2001c25980ef29ce1ebc79f8f7d07964232077c07900fa001c08b864303de561424488790a16018c91791fb07aa59c489e926d0fc5001e03e92d3003601e441880dd0e1616b43be81e7208a39ac7378f411efe00f4ae1891f122e183c4b4895921fe43ec0da908129ce045c84988a90512199c1fe949106b6001c392821d0df20f240f087f7080603bcb678feb02da26220dacf41007a006c06e95c3122e266487f891f12d2183c7bf8e6f1cd61c2c3a1877d220a0164280946d061a0c2c0d38a7d0d521ebc84c84031fd6304c0da863f25aa151c25282591046278c4c0846b10150966392871f109e214442a84d10dee55dc347852b13ba271405f899c84934c7436d91fb09aa065c92b41158966420a03ec84b022a01e40eb807d04923d0c259908307ea536421e90470612385484e424980fa4f3c08a807903ae1df412c83f529b210f48728309054e006caef824915460adc70a8ab2854f143402e84f10f7e1d943b084b105264baa12cc07d279e045403c877d266a5e2c25990851f6a13dc5b24249a1ca070c02e850d03ae10f4a6c9795279e010c09892ad04d665ac12496210961092635187cf0326336203ec11500f21df403e8f431f02092412c84bf213a1ed4b788555214509668508e731cee0454259908300f203740768cc50ace09f42538fb88493045403e84b3154e420a03ec115096601e43be807d1e263cfc27d82591e960c4412482a70f6a3d34317895f135226bc4d383f7247e273487f8f4528ce14240d391fb0d161b6c3ab84a709a23c6c98c81652e320d4a153c11500fa2a8a124cf4b0622) (ReplayFast.packedGroup 6 0xc1c27785090e06006c10486d11792168c8cf84afa70a3a92252c2f1107e0cd45e49384893f1c14013806d05a64fc4b61449d8e0a1a7224dc70505da0cd41a244998b1264b2104c70505e21434bca84ef04121b4439f989f2b3e210429185b6891f0bb4ae9916927522b045e48457331111f6aea865e8803268c200443585fa0f3443b87b90daa6202218c2f5315a580a1c9c59b0a1e217431e853b132e1ecc44a85530a9a076c3838392874b069c1d244018b1660e4a1b43d386ee60fa014c7b72ef621d401443978b961c1a1c9c45311fd061602381852296025c26c849c865322543d787708647012c8b48ac1072e1ae217fc4eb07790b9628482c389de1c0c3ac85790da1093e289832900d20b0c939415782ae0e4a11dc221140e0ba4191965c833f281cad48a1f2f51055e1279325098208ec77c824f07a63bf40cf801b1dfe1e54a658ee309663bd428582ff1df6578c4d4893f09da0b940ab94ab102d0bfe2598ef50a16206a0cfc4c107a63bf4768824f04763be478084011df610c477f819f1dae3bf478084311dfe0bfc2768435297a3b7a21acefd1e0210c477f82ff25b63b8c31284b31dea13ec0b380bb278e280c44383091e0626149de962c88634b6c77186250f1210c21e9c4c107a612ccb638ef487a7130411d8ef9049e13b47808401086a3bfc3db831507a63c0a21aced125b63b8c77d86250f0610c637a95d93306269c00897e90e7510062608ed104763be41278f0109663bd420097271dfd100696d8ee30c6e57644d889531dc60b94a558ed708921cea127c4c1049e0fce2598ef4849f093c76e4375b306000462b424f8982107c11d8ef92d8e093a15bc7992ff5095e2758c5727b6184c3118edf04ae3c0a127cedd049e11f477f424f9e020adc286806904c61e0c37a8ee3080265f4adb8f031dbe3bec2ca8623049d0ade23e8ecb07e63b5c01d8ed109f236c477f878308623b9c17082ad086a3b8c8ea8173122e10fcbab90ff1e0618943dd98b71df60dd423d82b6886b1e0c76b803b09f236c41f68edf02da02ec21a44319d963bfc3c183f31dae00ec76882df298e315c48d928308be36c41f6803b08623b7a1f9cecb07e611f63db972705ce1c1418a84831e0511ae6d8819504d20fec78143f39da23bfc1f9989d1dcd119e1078ede87e71bd43c1803d05be531c62b91f3123e213c30798770cc2627c1f9845f8c6e3b8a1f9c6131b62612429c85370fce18743978efb07e63c0a224c1a903e110f61f6816c886b4584bab891b0b0215cc499443182da02ec2b9952a880f18dc62b440383525024a2443bd90ea1ee41de44018c8612443dd80692b6e27dcbc788272711082e10596d087fb4bb4b86924c858b1e0c16243fbae4e0c521fbc7b70c8609a4248987087db12141f643f589f21e34bab43f389221eec44988fe87db0b8c1b541e3903e078a1f1c78920950f4e43a83bc879b4e1cb5a8877086d08ee11d839284eb09d43c6824c879712244338436878f176ccc183b18efa1e6400c43ad959e2f6a1bbd0ff03660ec41b442598302121417183ff075a10c44048258860b0ffc3828305172a0b4c26f8293004e50721b8c2e306e20ddc36d953d095a6444152425991061c3c12c43bd8e0a63fa1d8c74f2a950eb60c097aa8733185c27b89171346226a1c5c4f70c2e5c6a1bdc93927fd055e172825111ca055c353423b84760dec260838b07322a0477f439984760dec26086f507161cec17284f92c22065ca398021013a3b5c26d816f05a60fbc98b856e87174c94771863109f23b44172873b0b1e05ac682877d0f063bfc27787050e7a213c2dd8ddd13750e1e37a858f09f25764ca489a9134e126c24c923f262e16ec8b6885910a650821bdc23b264a130478083211da23b8c39d84b31dea006c77f8d0512ee1e5402789a11df90da62c5997686470e643f34321832e4d62186c16f153108ee11d892286171fc4165c4e707210b0e3d8869715961dca15bc50906120c64abe804f0956154c1bd42a785ce08fa11dc23b083e13046d88ee7007a0a9c76884fb056e3c041618ee30c6205dca52843f2eae245c48c8f030f121e0c87f90fb28d63bf477f91d91df662f4c6d8edf0b4e0c6c15281cf02c50b0e780803d090a0b0c77f82fd059626a43ed8edd1e061edc43b98812f2e19dc338830b224a0c1476f430b8c5221dc2598ef51b62245c48e89c106463b7c2c78171320a33b42dc8efb1dae14ac320819328526382165c03d1b622464a7b912513bd0b0e01e878305be316215bcee7007a12cc77a8db100363bfc16f89fd1e061eccc358eff1dce050c77e87950cce624a153c4b325f63bd2125c3091465092692e90a510923fc211dc23b083e12ccc4e82212b525f14b7d824b098636c41248ef4852f571c27394f28497421c7438249a8f2161211dc923052e5384124824b0476130476b424b9e023f041258f8884930a5c31884b3044253849bc9425049208ec1318fbe84933f04845986104910a5e49182f5052e0a9c2608ee31dae3b44a7b8917123a246487f89c113521f6c78184bf1dfa0ab4c6283092a96069cc0d8ced1dbd0a9e14b84f90966088417a85ad284a0c741a992f1249e1bcc1f782a7262e245c98691611dad0a9e97d8fe8852f12cca7082f51e023f04845817929ee4bec48b8f8921fe13ec714830925e2))) (q (ReplayFast.packedGroup 6 0x1db42c341c38b0e08042df858d0059055e34193d927090546a4280d583b20cbc939409b8dea18ec3ce809328ae247c30789cd30f21d4c3ab87f3089620d4aa79692806718a431b8f32800713041f984c10136148c260803300061c2c346809b0c6a3c0c8fb8edc813700cc260809b02ae054476884fb01aa3b2c38582dd0f3a1774a9b8ee71b8e0c24b0040d5898200cc00184ed065a070c77d80d50c461c0478140d58982070c77d832d000613b40a88ed109f6055c19d80330a16026c3ce9537134e1c2c38086a721fe50ac78185891dbe4e840db804f07ae23cc2a380d5022d0cb626081570066000c04d879d1dc6451476b81c31df6578c4d4893f0e165184a158ede8387000c27692530065054693b80338982026c0ab879d1e0213e40198efb02a20e1c76841518a1a01a426080331df63c0404d800302ae081478184ab02a23b8c32181c31d96187426080331df63c0427c809b0dea000c6d881570f3a57646428c95134e002401d8ee72fd2119c76b41c38a1a48e40e182930aae1474a7241518066026c0ab84c11df63c0427c86f50f3a1894af189a9135e471c4b489cd02a23b2ca6c82dd192a54bc184832d2b91054626080331df61894034850d0136055c78084ab0a8e13e43ce95e3134e268cbd7873a8067130478084f90006055c04d850902a2184c1988ed1074a0e8c1ec8ecb198a2794a6395c304fa1984773803323e90f662608157013613b40cc8ca7109e0f6416b82db0c02012477343d989823b440ab8dab0986026a1d1c4c108be0542198c151098256dc22f41518a12130478080031b5636bc04d81570f3a05447688537062226bc4d38969139a43fc02a91b10ffa447ca338ecb110a1a2c02781a7096248c4919849b1e0618fc7738ee305b65c8a0a8c4c11e0213e404d81570f3a57644d489af238e25a44e681511d96536416e8c952a5e0c24c3b832d8fe60e8a0a8c4c102ae026c00195b702a20b6cb358ee682a31304780809b2bb226a48e3815730ee61e4330884f06763b8c276871103460bbca4394ab0f8204ec4168123181d000e2608ef90c52130477c809b02ae1e742358ed109f654dc4d789a712d227341ec8f0100063bec0a88ecb0bba641477388b11dbd05462608efb0136055c27d9537134e26bc4b489cd07b23c0487f89a9127e162c260809b02ae1e7439d82ef274231ec0db800d06120542001c4c11df2055c2358ed1013613eca9b89a7135e25a44e683d91e0226a448c871100063b2c27882dd01261a9453140038982026c0ab84fb2a6e269c4d78969139a0f64780870b21fe26a449f80031b5a36c4388855505b63b9c39d9255253a065c5038309065a0cc41f792412a964c4c26c81a71dae2854542839b25fa11d4ac698048aab026c0ab84fb2a6e269c4d78969139a0f642608f010e16026c0ab95371352000c25f8efd0d2e0ca47818cc10a663b5c29cc0472c110f6687f84fb098236ac6d7809b02ae01541ec8ecb0b1e1cea235c4c11df211ac93b809b09823c0437a8efb09ee055c3ce90e529b2069c184959f0a8e0e2c4e589cd30623a92235c4c11df256dc001c4c10136055c3ce8ee300063b4427d8d050e765ba4765400382ae1304771809b0f3a11ac77d84f70006579476589a9134e14e491f893f13461cec0b58e972ff21de40a6446b82ae1304771809b0f3a11ac76582dd2dce13e493b8f0088d7130429c8f0100d248bc260850d097e3bf434b846a8a7313047718daf013657644d489a7127e06ac39d43a582ae0c4404d8917123243fc1ec94670b120e921d1c1570966026c16e879d06aa605435883a2835705ac0d54387994a26bc4d389cd070343fc2f341ab89f21bd40458381070e06ac98a451594465aca1d6c3ad0031127e476843a8937012417582210a2a00c21afccb106bd11ae38583330cba4aa21b7c70b2c45095e1b78690849b1c4419d908502ba321c846420589f21e741268204841303b497f409b89661dec260809b1dfd03c632d84e881370824260809b04ae451c76897271df6055c235833b00363c04188870505e6666c1a28ed70346220439d80f127ae16540db80bb07de5cc2235c15700363c04188870505e6120c781862303621cea12bc09b0412130471f97271da23bec12b8ee7107e19e476e425782ae006c7808ecb0e4e3b8c3c88311007a0b642f08e1504ae3c0c77e8ed70f6a11aa04dc209003638fc260849b0136055c7688f011df23bec188879118f61cea04dcef92cbe3b4427d81571b621424277870505e60b0cb6e809b0f6a3b7c76b8f0319da4a2c4af449b8412130424d849f02ae006c7688f011df23bec188879118f657c476f449f8a12006c0ab833b093d126e00d82090982126a29bc1570a2e5b7c27d8ed48937055c7688ecb1e023be477387910ec508262608eff098238fc24d82091df6006c78084ef1bda3b8c13a8f03043a3b72104c1570676082224dc4c11c7e3bfc286979502ae0cec76585370a723be423ec47d093514e6bca806902ae006c780879104863b5c02582210646281c362453782ae006c780879109f23b2c7738c950c523be4b9385238c3a3bea28fc5e3034a2cea28ad4ab2cd23b12280c6170c62408a24fc2ed2ba645a424f84572cde12b2194c50f0651138e31b8c8489ab06342d0874d28c9132e27686a689872584c3c4209af2a) (q (ReplayFast.packedGroup 6 0x49344068347061249d425995c71fd1072e001962b05c20114155924d101a0ff4386834706361f548a040f38966417407981ef0016000c2599043210a00f416f94c71216245c84690ff0396422c18f98b932a64ff400695b524ba3fa20e5c4b32086531c48c89a9210a1e0c65240f3800607bc269800b01e6654c25984fb2086531c48c89a903a242342d7988f211503ce2598003208639a401e82df0e5e4234c4598b88017072c00580f305d607c426d929d00060acc91a8413268907c63ae800283c30f7436f407f89da07c2005c07f03c20ec407981cb001608d41978003000e08142598285069612cc13795e3134e0b6c27b8003000e1d0c37a83310ede0bbca7e8a3b07d50cc67c094fd048e3a247b44205840a000a197c00b03c203cc7bd833100050a160018f770ede410a137c0031f061dbc8424205b2a61dbc7b9400b8016072c07981e100fe0ec411a820504de1c9c0d984b30c4a0284001800705de53f40ee827b05b6322c325815d214234147fa427b8006410ca73904e84df0814af189a9127e269c27d832f20c10816001800732a6539c1029029050a4082102c205000508d6001880301e50816003901083e316840f8400b80fe07841d880f3039613ec0018007209239ec831902305b612cc84294e721520c4410a909b1522002cb2141e1839603cc0f0800300821f640a9853e83c303cc0e5807f03c212cc00180410fb20ae44f6908a83c3000c0a980410fb211543a1878303c21114ca999830c4a004402c851704de269cb0783ea83c3000c02087d90469073634d831904f503ce0e5807f00063d1427b80f31e5e18940f083b11e7a578c25989af134e3cfc4e689a329ce3d2c37a83811e26567c75282050a8e1a2c7a697af0eae3c94184889b24e63d0c0e685a1031e0ffc43c938109b6331a0f0c0f31e5e189400181531e265e2c0d994e71e961bd43c195d93306269c00890ff06ee608caa58f431e4a0c24bbb412f890a0ae424d40f38006001c15c8dcf1ba212c2042c085025e0ae40c181e101e65c2c34d9888875b4cec001426f8006054cca98f7d21060bec23941cb80fe072c55180030676001c0fb879d096608545ff826f08820eb42fb87be84df000c19d8007042a2ffc26589ad097e13dca9b89a721fe26a449f8f85213a476413744cb8006112619d84488707255445241cb80fe2a8c0e5956c865f43fc8ec83828397085400184450106191c0018bff02a6050c5ec99a92aea13d40d98b7505f607720d5c6290c3a426a03fc07f065e072c001800703ee137431481ab0a220fc425984412f4212cc22085110006017479f94e72a423d2c752854d0aa65764345869b0d2a26bc4e698150612035411d88c1290a6544792837b1e350fc600183f11e5d0cc63b785288357000c00386290a3a1e7419884d90996018c28494e7095a1a2c291840f2bb226a449f89a71be653f40d58f688a471e7427d8d052a6e26bc4e687fd0b81136600199531ee6018c28494e709f612b481495370d161362198c0031b9a3c4cbc5983d09f6539c334953706623d2a28ec003000e404479e8f7b09664174a7397151a0a0e0a26ec003000e3d0c83091ff0966420c031850929ce1dbc25690a11f021a2caec84d9ae861ff2265c4b30bd63df203fc00300fe011425984cb0ece0402265c1cb065e132cab6879d155a2a8c25f8f851a0a09ba265c0030893001c23f407f865e01fc551426fa9fa3fc203fc003008212cc08080630a1201fc256826f22250dc60ce82f785de2ee2041c2f70556010465c8083328251cc36f432f865e11241b844739a0a1372224c5b100050dc6197844908e6000c02087d90966410c222995305f651cc7f483711f6911ce001832f008211243ec81cb0229112619781cb155a111400184bf204a412c17d94731fe20dc47de444580060104b084371807e0dea197c37103962a8c00184b31e7e539c7a581531e261bd43c1850923f61a2c27d8f430c5257644d789cd0eae0c247978d051e4a169c4d889531ba20cec269810f1e361f5c1974371af16000c2848dd1090a0cec26984bf1e8e0ae4a90808523f60dc4c4c8553026e09da122c33b09a6010c1f941cb8b36072c28784cb0396091400141cb83960856401800283e306342ea41cb8006111410a81cb2f1611247a58509000647ec34595210aa6018c43781cb03ee480c7978f3d2dbe26bc4d889cd12a61ff4c0a8f1306125f0406a92731e4a52140d381f11e3511269018f4b1e7a6564334994c842b000c4a08f4b0006072c0fb8aa32f16018c284952110de47ec2a685530d2a21b400191fb0d16018c437815303ee480c7978f132bb226bc4d889cd12a6605418482e317d23c942248f1b0342521423983f9086d072e001800709b2018c284886f0676134c31f851d23f61a6cc4484790396066c10a451d80064b4c55144d980064b4cbc544c3890a482c0cd812f042a072c87e9131312d130631f949e8963121424dd899312e62221bdc53302460dec676447597c211ae3bc8bb487e71214cb381930262072c1f99392871724744a88917134605dc0d9944f28620e2a233c7b310e1117e0d4985a88971d44209857487e7009450543d985c60fe412843d782da619a0e2c18f03890e9618d9140874710d432243878f224172198c5e500150cbeccb87f0865b5344b84960283b3) (ReplayFast.packedGroup 6 0x26c1028277abb226a448c951d047609262ad80028477000c4508f98840b18dc0f8409b85ba1e7427c96e7096600ec0b98c8502021894752868b013507c600180450966110419d800703ee654c28684cb0a9e5484752810b0d361a548628525047505463838c7d0b9d02fe005800d09660004084844100060cec00381f70f3a02fc0f8850d040a539ca90824904f64f8c31b891f1236247464a860f25062544aef95c10aa609dc0a88fc084ef000c01e94e702e6048c12196e52142069c9398309226e481c11992691fe9092610281f10016000400681091d4a1a6c05f81f30c6e0922137c55302a10926005800d05ba1e7427c96e709661104001805d0676001c0fb95d9192a26a47d690471232285ca8e97c31fb908160f8800b001a000408480bf040a0924005800d09661104001805d0676001c0fb82dd0f3a18dc25f904b1f7a42bc9f18c950ab2010c48f84f7109e25a485283372b3e3a941e78553078a04d4040827d07d20f8489b835b061211b493990b10bf60f52124c20500160004006810903e2143405f823585ba1e748ea89191352578c8ea891d12a2247c4b481730006017431b82432dca12fc53b81a719fa13f484e899721490816005800d0002042405f84f9001a1e740058637112107ce27c803b09c507c6005800d0002042405f800300ba12cc16e879d208607bc9f18637123e247464a896912a213cc27c84f7211642140e88fb52bfe3fa40b48a772f7a42320e8c6370006017425981730246090cc648a77022a069c4cb908c817f000c02e833b000e1e74806995308fe38cc71793e30a1a539c48f8919124212b425590290c1e27344d4868b0a8e13e437a952f2f0a60543a996df056e32943f988350cca0c3c44296930c2615cc8118a29196a27147ea8597017e146a084c4b300063df4084983d2add0426001833b000e3dcc2598f7d1eee60bc0e8400d8006042400684d3001607c40a99795000e404431b81f329ce41a4aec89a9123247542ad8fb083e7160c00141f18006042400680011ef612fcc538f84821300042598108801b000400187ef0016003425994c7123226a408481d102a618dcaec84bf07410746001956f0c6e539caec8f888213000c14c8f7c801b000400184d301e6001c00681531bea04ba079c0032022054c7b9400d8002000c00381532add0006005800d0002042407986370002002c00682dd09f62354a9b40f3801600340008003067603ccc1e879d0f7e22fa084c0030676001c079983d08fd03ce001833b000e13ecca981ef056618dc259847119090156188946703e60d5a000c003001a0cec00381f7001612cc02a8001007a410c8068637078e412413b8a8c80ab000c19d800709f6570c642891f122e18dc4b489cd21fe654c23f8e331c5e0154a739028801b0744001800d021203ca0e8c003001a03ccc538003001a0aac02280f300c60b84b15948907f90036001800d000e03cc0059011207a64dc01e956d29ce5c5420341cbaeee598490383190f26312440a400d800603cc269800b039607440f882b9315e081411a803d298e24644d4891721fe000ca7386372bb242a40d993fd0716552c00690a1061256d4bbb8ff4846b12cc824827b0c4a1e0c1ba4205840a531c48c89a9007a000ca7380a10e5e08d4aec812f205108d6001861d035642ac81180850f760792102c003057212cc824900d04f6129c3c1994f151d07c60e881cb01e6002c0f88235007a531c48b89a30006018c31b84bf0492081211ad049209618943ca837483e3002c07981cb03a2000c031847f151a00f439784bf214a42c430e820508ce4b94cb4909c83a3072c00184d3001612cc27d82df1c8a412425f904b04f604bc3c1900d03661894af199831b4e00040b981d11f59072e00180f309a6002c0f881cb046a000c0318509095a1a5434d95210aa61534a73886f0c6e09bc13bc00300c6142443784b309f6000401e994f04f6043caec94991fb909be171800305721cbc62b877d0f0642dc243856b10ce63142fc88f50636209c13b4235839607c40058637151a00f439782050b5e33f2102cc570f0613f20e5c1f101e6000c031850910de134c00581cb29ce5484256854d0aa61a6c34a812f201a40a401e872f0f0640ac62b87bb090e219c309837e839707c4079800300c6142443784d30016050c23f82e3039609140e08b9f298e199c48e8fbd1fe227040b68ced169a066c84e41f181e6000c031850910de134c00584b309f60b7c0e5900d0c6e12fc825827b0f0657644d489a7123243fc8ea8fad021e07449ab8fdc83a313ec4c19757208e05a4b1241cb8006018c284886f097e04bc82540f38a5203cc0e5800309a612cc84281f103a2654c31284b300065384b159993211507460e881ee83e3002c2598e6900060aac02282d7197a5f1450394e12c5608849268fb521165bec406803b25ae00c405b81f10ce607443f3995301960d847f441f1a49a2034be28fb507fa1c341a395c706123fa40b68a028397000c07984d30396002c2598e6900060aac02284fb01425384170962b0442422c33d86730f060744ca98cbd2f8a281cb7d92d71f6a1f9c018803b02e6032c76280c92eae076c1e28613239e4f620e8c4b31cd204bc00141cb80060aac022800b05c20ff438681cb32a613ecc1283ef000658ac17080450556))))) (q (q (q (ReplayFast.packedGroup 6 0x18c000801b205238d43c4878d204a40ac15c870505ce043424180ef2042034c811858b022a1404a9d8fa4822b000c03180010e2238fc0218a17280663e2069c0030572018c00087111c7e1424a9084ad0aa6153434a848d078a209c37880d310c5043611281cc81df11ec18d8372819b026cca9800b0002403408680cd20221774900861d2e4e408a066c0cd204200043db84fb05ce00f471a87111c7e18a407797571faa0594129410d813611fa066c00109f6006c814870532a613ac1de97272056408c3118517134e43fc4d181c52a2e3f5204dc003000e002c04d810d0002006c27e81150efa000c25987890f1a421c743909d2162018c06690a5064a2ac208ac00109d6000c003801b022a42bc3cf8131877a42da08ac00109d61e243c683bd2161042e000801b07c6413a04dc10b01350436c7e80008217000405f80028213069c125954a81ab0bfc000409b8002006c27e800b01360354001800709f606ac084864517b6042c01e8c572eae0b5c0b2810d026263cc1d6410d82ca19140d58003000e12cc000801b18b612141e6821917c244fc95383052119042e000801b2092412c8288887144a1d045f041098356000c00380010f72042c01e81088217000c0038491000213ec00d975702ca10d2084c0010e2238fc7229047209257942ae89a681ab13ec54680d5021200f462b82d72eae000c00380a10002042c0218131090a20fc41d98ed32ce096c12f410b82ca000c00380010036121441f8c6d11020f34a86846f131e3f0a084c4bf15a5035600084eb00060ef4003409b8016026c06a8a8d007a000c00384fb021218a4bab95eb02e207047cc8e1b0489042601e8003000e39e4851863507ea09140e08c5a81ab000c00380010f72124432098710199026e000972703dd002e000800b0136006c81480d50016026c001800128aa03763c8901081ab002c04d8f2e81a3000400d8f4b0f123d1a066c0010006001c17387111c7e085a04dc0030002001ca2a801b1e961e243c68f471e9a0ae417388da80170334005809b01a2035400180410002006c8149021204640441888c7b00e63f5206ac0d10016026c06690230002006c81490110622000c02082f327d21034a5581651faa28247d240d181363cba066c09b00060004a2a8f2e8137000c04d8001017f63f4003400b8006002c031850910de02fca9084ad0a9a1a5406680010e2238fc79784ef05861c0c36987e710fa1272066c5090006018c256869b10de00043888e3f000e0ae43db988908f20c6c1bc40bf88fe026e0018001000e0216a2a8aa2801b5c9c000400bb2a6000c003800128aa5e2a000c0010006002c230904c80170004006800300163d2425990890676001c81393e3123226a431b84bf2dbe0342006c0030002419c00684b3211212fcc5390ac801b000400690270c6e002c7a4800300e21fb4259908909f63a3c71f904d007a021484f8177294a260c25f8917123624741c580bf215a43fc87d9283136a270485391d90a123fcca90810f0a8e3efc9b68123019a16fc0ec80da810b00040058f49007a00348138637000601c43f684b3211202848338e8f1c7e021405f90b5090e21e404d90a701aa0ae4a7390b306c2072c7f940d58002587a04dc001000612cc84480bf216a018c83380dd1d1e38fc31e88ff112a42cc04082c4810b00040058f49007a0034813800300e21fb427d975704e605a4bb48ff2810314242568327095500360009067000612cc844806325e60004001800b1e9212cc8448063001a427c04290a7064a0202042c001001a427c31490670006002c7a484b321123a3c1228fbf0a7a4db41218bc7017e5832006c001209a419c00180710fda12cc84480a101ba3a3c71f800d013602fc85a81e5010a21c205fc0030b66539c14d409b8002419c0018e8f1c7e18fc261400d8002002c7a4803d20ce000c03887ed0966422403184fb1d1e0034853861d2eae10f4040d2e51f7d0036000800b1e92419c00180dd140a18fc7df8bdb0c6a42d424884c102da066c5af400b8002000c25990890082002c3b38f868017000400580030676001c81384b3211204340408d0500190206000800300160cec00390270966422408680630842427c25f90ad29ce42cc39390a70a12166c25684e90d161bcca25800da9fa3fca005c0030082000483384b321121f64b0f40018006003419d800703ee002c259879d0002042402e8441017e01140f8809b03e6020428694e70a9e548408581151f8252140e889191352578c06a90a883a3000c02282dd2a3a56847fa855121410456001833b000e033c65e813c810307cc00182b303e20114259844100ba0cec00381f70f3a422c15081d11f6a045448c89a92bc6421419b808123ae500a08ac003008a12cc16e811483a3144c25982dd0f3a00ec8ea824d123e24744b4895103a107ce0f88637000607cc25984410676001c0fb82768137002c0068001021202fc04d800300ba12cc22081f103de081419d800703ee1e7411a89191352578c25f84fd1f7a4294acf83cf23ae0cdcc3942358016003400081090966110405f809b067608d4001800703ee092211ac1f12a3a081400184b308820cec00381f7047508160f881ef0a1a08d208ad51d2b423fa42a881148137002c0068001021202fc0f880030966110419d800703ee) (q (ReplayFast.packedGroup 6 0x1cc27c800900060004a2a80071ee61e44b2189a9247e00342598f7d09de01046fa87111c7e142438195210a9a467c9f486d1093a059424c400d8002006c00684fc813312cc220800100361292039c0030002515400380092a1228bc7b18f69048e4da2030c0090002000c7bd94551e250036030879109f2026404684b301a20034220809b00aa145c4d48919127e47540838073011e001400087111c7e000cae9854507de3ee49bb823a8137018404c84b3001a034419d8107021226a448c91d5088200040018545013614347da410981a2018431b96de820f2a34068806101321e4427c844c81ab088cbe240d18006112403040cd85a64dec018409b80021c4471f847c8133000c000939f15450186030956c810b0884360924c80c3000c0a9800daade0026001800900025bc400640338dd621fc376400d897e00cc004800100063b0c03182ed001a000c0048045014200043888e3f003645a411080670946095419c83bf0782018436080e8801b00cc00681e70006002402280a10002006c8b48221197a019c3fc405583ce18c48ff40338006002400096f10066003425f805480e7079c00087111c7e000c0bb87dd171e39e40da40559d0e12cc843800909f600043888e3f0006574c8b4831b218a0fbc184810324ea3fc2019c0010012000cb788084801b000c00480012de211fc0008003000e0024b7892f503dd002e3dc949a801300240398033001a1df4000801b18da217a004c0090002006c7a580090002006c10a90a1001600343be803320d20d8c02a90a90d0a13ec2998a0c80ab000400d84b321163a4c3888e3f05c900ce019805500e7002c0bb8631001212cc27d80010e2238fc00d80032116413c7498063007a529448b891b123a0e2c25f84fd21fe43ec4da8951138242a48ec85091fea12ac08785471f82048ca9d853303850156004800d0efa000400d90a109d6015418a813080ab000400d800909665c9c845403380060004a2a800900363d2a004c0090016079c02a800d0f2200cc18b8647149641840839062806700cc005807309f600343c88009207a00f4a52891721fe43ec8ec809b1fc101ce02a800d0f2200248304033801a1e4400487890efa12cc00087111c7e39641c3906505ca3cf2004c0730066015406680090006002c01e809900c6078c15c8001001a1df4173810d01a2045418d82a7089e0dca068c00b007a02640f38647035600343be80010a7a2e3c047891d12a203440e38fbb024614cc49a8ccf045e33fa068d09b33223ee204cc4b3210a0264841400980e600cc02a800d0016411c824810707160024a5240cd80e600cc02a800d0f12002c085909d214a00f404cc38b294901ce0198073007a002c02a84fb001a1e3404c90a3294a245c87f90fb23b2026c7fb4099801600343c48055006601cc04c8003019a018c284886f01a5033601e800b096613ec84194a5122e43fc87d91d91fd2026e2d380d4813300f425984fb0002006c843909d0a12529438282e7122e43fc87d962d23b20b4c1ff8ff080e700343c687890966412c82190511c8a034a019c0030002515400581e700aa00cc006878d01423d0c6e88f4d01a25e2c15c80730c8e3d140d9810706ee00240088017151224bc4dd9627250a07742a385611e3654849f293750186045426f8165013101ce001800128aa37440694055800200343be8c6c801b002c006809b00aa000400d800321423d2c682804100e63fd204dc10900ab0034066809b00a9042600680010036000c0b18f4a81370034005800100361ccc82740558002006c834400d81360034066800b09f6042401e805513064182084c09b03962a3204dc00d019a002c08481cd01361c9c84d8d050f51026e006809b1545073627d906107a6418a084c00300024e7c005800d09f63d0c68296431e4a269c2d390ff01a901562ee93e305b2247c48b896921fe0152006c00b001a042431b803d019a002c27d80010e223254bab816914310036066800b039a003410a8f3d0e4e3d120e6c4b30002000c79f81638082610a084c0cd001612cc0009043207a1c9cb93904881a7000c15c8063021a000417387b701de034a06ac0010212058a066c0010016006c066904f0002006c00194551e9613ec01e89832142028431b81cc819b0334001800128aa002c0f384fb0e2238fc06a87b7039600f44c181d123fe39e4bab82e702ca094c3ee41d1801618dc01e800b09f602840e6cc572eae0b5c0b9800109d60ef40e641cb801612cc27d80010e2238fc0018e45208618dc28b89a9134e24648ea8fad0396411c68283771fba043c82440d5819a002c27d8a8d007a260c55680cd00162a3401e80a10002035425f90b10c6e0b9c21f8173039b05a40b280010966079c00d8705039a193441d88812f065ad441f81dd1fee091ca86821e839b000438287111c7e166cb938e691f6a3fa443d82608397002c27d80010396369c0b4883b1fb9072e0d381a924523f72066c0010006515404287b72f16026c06a83fb1e99026e00581e724061aa46e8978b09f600043888e3f00063d0c28b8d051352269c4d589b11e4a48fc1bb89b512a63d14284810f2a42354c3eb8f1b0a8e00b62df96ff02461634100802d0b0d021600180850001002e04d80cd00160376000801b01ba40a2005c00b013603343be800332a6) (ReplayFast.packedGroup 6 0x107c09b8055057262bc097400fa0963ef477e812506f24192000c2c10002003c26280d101de0b64419400f8002003a09bc13715b50dfe3bf8246845b066c1f682e302da29cc1164137826e08460038054826f04dc02a821907d904de06e837f00aa0bf4440848503365d14bcc8381042204dc037917532010e068e59175107d0dfe001823504460f5c123437bac9a00321bcc03900a20a1c4884377824e13342b9840286eb049c091820486cf06cc0d8436383661b2ca03961a86c30d9c1e2434bad02455c9264141820a05021a3c4051f3902ae90380ab2eed031e17180c682074314ae984050205031e1ff818f240e5ddcb308439086e114c18c80c730550bce001800883331afc084400380aa003400182f32b21000e96995a3045e000c0cc84ed25b609d45a7924101b90cde25d8f3e800300045344331800212d2197c0010fa10c9e0008c12862f000486d430f80023882182c0011d5d0bb60008dd485d700047ab42e580023d52163c0011c910b160008e4c8587000479842b780023c9a153c0011eb10a860008eb28533000486b42858002415213dc00121a109de00084c684eb000482f4273800241b2137c0012195099600090c884c30004867425f8002431a12dc0011ea1095600090d4849b0004784424b800239aa124c0011cdd091e0009094848b000484042438002424211dc001213108d60009092845f00047bf422380023eda10fc0011cd908660008e70842f00047e6421580023f1a102c0011db107de0008f1c83e700047e741f180023eca0f7c001212d07960008f0e83b3000486641d1800241ba0e6c0012029072e0009030838f00047f541c380023ffa0dac0011fbd06c60008ffc835700047fc416380023f8a098c0011f89045600090bc821700047a74109800242e2083c001218503ce0008f0681df000477840dd80024112069c001207d03460008eea817f0004829409b80023eba04cc0011e7101ce000905680c3187c0d840558002407a01fc0011ded003e26280011de23bac78682db00023bc476c8eeb1e1a0c443c5803f06fa0d54007838312c900b60008007159100360008f4080130004847400380024b4c77b400180060034000801b005a002402a84b321160184752809b1f82010cacf80990d7a054c00380730c8e42a402e8a17214241a437f86370e2238fcb78827b05b24f8c42683990af64abc163812d181902660308001003600b4259908b013602647e0409b8002006c016800900aa01cc8508637007654ec091837b0b1263243a58ff481331bfc04d407380c2000c0068001003600b400484b32116567c2a38ea50d361bfc02e80550e2238fc31b80732bbe42a404c8fc1142e5f0c7fa816904c902660308001003600b4259908b00e642a402a850d319e1952039c0010d76018202ac05500060cec003802d0dca0002004c4b3005a003400480010036000c7a5840f211501860168001003600247c44055805a0024000801b00063e240a99068805b0184001800d0132567c2a3805d03c601cc01684f900021c4471f80bf00aa03443c896df192a26a44d38919247e268c8ea96f101a6411c7d697812f5e14ac3b48fdc81a7000c006805d03c60004b78904901363eb2068c02d017e01cc001806102a641840bb8055001a0264acf854700ba078c003808709f2002400087111c7e5bc43f7803d1306529448b891d1382034404d8a1720c6191c9ba8401073215ec957812d14cd0346039800300c2054c83080bf005a00f4a52891d1382246c4da8177087e015400680992b3e151c35480010e223ec4cae9319024616fc2c3876d126902fe039800300c2054c003802d09f200340048001204203cc06e8629192a175a04cc00300c2054c0039953096601cc006800100aa03442544073817e01cc3128061005a12cc220800d00021c4471f80030e0a5bc404c803d06c2034428682750cbe1684ab385631fed0346001806102a600b427c905d070e325204cc4b300c2410c28680991d4901ce05f80610002034435d800300c2054c01684f920c618dc03940d180c2003400080030d765bc482440bf800601840a98007005a13e4006800900021c4471f80f30966654c51680dd0a1a1c1435d96f10cbe408c8069567192a158c27240738f223252030c07300c20004001800d2de200b427c80091bea3e047bb803d017e3dcc0bb84b3130610fc7be877d0f223e2c0318f7b05720b9c077810d022a0c947b140bf8bb6003400480010006001c3db82b905ce0c54a4d8f8a80e700b403984b300c20004001800d2de213e40048df51f023e0c7bb8f7d02ee18c401e843f2eae3e2c3c880d31ef501ce0008003001a002405f8f7280c30184039802d0002000c00696f100123ddc01e836110763da2039c0610bb60004275800d0012000c7b980070f6e0ef418a8f8a80c312cc00480011f065c9c7be402d800600049cf807300c200340018153000e0fc402a84f900021c4471f8dd11e7a3d0c3c89643096626a44d389ab13623cfc91f89a3136a254c28695211d4a151c34d802d01363d14bd781ed1e49026e00680030a1a548400087111c7e09ba016cf43001a1aa400087111e36354c3eb802c80e7000c000939f00c212cc79f850d001a374419a800080c313e4004800100063c4c03094550f22001c7b98637042a3e04b2189a9127e))) (q (ReplayFast.packedGroup 6 0xc01f80010a0e0034111805501ba51542998175048e1bd417d81c703521d7c98a892e80070dec0044001801e079c0508029011a000400585ad0006141c3a1936f006600d495989251232023c06a808d01421d0c0ea835280c3088c14b81c680670e2c007c02900c200d402880330676107c0f380a1011a0004005800f048608640f581c7018612ecb80824480c300cc0f380a10052023400080bf007d00ce00181e7014200a404680010016141c8b4830900664acc492891929ee088a019d16906360cec20f82f9007e086415582408053000c0198061005200340018dff014e09d2030c029071500ce8a3800c8053000c540800c8017002c0f380a105e602340008003001e00241218219043e00fc9b784bb048a00a413a84c5046a00cc1118195041e09a40e38061047500ce0f380a1011a00040018035098a08d433c800f04864dbc9d78927122a24ac4e68051043e086409290f900ea071c13e818304d208ec157868b00662312014c1e70142023400780030002087c0148ada8017079c05082f3011a0004001800f0e86002410f800705f20aac014800b0a4e08ec440848503365ad42374077898a4292001c0a103ce000c04682f3001e141c044807701e6090c123803f04ea162c37a8b4f26820374492897f002e065ca7e9241038e136c54e83ef253503ce03b8003007e4d0c05081e7011a0bcc007824304460c34052d4fd038d01de425800380060cec0038011848e0034124824b041200fa001c41f03ce0284000800f048609d40068219002200fc24282f504425bec03b81c703020dac0014077843243e425d822308620912008c1e70142091c37a800d0432003c12180010a0e01141558a6105ea0c2403b82230022071c09780f32b8d00460db8bbb278200449a8400f814a37b400740a7844608b406e400f84b20cec05081e7014a0234179800f0bb61d0c01f824726822d3c492892b01ba471c4988969139a09cc16b81972482136c0e0822127e6071cb0180a684e70c4437a878523621c841e8835729aa46f4b4a4259801e00fc13a80a5032e02840f3808d05e616b428380892c22091ca39801f0dea088c29e96f90a66071c2c783b502de24bc53c897a837f026c1da81b4814b003400780a50492092c01f9341006a24940df8919048e5d1400491250382071a0cfc19f0ce656a2052c00f15b609d40f380a1001a003c01f803500020294004825912364a0c0e0989d038e029e1da8222814b00fc01a8051055a141c3a1863f05ea096448b90ff1a8202940538509034e0c249198221318a116c1664259811e0704c4e816d0445003e05081e71096003a0ddc5b10375094e178825283ab57c40ea40e19152038201bc0372939021602580848427006c0ae420d8d5e22820f1c6af0ab504361db83c2820b190c082406d80da0432009c33b002504fe11293d881c31d0c0704137871215d2082c7b511a103ce38683fc801f003c19d8006801f107c00080070432003a05fca59000d003e022800e805b041409f400f874a2982001d5c707fe0964273870d0afa0f2a000c05501ba0034000800704ea4f8c48b90ff268200fa000c0dd001a00f400080030a0e0cec20f800f017e03cc01682350f6e121417e813700a20864c769713038e44940f58917048643fc9598309274e0dcc01582250dde0a9209bc137007d00b611a8137007e091c10c88ef1242064cb89802d038d04de02187d881e702fcaaf933d1a8102fe1bf82190d521d0c56d8193090a010c1f983a308a100b62c7817114620a72000c055000600340008007005a026c0f8820531ae4d02016c007329e00b4a7b8325122e246c87f9283017e0c94a7b891b250614cc0bc800702fa163ca9640bfa6820ed40e881c102c500b605f8273045a03ca000c2230676107c006994f00020374007802d026e1edc01f94f70432246c25b9283076a071a09bc1790a0e0b8c0f182df22324ca448f89171236247430790ff122a4a0c4e098b3026e05f4028812525664c0403a8309034e09f418598c51fed078e77f94f7064a246c13d928303820ed40e1417d849a070476f41378a66163c05d934a805b63f415c853305c6236cb96877d005a0c14097402d85be05f411d400f80060022000c137000e00b4000800e805b00b47a3413780060cec20f800d026e08d42629549001214f401f85a50a6605e4c76806305fa1d0c0f191410426008411d96332d861e1c410862b1ada31946b183650419084ec76870505fa12143dc800b310221dc15a82a302ae5a0c8ab88fb08660d849c3413787320372001c055070e04dc001819504260e2c02880dd04ea2d3c16c8287048e38fc10c837d04d21e3c11d4213870e04dc00185070e860cec20f83ad01ba08641de824705be23bc48f891723c6183c87f9301034e48a40e383270a126144109823b08b65fbc42784850f79084e284863f0b36065424896650102084c0999400877b06543db83f72e8a0ec618a823a875b4cf401f43a180e22b6a1ccc37f04690e1e02a8387026d0e2e003803e870f2b6c1c0d2e500c6040653f8100826f04dc1c080dd044600fc092837904e908b60928378826f0e0409b82230006015406e994f1dca141c044803f00a2049410c824705be23bc48b891b21fe2454941930100ea069c1168383816e02ec96881c68703084409b8ee50676) (q (ReplayFast.packedGroup 6 0x8c008800b0086033c20f8001014207bc13a821901ba08d401e82df298e199c48f8917123a183c4ac90ff12a200a40049769038e05a40d493270a32479412290f5047a090c285828b050200cc11d87b3072614ec4cb889509b6154c8df88b90e8e0f12019c249049618e42d981fd03fe1c9408f8ca108d225e2014d4c7123a254448f8959122e08d433382df04ea00040f780cf0b5a18b40bb8723109e215c42c823b00521ecc24381c70bde030c0c3968101ee59c407f402982ee43ec01e81a92c3a14640ff89ff0479004612380010022008e0f794e104e900460058001011a07bc06e94e7007a531c12293fb122e01640e390ff28da4ff40d38243245222d2005cadb04ea00040f78003807e12ecb6382448003000402a8011007e002c02080032cda0022001c00b0052091c00182230246004401f862d0d8e28bc0e3400b8052091c00182230246002c13a8311002200fc0008743014200340b980230012018411a84b9048a0d8c019406182e600ec13a8061048a4fec41d81c680c360f406e82d92e4e0254121836d122d008e2d685330a7a2eac0118b40805300a4004800b04ea000c111824b049201e40068011100600fa014c00b04ea000c111824b049201e400681230c5a1b1c0524023b21e0ce41dd83ab0279000e00195090006008c008800b0e86028401f821f04320034014800900c2037416c976905e20684c3281c68053000c10c821f002200fc00580a10e8600a4030d5d322d2115c03394168053008c0068219043e004401f850701ba4f8ccb78917005208d487f90fb048647f48ec8245021e071a001c061011a091c0018219002200fc01180a1033a022418081ba8113037416d94fd05de071c0b581a90b1e29cc31340618046033c123824b04920034076951d298e018406e408382d605dc15b406d836a080c15b405783520d9a014c91d12a2245c4d181770c5a06cc344944e8047002c13a4011800201540938071001600040088275001a0de406e966b2fba029a008c00100aa049c011807100160284046874304ea478c56d801106f20374014822302e65034019d727048500a633c804b0b21008e00580010a0e008c0e6831101ce1b0a011c00b04ea0024cbc9340801f05cc8ea81b3123a2544b0d400b804600fc2628235001600d402880890a0e003c9fc81c6801f000400580230066003c1568089024e478c10c833b083e020c014822302e65de2019c00b0112049c0118032801f003c0118ada801f023c036800b001e015c04480dd038e23bc880842c80af023c00780230016022400085072ed220ec09d8057048d023e044800f024e008c00580338002141c00480a70c5a00cc04781c6814f002409d80a6811f00241188182810b18e4316826080af049c1718b3f05be026c0b983771676063c0da402380e2003c02b80232de2091a011c00b0112021437a97510676134c02282e10442071c0119647197a5ecc18c82190789015e02b823500160cec26980890a0e091c10c936f2ba612e41f7824524ea040c0e34085810a629c0cc98a7048a022400582192c5619cc02282ab05c2493440682210676134c0cf8a07197a5bec11187e725ae00ec9fd86b30196071a042c009008a0aac170924d04420004047955f00c6501404281e0811f58ac170804506960aac92682210676134c00580890a0e1d0c02b82470e0a0bfc9d395d302ae116c20483090972023c35a872b08dd023eae983ef020e0a8408192751fed015eb1582e105560114044800b0a0e1c441fe865725e2609418483ef24ea571c0e3400f8152015c00580890002141c06e80f3011e002401e94a5122e43fc87d91d90676107c0e38219048e1edc007408f807a035c047891721fe43ec00491d9038e04bc07040f380ae002c06e80890dea531c48b80f302825d441b481c7030763ac121414180ae0022079c00b0112531c48e895112364a0c48b86f5007a000406b80092ea20da40e382230486169c04040e1807a09bca52891d12a2246c941862d02ee3efc09192852a7607f405b85893329035e0b9832e818f4a0c4a880808153038411a40818c5a048c94281fd016e665202bc0e1046a037402b806d9dca091a02bc03f046a0ae410c833b083e022400594c7122e24744a880ab048a018c03680570446010c50b98f9023204b41e28081068e071a040c2190676107c0b481a923ca07f41218639010208ea02bc00b0112531c48b90ff04920864125833b083e141c0918057038e598406381c50196663a02bc1730a0e245c87f81af123a254448d928321f600f40d480bb292a4d7c05481fb2e82035c02b859906260f2448340aba98e245c87f803d27f602ac0e340e181c2002c07982e70e0a04fcca181610d520224000850701421d0c10c803f01ba0024031803d294a245c87f90fb23b2071c097804301862b0c34198ed07fe061ca79950506c2056cb94814e825f037401e8009294a24744a8862d02ee088c09185332a4a07f42c4874a81c303cc0b0972705fe000432680890486038411d40f380160356123877f01b902fe29982228017003400585070112049c001862d00660292053c53d17c6088a044c00100a9020e09d804b044200a41548140806705ac201402980960b84110924d14e2591cc3f400f830e094a005c00b28e60032005c00b007e003400080828017) (ReplayFast.packedGroup 6 0xa423283b90756223c514896f00c62da41a68349067e2ddc5b38b6b11da0afc22b97b880c710bc2148b7b06ba2db2014c0410a1e018c437800f00ae1254005802f001218b4040808f09e20594014809d03ae184447688f100f2075c287806310de010c09a839500f603a421986b707de1a9c03e85890be655843f388110a5616e44dd89c321f62484b0e806c813b143c031886f112a010c95a809d078a1a7c3b9826b04e2038c9a3409d813a17bc20d88730e160b4c11487cc8053143c031886f092a225405381d7005204d403cc3c500f25fda053c42f00c621bc47d809d105e1f4c1e2870b0e8d0276021813507d201ea02bc081005e13c4020800f00160cec05091bf014e015c0548043013a114ca8c81da813b1ebc3d388951202032c1dd845d0139032e28781db076e02ae05586a6814f028404091bf005e002c05380cb0201029e004862d0676193c8c98bbd014e11b485a40cb8082018c01780090c5a000445488950196116423a85fb245d032e005800f010202848df833b03b60efc060810d218a0afa055c7af09ce168c19486930e8a219c41285ee8153021411d9193257d027604e86dd0ee5023e0208081005e0bdc27880090c5a020c5ac8057011e2d2202bc50f0bea1a9a020c081005e028402b81dd0c8e01045ba4081a9fa0202044c7af05923812040c081005e22d2040c00f010202840c24081805e191c00780c300160cec0508081010a0224a738d2108da2ef467a81872a0a2e64394849281130cec0af811700261e6c3d08298810300bc278800b0676003c45482130026090c08081d70c8e028431081b316ea31240318ac30a1621bc061804306761a9c974822502aa1c740a78b89040e2054044402f805e35040558081001e00bc8a280a9047618e406582e5038600cc77f40cb801600bc007833b010202ac054823b0c7211b42cd850f0f36032c0478b7516de2ddc35385c3022e2dc4884857b1876109c59e40cb801600bc007833b0142020405580a9047618e423691bf23262ef405385fb26a902a6050859b0a1e217431e853b132e154c2a681db076611740548e050f5e2b6a055d769001d02062d68081001e0284017922916c60444089922f1a8100be0079145005d01fe6038c8f03ea30d2017c247001601fc017800d05ba071c20e8244811f06a40e3402f80fe00bc00580a1001e0624a3e8247015618e40478d2081573e7491480c30312010c05580f901ee0cf49d68409082a3484063c46f115e2f7a055d229039e06242cd945b067604d40478493014e086454d40a78676045c11d846d0f362efa047c63d067a560a03fc02f0016003c123833b00fe143c031886f29ce023c31c823b0a76154c05592e280ff143c031886f008601fc053807a8157184c050853b132e15340ed83b308a615cc2bf80ab2ce2560a055c89511fa0e5c5e740a98b36143c26d870902a1023e031808f25c5029e2cd8189018648a4a2d80f70d92073ccc4408fa9ce018c19d8001025a01fc91780a7022e44fc04782dd047611b43cd8bbf17b62e84212914f15b9029e05088a90c7a265c44a81db17c21164235409d83b61174229826c81132eb41a18bbc80ff04d4096850f00c621bca73859b00860624061922928b62b0c95a83c50d0e1a7cbfb8227075215341af402f801e01fc123800b014216b415d8057005e188412d81b1210a0b740b4826680ff002c19d80a10b5a003c03194e700fe02060178621048501fe0c492291f3a2d8c6248459077e04b4086866d057d00be05081dd00ae002c0008b750c9a22a400988a90142015c0ee8b7511e223b447b88e116f22dec5b78b7d0fd61194aa8400f801e088a00fc1750076007c2b3400f805e003c09180090c5a1b1c0e394fd11690106310862d04bd00be00780a1048600240d98080803f246c063891c801f091c00784ed1026003c27680410276048c005833b0142022403f818d0b42519426a8649013a007c624824315b6084c11d94a30c421934c66841901c9003e123800f005e002a044c0a100ae077459e407f80261e6c5a24041848e002c05384ed1026002c05380410112002c19d8243048a058431085050a9208d44a28213038e193403f40a7805e003a044c1230a16090c310808929ea071a047c33b022e3d1c198879717dd00be0508123000200340b98567122e247487d89512b4e08ec31e853b132e22540d381fb08c621e447e87e32f4a071c01797410ef22d1a007c243001e003203fc18d2cd201fca5988070832662c2a0408989da20e2005c00b04e9019e310863904a9002e03392d9001501e62f986a680cf09d4004824700ce02840058079048606cca3980818c8e18b4111853d024614cc60e87ad192101e6a39800103de088c29e808129c208d4299862d01ba050c33380791abd02060008b8303dd002e005800c80cf019c02c40798b5e193a033c00315b50186a7080dc80b300040f7403382d2049c01a918108bd00a603192e28047460c049401184ca539c084400b848e00040118011000207bc13a8223024605cc8ea891d12a26644121800b038e06a422f84a103f6184c31c800908c608ec3d988792641002e008822302e6037413a994f001600a40048033028608d4333818f16b500ce00081ef29ce02ac122402982e6475448e89513322090c2d3891b25060202008c2470002)))) (q (q (ReplayFast.packedGroup 6 0x224047858f012e51640e340978b16090a047c62d2a76088a03ec07d00a9022602a80892a1200340f7804300ba1a841788bc9043207b42a287050bd218b404780dd038e08d401e82d90f1647e42d583090a565b0c225823e811f1aa41788bc90e0a17a40bb808700860174350862d0e2207b404781c70b1e092c12480dd048a00f416c93e3092e13fc2d5891f122e25ec295852d0a62256487d86fb0dfa0334487821b026e274c1c6866a811f010c02e86a105e21c142f4850d290a5484752812d0aa663e4b8486db18a60ec2044c0552a120216006807d8c5a05dc01f8127294e24744a884bb03fa604c122402f805e00fa039d39f001900be06e8245050e014c11c4029801201f4017824700e60e2c13a808500520baa042c00702fe065cb03853d044603740e381250a660a1c0b78c01258230fa014c029066e536418481bd0a1a01a40c08785305a0ffc0e0809902b6096c14382db239a4f14264402983ee14cc17687850dea03d415b808b0b1e0ed449b892f2506273487d97fd137e4da4085950b005216f42dc81a724e6096c153884f0c260c2424484c51e8e3a94acf868b0d361a542a9854d0eaa15ac44294ed11f90206023800c80e714e4006402f80fa001c0f38085005e3bfc07781e5040a0b7488c824d039205f416e932912364a0c48b90fb123e25a488c86f502f21e144f5803b23d214cc043858f017655749b497fd01b2037c2238ef5023a49cc0dc830912920d541ab8971195d00be040802f01a6419c0f882df0a6605e488c932903a2246c94183b5006e644c0b1402f806a00bc18b8073042e4bfc14381250a6605e4a16402f805e06f4044808f06120b2c26b408f85ba4bfc48f860f221a246c94189cd12d21bd401a878523e6215c4298859097644d41ab83d106aa0a0c1438257058e0b1404d87552e3e14cc0bc80370886223405c931a81133efc19281c104f500be25d802f011e070c04481b4811f00d4892891b25060ed40df8fbf01130a1c3c29659226d02160f78275048e0e2c37a96d705ba00d48f9884f10ae08ec5c6838b04ea0374143913700ff12ec18494d9048901f603e8ded001901f603e807f07160206c1680350102071a03fc1930096001c718838b073631a4181807f032604ac18195d3305a281cad48bc907f20c3caf780c525dd01fe01a81930b1e05c4892891d04762704315979b0b72213c29584bb087603ec122914921c901f613a800703ce01f4ca7807f01a2081416c853302f24ca488c89171236247487d9283138205f42c780bb2aba4da42de80d9088e661c08e894b037101feca7807f0103449448d8477044501f61c5807d00ff337c0e3407d806a064c0038171224a247406e821f0432270414382d90e0a0bc42f48c3917924bf415e83e107b62ff421d884f0d3101ee2368bd480f3078c174820d23ea0694159806d8f7e3142032c04b06460194247405985c6094202bc12108da2d72028c2d905090126bb481c68083006c123402d82ee17f2005d4c7012640340bb9046800744b45e54001800207bc00d800b000600b40c8804700ae01640248e3100e2086456d870b05de478c4d09109079e0b4c1fc80408093562441b402d805a016402880570006002c02480dd04460a1c0928239122624c438581c100da071c1da80088093065c9ac8274805b000c005802d03220124b358301073604ac71882192b520f9424081330876201466c402d8016000c02b80590742065cb35853d00120c040248071038208840e39651005a088c092853302de3002036c4ed0d1901ae3be879b0031015e03680570006016403582130142090c0e38327047614142ca95970c3e24a425d89c9048a26942f6406da9fa000a035c3210015018e11a866701b901660018057007e002c5c1800680af2b6c001884b0015010600e8025129e5002017c1310b6a06aa014c85724cd000e005802900e2014400680350006091c10c821f04ea570c48d8915005e03742628287046a01d46a08119024a0f3c4d091090446009400e806b19860f140c99502805f00a410f821900e22b6c6a089a1003a01ac11082e92ca20f92001c02900e2131400182348053002c1c5800d00160cec01f841f0052086418f802f046a0ae43d8933909164c2a017c00b00521aa41c04029805e00a411a402f80161aa4123822329c203740a182df0cce0b8c92e802f04a2071c00483ef119500be171925d033605b46264029a22e62c2005c00b00a900460f48bfb002230c2005c0590036002a008c11903f201fa005c001001607ba007c16b1d2e26f42b6400b805e003c0058011005200ce023819d0b2500a6004862d001a00fc01981c68023003c06180290d52028401780cf030e004402381852952452c04b827909b61064208840b01124a5c07b80850c9e0f7c5d880c717aa2f72008c00f030e00bc27880090c5a00340bb801116b100a60058ada80231a94323400b801e023c0ce808f010200bc005805700521aa4008862d038e06a45ba864f00c6010402b80290f5e5f7c017821f09e2143c05540119e8609bc16e8f43002210747f6402980ae0204047802f0016002431681c703522dd4080864f0052018e0d48b7502ca118c21188f701462da41a08b768053010444a8057001602040e381a916fa22a401780090c5a2dd404785db001e033c19d800116de) (q (ReplayFast.packedGroup 6 0x5adc48d8915006a032c00a82230242008ca6c824500a601d413e803b197e0d0c021403b81965364122891d12a2245c04381fb0402069c95b80b303de1444bfe85df0485008e000803f002a088c09096b71236245401a8309007601d402780228077000401f96b7061200541118121123a2544065804300fe00ea021c001007e0a441438283051e5adc48f89692e4608ec00a8223139a183c48d80cb06ae119402d804300ff01a46a0405b846a0cec124824b0486084c0f7808f221a5c7c3f9865104ae19bc02d83a680870484b5b891b2506245c87d803501965dacaf681c7034e02ec9ff8149144e128414a87fb09a20e3c8f4890d0a2900ee388833b00d60d3ca3b95ec8047032cb0a91e12dad0056000803f2d6e247c307800503de443433095a90676000401f96b7000a5c54065891f12d20374143807f06a900160658001007e49dc8f14001819600043c080cb0002006c123805d0a26054c003805504ea034400682dd013a024c48f8969123a2544061823b0146002431689c1010a071c2c785bb10a629d429685310076088c021891721f62564124824b0046052c0ff81190252047c05b8015000a119407e83af071a037411b823d0cca443a061c6390f3629da051c0cb0002006c0a9800700aa09d4068800d048e027404281c70076088c02182dd0126245c87d8219043e01740d0985d0a96560ca1a86130c7a43c412181a7283e498c011403b8036091c16e8093123a254448d9283122e43ec48f860f0492092c01d80bb28c2048c942824327fe569c00485350a5e08ec31e8997112a069c51381fb09a21664231887911fe1df43d789eb0e42198c11a408581a2032c000801b001a054c13a824705ba001c02a809d012624744a8805d0146032c10c821f00ba0212051c223066643c446080c2813b0344065800d02a6001c02a804982ee05cc0b480090092088a00fc0cb02a60842000c00101aa034400f80a1001706840b280cb02a6001c10f8219044600ec04e89172b86080c123800b01b902760d082230076063c0e381ef0432032c0a9800700aa087c2d6816500ba43eca3082430d76028c123891f12365c5437a82dd13d625a4941866100be037402282e9044232f414f825d006259741ce8413019249fc94d405f8196054cb8a81ef0dea0b744f5800700aa023c3f990fb28c2090c05d803b0492092c332805f04660d541ad830908da51440d398332745017e0658153000e5c1402a401f81a20032005c2f117921c1402e804504422b7c65e8a070062597404e8a3f0192017a000c0d1001a007c06a80cb02a6001c00080550432071c111820d02e60374101891d12a2002c06392072f82030e0d3961b048500ae2cd97588003032c0a98007003e03440a2817b01aa017402a81ef044600ec01582430a22028c48f891d12d2254400082472e2a0b74047884f0142174c309863d14ee08ea000c001019600ac06982428147570c05186bb048d00ae00f8223017600ec0658153000e56d402a401f81aa03440658153000e017402197d70d42030c06b802b016e031402a8219001a071c0b481e301ba080c48b90fb283e090c00f80fb073e49fc06c401f8002034400680d50196054c00380550432078c06e8203123a254408c801f2b4e563c11d400b8002032c0a985ad001503661ca92af0709035e000804301f2007c07f81192fa2032c02e803101861a84beb80d501a2054c0038055043200340e392af044205a406e82d904062d3448e842b12a230dc2e98bed0169030e00080cb00ba010c35097d71586030cbe8801f0b42516c10c941481ab032c0a9827481a71aec00f40d190060284066d3cb0197000411740c78146076204dc5ad015500b610c822300aa091c13a9325063a00b400684f104c6529c0f7891d10b627042c492a5047616bc04d8242810744dc006407b97922dfc15e83db07c20fa45c98b9700f62e8a016d325005a0b0cbba8082805b5dd4016409b8136069c965409b8e1627044a8833b083e186c9ba81fd0a560464171991d00b20f6409f80212b56104c04d40658cf20192060c025003a03da05cc027276d02ae000801b003d02a601f8243044624f40e3408f85ba023a053c2b12ea5028e3a180a18002007a04ec7e10f9e19d40ac409b81f203ec0609890813301c41118275024200ba047c09321ee54ba00cc7bf0031022605d931324de2422039c3ff30320e4200fc22f0052007a019cc4f318211644f3402982a64bec6a0401f8016002200bd5b5002e608a005c2750052002c01980550c5a022400f818b28b2191c29e80bf044605d4630401f805201cc00580550112091c111800d011e162400f4089801600cc02a862d017e088c0e380bb2f6e4d244dd824321f614449b481a7244900ce039800b027614f412396d700aa02fc3168375183e307456d87c111ee23b447088f10c8e1aa460b8c23184a30842ed80ea801701540398033048e5b5c0f78219043e01741b8800d001602140e3400b8b1e022c123821903c6037416d86f50492092c31680710016035401e85ab23e6247c48b88530c1e5ff48868665146e266c13b408583da0894561403380aa00cc042407d82d63a5c6258c51047623dc24f407384ea01f402a808900e5025e20b917b034901ce03980bf0a7a18b409d8375183a193c56d821d09de003203ec07d00aa) (ReplayFast.packedGroup 6 0xcac012802b048e5c54047910d06aa0d5c1e887f30cca08cc13f846308ca00440e381ed0446036c06f811b016e02f44c096610f92214c004401185b2012401e8095123e25a41849723047607bc047884f0dea032c195891b2506245c046822b0432087c00b8243014216b4005863d00be6014111806f072a50bc008402b803a0c2413a805505b2012401e8095123e25a4007870505e200ac1aa8357051211b411a823b09060282015c77d18da0282012c01d061209d402a82d9009200f404a891f12d2003c11580cb007e0a1c1aa96d700a6091a00ec0cb003a01a402e8d40803b007427080218162032a00ec27500aa0b64024803d012a24744a8891b122a245c48f860f001e07bc11580010a56007401082d105e2091c047910d0fe6199404780870492092c06580b129b202b42888245034e090c24b97fd109a5ed4105402184ea015416c8049007a025448b90fb01960fbc1ff81c7029a090c28880b0803b09d40658025003a009c034805d059e0b541c2802f007e105c08c80f70131003e13a822b00aa032c02083330e160b6c066803f00720a1c007800d0122478493b891b004e013c48a92a3276e0e1411c8099082e0464060400f80561c2c0658333008209d417794fd27da4a8c94c81c70012086c01383ef2552069c995800f128608ec4ac8021114a08d2015c70b01960ccc024800d29fa4fb40e3816b001100866788212802b00340658153007e05a4b5b891d12a2246c48a891f12b2086410f812709764a4412282430a1a166c00a81ef04c6091c52284eb09d100560658153007e0104127806080270024065827502a600fc04d802c800300140068001005609d2000c0550026088c0108243000a00340528001007e0484002800d28c206b40b38147002a43ec2368009129a08ec0d188790bb207f200ac61b28c206b402640138042090c02a8005001a032c03a827500f6071c0d6807f0e220054004800f0026020403e82db01ba5fac1cd923524be618a040c19d000200fc13e828701ba0c041cd8a5a80fb0084121805500ea01ec0e381ad04ea01fc00a8009001e08ec0b5861b00d6020c10981ef0a061bd498a89bb12c605ac002800d033a020400080cb06120bbc464807d013e30e41ca921281070154010807500f6071c00a800902d6090c002800d033a06b400082ef187230bc5d981de802b001400a800c80ff00140069509048d01ee00294fd001900ae99280ca80430014006807504ea53f40158041000a003403a827529fa00840d180a080eb032c0029325001901ce002800c80c70f9cca581388057001400680210346032c01582db01ba497c050402b800a0034010819d03460bbc02a8001007e088c0908009027602fc605402180aa071c0318005001a00841778005001a01cc06e8055005602ac12382db169901ce06593eb048e497cb6b402180aa071c031802b000a003401080730142497c0654073800a003411d80ab048e0cec000803f01ba0a1c16d80a105de314461c87af05810086031802b001200140068001007e11b4039824727d64fa4183950901ba008411182872d8604841848ec712ce0d62039c46d00c600ac0048001007e3a5c96689c2805700140068001007e13b42cd802b2cd6174412380dd0c7a0a1c16d812704761e6c23695a712ce0d6a031c005001a059c0b5822300120056040966c800b032c0148275000a090c0318055002a05940b489d7038d018e0028243005209d4000803f006a032c031891f2b86091c66f86bb038e44940044063805209d403982dd00c6091a039c005048600a413a807300f601d40f7878f12d2070430788a9000200fc1aa827d050e037417497c5044605b403182470f8262cc628819b001101ee11d9585014201d60398005048600a413a8001007e032c03a823b112a27bc02082dd0efa1ebc89a823480eb00a413a8001007e010497f891f12d20b7403980cb0f360d54143922d01b901ce00080cb061253646a0406b8e2201aa002c001007e032c25d82450a1a01a42559813005209d4000803f00c6091c97f891f0c1e00140f7952f109e1bd428180cb011a245c25d824500ea268c2ed806b05ba00d42a391cd00e6071c2ca8017260617b402a82230c266122039c02904ea000401f80cb00e6601c00a805480eb01a405084f10b8e216a039c07300aa05dc0b980092ed2088a039c08d019606f4c16807301ba0c24143808280c702ac0318055005201d4ac2811718d901d603180550432066c4408c370669018e0148275002a05a403181c6805300a406540658196026c35d800880c705dc523800880c3037411a8063051a5b22016c0cb005a002202dc12700a9010e02082df00c1008e03491e2802b02340f38219043e032c000833b002a0b5c16c82dd01ba010412387050bd200ec33c8023014e019451f8c5315be124c5a9403b81962f2419d803f046a12f412290e5034e12bc38295c7038e0d14ad480090942088a00ac001007e032cb5b891f12d20054123803b0086014e178833b17922dfc16082bd07ce1aa459f812100f5010e02081ef048e010c1aa83510f16008c11a4043a6de091a01dc015048e000401f96b7123e25a4143829101ba08d4011803b26de0d5a01dc015048e000401f828701ba0a4411a804103de1df43c784cf0475008e33c846d111608ea00ac001007e))) (q (q (ReplayFast.packedGroup 5 0x7ca005c00f00663f52003c0cd007d00160238001001601640508007007e003c00f802d005e0014022800d00e612ac8e695bf22b2297c0308d5901b9007e0228001003e1df4005800f062a006c10f823b01420654082401f8002091c00780288017002c00f405185ba014200fc01f15b5011e122806b0001000e022824300060032002c0472441000e1238005001208ec97f852b000501ae00392aa805300a403540758172032a00cc029003101be04b80ca80db00a40ae406980520e2a009c01301950196c0380ca80c747840654061a4e6032a02fd79301950176a6c80ca80b345cc0654055a1ca032a029c9ef0195013605a80ca8097144c06540498052045a022c02904e9010e01487c080830ccc065403d80ba032a01dc0b3019500e605780ca8067074c0654031837a032a017c50d019500b603480ca8057598c0654025a546032a011c0cb0a1a567c75294d921ca0a4c078401dab3e032a00bc6bb01950056065851306dd004e19991e10e160bbca37400f819656dc9e78d40800f003c00340118ed602aa007c1530195002e0f3800180220284000800d001e59ac06e4001802e0b5c02a800b007e005409080cf011a00440f7800f01ba000429580cb00260b74123803b2be219e4054883f014e652c09c851e802f015400a8173001600fc01a80010a56032cb5b891b25064a34b6680b7038e005c004884d0486169c9e14017801600fc01a8055002a05ccb5b891b000214ac941928d2d9a071c05b96608027004c06540158446002c01f8011001e03740658055002e005416b801d048a08841968ea4803b002c955401780960864065817702d200240e380230aa1005600780dd00220ba45a681a10141004e13a826326f2091a005c00f01ba002c11180cb0432078a005c00f01ba000400580cf008a032c02e8219043e0c0c1108a07006214842a195ef107d002e02a81730196054c13a801103de091cb8a86f505ba27ac33080cb02a609d412382dd00225c5400780dd008a023410c91f500f20ba4159800b00d9004600780dd245a032a007c00100aa032c115800f0676054c99282e3007e003401c801100b24974c63804301220fbc0e381a7122e43ecba08223002a004a008c0cb001e015499281ef25ba098c122824700ca474c019400f800214ac02a80cb001e004400682ef29fa005c00e82472a121c1405487f50141007613a800f002200341778017007e0a1ca7e81c7000214ac02a80cb05b602840d194ab044602a40b381211872018c5fe40179c4a0282008c00f03de09d4000852b00aa09241258219043e032c01e82d90092025448f891b0c1e25a4941801d0612) (ReplayFast.packedGroup 4 0x9c031400580220282001c2ef05ae01a400e800d2d6e245c87d891b000628c401a82f100120114454801516be0a6c3cd804b00c60104385800500a601e4027803b22f2005c040800a802b0b5c034801d001a5adc48e8951122e43ec1788009008a22a402180490096018c0208005004e00ec1f781a7265615b4005840b083200548bc86d908dd00760088009000601f4011803302ea0b0c01883ff14d60072011c01100fa0024178806905ae05e490f8079123e215c30797ef00b20ffc00240178c66015a001c2f10005001603a80628007004400282ef002e22a4001806880130044004401d80be00c426f8038802f0044007806e8023000400b9973001e0044123806100d20114006807300d64bfc295824512364a0c00e91cd2b7e019403f816d006d005e0088247002e13b4b25401780d2011400780dd001a01cc014828700d6091489b802d005e0c2402695bf00390046034801109d6131425d8023022900460348011000a00fc636805b0f6a005c3268b4300ce408c30f81ca802301a48f1800f0022007403995bf00a900fe038813a807b00f401f40818116022203fc383000101b600d806c80fb00141a9402980520112034c069000101ee0028fbc80f300147df4061800a088a02cc005042d011e0028214806700140fb401f800a)) (q (ReplayFast.packedGroup 2 0xc000800f000a001c050806d003e0c94855400780060044007800904c100160088001000a012c006800704ca002c02a8109097a00f401c400b8022011c007825f034e00c49818fec800f00140038001001e01dc002800b001b006c022802b00a1002e88c84c500f5002603680a08007004400180a1004a) (ReplayFast.packedGroup 1 0x2001400880070156000c007801900260104025805d0042042c25d803c800f0044001800f014201b411d40058022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41788 : (runProg 6 (evenMask 217) (s41788,get4 s41788 0) p41788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2975 121),(R Z7375 u104 104),(R u1 Z3 1)⟩,⟨(R Z803 u8 8),Z3833,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z4912,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2421,Z6154,Z2421,Z2421⟩⟩,⟨⟨(R Z191 u100 100),(R u94 Z3204 94),(R (R (R Z7733 u34 34) u98 98) u104 104),(R Z191 u100 100)⟩,⟨Z993,Z4176,Z993,Z993⟩,⟨(R u94 Z1644 94),Z5189,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2589,(R (R Z6553 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨Z511,Z3315,Z511,Z511⟩,⟨(R u94 Z1138 94),Z4616,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1971 37),Z5476,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2732 101),(R (R Z6846 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u94 Z700 94),Z3579,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4785 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5848,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2861,(R (R Z7131 u34 34) u98 98),Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u44 Z3069 44),(R (R Z7447 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3877,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1539 94),Z5026,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u44 Z2442 44),(R Z6264 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z300,Z3259,(R (R Z7757 u34 34) u98 98),Z300⟩,⟨Z1019,Z4284,Z1019,Z1019⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5305,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,Z6586,Z2641,Z2641⟩⟩,⟨⟨Z576,Z3380,Z576,Z576⟩,⟨Z1180,Z4688,Z1180,Z1180⟩,⟨(R u121 Z2100 121),Z5555,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2777 u38 38),Z6916,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u94 Z716 94),Z3666,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1357,(R (R Z4809 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z5954,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2877,Z7188,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z3137 121),Z7506,(R u65 Z62 65)⟩,⟨Z910,(R (R Z4000 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1558 27),Z5083,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,(R (R Z6362 u34 34) u98 98),Z2471,Z2471⟩⟩,⟨⟨(R u65 Z434 65),Z3276,(R Z7774 u104 104),(R u65 Z434 65)⟩,⟨Z1038,Z4356,Z1038,Z1038⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5360,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u36 Z2659 36),Z6682,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R Z616 u108 108),Z3446,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1205,(R (R Z4742 u8 8) u72 72),Z1205,Z1205⟩,⟨(R (R Z2167 u98 98) u108 108),Z5704,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2805,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z754,Z3746,Z754,Z754⟩,⟨(R u91 Z1391 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,Z6022,Z2362,Z2362⟩,⟨(R Z2909 u104 104),(R (R Z7255 u34 34) u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3184 u30 30),(R (R Z7646 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z936,Z4060,Z936,Z936⟩,⟨(R u91 Z1598 91),Z5158,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,Z6484,Z2541,Z2541⟩⟩,⟨⟨Z485,Z3298,Z7839,Z485⟩,⟨(R u85 Z1122 85),Z4468,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1896 101),Z5404,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2686,Z6773,Z2686,Z2686⟩⟩,⟨⟨(R Z669 u69 69),Z3536,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1231,(R (R Z4765 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5798,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2836,Z7029,Z2836,Z2836⟩⟩,⟨⟨Z774,Z3789,Z774,Z774⟩,⟨(R u91 Z1425 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z6086,Z2388,Z2388⟩,⟨(R u121 Z2942 121),(R (R Z7333 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2979 121),Z7393,(R u1 Z7 1)⟩,⟨Z810,Z3854,Z810,Z810⟩,⟨(R u94 Z1527 94),Z4937,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2430,Z6178,Z2430,Z2430⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3225,(R (R Z7738 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1002,Z4227,Z1002,Z1002⟩,⟨(R u94 Z1648 94),Z5205,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2593 u98 98),(R (R Z6557 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u91 Z546 91),Z3321,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z5480,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2740 101),(R Z6858 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z704,Z3595,Z704,Z704⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4792 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,Z5852,Z2276,Z2276⟩,⟨Z2865,(R (R Z7135 u34 34) u98 98),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3099 u108 108),(R (R Z7451 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3882,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1543 94),Z5033,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u44 Z2446 44),Z6286,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R Z324 u8 8),Z3264,(R (R Z7761 u34 34) u98 98),(R Z324 u8 8)⟩,⟨Z1026,Z4299,Z1026,Z1026⟩,⟨(R Z1812 u100 100),Z5318,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,Z6598,Z2647,Z2647⟩⟩,⟨⟨(R u44 Z584 44),Z3386,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1184,Z4704,Z1184,Z1184⟩,⟨Z2112,Z5584,Z2112,Z2112⟩,⟨Z2784,Z6926,Z2784,Z2784⟩⟩,⟨⟨Z726,Z3690,Z726,Z726⟩,⟨(R u91 Z1378 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z5982,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2886,Z7196,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z3144 121),(R (R Z7526 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z920,(R (R Z4020 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1566 27),Z5087,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2484 u108 108),(R Z6369 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z3280,(R Z7804 u104 104),(R u65 Z447 65)⟩,⟨(R u85 Z1070 85),Z4380,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z5370,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u36 Z2663 36),Z6704,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z639,Z3463,Z639,Z639⟩,⟨Z1212,(R (R Z4751 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2175 44),Z5734,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2811,(R (R Z6998 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z759,Z3754,Z759,Z759⟩,⟨(R u27 Z1395 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z6044,Z2371,Z2371⟩,⟨(R u57 Z2929 57),(R Z7268 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3192,(R (R Z7650 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u91 Z964 91),Z4096,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1616,Z5165,Z1616,Z1616⟩,⟨Z2559,(R (R Z6536 u34 34) u98 98),Z2559,Z2559⟩⟩,⟨⟨Z495,Z3302,Z495,Z495⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4524,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5412,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2695,Z6797,Z2695,Z2695⟩⟩,⟨⟨Z673,Z3550,Z673,Z673⟩,⟨Z1238,(R (R Z4769 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2229 44),Z5808,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2841,(R (R Z7058 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z778,Z3813,Z778,Z778⟩,⟨(R u91 Z1429 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6110,Z2401,Z2401⟩,⟨Z2946,(R (R Z7353 u34 34) u98 98),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2998,(R (R Z7424 u34 34) u98 98),(R u1 Z11 1)⟩,⟨(R Z824 u72 72),Z3861,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1531 94),Z4962,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2434,Z6210,Z2434,Z2434⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3239,(R (R (R Z7743 u34 34) u98 98) u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1008,Z4255,Z1008,Z1008⟩,⟨Z1652,Z5278,Z1652,Z1652⟩,⟨Z2618,(R (R Z6562 u34 34) u98 98),Z2618,Z2618⟩⟩,⟨⟨(R u91 Z555 91),Z3351,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1158,Z4659,Z1158,Z1158⟩,⟨(R u101 Z1999 101),Z5495,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2753,Z6870,Z2753,Z2753⟩⟩,⟨⟨Z708,Z3615,Z708,Z708⟩,⟨(R Z1330 u30 30),(R (R Z4799 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u37 Z2287 37),Z5863,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2869,(R Z7146 u104 104),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3103 u108 108),(R Z7467 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,(R (R Z3979 u8 8) u72 72),Z896,Z896⟩,⟨(R u94 Z1547 94),Z5062,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2450,(R (R Z6310 u34 34) u98 98),Z2450,Z2450⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3268,(R (R Z7765 u34 34) u98 98),(R (R Z349 u69 69) u72 72)⟩,⟨Z1030,Z4304,Z1030,Z1030⟩,⟨Z1817,Z5341,Z1817,Z1817⟩,⟨Z2651,(R Z6622 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z602,Z3413,Z602,Z602⟩,⟨(R u85 Z1189 85),Z4716,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2129 44),Z5677,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2794,(R Z6938 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z731,Z3696,Z731,Z731⟩,⟨(R u91 Z1382 91),(R (R Z4831 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,(R (R Z5992 u34 34) u98 98),Z2342,Z2342⟩,⟨Z2892,(R (R Z7228 u34 34) u98 98),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3160,(R (R Z7530 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z927,(R (R Z4032 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1584 91),Z5098,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z6380,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z471,Z3284,(R Z7809 u104 104),Z471⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4428,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z5385,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u36 Z2667 36),(R (R Z6738 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z644,Z3472,Z644,Z644⟩,⟨(R Z1222 u8 8),(R (R Z4756 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2211,Z5747,Z2211,Z2211⟩,⟨Z2824,(R Z7011 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z764,Z3763,Z764,Z764⟩,⟨(R u27 Z1399 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,(R (R Z6064 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u121 Z2933 121),Z7282,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨Z141,Z3196,(R Z7663 u104 104),Z141⟩,⟨(R u91 Z973 91),Z4120,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1629 u30 30),Z5175,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2568,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2568,Z2568⟩⟩,⟨⟨Z499,Z3307,Z499,Z499⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4544,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5417,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2699 u100 100),(R Z6821 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z680,Z3566,Z680,Z680⟩,⟨(R Z1248 u72 72),(R (R Z4775 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2233 44),Z5813,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2853,Z7066,Z2853,Z2853⟩⟩,⟨⟨Z784,Z3820,Z784,Z784⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z4899 u8 8) u72 72),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2407,(R (R Z6130 u34 34) u98 98),Z2407,Z2407⟩,⟨(R u57 Z2950 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u91 Z3029 91) 121),Z7429,(R u1 Z17 1)⟩,⟨(R Z829 u72 72),Z3873,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1535 94),Z5005,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2438,(R (R Z6254 u34 34) u98 98),Z2438,Z2438⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3247,(R (R (R Z7747 u34 34) u98 98) u104 104),(R (R Z295 u69 69) u72 72)⟩,⟨Z1014,Z4271,Z1014,Z1014⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5294,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2627,(R Z6569 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z565,Z3373,Z565,Z565⟩,⟨(R u85 Z1175 85),Z4672,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2067 57),Z5506,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2764,Z6902,Z2764,Z2764⟩⟩,⟨⟨Z712,Z3642,Z712,Z712⟩,⟨Z1348,(R (R Z4804 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u37 Z2296 37),Z5869,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2873,(R (R Z7178 u34 34) u98 98),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z3117 57),Z7478,(R u1 Z38 1)⟩,⟨Z905,(R (R Z3988 u8 8) u72 72),Z905,Z905⟩,⟨(R u94 Z1551 94),Z5073,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u44 Z2454 44),(R Z6318 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u1 Z408 1),Z3272,(R Z7770 u104 104),(R u1 Z408 1)⟩,⟨Z1034,Z4348,Z1034,Z1034⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5351,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u36 Z2655 36),Z6666,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z612,Z3420,Z612,Z612⟩,⟨Z1199,Z4732,Z1199,Z1199⟩,⟨Z2162,Z5699,Z2162,Z2162⟩,⟨Z2801,(R Z6951 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z749,Z3727,Z749,Z749⟩,⟨(R u91 Z1387 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z6010,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2900,(R (R Z7251 u34 34) u98 98),Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3175,Z7552,(R u1 Z101 1)⟩,⟨Z932,(R (R Z4040 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1591 91),Z5134,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),(R (R Z6456 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z481,Z3294,(R Z7813 u104 104),Z481⟩,⟨Z1107,Z4452,Z1107,Z1107⟩,⟨(R u101 Z1891 101),Z5389,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2678,(R Z6756 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z656,Z3495,Z656,Z656⟩,⟨(R Z1226 u8 8),(R (R Z4761 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2220 u108 108),Z5789,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2830,(R Z7015 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z770,Z3783,Z770,Z770⟩,⟨(R u91 Z1421 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,Z6080,Z2381,Z2381⟩,⟨(R u121 Z2938 121),Z7304,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z181,(R u94 Z3200 94),Z7675,Z181⟩,⟨(R u91 Z982 91),Z4155,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,Z5184,Z1640,Z1640⟩,⟨Z2580,(R (R Z6548 u34 34) u98 98),Z2580,Z2580⟩⟩,⟨⟨Z507,Z3311,Z507,Z507⟩,⟨Z1134,Z4596,Z1134,Z1134⟩,⟨(R u37 Z1961 37),Z5461,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2708 37),(R (R Z6842 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z689,Z3572,Z689,Z689⟩,⟨(R Z1252 u72 72),(R (R Z4781 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5819,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2857,(R Z7087 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z796,Z3825,Z796,Z796⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z4903 u8 8) u72 72),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2414,(R Z6137 u104 104),Z2414,Z2414⟩,⟨(R u57 Z2955 57),(R Z7362 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2976 121),Z7384,(R u1 Z4 1)⟩,⟨Z804,Z3835,Z804,Z804⟩,⟨(R u94 Z1483 94),Z4914,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2427,Z6158,Z2427,Z2427⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3205,(R (R Z7735 u34 34) u98 98),(R (R Z192 u72 72) u100 100)⟩,⟨Z995,Z4180,Z995,Z995⟩,⟨(R u94 Z1645 94),Z5190,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2590 u98 98),(R (R Z6554 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z534,Z3316,Z534,Z534⟩,⟨(R u94 Z1139 94),Z4620,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1972 37),Z5477,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),(R (R Z6847 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z701,Z3589,Z701,Z701⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4787 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),Z5849,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2862,(R (R Z7132 u34 34) u98 98),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3074,(R (R Z7448 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u65 Z866 65),Z3879,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1540 94),Z5027,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2443,Z6270,Z2443,Z2443⟩⟩,⟨⟨(R Z321 u8 8),Z3260,(R (R Z7758 u34 34) u98 98),(R Z321 u8 8)⟩,⟨Z1021,Z4288,Z1021,Z1021⟩,⟨(R u36 Z1773 36),Z5307,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2642,Z6588,Z2642,Z2642⟩⟩,⟨⟨(R u44 Z578 44),Z3382,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z5556,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2778 u38 38),Z6917,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u94 Z717 94),Z3668,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1363 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),Z5958,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2878,Z7190,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3138 121),(R (R Z7522 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z911,(R (R Z4004 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1560 27),Z5084,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R (R Z6363 u34 34) u98 98),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z437 65),Z3277,(R Z7775 u104 104),(R u65 Z437 65)⟩,⟨Z1040,Z4360,Z1040,Z1040⟩,⟨(R u36 Z1837 36),Z5361,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2660,Z6688,Z2660,Z2660⟩⟩,⟨⟨(R Z617 u108 108),Z3447,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1206,(R (R Z4744 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2168 u98 98),Z5705,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2806,(R (R Z6995 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z755,Z3749,Z755,Z755⟩,⟨(R u91 Z1392 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2366,Z6030,Z2366,Z2366⟩,⟨(R Z2910 u104 104),(R (R Z7256 u34 34) u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3186,(R (R Z7647 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R u27 Z941 27),Z4080,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨Z2542,(R (R Z6533 u34 34) u98 98),Z2542,Z2542⟩⟩,⟨⟨Z486,Z3299,Z486,Z486⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4500,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1898 101),Z5405,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R (R Z6783 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R Z670 u69 69),Z3545,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1232,(R (R Z4766 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2226 44),Z5799,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2837,(R (R Z7043 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨Z775,Z3792,Z775,Z775⟩,⟨(R u91 Z1426 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6090,Z2389,Z2389⟩,⟨(R u121 Z2943 121),(R Z7335 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2980 121),Z7394,(R u1 Z8 1)⟩,⟨Z813,Z3858,Z813,Z813⟩,⟨(R u94 Z1528 94),Z4957,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2431,Z6188,Z2431,Z2431⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3233,(R (R Z7739 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1004,Z4239,Z1004,Z1004⟩,⟨Z1649,Z5215,Z1649,Z1649⟩,⟨Z2594,(R (R Z6558 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z548 91),Z3331,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1154,Z4644,Z1154,Z1154⟩,⟨(R u101 Z1996 101),Z5484,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6859 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u94 Z705 94),Z3596,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4795 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z5853,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2866,(R (R Z7136 u34 34) u98 98),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3100,(R (R Z7452 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z883,Z3883,Z883,Z883⟩,⟨(R u94 Z1544 94),Z5038,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u44 Z2447 44),Z6288,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨Z326,Z3265,(R (R Z7762 u34 34) u98 98),Z326⟩,⟨Z1027,Z4300,Z1027,Z1027⟩,⟨(R Z1813 u100 100),Z5331,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2648,(R Z6606 u104 104),Z2648,Z2648⟩⟩,⟨⟨Z592,Z3388,Z592,Z592⟩,⟨(R u85 Z1186 85),Z4708,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2117,Z5586,Z2117,Z2117⟩,⟨Z2790,Z6931,Z2790,Z2790⟩⟩,⟨⟨Z727,Z3691,Z727,Z727⟩,⟨(R u91 Z1379 91),(R (R Z4817 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R (R Z5989 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2887,Z7199,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z3150 121),(R (R Z7527 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z922,(R (R Z4023 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1571 27),Z5095,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2485 u104 104),(R Z6370 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3281,(R Z7805 u104 104),(R u65 Z450 65)⟩,⟨(R u85 Z1073 85),Z4408,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1880 37),Z5371,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u36 Z2664 36),(R (R Z6721 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z640,Z3465,Z640,Z640⟩,⟨Z1214,(R (R Z4752 u8 8) u72 72),Z1214,Z1214⟩,⟨Z2188,Z5735,Z2188,Z2188⟩,⟨Z2813,(R (R Z6999 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z760,Z3755,Z760,Z760⟩,⟨(R u27 Z1396 27),(R (R Z4871 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2372,Z6046,Z2372,Z2372⟩,⟨(R u121 Z2930 121),(R Z7269 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u94 Z3193 94),(R (R Z7651 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z4108,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1624,Z5168,Z1624,Z1624⟩,⟨(R Z2562 u34 34),(R (R (R Z6537 u34 34) u98 98) u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨Z496,Z3303,Z496,Z496⟩,⟨(R u85 Z1127 85),Z4528,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1939 101),Z5413,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2696 u100 100),(R Z6798 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z675,Z3551,Z675,Z675⟩,⟨Z1240,(R (R Z4770 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2230 44),Z5809,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2842,Z7059,Z2842,Z2842⟩⟩,⟨⟨Z780,Z3816,Z780,Z780⟩,⟨(R u91 Z1430 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6112,Z2403,Z2403⟩,⟨(R u57 Z2947 57),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u27 Z3003 27) 57),Z7425,(R u1 Z13 1)⟩,⟨Z826,Z3862,Z826,Z826⟩,⟨(R u94 Z1532 94),Z4964,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2435,Z6226,Z2435,Z2435⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3240,(R (R (R Z7744 u34 34) u98 98) u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1011,Z4256,Z1011,Z1011⟩,⟨Z1657,Z5281,Z1657,Z1657⟩,⟨Z2621,(R (R Z6564 u34 34) u98 98),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z557 91),Z3352,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1168,Z4660,Z1168,Z1168⟩,⟨(R u101 Z2000 101),Z5503,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2755,(R (R Z6891 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u94 Z709 94),Z3616,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1344 94),(R (R Z4800 u8 8) u72 72),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u37 Z2290 37),Z5864,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2870,(R Z7149 u104 104),Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z35,Z3105,Z7474,Z35⟩,⟨Z898,(R (R Z3980 u8 8) u72 72),Z898,Z898⟩,⟨(R u94 Z1548 94),Z5065,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2451,(R (R Z6311 u34 34) u98 98),Z2451,Z2451⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3269,(R (R Z7766 u34 34) u98 98),(R (R Z350 u69 69) u72 72)⟩,⟨Z1031,Z4308,Z1031,Z1031⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5345,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2652,(R Z6628 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z603,Z3415,Z603,Z603⟩,⟨(R u85 Z1190 85),Z4720,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2130 44),Z5678,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2796,Z6940,Z2796,Z2796⟩⟩,⟨⟨Z733,Z3697,Z733,Z733⟩,⟨(R u91 Z1383 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z5994,Z2345,Z2345⟩,⟨Z2894,(R Z7230 u104 104),Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3166,(R Z7540 u104 104),(R u1 Z92 1)⟩,⟨Z929,(R (R Z4033 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1585 91),Z5100,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2497 57),Z6390,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z475,Z3291,(R Z7810 u104 104),Z475⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4440,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5386,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2674,(R Z6740 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z647,Z3475,Z647,Z647⟩,⟨Z1223,(R (R Z4757 u8 8) u72 72),Z1223,Z1223⟩,⟨Z2214,Z5748,Z2214,Z2214⟩,⟨Z2827,(R Z7012 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z765,Z3775,Z765,Z765⟩,⟨(R u27 Z1400 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2378,Z6066,Z2378,Z2378⟩,⟨(R u121 Z2934 121),Z7293,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u94 Z3197 94),(R Z7665 u104 104),(R u36 Z161 36)⟩,⟨(R u91 Z977 91),Z4131,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1634 94),Z5176,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2571,(R (R Z6545 u34 34) u98 98),Z2571,Z2571⟩⟩,⟨⟨Z500,Z3308,Z500,Z500⟩,⟨(R u85 Z1131 85),Z4548,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1958,Z5427,Z1958,Z1958⟩,⟨Z2700,Z6823,Z2700,Z2700⟩⟩,⟨⟨Z682,Z3568,Z682,Z682⟩,⟨Z1249,(R (R Z4776 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5814,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2854,(R (R Z7072 u34 34) u98 98),Z2854,Z2854⟩⟩,⟨⟨Z787,Z3822,Z787,Z787⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z4900 u8 8) u72 72),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2409,(R (R Z6131 u34 34) u98 98),Z2409,Z2409⟩,⟨(R u57 Z2951 57),(R (R Z7359 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u91 Z3038 91) 121),Z7431,(R u1 Z18 1)⟩,⟨Z830,Z3874,Z830,Z830⟩,⟨(R u94 Z1536 94),Z5021,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2439,(R (R Z6256 u34 34) u98 98),Z2439,Z2439⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3251,(R (R Z7754 u34 34) u98 98),(R (R Z296 u69 69) u72 72)⟩,⟨Z1015,Z4272,Z1015,Z1015⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5295,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2630,(R Z6570 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z566,Z3375,Z566,Z566⟩,⟨(R u85 Z1176 85),Z4676,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2086,Z5507,Z2086,Z2086⟩,⟨Z2768,(R (R Z6907 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u94 Z713 94),Z3653,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1350 94),(R (R Z4805 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u101 Z2304 101),Z5870,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2874,(R Z7180 u104 104),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z3118 57),Z7482,(R u1 Z40 1)⟩,⟨Z906,(R (R Z3991 u8 8) u72 72),Z906,Z906⟩,⟨(R u94 Z1552 94),Z5075,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2455,Z6332,Z2455,Z2455⟩⟩,⟨⟨(R u1 Z411 1),Z3273,(R Z7771 u104 104),(R u1 Z411 1)⟩,⟨Z1035,Z4352,Z1035,Z1035⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5352,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2656,Z6674,Z2656,Z2656⟩⟩,⟨⟨(R Z613 u108 108),Z3425,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1201,(R (R Z4733 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2164 u98 98) u108 108),Z5700,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2802,Z6954,Z2802,Z2802⟩⟩,⟨⟨Z751,Z3742,Z751,Z751⟩,⟨(R u91 Z1388 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z6014,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2903,(R (R Z7252 u34 34) u98 98),Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3180 u30 30),Z7559,(R u1 Z103 1)⟩,⟨Z933,(R (R Z4044 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1592 91),Z5135,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z6458,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z482,Z3295,(R Z7815 u104 104),Z482⟩,⟨Z1108,Z4456,Z1108,Z1108⟩,⟨(R u101 Z1892 101),Z5399,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2680,Z6759,Z2680,Z2680⟩⟩,⟨⟨(R Z665 u69 69),Z3496,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1227 u8 8),(R (R Z4762 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2221 u108 108),Z5792,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2831,Z7022,Z2831,Z2831⟩⟩,⟨⟨Z771,Z3784,Z771,Z771⟩,⟨(R u91 Z1422 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6081,Z2382,Z2382⟩,⟨(R u121 Z2939 121),Z7308,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3201,Z7676,(R Z188 u72 72)⟩,⟨Z985,Z4156,Z985,Z985⟩,⟨Z1641,Z5185,Z1641,Z1641⟩,⟨Z2582,(R (R Z6549 u34 34) u98 98),Z2582,Z2582⟩⟩,⟨⟨Z508,Z3312,Z508,Z508⟩,⟨(R u94 Z1135 94),Z4600,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1962 37),Z5462,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2712 37),(R (R Z6843 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z694 u30 30),Z3574,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1253 u72 72),(R (R Z4782 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5820,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2858,(R (R Z7108 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z798 u8 8),Z3828,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1476 94),Z4904,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2415,(R Z6138 u104 104),Z2415,Z2415⟩,⟨(R u57 Z2956 57),(R Z7371 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2977 121),Z7387,(R u1 Z5 1)⟩,⟨Z807,Z3837,Z807,Z807⟩,⟨(R u85 Z1487 85),Z4917,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2428,Z6162,Z2428,Z2428⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3211,(R (R Z7736 u34 34) u98 98),(R (R Z193 u72 72) u100 100)⟩,⟨Z1000,Z4184,Z1000,Z1000⟩,⟨(R u94 Z1646 94),Z5191,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2591 u98 98),(R (R Z6555 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u91 Z541 91),Z3317,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1140,Z4628,Z1140,Z1140⟩,⟨(R u37 Z1973 37),Z5478,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6848 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z702,Z3591,Z702,Z702⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4788 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5850,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2863,(R (R Z7133 u34 34) u98 98),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3089,(R (R Z7449 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3880,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1541 94),Z5028,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2444,Z6276,Z2444,Z2444⟩⟩,⟨⟨(R Z322 u8 8),Z3262,(R (R Z7759 u34 34) u98 98),(R Z322 u8 8)⟩,⟨Z1022,Z4292,Z1022,Z1022⟩,⟨Z1791,Z5308,Z1791,Z1791⟩,⟨Z2644,Z6590,Z2644,Z2644⟩⟩,⟨⟨(R u44 Z580 44),Z3384,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z5568,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2779 u38 38),(R (R Z6922 u34 34) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z719,Z3670,Z719,Z719⟩,⟨(R u27 Z1364 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z5962,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2879,(R (R Z7192 u34 34) u98 98),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3142 121),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u65 Z64 65)⟩,⟨Z913,(R (R Z4008 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1564 27),Z5085,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6364 u34 34) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3278,Z7789,(R u65 Z441 65)⟩,⟨Z1041,Z4364,Z1041,Z1041⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5362,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2661 36),Z6690,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z618,Z3449,Z618,Z618⟩,⟨Z1208,(R (R Z4747 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2169 u98 98) u108 108),Z5706,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2808,(R (R Z6996 u34 34) u98 98),Z2808,Z2808⟩⟩,⟨⟨Z757,Z3750,Z757,Z757⟩,⟨(R u91 Z1393 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z6038,Z2367,Z2367⟩,⟨(R Z2911 u104 104),(R Z7257 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3187,(R (R Z7648 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u27 Z945 27),Z4088,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,Z5162,Z1614,Z1614⟩,⟨Z2548,(R (R Z6534 u34 34) u98 98),Z2548,Z2548⟩⟩,⟨⟨Z488,Z3300,Z488,Z488⟩,⟨(R u85 Z1124 85),Z4512,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1899 101),Z5408,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2691,Z6787,Z2691,Z2691⟩⟩,⟨⟨Z671,Z3546,Z671,Z671⟩,⟨Z1234,(R (R Z4767 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2227 44),Z5800,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2839,(R Z7045 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z776,Z3810,Z776,Z776⟩,⟨(R u91 Z1427 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z6094,Z2392,Z2392⟩,⟨(R u121 Z2944 121),Z7337,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2981 121),(R (R Z7401 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z816,Z3859,Z816,Z816⟩,⟨(R u94 Z1529 94),Z4959,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2432,(R (R Z6194 u34 34) u98 98),Z2432,Z2432⟩⟩,⟨⟨Z247,Z3234,(R (R Z7740 u34 34) u98 98),Z247⟩,⟨Z1005,Z4240,Z1005,Z1005⟩,⟨Z1650,Z5233,Z1650,Z1650⟩,⟨Z2600,(R (R Z6559 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u91 Z550 91),Z3339,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1156,Z4652,Z1156,Z1156⟩,⟨(R u101 Z1997 101),Z5490,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6860 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z706,Z3613,Z706,Z706⟩,⟨Z1307,(R (R Z4796 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2284 37),Z5854,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2867,(R Z7137 u104 104),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3101 u108 108),(R Z7462 u104 104),(R u65 Z32 65)⟩,⟨Z885,Z3886,Z885,Z885⟩,⟨(R u94 Z1545 94),Z5039,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u44 Z2448 44),Z6304,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3266,(R (R Z7763 u34 34) u98 98),(R (R Z347 u69 69) u72 72)⟩,⟨Z1028,Z4301,Z1028,Z1028⟩,⟨(R Z1814 u100 100),Z5338,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,(R Z6614 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z593,Z3390,Z593,Z593⟩,⟨(R u85 Z1187 85),Z4711,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2118 44),Z5672,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2791,Z6934,Z2791,Z2791⟩⟩,⟨⟨Z728,Z3692,Z728,Z728⟩,⟨(R u91 Z1380 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,(R (R Z5990 u34 34) u98 98),Z2329,Z2329⟩,⟨Z2889,(R (R Z7205 u34 34) u98 98),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3155,(R (R Z7528 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z924,(R (R Z4024 u8 8) u72 72),Z924,Z924⟩,⟨(R u27 Z1572 27),Z5096,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6371 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z455,Z3282,(R Z7806 u104 104),Z455⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4412,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5372,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2665,(R Z6723 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z642,Z3469,Z642,Z642⟩,⟨Z1216,(R (R Z4753 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨Z2815,(R (R Z7000 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z761,Z3756,Z761,Z761⟩,⟨(R u27 Z1397 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,(R (R Z6061 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u121 Z2931 121),(R Z7270 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z3194 94),(R Z7661 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z4112,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,Z5171,Z1626,Z1626⟩,⟨Z2563,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2563,Z2563⟩⟩,⟨⟨Z497,Z3304,Z497,Z497⟩,⟨(R u85 Z1128 85),Z4536,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1940 101),Z5415,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2697 u100 100),Z6800,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z676,Z3563,Z676,Z676⟩,⟨Z1242,(R (R Z4771 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5811,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2845,(R Z7060 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z781,Z3817,Z781,Z781⟩,⟨Z1446,(R (R Z4897 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2404,Z6114,Z2404,Z2404⟩,⟨(R u57 Z2948 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u27 Z3012 27) 57),(R Z7426 u104 104),(R u1 Z15 1)⟩,⟨(R Z827 u72 72),Z3866,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1533 94),Z4975,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u44 Z2436 44),Z6238,(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R Z272 u38 38),Z3245,(R (R (R Z7745 u34 34) u98 98) u104 104),(R Z272 u38 38)⟩,⟨Z1012,Z4264,Z1012,Z1012⟩,⟨Z1659,Z5282,Z1659,Z1659⟩,⟨Z2623,(R (R Z6565 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u91 Z558 91),Z3353,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1169 u21 21),Z4664,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2009 u104 104),Z5504,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2758,Z6899,Z2758,Z2758⟩⟩,⟨⟨Z710,Z3619,Z710,Z710⟩,⟨(R u94 Z1345 94),(R (R Z4801 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u37 Z2291 37),Z5866,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2871,(R Z7150 u104 104),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z3106 57),Z7475,(R u1 Z36 1)⟩,⟨Z901,(R (R Z3983 u8 8) u72 72),Z901,Z901⟩,⟨(R u94 Z1549 94),Z5066,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u44 Z2452 44),(R (R Z6312 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z352 u69 69),Z3270,(R (R Z7767 u34 34) u98 98),(R Z352 u69 69)⟩,⟨Z1032,Z4312,Z1032,Z1032⟩,⟨(R u36 Z1824 36),Z5349,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2653 36),Z6654,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z605,Z3417,Z605,Z605⟩,⟨Z1193,Z4724,Z1193,Z1193⟩,⟨(R u44 Z2133 44),Z5679,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2797,Z6942,Z2797,Z2797⟩⟩,⟨⟨Z735,Z3703,Z735,Z735⟩,⟨(R u91 Z1384 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,(R Z5998 u104 104),Z2348,Z2348⟩,⟨Z2896,(R (R Z7248 u34 34) u98 98),Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3169,(R Z7543 u104 104),(R u1 Z99 1)⟩,⟨Z930,(R (R Z4035 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1586 91),Z5101,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z6394,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z478,Z3292,(R Z7811 u104 104),Z478⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4444,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z5387,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2675,Z6746,Z2675,Z2675⟩⟩,⟨⟨Z648,Z3489,Z648,Z648⟩,⟨(R Z1224 u8 8),(R (R Z4759 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2217 u108 108),Z5750,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2828,(R Z7013 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z766,Z3776,Z766,Z766⟩,⟨(R u27 Z1401 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2379,(R Z6070 u104 104),Z2379,Z2379⟩,⟨(R u121 Z2936 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3198,Z7673,(R Z162 u8 8)⟩,⟨(R u91 Z979 91),Z4132,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1635 94),Z5177,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2574,(R (R Z6546 u34 34) u98 98),Z2574,Z2574⟩⟩,⟨⟨Z501,Z3309,Z501,Z501⟩,⟨(R u94 Z1132 94),Z4552,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1959 37),Z5445,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2703 37),(R (R Z6839 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z684,Z3569,Z684,Z684⟩,⟨(R Z1250 u72 72),(R (R Z4777 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2235 44),Z5815,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2855,(R Z7074 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z789,Z3823,Z789,Z789⟩,⟨(R Z1470 u30 30),(R (R Z4901 u8 8) u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2412,(R (R Z6132 u34 34) u98 98),Z2412,Z2412⟩,⟨(R u57 Z2952 57),(R (R Z7360 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u91 Z3040 91) 121),(R (R Z7444 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u1 Z840 1),Z3875,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1537 94),Z5022,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u44 Z2440 44),Z6258,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3257,(R (R Z7755 u34 34) u98 98),(R (R Z297 u69 69) u72 72)⟩,⟨Z1016,Z4279,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5296,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,(R Z6571 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u44 Z569 44),Z3376,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u85 Z1177 85),Z4680,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2093 121),Z5508,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2771,(R Z6909 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u94 Z714 94),Z3661,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1351 94),(R (R Z4806 u8 8) u72 72),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u101 Z2307 101),Z5871,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2875,Z7182,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z3132 121),(R (R Z7502 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z908,(R (R Z3992 u8 8) u72 72),Z908,Z908⟩,⟨Z1553,Z5076,Z1553,Z1553⟩,⟨Z2464,Z6338,Z2464,Z2464⟩⟩,⟨⟨(R u1 Z415 1),Z3274,(R Z7772 u104 104),(R u1 Z415 1)⟩,⟨Z1036,Z4353,Z1036,Z1036⟩,⟨(R u36 Z1828 36),Z5354,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2657 36),Z6676,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R Z614 u108 108),Z3441,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1202,(R (R Z4734 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z2165 u98 98) u108 108),Z5702,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2803,(R (R Z6972 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z752,Z3743,Z752,Z752⟩,⟨(R u91 Z1389 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z6016,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z2906 u104 104),(R (R Z7253 u34 34) u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3181 u30 30),(R (R Z7643 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z934,(R (R Z4048 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1596 91),Z5136,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),(R Z6462 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z483,Z3296,Z7835,Z483⟩,⟨Z1111,Z4460,Z1111,Z1111⟩,⟨(R u101 Z1894 101),Z5400,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2682,Z6764,Z2682,Z2682⟩⟩,⟨⟨(R Z666 u69 69),Z3508,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1228,(R (R Z4763 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2222,Z5793,Z2222,Z2222⟩,⟨Z2833,Z7023,Z2833,Z2833⟩⟩,⟨⟨Z772,Z3786,Z772,Z772⟩,⟨(R u91 Z1423 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,Z6082,Z2385,Z2385⟩,⟨(R u121 Z2940 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R u94 Z3202 94),Z7680,(R (R Z189 u72 72) u100 100)⟩,⟨Z989,Z4164,Z989,Z989⟩,⟨Z1642,Z5187,Z1642,Z1642⟩,⟨Z2585,(R (R Z6550 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨Z509,Z3313,Z509,Z509⟩,⟨(R u94 Z1136 94),Z4608,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1969 37),Z5463,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R (R Z6844 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z698,Z3575,Z698,Z698⟩,⟨Z1254,(R (R Z4783 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 Z2239 44),Z5837,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2859,(R (R Z7128 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R Z799 u8 8),Z3829,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1477 94),Z4906,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2418,(R Z6139 u104 104),Z2418,Z2418⟩,⟨(R u121 Z2973 121),(R Z7372 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2978 121),Z7388,(R u1 Z6 1)⟩,⟨Z809,Z3841,Z809,Z809⟩,⟨(R u85 Z1493 85),Z4930,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2429,Z6176,Z2429,Z2429⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3219,(R (R Z7737 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1001,Z4188,Z1001,Z1001⟩,⟨(R u94 Z1647 94),Z5192,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2592 u98 98),(R (R Z6556 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u91 Z544 91),Z3319,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1141 94),Z4636,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1974 37),Z5479,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2738 101),(R Z6857 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u94 Z703 94),Z3593,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4790 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2246 44),Z5851,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2864,(R (R Z7134 u34 34) u98 98),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3096,(R (R Z7450 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u65 Z872 65),Z3881,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1542 94),Z5029,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2445,Z6282,Z2445,Z2445⟩⟩,⟨⟨(R Z323 u8 8),Z3263,(R (R Z7760 u34 34) u98 98),(R Z323 u8 8)⟩,⟨Z1025,Z4296,Z1025,Z1025⟩,⟨Z1811,Z5312,Z1811,Z1811⟩,⟨Z2646,Z6596,Z2646,Z2646⟩⟩,⟨⟨(R u44 Z583 44),Z3385,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1183,Z4700,Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z5582,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2781,(R Z6924 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z724,Z3689,Z724,Z724⟩,⟨(R u27 Z1377 27),(R (R Z4812 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z5966,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2881,(R Z7194 u104 104),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3143 121),(R (R Z7525 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z918,(R (R Z4016 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1565 27),Z5086,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6366,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3279,(R Z7803 u104 104),(R u65 Z443 65)⟩,⟨(R u85 Z1069 85),Z4368,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u36 (R Z1841 u34 34) 36),Z5366,(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨Z2662,Z6702,Z2662,Z2662⟩⟩,⟨⟨Z621,Z3456,Z621,Z621⟩,⟨Z1210,(R (R Z4750 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2170,Z5707,Z2170,Z2170⟩,⟨Z2810,(R (R Z6997 u34 34) u98 98),Z2810,Z2810⟩⟩,⟨⟨Z758,Z3752,Z758,Z758⟩,⟨Z1394,(R (R Z4869 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2368,Z6042,Z2368,Z2368⟩,⟨(R u57 Z2915 57),(R Z7266 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z3188 94),(R (R Z7649 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),Z4095,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1615,Z5163,Z1615,Z1615⟩,⟨Z2554,(R (R Z6535 u34 34) u98 98),Z2554,Z2554⟩⟩,⟨⟨Z489,Z3301,Z489,Z489⟩,⟨(R u85 Z1125 85),Z4520,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1901 101),Z5409,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2694 u100 100),(R (R Z6796 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z672,Z3548,Z672,Z672⟩,⟨Z1236,(R (R Z4768 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5807,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2840,Z7056,Z2840,Z2840⟩⟩,⟨⟨Z777,Z3811,Z777,Z777⟩,⟨(R u91 Z1428 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2398,Z6102,Z2398,Z2398⟩,⟨(R u121 Z2945 121),Z7341,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2982 121),Z7405,(R u1 Z10 1)⟩,⟨Z822,Z3860,Z822,Z822⟩,⟨(R u94 Z1530 94),Z4960,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2433,(R (R Z6196 u34 34) u98 98),Z2433,Z2433⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3236,(R (R (R Z7742 u34 34) u98 98) u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1006,Z4253,Z1006,Z1006⟩,⟨Z1651,Z5261,Z1651,Z1651⟩,⟨Z2616,(R (R Z6560 u34 34) u98 98),Z2616,Z2616⟩⟩,⟨⟨(R u91 Z554 91),Z3341,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1157,Z4657,Z1157,Z1157⟩,⟨(R u101 Z1998 101),Z5493,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6861 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u94 Z707 94),Z3614,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1329 u30 30),(R (R Z4797 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u37 Z2285 37),Z5857,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2868,Z7140,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3102 u108 108),(R Z7463 u104 104),(R u65 Z33 65)⟩,⟨Z894,(R (R Z3976 u8 8) u72 72),Z894,Z894⟩,⟨(R u94 Z1546 94),Z5058,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2449,(R (R Z6309 u34 34) u98 98),Z2449,Z2449⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3267,(R (R Z7764 u34 34) u98 98),(R (R Z348 u69 69) u72 72)⟩,⟨Z1029,Z4303,Z1029,Z1029⟩,⟨(R Z1815 u100 100),Z5340,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2650 36),(R Z6620 u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨(R u85 Z1188 85),Z4712,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2121 44),Z5676,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2792,(R (R Z6936 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨Z729,Z3694,Z729,Z729⟩,⟨(R u91 Z1381 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R (R Z5991 u34 34) u98 98),Z2341,Z2341⟩,⟨Z2890,(R Z7207 u104 104),Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z88,Z3158,(R (R Z7529 u34 34) u98 98),Z88⟩,⟨Z925,(R (R Z4028 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1580 91),Z5097,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6378,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z459,Z3283,(R Z7807 u104 104),Z459⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4416,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1883 37),Z5383,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u36 Z2666 36),Z6727,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z643,Z3470,Z643,Z643⟩,⟨Z1219,(R (R Z4755 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2209,Z5737,Z2209,Z2209⟩,⟨Z2821,(R Z7001 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z763,Z3757,Z763,Z763⟩,⟨(R u27 Z1398 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,(R (R Z6062 u34 34) u98 98),Z2376,Z2376⟩,⟨(R u121 Z2932 121),(R Z7271 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z139,Z3195,(R Z7662 u104 104),Z139⟩,⟨(R u91 Z971 91),Z4116,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u30 30),Z5174,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2565 u34 34),(R (R (R Z6539 u34 34) u98 98) u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨Z498,Z3305,Z498,Z498⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4540,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1941 101),Z5416,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2698 u100 100),(R (R Z6819 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z678,Z3564,Z678,Z678⟩,⟨Z1245,(R (R Z4773 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5812,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2850,Z7064,Z2850,Z2850⟩⟩,⟨⟨Z783,Z3818,Z783,Z783⟩,⟨Z1447,(R (R Z4898 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2406,Z6122,Z2406,Z2406⟩,⟨(R u57 Z2949 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u27 Z3014 27) 57),Z7428,(R u1 Z16 1)⟩,⟨(R Z828 u72 72),Z3868,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1534 94),Z5003,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2437,Z6248,Z2437,Z2437⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3246,(R (R (R Z7746 u34 34) u98 98) u104 104),(R (R Z294 u69 69) u72 72)⟩,⟨Z1013,Z4269,Z1013,Z1013⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5283,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2626,(R (R Z6568 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z560,Z3372,Z560,Z560⟩,⟨(R Z1170 u21 21),Z4668,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5505,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2762,Z6901,Z2762,Z2762⟩⟩,⟨⟨(R u94 Z711 94),Z3620,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1347,(R (R Z4802 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u37 Z2294 37),Z5868,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2872,Z7173,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z3112 57),Z7476,(R u1 Z37 1)⟩,⟨Z904,(R (R Z3984 u8 8) u72 72),Z904,Z904⟩,⟨(R u94 Z1550 94),Z5072,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u44 Z2453 44),Z6316,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z406,Z3271,(R (R Z7768 u34 34) u98 98),Z406⟩,⟨Z1033,Z4320,Z1033,Z1033⟩,⟨(R u36 Z1825 36),Z5350,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2654,Z6656,Z2654,Z2654⟩⟩,⟨⟨Z608,Z3418,Z608,Z608⟩,⟨Z1194,Z4728,Z1194,Z1194⟩,⟨Z2150,Z5698,Z2150,Z2150⟩,⟨Z2800,(R (R Z6949 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨Z739,Z3706,Z739,Z739⟩,⟨(R u91 Z1385 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),Z6006,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2898,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3172,(R Z7544 u104 104),(R u1 Z100 1)⟩,⟨Z931,(R (R Z4036 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1590 91),Z5111,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),(R (R Z6454 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z480,Z3293,(R Z7812 u104 104),Z480⟩,⟨Z1095,Z4448,Z1095,Z1095⟩,⟨(R u101 Z1890 101),Z5388,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,(R (R Z6754 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z654,Z3491,Z654,Z654⟩,⟨(R Z1225 u8 8),(R (R Z4760 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2219 u108 108),Z5751,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2829,(R Z7014 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z768,Z3780,Z768,Z768⟩,⟨(R u27 Z1403 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,Z6078,Z2380,Z2380⟩,⟨(R u121 Z2937 121),Z7301,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨Z175,(R u94 Z3199 94),Z7674,Z175⟩,⟨(R u91 Z980 91),Z4140,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1636 94),Z5183,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2578,(R (R Z6547 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨Z506,Z3310,Z506,Z506⟩,⟨Z1133,Z4592,Z1133,Z1133⟩,⟨(R u37 Z1960 37),Z5460,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2706 37),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z686,Z3570,Z686,Z686⟩,⟨(R Z1251 u72 72),(R (R Z4780 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2236 44),Z5816,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2856,(R (R Z7085 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z793,Z3824,Z793,Z793⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z4902 u8 8) u72 72),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2413,Z6134,Z2413,Z2413⟩,⟨(R u57 Z2953 57),(R (R Z7361 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z3041 91) 121),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z3876,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1538 94),Z5025,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u44 Z2441 44),(R Z6262 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R Z298 u69 69),Z3258,(R (R Z7756 u34 34) u98 98),(R Z298 u69 69)⟩,⟨Z1018,Z4280,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5297,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z6582,Z2639,Z2639⟩⟩,⟨⟨(R u44 Z572 44),Z3378,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u85 Z1178 85),Z4684,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2096 121),Z5530,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2776 u38 38),Z6911,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z715,Z3663,Z715,Z715⟩,⟨(R u94 Z1352 94),(R (R Z4807 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u101 Z2310 101),Z5872,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2876,Z7187,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3136 121),(R Z7504 u104 104),(R u1 Z43 1)⟩,⟨Z909,(R (R Z3996 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1554 27),Z5079,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z6342,Z2465,Z2465⟩⟩,⟨⟨(R u1 Z424 1),Z3275,(R Z7773 u104 104),(R u1 Z424 1)⟩,⟨Z1037,Z4355,Z1037,Z1037⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5356,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2658,Z6678,Z2658,Z2658⟩⟩,⟨⟨(R Z615 u108 108),Z3443,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1203,(R (R Z4736 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2166 u108 108),Z5703,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2804,(R (R Z6992 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z753,Z3745,Z753,Z753⟩,⟨(R u91 Z1390 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z6018,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z2908 u104 104),(R (R Z7254 u34 34) u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3182 u30 30),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u65 Z116 65)⟩,⟨Z935,Z4052,Z935,Z935⟩,⟨(R u91 Z1597 91),Z5141,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,Z6472,Z2537,Z2537⟩⟩,⟨⟨Z484,Z3297,Z7836,Z484⟩,⟨Z1114,Z4464,Z1114,Z1114⟩,⟨(R u101 Z1895 101),Z5403,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2684,(R (R Z6769 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨(R Z668 u69 69),Z3512,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1229,(R (R Z4764 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z5796,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2834,Z7026,Z2834,Z2834⟩⟩,⟨⟨Z773,Z3787,Z773,Z773⟩,⟨(R u91 Z1424 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2386,Z6084,Z2386,Z2386⟩,⟨(R u121 Z2941 121),(R Z7312 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R u94 Z3203 94),Z7683,(R (R Z190 u72 72) u100 100)⟩,⟨Z990,Z4168,Z990,Z990⟩,⟨(R u94 Z1643 94),Z5188,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2588 u98 98),(R (R Z6552 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z510,Z3314,Z510,Z510⟩,⟨Z1137,Z4612,Z1137,Z1137⟩,⟨(R u37 Z1970 37),Z5474,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),(R (R Z6845 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z699,Z3577,Z699,Z699⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4784 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5847,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2860,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z801 u8 8),Z3830,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z4910,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2420,Z6146,Z2420,Z2420⟩,⟨(R u121 Z2974 121),(R Z7374 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41788 ok41788)
