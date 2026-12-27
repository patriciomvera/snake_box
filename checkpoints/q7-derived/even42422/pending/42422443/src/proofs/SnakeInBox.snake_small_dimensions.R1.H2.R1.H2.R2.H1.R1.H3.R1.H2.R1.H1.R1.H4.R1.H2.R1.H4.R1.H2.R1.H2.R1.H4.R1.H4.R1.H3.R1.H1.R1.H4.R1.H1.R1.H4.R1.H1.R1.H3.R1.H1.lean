import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s41033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372081034554964132026) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315628109) (lf 9371954881531346681884) (lf 7315628109) (lf 7315628109)) (node (lf 9003074085041039229124) (lf 7674728318260832927758) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5301854223) (lf 141304359002353) (lf 5301854223) (lf 5301854223)) (node (lf 417811) (lf 900827139132686376) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 9372080988917983051816) (lf 16443416773) (lf 16443416773)) (node (lf 136905372803273) (lf 7674584209669826576410) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7895918115861830975622) (lf 3375401) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362559541) (lf 1080971125838446656) (lf 4362559541) (lf 4362559541)) (node (lf 16846119067) (lf 9298276015816687157320) (lf 16846119067) (lf 16846119067)) (node (lf 132507192090799) (lf 120957285662756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122606352326799) (lf 3539287) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681079912863791333380) (lf 7084306412609045069848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70925010313249) (lf 16577790056) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056371) (lf 127558247841886) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335443) (lf 1153060609606975708) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 963877532842246168) (lf 6912598055) (lf 6912598055)) (node (lf 14966972615) (lf 9150449838557864919070) (lf 14966972615) (lf 14966972615)) (node (lf 128108608413863) (lf 8707863079980758712334) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 141303419248833) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 1035935128222482476) (lf 516153) (lf 516153)) (node (lf 14967038103) (lf 9150620984139798331438) (lf 14967038103) (lf 14967038103)) (node (lf 16040960235) (lf 8191246166121964421146) (lf 16040960235) (lf 16040960235))) (node (node (lf 50031738707987) (lf 3506485) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389042205) (lf 1026937276360065108) (lf 8389042205) (lf 8389042205)) (node (lf 105181121531399715324264476) (lf 9298276037806919712880) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 62129856946281) (lf 9445732855025110859812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486430125394151096454) (lf 8265006119719660945432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101305041) (lf 1044949474772582480) (lf 15101305041) (lf 15101305041)) (node (lf 16980582645) (lf 8560226106682844512324) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13221798021) (lf 141304358756543) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 900827138327379996) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1080987069898670280) (lf 7084387486198430908456) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454243881) (lf 107762072190996) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801187861) (lf 3178761) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023615) (lf 1135014320159031342) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 9371846811632964010042) (lf 15101239449) (lf 15101239449)) (node (lf 110016824881924623630630988) (lf 10737762336) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (node (lf 12953575611) (lf 1117015865977405536) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701911) (lf 10737836064) (lf 69825498701911) (lf 69825498701911)) (node (lf 132507192107217) (lf 999913472794427434) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 123708011454623) (lf 3309933) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 6641539521041959993372) (lf 128106595147973) (lf 128106595147973)) (node (lf 15504007331) (lf 5903651735997144842254) (lf 15504007331) (lf 15504007331)) (node (lf 2023655) (lf 8560280156475442823248) (lf 2023655) (lf 2023655)))) (node (node (node (lf 335897) (lf 70927023808577) (lf 335897) (lf 335897)) (node (lf 15839109284) (lf 900827138461597726) (lf 15839109284) (lf 15839109284)) (node (lf 64327672045637) (lf 9298059825442386935848) (lf 64327672045637) (lf 64327672045637)) (node (lf 132506789404901) (lf 8560181044298291658772) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7822230220957885309074) (lf 3490073) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 900827140340645946) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 9298276011418640646208) (lf 8255152219) (lf 8255152219)) (node (lf 1080994218402152620) (lf 7674737335355692335136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14832378013) (lf 3260747) (lf 14832378013) (lf 14832378013)) (node (lf 140750441922744) (lf 1135039060579942512) (lf 140750441922744) (lf 140750441922744)) (node (lf 140202699579551) (lf 120958292295722) (lf 140202699579551) (lf 140202699579551)) (node (lf 958515) (lf 122059079008326) (lf 958515) (lf 958515))) (node (node (lf 15235063971) (lf 3252619) (lf 15235063971) (lf 15235063971)) (node (lf 745539) (lf 8264952078723155656732) (lf 745539) (lf 745539)) (node (lf 130307766132963) (lf 8191093037137563779086) (lf 130307766132963) (lf 130307766132963)) (lf 9445854497302812360888)))) (node (node (node (node (lf 155659) (lf 8658067565) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 107213658325003) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 9150620974244193681436) (lf 7449747535) (lf 7449747535)) (node (lf 9003074083391570215076) (lf 9445615749340171108366) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113811198697607) (lf 141304358969537) (lf 113811198697607) (lf 113811198697607)) (node (lf 1466515) (lf 1026927928699289640) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 9150368781461153497132) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150666052579048063176) (lf 107762474844186) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10330428900450345598996) (lf 3195179) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857197) (lf 954873085252239432) (lf 3959857197) (lf 3959857197)) (node (lf 68725987057755) (lf 9372026971011221946454) (lf 68725987057755) (lf 68725987057755)) (node (lf 140203907735727) (lf 130852890460196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122606218076303) (lf 3244381) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907571875973) (lf 8412471985918548705304) (lf 125907571875973) (lf 125907571875973)) (node (lf 12987084341976450596896) (lf 15973376110) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9224480056518695862450) (lf 129757942218856) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1089541) (lf 2089087) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 1080971123154092056) (lf 15503532199) (lf 15503532199)) (node (lf 14966972559) (lf 9298167906335885885470) (lf 14966972559) (lf 14966972559)) (node (lf 9076870068535266394310) (lf 84672327663636) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 9482770506746634698944) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 1144021519279570988) (lf 319511) (lf 319511)) (node (lf 15101255893) (lf 7379562419573154644020) (lf 15101255893) (lf 15101255893)) (node (lf 16846282987) (lf 8191291202118238208026) (lf 16846282987) (lf 16846282987))) (node (node (lf 85232590957988797898440714) (lf 3424567) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11658900732827557789724) (lf 1135023667417153620) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 139103053766813) (lf 9529876494) (lf 139103053766813) (lf 139103053766813)) (node (lf 62129856913489) (lf 14764703786) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 53330676293663) (lf 3457381) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453701) (lf 9298023787849274884120) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890896033) (lf 1112519963803762768) (lf 123709890896033) (lf 123709890896033)) (node (lf 16980549861) (lf 8707854102468317904964) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764852231) (lf 9445881521099734106334) (lf 4764852231) (lf 4764852231)) (node (lf 127555698237604) (lf 1026927927893983260) (lf 127555698237604) (lf 127555698237604)) (node (lf 131956429430984) (lf 8486340035802906968104) (lf 131956429430984) (lf 131956429430984)) (node (lf 66528037642341) (lf 122055723565076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840614172431630340) (lf 3326217) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361316282518) (lf 878307492533633076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950537) (lf 9150485886046581620800) (lf 16711950537) (lf 16711950537)) (node (lf 110016824868412175078228012) (lf 108862389141536) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (node (lf 12819325103) (lf 1144037463741677664) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418591) (lf 936847139521822752) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303419347177) (lf 1153035862406725674) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 123708011454617) (lf 3260783) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027399365) (lf 7084306414808068325404) (lf 14027399365) (lf 14027399365)) (node (lf 57731139264581) (lf 8707556835206096961550) (lf 57731139264581) (lf 57731139264581)) (node (lf 113643749955258445950943288) (lf 8707863116264642429008) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 9740205152083657146372) (lf 70926889590897) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 11142328850567594819598) (lf 1026927928028200990) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544200348022960848916) (lf 8855446054063609479208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905372803303) (lf 8560226080294565445652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1026927929907249210) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 9371909869724328706120) (lf 6376087579) (lf 6376087579)) (node (lf 1957999) (lf 8560226086891635212320) (lf 1957999) (lf 1957999))) (node (node (lf 18144022454287) (lf 3211601) (lf 18144022454287) (lf 18144022454287)) (node (lf 140750441873568) (lf 1135043458626453624) (lf 140750441873568) (lf 140750441873568)) (node (lf 9371954918371161129118) (lf 16577511494) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 811091) (lf 140750776959046) (lf 811091) (lf 811091))) (node (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (node (lf 1695939) (lf 7379562406379015110684) (lf 1695939) (lf 1695939)) (node (lf 130307497681061) (lf 936826793187688462) (lf 130307497681061) (lf 130307497681061)) (lf 8389615707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224768221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 878294296514854936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302181903) (lf 9372080982320913285148) (lf 5302181903) (lf 5302181903)) (node (lf 61029942616135) (lf 8191291195521168441358) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 113261375897743) (lf 141304224751857) (lf 113261375897743) (lf 113261375897743)) (node (lf 101716973625493) (lf 1135014319756378152) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 9371846803936382615596) (lf 52232641470535) (lf 52232641470535)) (node (lf 9150666052579047833768) (lf 122056126218266) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 101715631349909) (lf 3326251) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389091357) (lf 1035937878545055816) (lf 8389091357) (lf 8389091357)) (node (lf 53332555767837) (lf 9372026976508780085344) (lf 53332555767837) (lf 53332555767837)) (node (lf 140203773255855) (lf 8191237164420267802660) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8191075032088930599054) (lf 3162463) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 9297915701458217795608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490653) (lf 17181892736) (lf 141302345490653) (lf 141302345490653)) (node (lf 8121131093) (lf 140753327095916) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483200005) (lf 115457138711704186634747966) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 878288799225069596) (lf 15503515783) (lf 15503515783)) (node (lf 7583965263) (lf 8412490009113151242280) (lf 7583965263) (lf 7583965263)) (node (lf 9076870067985174806694) (lf 87970862596116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3227907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 900827139535339566) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 9371810779537410097204) (lf 15101255881) (lf 15101255881)) (node (lf 68726792478821) (lf 9445669799132769419290) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 120407060603027) (lf 3178813) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592303) (lf 1035945575126450262) (lf 4362592303) (lf 4362592303)) (node (lf 139103053717661) (lf 12013699092) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926084186193) (lf 15972810794) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4362346521) (lf 3457383) (lf 4362346521) (lf 4362346521)) (node (lf 5436416071) (lf 8412724187497681911832) (lf 5436416071) (lf 5436416071)) (node (lf 17248821409) (lf 7231790287708884205582) (lf 17248821409) (lf 17248821409)) (node (lf 16443547829) (lf 8560226107782356140102) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 9408965512754617893054) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267570048622602) (lf 1116999920441557020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698586323) (lf 9298023796645367906344) (lf 14698586323) (lf 14698586323)) (node (lf 66527500738601) (lf 140747421515796) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 1008913530995081268) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227720) (lf 8486511185782886891584) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104127639781) (lf 127554087092256) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 6241361941) (lf 3162439) (lf 6241361941) (lf 6241361941)) (node (lf 17114325167) (lf 1135032463510175844) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195679) (lf 12013830180) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445818464107210014928) (lf 120959433146436) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1008911880453079196) (lf 3441009) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044949476249747652) (lf 8486258964412544385052) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 59930430971941) (lf 7231844330904412749838) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249018101) (lf 8781713142954398154832) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 11611119749) (lf 70926889525313) (lf 11611119749) (lf 11611119749)) (node (lf 130854635823270) (lf 1135014319085289502) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832804051) (lf 8486529186987256873000) (lf 14832804051) (lf 14832804051)) (node (lf 136904835915945) (lf 8560280123490093989908) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893331) (lf 3359007) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1135014320964337722) (lf 16711622809) (lf 16711622809)) (node (lf 14967087323) (lf 8855464086054305038408) (lf 14967087323) (lf 14967087323)) (node (lf 69826572574767) (lf 8781650066171335786528) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52228882915343) (lf 3391829) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 6641530511643681980440) (lf 1614019) (lf 1614019)) (node (lf 53332690051153) (lf 16577593424) (lf 53332690051153) (lf 53332690051153)) (node (lf 2007267) (lf 129756331606096) (lf 2007267) (lf 2007267))) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925315) (lf 9298023790048298139676) (lf 1925315) (lf 1925315)) (node (lf 130307766132901) (lf 114358739402766) (lf 130307766132901) (lf 130307766132901)) (lf 16980599019)))) (node (node (node (node (lf 1597573) (lf 141304224653533) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 878304192119652376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027448519) (lf 7379562407478526738462) (lf 14027448519) (lf 14027448519)) (node (lf 108203214782563847118569510) (lf 8560280120191559106574) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5436088335) (lf 141304224686273) (lf 5436088335) (lf 5436088335)) (node (lf 1098979476296319140) (lf 878307491996762156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856248573974) (lf 9150485876150976970798) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7315742763) (lf 140747824168986) (lf 7315742763) (lf 7315742763))) (node (node (lf 828750302635278484) (lf 3522863) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362444829) (lf 1144024264971190283) (lf 4362444829) (lf 4362444829)) (node (lf 105180088500219139439820828) (lf 9150621013826612281444) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9372026984762365821102) (lf 8707800041680603316260) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8191210140077751713934) (lf 3342687) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 7084360455804573614104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321377) (lf 1112519962998456388) (lf 15101321377) (lf 15101321377)) (node (lf 8389566517) (lf 8707755023276515573828) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1351813) (lf 141304358985951) (lf 1351813) (lf 1351813)) (node (lf 10920940896786378440740) (lf 810733699330375708) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7584096337) (lf 7084360464600666636328) (lf 7584096337) (lf 7584096337)) (node (lf 57731273498697) (lf 7674584206371291693076) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46731190509587) (lf 3326211) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466535) (lf 1026927929101942830) (lf 1466535) (lf 1466535)) (node (lf 14430052505) (lf 9372026952319524274228) (lf 14430052505) (lf 14430052505)) (node (lf 62129722662957) (lf 7231862355198526914592) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 981886983818403986) (lf 3326269) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341883) (lf 1144031966183538774) (lf 8523341883) (lf 8523341883)) (node (lf 1135028616763703452) (lf 12013748250) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 13577380161132323209296) (lf 1071964470836232234) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 88521357631641) (lf 3178861) (lf 88521357631641) (lf 88521357631641)) (node (lf 7047028805) (lf 9298167903037351002136) (lf 7047028805) (lf 7047028805)) (node (lf 7181492323) (lf 8559955861018387841038) (lf 7181492323) (lf 7181492323)) (node (lf 974951) (lf 8707863110767084290118) (lf 974951) (lf 974951)))) (node (node (node (lf 204807) (lf 70927023841377) (lf 204807) (lf 204807)) (node (lf 59926403964965) (lf 878297595452440606) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 8412616109902717845544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129453998121) (lf 8560172037099036901396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 3293461) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 1116999922052169780) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253129368) (lf 9371954901322555981888) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 132507057823917) (lf 7305793446681575456800) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 1135033563021803622) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140202833862815) (lf 1466410) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153054011731804368) (lf 130855037943876) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (node (lf 647235) (lf 6641602571436743295004) (lf 647235) (lf 647235)) (node (lf 64328208785445) (lf 8707583856803861233678) (lf 64328208785445) (lf 64328208785445)) (lf 17249018089))) (node (node (node (lf 1409180) (lf 70926620958785) (lf 1409180) (lf 1409180)) (node (lf 1071961176664227982) (lf 878300894658461736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 8855473075661373751336) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789388457) (lf 7674566195271317061658) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14429642899) (lf 3227941) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454618) (lf 963877535526600768) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070931) (lf 9150620998433449492552) (lf 14967070931) (lf 14967070931)) (node (lf 110620845065368920025317422) (lf 882795691481841700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 105014166282395) (lf 3359063) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 9297870665461944008728) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 14899634270) (lf 53332689952801) (lf 53332689952801)) (node (lf 2023651) (lf 127558113624156) (lf 2023651) (lf 2023651))) (node (node (lf 88255274414891845003001860) (lf 3383707) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241787981) (lf 9298113862040845713436) (lf 6241787981) (lf 6241787981)) (node (lf 134706081079493) (lf 129751902421006) (lf 134706081079493) (lf 134706081079493)) (lf 17114816731))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 3539327) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 8486529180390187106332) (lf 1695823) (lf 1695823)) (node (lf 9003074085041039229092) (lf 8117450176030667472910) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5301985295) (lf 141304359002337) (lf 5301985295) (lf 5301985295)) (node (lf 1482931) (lf 954870334661230632) (lf 1482931) (lf 1482931)) (node (lf 14295802005) (lf 7379481350381815316524) (lf 14295802005) (lf 14295802005)) (node (lf 136905372803241) (lf 10335109146) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 4362559533) (lf 1116999922857476160) (lf 4362559533) (lf 4362559533)) (node (lf 9224371956933029675162) (lf 9372062992111659581512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140203907735783) (lf 122056797306916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 122608365609119) (lf 3490139) (lf 122608365609119) (lf 122608365609119)) (node (lf 97926681115941660810297348) (lf 7822176175558769311768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695248) (lf 15839158380) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1859795) (lf 129757271130206) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 1153060609606910172) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 1008913529116033048) (lf 11342766243) (lf 11342766243)) (node (lf 16040714439) (lf 9298023791147809767454) (lf 16040714439) (lf 16040714439)) (node (lf 131407143526599) (lf 9445732842930482954254) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570207763) (lf 9482770506747171700960) (lf 5570207763) (lf 5570207763)) (node (lf 466983) (lf 1080971124496269356) (lf 466983) (lf 466983)) (node (lf 14430036119) (lf 7379535397975390371892) (lf 14430036119) (lf 14430036119)) (node (lf 15906726115) (lf 8560181047596826542106) (lf 15906726115) (lf 15906726115))) (node (node (lf 85231410240267290920763402) (lf 3522869) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8388976669) (lf 1035944475614822484) (lf 8388976669) (lf 8388976669)) (node (lf 139103322218715) (lf 9372063014101892137072) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926084202605) (lf 13153894442) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 53328528793625) (lf 3539297) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466154191170060422) (lf 8486367048604578218008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248821469) (lf 1062963873282097232) (lf 17248821469) (lf 17248821469)) (node (lf 16712114405) (lf 8707800059272789360708) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1105927) (lf 140204578824415) (lf 1105927) (lf 1105927)) (node (lf 127554691580068) (lf 954870333855924252) (lf 127554691580068) (lf 127554691580068)) (node (lf 123159329751240) (lf 7379535391378320605224) (lf 123159329751240) (lf 123159329751240)) (node (lf 66527500755017) (lf 108861583835156) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83417800140907063963435012) (lf 3211529) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 1144021519413788718) (lf 1368215) (lf 1368215)) (node (lf 16711852233) (lf 9150593969139103825978) (lf 16711852233) (lf 16711852233)) (node (lf 110016824881924623630630956) (lf 936836688792338464) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 51129505521691) (lf 3547567) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575599) (lf 1135030259721961539) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001951) (lf 12013797408) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303419363561) (lf 1044949469739221034) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 106113677893785) (lf 3342701) (lf 106113677893785) (lf 106113677893785)) (node (lf 14027399367) (lf 6862900449926877265948) (lf 14027399367) (lf 14027399367)) (node (lf 15772442787) (lf 84671925010446) (lf 15772442787) (lf 15772442787)) (node (lf 2023639) (lf 8707854109065387671632) (lf 2023639) (lf 2023639)))) (node (node (node (lf 598041) (lf 70927023743073) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 954870333990141982) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 9371846801737359360040) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835916005) (lf 8707754996888236507156) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230218758660702340) (lf 3522841) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 954870335869190202) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 9372062987713613070400) (lf 6241869851) (lf 6241869851)) (node (lf 1135039063399415980) (lf 8560181050895361425440) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14832345237) (lf 3293515) (lf 14832345237) (lf 14832345237)) (node (lf 1153027620231119008) (lf 1144046255204073483) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9371954918371161194702) (lf 13154803780) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1007715) (lf 127556637229126) (lf 1007715) (lf 1007715))) (node (node (lf 15235080355) (lf 3375481) (lf 15235080355) (lf 15235080355)) (node (lf 876611) (lf 8855247889082935050268) (lf 876611) (lf 876611)) (node (lf 128108474425541) (lf 9529802766) (lf 128108474425541) (lf 128108474425541)) (lf 2056315)))) (node (node (node (node (lf 286739) (lf 8658067549) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 107215269134347) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465167) (lf 9150666010240467468316) (lf 5436465167) (lf 5436465167)) (node (lf 9003074085041038983332) (lf 7674737325460087685134) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95668115988614) (lf 141304358904033) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 1035935127954047016) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 8412526040109193527340) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150666052579048063144) (lf 108861986488346) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857181) (lf 963880284506996808) (lf 3959857181) (lf 3959857181)) (node (lf 68725718605909) (lf 9371981940512506298464) (lf 68725718605909) (lf 68725718605909)) (node (lf 140203773485287) (lf 140748495257636) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 122606218043535) (lf 3277149) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276696404162) (lf 8486258962213521129496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 12987084341976316379168) (lf 17180917811) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 2007157) (lf 130857453863016) (lf 2007157) (lf 2007157)))) (node (node (node (lf 172037) (lf 70927023726687) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 1116999920173121560) (lf 11745419427) (lf 11745419427)) (node (lf 16040714383) (lf 6641602578033813061672) (lf 16040714383) (lf 16040714383)) (node (lf 9076870068535266394278) (lf 7305604288900155785236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161191059) (lf 9482770504547611443392) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 878300895061114926) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 8265006135112823734324) (lf 14430150857) (lf 14430150857)) (node (lf 1126030764565946594) (lf 8560226083593100328986) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 87421711769747) (lf 3473719) (lf 87421711769747) (lf 87421711769747)) (node (lf 11658900736126092673052) (lf 1144030866671910996) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 139103322218709) (lf 12013649934) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926084202577) (lf 14898937898) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 35736342732825) (lf 3359079) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259987013) (lf 9371810764144247308312) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345474209) (lf 5903624714399380570126) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980549845) (lf 8781650085962545086532) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4764917767) (lf 9445881521099734106302) (lf 4764917767) (lf 4764917767)) (node (lf 32438747504683) (lf 1035935127148740636) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 8855274917277769089064) (lf 5839167571) (lf 5839167571)) (node (lf 62129454227529) (lf 127553281785876) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980840616371454885892) (lf 3162383) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 900827139937992756) (lf 1515577) (lf 1515577)) (node (lf 15101141145) (lf 9298059838636526469184) (lf 15101141145) (lf 15101141145)) (node (lf 110016824881924623227781164) (lf 114359947362336) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2214830101) (lf 3260741) (lf 2214830101) (lf 2214830101)) (node (lf 12819325087) (lf 1035953271707844708) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 1112511164489383968) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 132507057856721) (lf 1153052355081388074) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 864779649745649816) (lf 3285391) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128107132035269) (lf 7379454319987958022172) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162520133) (lf 6051252710184853962766) (lf 59930162520133) (lf 59930162520133)) (node (lf 13872528070710259515448) (lf 8781650092559614853200) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 122891) (lf 70926889590881) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 1035935127282958366) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 9150593959243499175976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132506789404873) (lf 8707800032884510294036) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080579607) (lf 3277083) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 1035935129162006586) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 8855446071655795523656) (lf 6107586587) (lf 6107586587)) (node (lf 69826572574823) (lf 8707800039481580060704) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52229017165851) (lf 3244369) (lf 52229017165851) (lf 52229017165851)) (node (lf 1597507) (lf 1144050657881211000) (lf 1597507) (lf 1597507)) (node (lf 9371954918370892693662) (lf 13959299123) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 111830139851395718072385586) (lf 120960238452816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794255) (lf 8412580074508629049372) (lf 1794255) (lf 1794255)) (node (lf 125909316706469) (lf 1152999578522697742) (lf 125909316706469) (lf 125909316706469)) (lf 8523833451)))) (node (node (node (node (lf 1106053) (lf 139105067180253) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 878296495538143256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449862223) (lf 7379454321087469649950) (lf 7449862223) (lf 7449862223)) (node (lf 61029808365639) (lf 8560226076996030562318) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 927837191354310790) (lf 141304224751841) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702591025301) (lf 1144021519011135528) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672326) (lf 8855464070661142249516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150666052578913616040) (lf 127553684439066) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10805780629) (lf 3359023) (lf 10805780629) (lf 10805780629)) (node (lf 4362510381) (lf 1080973874818842696) (lf 4362510381) (lf 4362510381)) (node (lf 68725987057693) (lf 9298276029010826690656) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372026984762366017742) (lf 8707745998485074772004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8191210140627843104918) (lf 3211615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276495052932) (lf 9371702677753190219800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025212065) (lf 1112497972765573188) (lf 123710025212065) (lf 123710025212065)) (node (lf 8121131061) (lf 140753461313646) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4630683653) (lf 115457138711704186634616894) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 878294296783290396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965261) (lf 9297933724652820332584) (lf 7583965261) (lf 7583965261)) (node (lf 1908841) (lf 7674566191972782178324) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 954870335063883822) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 9298059832039456702516) (lf 16711950551) (lf 16711950551)) (node (lf 59930565189677) (lf 8781650062872800903194) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 837756402579759250) (lf 3195197) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362592287) (lf 1080981571400237142) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232520916) (lf 16577101844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926084153425) (lf 17180917802) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6509830169) (lf 3539303) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 8486511163792654336024) (lf 7047028807) (lf 7047028807)) (node (lf 141302345375905) (lf 7305577264003856629774) (lf 141302345375905) (lf 141302345375905)) (node (lf 16443416757) (lf 8707800060372300988486) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 2105473) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 1135014318951071772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698602707) (lf 9371810772940340330536) (lf 14698602707) (lf 14698602707)) (node (lf 57731139051561) (lf 7305793440084505690132) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 1026927929504596020) (lf 8120639541) (lf 8120639541)) (node (lf 1008923978503880856) (lf 8855446067257749012544) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 130307900350637) (lf 129753110380576) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88521223397525) (lf 3211591) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325151) (lf 1144039662764933220) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862871) (lf 16577232932) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153054011731837160) (lf 122058944790596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1008911880453079192) (lf 3457393) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 647245) (lf 8855193845887406506012) (lf 647245) (lf 647245)) (node (lf 57731139018789) (lf 7674566188674247294990) (lf 57731139018789) (lf 57731139018789)) (node (lf 16712114409) (lf 9445795929609149972560) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11544002692) (lf 70926889394241) (lf 11544002692) (lf 11544002692)) (node (lf 130853629116558) (lf 1144021518340046878) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916741) (lf 8855464068462118993960) (lf 14295916741) (lf 14295916741)) (node (lf 128108608430249) (lf 8560289130689348747284) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671562903) (lf 3522847) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 1144021520219095098) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 9150611991234194735176) (lf 14832853203) (lf 14832853203)) (node (lf 61030076833839) (lf 8707908125872637149216) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86440483642843358226989070) (lf 3473749) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630403) (lf 6862891440528599253016) (lf 1630403) (lf 1630403)) (node (lf 70925010329693) (lf 14765416540) (lf 70925010329693) (lf 70925010329693)) (node (lf 2007251) (lf 130855843250256) (lf 2007251) (lf 2007251))) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925339) (lf 9371810766343270563868) (lf 1925339) (lf 1925339)) (node (lf 134705812644037) (lf 120955809267726) (lf 134705812644037) (lf 134705812644037)) (lf 16980599003)))) (node (node (node (node (lf 1204359) (lf 139104664527069) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 878307490654584856) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 7822284265248361283614) (lf 14966989007) (lf 14966989007)) (node (lf 131407277777123) (lf 8707854072781503954958) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 663585) (lf 141304224555201) (lf 663585) (lf 663585)) (node (lf 1098979476296319124) (lf 900827139401121836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967038163) (lf 9371846805035894243374) (lf 14967038163) (lf 14967038163)) (node (lf 8255299691) (lf 7674728324857902694426) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269787) (lf 3391797) (lf 1269787) (lf 1269787)) (node (lf 8389140525) (lf 1144024269602144328) (lf 8389140525) (lf 8389140525)) (node (lf 105181121531399715726983196) (lf 9150666049822886068324) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9372026984762097385646) (lf 8191345250811324891172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1318945) (lf 3375457) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 9150395792063801491480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490641) (lf 936857586157355078) (lf 141302345490641) (lf 141302345490641)) (node (lf 7852564565) (lf 8781541999571487998020) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1613957) (lf 141304358985919) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 878300893853155356) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901350691461298487368) (lf 7379508369780556333096) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 57731273498665) (lf 8191093040436098662420) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 1035935128356700206) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 8265006138411358617658) (lf 16711868569) (lf 16711868569)) (node (lf 68727060930637) (lf 7674584212968361459744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 981886983952621714) (lf 3350935) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228243487) (lf 1026943873429831776) (lf 4228243487) (lf 4228243487)) (node (lf 1135030266232471708) (lf 16577151002) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 13577380161132188991568) (lf 936857579513495594) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 106113677910173) (lf 3195245) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047094345) (lf 9371954879332323426328) (lf 7047094345) (lf 7047094345)) (node (lf 15504023779) (lf 8707529813608332689422) (lf 15504023779) (lf 15504023779)) (node (lf 974935) (lf 8781650087062056714310) (lf 974935) (lf 974935)))) (node (node (node (lf 335879) (lf 70927023841345) (lf 335879) (lf 335879)) (node (lf 7315234859) (lf 878300893987373086) (lf 7315234859) (lf 7315234859)) (node (lf 1744981) (lf 8486403086197690269736) (lf 1744981) (lf 1744981)) (node (lf 66527500509225) (lf 8707745989688981749780) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283269) (lf 3326229) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639529) (lf 1135014320561684532) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 9150666030031676768320) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139104396091565) (lf 7674728328156437577760) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 141300197744801) (lf 1144040762276560998) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202699612375) (lf 2023466) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153054011597586640) (lf 140750642741316) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (node (lf 745551) (lf 6862999529118679597084) (lf 745551) (lf 745551)) (node (lf 107598678076773038304280644) (lf 9445453619753585475598) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141303956185273))) (node (node (node (lf 11544002692) (lf 70926084087873) (lf 11544002692) (lf 11544002692)) (node (lf 434227) (lf 878304193193394216) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 9150620980841263448104) (lf 14832804037) (lf 14832804037)) (node (lf 136904835899593) (lf 8191075029336124031002) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671546503) (lf 3260709) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688242) (lf 1008913531800387648) (lf 137451705688242) (lf 137451705688242)) (node (lf 16846151899) (lf 9371981927318366765128) (lf 16846151899) (lf 16846151899)) (node (lf 110621361578709332567638062) (lf 107763145932836) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122606352326811) (lf 3408215) (lf 122606352326811) (lf 122606352326811)) (node (lf 55531042054213) (lf 6346436649659320827928) (lf 55531042054213) (lf 55531042054213)) (node (lf 70925010329633) (lf 14899142750) (lf 70925010329633) (lf 70925010329633)) (node (lf 2023603) (lf 129757136912476) (lf 2023603) (lf 2023603))) (node (node (lf 88255274414894044026257412) (lf 3408255) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315529805) (lf 8412724189696705167388) (lf 7315529805) (lf 7315529805)) (node (lf 134706081079461) (lf 130851414065166) (lf 134706081079461) (lf 134706081079461)) (lf 17114816699))))) (node (node (node (node (node (lf 155655) (lf 70926889558109) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 3178881) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465223) (lf 8855464061865049227292) (lf 5436465223) (lf 5436465223)) (node (lf 8707908163813707907236) (lf 8191237152325639897102) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81605370723245044522893318) (lf 141304359002305) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1532083) (lf 963877533915988008) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 8412499018511429255212) (lf 16443416725) (lf 16443416725)) (node (lf 132506789159081) (lf 936833390257455130) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2214797333) (lf 3457321) (lf 2214797333) (lf 2214797333)) (node (lf 4362559517) (lf 1135014321366990912) (lf 4362559517) (lf 4362559517)) (node (lf 1810525) (lf 9372081006510169096264) (lf 1810525) (lf 1810525)) (node (lf 132507192058031) (lf 127554355527716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421577519247) (lf 3178845) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115943859833552900) (lf 7895963151853741735960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600452128) (lf 15838666860) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1859763) (lf 130856782774366) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597603) (lf 1139548161054703836) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 1026927927625547800) (lf 11745435815) (lf 11745435815)) (node (lf 13893165199) (lf 9371810767442782191646) (lf 13893165199) (lf 13893165199)) (node (lf 127008828350631) (lf 9445795893325266255886) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 9482770506747171700928) (lf 1812127763) (lf 1812127763)) (node (lf 466967) (lf 1116999921515298860) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 7822257255745224917044) (lf 122609976533143) (lf 122609976533143)) (node (lf 16846266603) (lf 8707755000186771390490) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590831888008332066826) (lf 3359031) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11658630516849915559964) (lf 1080980471888609364) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123709890977949) (lf 9372081028500401651824) (lf 123709890977949) (lf 123709890977949)) (node (lf 62129856946257) (lf 13288128554) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4362346527) (lf 3375461) (lf 4362346527) (lf 4362346527)) (node (lf 8486466157489704943750) (lf 8855301930079440338968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101304993) (lf 1112518864292118608) (lf 15101304993) (lf 15101304993)) (node (lf 16712114389) (lf 8781587035567761784900) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 122887) (lf 140204578693311) (lf 122887) (lf 122887)) (node (lf 1044936279962468516) (lf 963877533110681628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131955422773448) (lf 8264979106917989695528) (lf 131955422773448) (lf 131955422773448)) (node (lf 66527500754985) (lf 114359142055956) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980732527781374738436) (lf 3227913) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023591) (lf 837768491234181172) (lf 2023591) (lf 2023591)) (node (lf 14295834777) (lf 9298167921729048674362) (lf 14295834777) (lf 14295834777)) (node (lf 110016382146554406048989228) (lf 999887084515049504) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946378261) (lf 3178821) (lf 1946378261) (lf 1946378261)) (node (lf 12953575583) (lf 1135030264486920288) (lf 12953575583) (lf 12953575583)) (node (lf 53332689936415) (lf 10738393120) (lf 53332689936415) (lf 53332689936415)) (node (lf 132507192074449) (lf 1062963868517138474) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 123705863938201) (lf 3162479) (lf 123705863938201) (lf 123705863938201)) (node (lf 128107132035271) (lf 6346436651858344083484) (lf 128107132035271) (lf 128107132035271)) (node (lf 8634112179769926238370) (lf 7674539167076483022862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2039929) (lf 9445723872015111913552) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598057) (lf 70927023743041) (lf 598057) (lf 598057)) (node (lf 61026049810447) (lf 963877533244899358) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 8412679160297501147176) (lf 64327135043605) (lf 64327135043605)) (node (lf 128108608659657) (lf 8117504222524730900500) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230220957683957892) (lf 3162395) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 963877535123947578) (lf 16711622837) (lf 16711622837)) (node (lf 6376087635) (lf 9372081002112122585152) (lf 6376087635) (lf 6376087635)) (node (lf 1135037413930598572) (lf 8117504229121800667168) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 990879889489084564) (lf 3342667) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140750441922720) (lf 1144046255204073539) (lf 140750441922720) (lf 140750441922720)) (node (lf 8265145767599913156766) (lf 16577495108) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1007699) (lf 129755660517446) (lf 1007699) (lf 1007699))) (node (node (lf 1017911383462019235) (lf 3408249) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876635) (lf 9297969746852769595420) (lf 876635) (lf 876635)) (node (lf 128108474425509) (lf 882783596853936142) (lf 128108474425509) (lf 128108474425509)) (lf 8523849851)))) (node (node (node (node (lf 548883) (lf 8389501021) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 878287699444989976) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 9298275991627431346204) (lf 6375989319) (lf 6375989319)) (node (lf 1892455) (lf 8191246159524894654478) (lf 1892455) (lf 1892455))) (node (node (lf 113260302033030) (lf 141304358904001) (lf 113260302033030) (lf 113260302033030)) (node (lf 3557072917) (lf 1080971124227833896) (lf 3557072917) (lf 3557072917)) (node (lf 9003002017000365523092) (lf 8412553061706957799468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8855486620552901755048) (lf 114359544709146) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893333) (lf 3260715) (lf 10268893333) (lf 10268893333)) (node (lf 8389091381) (lf 1008916280780783688) (lf 8389091381) (lf 8389091381)) (node (lf 53332555767885) (lf 9150666047623862812768) (lf 53332555767885) (lf 53332555767885)) (node (lf 140203773485231) (lf 7674728330355460833316) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122608365592719) (lf 3293533) (lf 122608365592719) (lf 122608365592719)) (node (lf 954873085387358340) (lf 8855193843688383250456) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101321437) (lf 17181335680) (lf 15101321437) (lf 15101321437)) (node (lf 8389599349) (lf 140753058660456) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 303109) (lf 70927023726655) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 1135014318682636312) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 6862963506918730334248) (lf 1712209) (lf 1712209)) (node (lf 9076843046387410583718) (lf 7674539170375017906196) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 9482761497348356702400) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 878304193596047406) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 9150449850652492824628) (lf 16711868629) (lf 16711868629)) (node (lf 1941613) (lf 8707800036183045177370) (lf 1941613) (lf 1941613))) (node (node (lf 102815008792731) (lf 3506487) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1008923977362178134) (lf 1564735) (lf 1564735)) (node (lf 123709890928797) (lf 16577052686) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926084186217) (lf 15570108458) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4362346525) (lf 3408231) (lf 4362346525) (lf 4362346525)) (node (lf 4899528773) (lf 9298059816646293913624) (lf 4899528773) (lf 4899528773)) (node (lf 17248821457) (lf 666610812995141646) (lf 17248821457) (lf 17248821457)) (node (lf 16980549813) (lf 8707908145663846449220) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134610055) (lf 9445881521099733975230) (lf 10134610055) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 1080949679992627228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151123) (lf 9297996775047603634216) (lf 5839151123) (lf 5839151123)) (node (lf 62129454227497) (lf 129752305074196) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840616371656237060) (lf 3211535) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543157) (lf 954870335466537012) (lf 4362543157) (lf 4362543157)) (node (lf 16711950489) (lf 9371846814931498893376) (lf 16711950489) (lf 16711950489)) (node (lf 139104396091627) (lf 120957017227296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51129505521685) (lf 3293509) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325179) (lf 1080989267981631588) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 1112519960582537248) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303419347153) (lf 108864805060676) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1008894837821505688) (lf 3309935) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15638012101) (lf 8264898035527627112476) (lf 15638012101) (lf 15638012101)) (node (lf 55531981545509) (lf 720654008523685902) (lf 55531981545509) (lf 55531981545509)) (node (lf 13872496543863466164280) (lf 8707908152260916215888) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 221195) (lf 70926889590849) (lf 221195) (lf 221195)) (node (lf 131404458745999) (lf 1080971123556745246) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308434414017740820) (lf 9298167911833444024360) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132506789404841) (lf 8781587009179482718228) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838675991) (lf 3293467) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 1080971125435793466) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 9371954905720602493000) (lf 8255135771) (lf 8255135771)) (node (lf 62129856897103) (lf 8781587015776552484896) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 52229017165839) (lf 3260753) (lf 52229017165839) (lf 52229017165839)) (node (lf 565315) (lf 1144052856904466556) (lf 565315) (lf 565315)) (node (lf 9371950412022486253726) (lf 13960110160) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2023669) (lf 122059750096976) (lf 2023669) (lf 2023669))) (node (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925327) (lf 8855301932278463594524) (lf 1925327) (lf 1925327)) (node (lf 134706081112293) (lf 107761669537806) (lf 134706081112293) (lf 134706081112293)) (lf 8523833403)))) (node (node (node (node (lf 1204357) (lf 141304224719085) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 878297595049787416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989263) (lf 7084360459103108497438) (lf 6375989263) (lf 6375989263)) (node (lf 108203214782563847118798886) (lf 8781587005880947834894) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 270351) (lf 141304224751809) (lf 270351) (lf 270351)) (node (lf 134702322458773) (lf 878300894926897196) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 8412616113201252728878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1925227) (lf 129752707727386) (lf 1925227) (lf 1925227))) (node (node (lf 12416393365) (lf 3440943) (lf 12416393365) (lf 12416393365)) (node (lf 4362510365) (lf 1117002671837872200) (lf 4362510365) (lf 4362510365)) (node (lf 68725718556701) (lf 9372063005305799114848) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372026984762366017710) (lf 8117504231320823922724) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8191210140627843104910) (lf 3277151) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 7084333434206809341976) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 936856486645727300) (lf 15101321425) (lf 15101321425)) (node (lf 8389566565) (lf 7674737355146901635140) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630814725) (lf 115457138711701987074490430) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 878296495806578716) (lf 1384489) (lf 1384489)) (node (lf 6510223433) (lf 7379481348182792060968) (lf 6510223433) (lf 6510223433)) (node (lf 62129454243941) (lf 90169885884436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023609) (lf 963877534318641198) (lf 2023609) (lf 2023609)) (node (lf 15101255833) (lf 9371846808334429126708) (lf 15101255833) (lf 15101255833)) (node (lf 68726792478765) (lf 8707908122574102265882) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523358271) (lf 1117010368419266646) (lf 8523358271) (lf 8523358271)) (node (lf 1008927827197329564) (lf 936847138716516372) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 111225898279995991999184976) (lf 936856480001851434) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 53330676293657) (lf 3309929) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 8855446045267516456984) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005126304) (lf 7674512145478718750734) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 991351) (lf 8781587036667273412678) (lf 991351) (lf 991351)))) (node (node (node (lf 13356032135) (lf 70927023841401) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 1144021518205829148) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7822320299542938452008) (lf 14430134419) (lf 14430134419)) (node (lf 66528037642313) (lf 7674728321559367811092) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516071190661) (lf 3227925) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 1035935128759353396) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227672) (lf 9150593972437638709312) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139104127639725) (lf 130852622024736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 1581121) (lf 1080990367493259366) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 936847139790258212) (lf 123710025162911) (lf 123710025162911)) (node (lf 1085498367919587536) (lf 127556503011396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1008911880453062808) (lf 3482023) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 745549) (lf 9150341751067296202780) (lf 745549) (lf 745549)) (node (lf 64328745918533) (lf 8117288046444081840142) (lf 64328745918533) (lf 64328745918533)) (node (lf 136905641238713) (lf 8781650099156684619868) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1278084) (lf 70926621089889) (lf 1278084) (lf 1278084)) (node (lf 130854635823246) (lf 878296496611885096) (lf 130854635823246) (lf 130854635823246)) (node (lf 14295916693) (lf 9150611973642008690728) (lf 14295916693) (lf 14295916693)) (node (lf 136905372803301) (lf 8781650059574266019860) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268893319) (lf 3178789) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 900827140743299136) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 9371972920119112007752) (lf 16846135515) (lf 16846135515)) (node (lf 69826438291503) (lf 9445804910420125663264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86441664369572614550765582) (lf 3490133) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 8412417942723020161048) (lf 1728707) (lf 1728707)) (node (lf 53332690051105) (lf 16577691740) (lf 53332690051105) (lf 53332690051105)) (node (lf 2007219) (lf 140751448047696) (lf 2007219) (lf 2007219))) (node (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128657491869890) (lf 9298059818845317169180) (lf 128657491869890) (lf 128657491869890)) (node (lf 134705812644005) (lf 122055320911886) (lf 134705812644005) (lf 134705812644005)) (lf 16980598971)))) (node (node (node (node (lf 1335431) (lf 9445872513900345131228) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 900827138058944536) (lf 3154452519) (lf 3154452519)) (node (lf 16040730831) (lf 8265006123018195828766) (lf 16040730831) (lf 16040730831)) (node (lf 128108608643271) (lf 8781641049076476379150) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1204243) (lf 141303956250849) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 963877534184423468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 8486529190285791756334) (lf 14430134471) (lf 14430134471)) (node (lf 7449960491) (lf 8191237158922709663770) (lf 7449960491) (lf 7449960491))) (node (node (lf 32437673631771) (lf 3424565) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389140509) (lf 963886881576763476) (lf 8389140509) (lf 8389140509)) (node (lf 105181121531399715726917660) (lf 9150666050922397696102) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9372022478413690945710) (lf 8707854084876131860516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214846493) (lf 3440993) (lf 2214846493) (lf 2214846493)) (node (lf 8486466157489772093634) (lf 7084387477402337886232) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 123710025113761) (lf 1112511167039520838) (lf 123710025113761) (lf 123710025113761)) (node (lf 7852564533) (lf 8117504248913009967172) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074183301) (lf 141304358887647) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 878304192388087836) (lf 128105521160357) (lf 128105521160357)) (node (lf 132505178595529) (lf 8264952085320225423400) (lf 132505178595529) (lf 132505178595529)) (node (lf 66528037642343) (lf 9932455956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 1080971124630487086) (lf 1564839) (lf 1564839)) (node (lf 15101239497) (lf 9298023806540972556346) (lf 15101239497) (lf 15101239497)) (node (lf 68727060930605) (lf 8560027928508030550048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1286173) (lf 3375425) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 1035951072684589152) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 936847139119169562) (lf 1826911) (lf 1826911)) (node (lf 132507192107241) (lf 1062958370958917674) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123705863954589) (lf 3244397) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912455614661) (lf 9372026936926361485336) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772459235) (lf 8781316789903305113614) (lf 15772459235) (lf 15772459235)) (node (lf 2040055) (lf 8707908146763358076998) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2751668231) (lf 70927023808625) (lf 2751668231) (lf 2751668231)) (node (lf 7315234853) (lf 878304192522305566) (lf 7315234853) (lf 7315234853)) (node (lf 51132995625029) (lf 8855337967672552390696) (lf 51132995625029) (lf 51132995625029)) (node (lf 108807456308923179341512744) (lf 7674737328758622568468) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6641530511650192507012) (lf 3375385) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 1144021519816441908) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9298239982621621616704) (lf 1794139) (lf 1794139)) (node (lf 139104127590573) (lf 8560172043696106668064) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 141300197695649) (lf 1117024662070427760) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245099679) (lf 114361222430762) (lf 122610245099679) (lf 122610245099679)) (node (lf 1007733) (lf 114362497499206) (lf 1007733) (lf 1007733))) (node (node (lf 2886000675) (lf 3506547) (lf 2886000675) (lf 2886000675)) (node (lf 876623) (lf 7084360458003596869660) (lf 876623) (lf 876623)) (node (lf 107598678076773038304280612) (lf 90169483231246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17249018041))) (node (node (node (lf 1171471) (lf 116061638510497148122693696) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 878307491728326696) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 9150666016837537234984) (lf 16443482325) (lf 16443482325)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429708439) (lf 3309861) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 1026927930309902400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 9150666034429723279432) (lf 14967070875) (lf 14967070875)) (node (lf 132507192090855) (lf 108862657576996) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88521357582479) (lf 3424599) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943860034904130) (lf 6420223625954293252120) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 70925010313297) (lf 16577708126) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056419) (lf 130856648556636) (lf 2056419) (lf 2056419))) (node (node (lf 88255274414894044227608580) (lf 3441023) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6241755205) (lf 9150593952646429409308) (lf 6241755205) (lf 6241755205)) (node (lf 130307497435301) (lf 140747018862606) (lf 130307497435301) (lf 130307497435301)) (lf 16846250171))))) (node (node (node (node (node (lf 286727) (lf 70926889492573) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 107212584452107) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376005711) (lf 9150611967044938924060) (lf 6376005711) (lf 6376005711)) (node (lf 9003056068993060733092) (lf 8707745986390446866446) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 96217938911367) (lf 141304358969585) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466531) (lf 1008913530189774888) (lf 1466531) (lf 1466531)) (node (lf 134705007206597) (lf 8486285994806401679404) (lf 134705007206597) (lf 134705007206597)) (node (lf 136904835670185) (lf 1071941381091835930) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3825475609) (lf 3162411) (lf 3825475609) (lf 3825475609)) (node (lf 8389140539) (lf 1144021520621748288) (lf 8389140539) (lf 8389140539)) (node (lf 53332555817045) (lf 9150621006130030886998) (lf 53332555817045) (lf 53332555817045)) (node (lf 140203907735759) (lf 129753378816036) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 105014032031887) (lf 3195229) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 8264898033328603856920) (lf 125908377215173) (lf 125908377215173)) (node (lf 12987084341976450695200) (lf 16577822828) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1728691) (lf 140752387571806) (lf 1728691) (lf 1728691)))) (node (node (node (lf 873787397950718084) (lf 1153060609204256988) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766215) (lf 1035935126880305176) (lf 11342766215) (lf 11342766215)) (node (lf 16040845519) (lf 9371846796239801221150) (lf 16040845519) (lf 16040845519)) (node (lf 131407143297191) (lf 9445804900524521013262) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 516135) (lf 1135014320024813612) (lf 516135) (lf 516135)) (node (lf 9076798001593970114710) (lf 8264979113515059462196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16040943843) (lf 8117504225823265783834) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957989897477251082) (lf 3408183) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11658900736126495326236) (lf 1117009268907638868) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 121510733455517) (lf 9372081032898448162936) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926084202601) (lf 13959299114) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6509830175) (lf 3391845) (lf 6509830175) (lf 6509830175)) (node (lf 1646665) (lf 9150449835259330035736) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 1071971072536854608) (lf 141302345474257) (lf 141302345474257)) (node (lf 16712114357) (lf 8191345268403510935620) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 127555698237606) (lf 1008913529384468508) (lf 127555698237606) (lf 127555698237606)) (node (lf 131956429430990) (lf 8412553059507934543912) (lf 131956429430990) (lf 131956429430990)) (node (lf 57731273269289) (lf 120956211920916) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840616371656237074) (lf 3293449) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023575) (lf 878304193998700596) (lf 2023575) (lf 2023575)) (node (lf 16711852185) (lf 9298239979323086733370) (lf 16711852185) (lf 16711852185)) (node (lf 110016824881924623630434348) (lf 107762877497376) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 51129237069845) (lf 3195205) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114341567) (lf 1144037459110920259) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 16577200160) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303419363537) (lf 1071971067906097194) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 123708011454621) (lf 3211631) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012103) (lf 6862945485923151052828) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 8117261024846317568014) (lf 1876069) (lf 1876069)) (node (lf 13872528070710259515496) (lf 8560289163674697580624) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 4899282969) (lf 70927023611969) (lf 4899282969) (lf 4899282969)) (node (lf 11142328850567594852390) (lf 1008913529518686238) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544308438262509879364) (lf 8412724196293774934056) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 128108608659625) (lf 8191291198819703324692) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957885309060) (lf 3195163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526441) (lf 1008913531397734458) (lf 12953526441) (lf 12953526441)) (node (lf 8255168603) (lf 9371900862525073948744) (lf 8255168603) (lf 8255168603)) (node (lf 1135039063399366828) (lf 8191291205416773091360) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 1144046259834699888) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9371954918371161194654) (lf 13289021510) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1007667) (lf 130855172161606) (lf 1007667) (lf 1007667))) (node (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855844362) (lf 7379535384781250838556) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 130307497681093) (lf 891790796242894862) (lf 130307497681093) (lf 130307497681093)) (lf 8389615723)))) (node (node (node (node (lf 548899) (lf 141304224768237) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 878288798956634136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731143) (lf 9372062967922403770396) (lf 7449731143) (lf 7449731143)) (node (lf 57731273482311) (lf 8117504219226196017166) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 113261375774854) (lf 141304358772929) (lf 113261375774854) (lf 113261375774854)) (node (lf 93091568007182266614972436) (lf 1116999921246863400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 8412616112101741101100) (lf 1761367) (lf 1761367)) (node (lf 9150634525732254580904) (lf 120956614574106) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805780631) (lf 3309867) (lf 10805780631) (lf 10805780631)) (node (lf 8389091373) (lf 1026930679290298440) (lf 8389091373) (lf 8389091373)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 140203773452463) (lf 8117450188125295378468) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7010483411371519295630) (lf 3342685) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026930679425286276) (lf 9150341748868272947224) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212113) (lf 17180917879) (lf 123710025212113) (lf 123710025212113)) (node (lf 8121131109) (lf 130857722298476) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 565253) (lf 115457138711704186634747998) (lf 565253) (lf 565253)) (node (lf 15503581351) (lf 1144021517937393688) (lf 15503581351) (lf 15503581351)) (node (lf 6510223439) (lf 7084324435803647606824) (lf 6510223439) (lf 6510223439)) (node (lf 9076870068535266164902) (lf 8559982885914686996500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161240211) (lf 3162371) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 878307492130979886) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 9298023803242437673012) (lf 14430150809) (lf 14430150809)) (node (lf 68727060930667) (lf 8781587012478017601562) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 120407194837147) (lf 3522871) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592315) (lf 1026938375871692886) (lf 4362592315) (lf 4362592315)) (node (lf 139103322218653) (lf 1062947927880466446) (lf 139103322218653) (lf 139103322218653)) (node (lf 62129722695761) (lf 15838576682) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509830173) (lf 3424615) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 9371846792941266337816) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101206689) (lf 81373390077966) (lf 15101206689) (lf 15101206689)) (node (lf 16443547861) (lf 8191291226307494019142) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 9445881518900173848766) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1080971123422527516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 8265006128515753967656) (lf 14430150867) (lf 14430150867)) (node (lf 66527500738633) (lf 130851816718356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639465) (lf 963877534721294388) (lf 3825639465) (lf 3825639465)) (node (lf 16711753881) (lf 8412724209487914467392) (lf 16711753881) (lf 16711753881)) (node (lf 132507057873069) (lf 122056528871456) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6241394717) (lf 3342661) (lf 6241394717) (lf 6241394717)) (node (lf 12819226783) (lf 1117018065000661092) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862875) (lf 98417296883748) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303419314385) (lf 114362363281476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8265006124671624773784) (lf 3342703) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15638077641) (lf 8412471988117571960860) (lf 15638077641) (lf 15638077641)) (node (lf 59930430971973) (lf 87970459942926) (lf 59930430971973) (lf 59930430971973)) (node (lf 13872528070710259417144) (lf 9445777915210640457808) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 352267) (lf 70926889525345) (lf 352267) (lf 352267)) (node (lf 104465350049934) (lf 1116999920575774750) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308438262509764628) (lf 9371954888128416448552) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136904835915977) (lf 8191345242015231868948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838725143) (lf 3326235) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 1116999922454822970) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 8486529204579442917448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 62129856897071) (lf 9445669802431304302624) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044242358287) (lf 3293521) (lf 17044242358287) (lf 17044242358287)) (node (lf 581699) (lf 6198808653873847435288) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 13959618640) (lf 1843297) (lf 1843297)) (node (lf 2056437) (lf 127557308317776) (lf 2056437) (lf 2056437))) (node (node (lf 29139809902597) (lf 3539321) (lf 29139809902597) (lf 29139809902597)) (node (lf 1794243) (lf 9150449837458353291292) (lf 1794243) (lf 1794243)) (node (lf 130307766132933) (lf 108861181181966) (lf 130307766132933) (lf 130307766132933)) (lf 17114833147)))) (node (node (node (node (lf 1335429) (lf 141304224719069) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 878300893584719896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731087) (lf 7084387480700872769566) (lf 7449731087) (lf 7449731087)) (node (lf 108203214755541699262988326) (lf 8191345238716696985614) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 663567) (lf 141304224686305) (lf 663567) (lf 663567)) (node (lf 828761849185206420) (lf 878304193461829676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419007622332438) (lf 8486403089496225153070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7449976939) (lf 130852219371546) (lf 7449976939) (lf 7449976939))) (node (node (lf 12416458905) (lf 3457327) (lf 12416458905) (lf 12416458905)) (node (lf 8389140533) (lf 1135017070347386952) (lf 8389140533) (lf 8389140533)) (node (lf 105181121531399715726983244) (lf 9372081019704308629600) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8855513644349823500462) (lf 8191291207615796346916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8191210140627843072142) (lf 3318163) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630687899719) (lf 8264925054926368129048) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821471) (lf 1112516664463523908) (lf 17248821471) (lf 17248821471)) (node (lf 8389566549) (lf 8560181070686570725444) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1220741) (lf 141304358985967) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 878297595318222876) (lf 7046766629) (lf 7046766629)) (node (lf 7583965257) (lf 8412499016312405999656) (lf 7583965257) (lf 7583965257)) (node (lf 66527500755045) (lf 7231862348601457147924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564851) (lf 1008913530592428078) (lf 1564851) (lf 1564851)) (node (lf 16711868617) (lf 9298167918430513791028) (lf 16711868617) (lf 16711868617)) (node (lf 68727060930661) (lf 90170691190816) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 981886983952629915) (lf 3309885) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 1135024766928781398) (lf 4228341791) (lf 4228341791)) (node (lf 1135030266232520860) (lf 98416625795098) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 13577380161132323242088) (lf 999906875724562474) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6510092321) (lf 3457387) (lf 6510092321) (lf 6510092321)) (node (lf 5436416069) (lf 9150593950447406153752) (lf 5436416069) (lf 5436416069)) (node (lf 6913040483) (lf 8191020979543525720078) (lf 6913040483) (lf 6913040483)) (node (lf 1040503) (lf 9445669823322025230406) (lf 1040503) (lf 1040503)))) (node (node (node (lf 891803995751956615) (lf 70927023841393) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3020251173) (lf 878294296917508126) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 8265042157312772997160) (lf 14698569875) (lf 14698569875)) (node (lf 66528037642281) (lf 8117450179329202356244) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 1080971125033140276) (lf 4362543129) (lf 4362543129)) (node (lf 1117010369560772760) (lf 9298167925027583557696) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139104396091621) (lf 140748226822176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121506840682651) (lf 3293511) (lf 121506840682651) (lf 121506840682651)) (node (lf 8657575969) (lf 1117019164512288870) (lf 8657575969) (lf 8657575969)) (node (lf 140202833862863) (lf 990890335318802468) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153054011731837136) (lf 129755526299716) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (node (lf 876621) (lf 9371702679952213475356) (lf 876621) (lf 876621)) (node (lf 59930162274341) (lf 8191075022739054264334) (lf 59930162274341) (lf 59930162274341)) (node (lf 16712114361) (lf 8781695136252470034526) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409156) (lf 70926621089857) (lf 1409156) (lf 1409156)) (node (lf 1071961176664227982) (lf 878297596123529256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 9371972902526925963304) (lf 121510330785989) (lf 121510330785989)) (node (lf 132506789388489) (lf 87971265249306) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546515) (lf 3195173) (lf 10671546515) (lf 10671546515)) (node (lf 3959775259) (lf 954870336271843392) (lf 3959775259) (lf 3959775259)) (node (lf 14832853147) (lf 8855473093253559795784) (lf 14832853147) (lf 14832853147)) (node (lf 110621361578709332567834702) (lf 11006197796) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88521357615247) (lf 3539285) (lf 88521357615247) (lf 88521357615247)) (node (lf 1859779) (lf 6198817661073102192664) (lf 1859779) (lf 1859779)) (node (lf 70925010329681) (lf 14898937907) (lf 70925010329681) (lf 70925010329681)) (node (lf 2056439) (lf 122060555403356) (lf 2056439) (lf 2056439))) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436448837) (lf 9371846795140289593372) (lf 5436448837) (lf 5436448837)) (node (lf 128108474179749) (lf 127552879132686) (lf 128108474179749) (lf 128108474179749)) (lf 17114816747)))) (node (node (node (node (lf 1597575) (lf 1153060609606975724) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 954870333587488792) (lf 6912548903) (lf 6912548903)) (node (lf 14027448463) (lf 8412580075608140677150) (lf 14027448463) (lf 14027448463)) (node (lf 131407277777095) (lf 8560289127390813863950) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1543675923) (lf 141303956250817) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1026927928967725100) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038151) (lf 9150611976940543574062) (lf 14967038151) (lf 14967038151)) (node (lf 109412288176133265261609002) (lf 7674737332057157451802) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 50029859659795) (lf 3473717) (lf 50029859659795) (lf 50029859659795)) (node (lf 8389042221) (lf 1008922877850550356) (lf 8389042221) (lf 8389042221)) (node (lf 105181121517887267174711324) (lf 9372026979807314968678) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1974385) (lf 8781650068370359042084) (lf 1974385) (lf 1974385))) (node (node (lf 2214846489) (lf 3490145) (lf 2214846489) (lf 2214846489)) (node (lf 7896134315035445444742) (lf 9297996766251510611992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345490593) (lf 990906279244038224) (lf 141302345490593) (lf 141302345490593)) (node (lf 7852433461) (lf 8191291225207982391364) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221666949) (lf 141304358887615) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 878307490923020316) (lf 101166412513444) (lf 101166412513444)) (node (lf 132506252353737) (lf 8412526037910170271784) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454243913) (lf 936830091722571796) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 1116999921649516590) (lf 1564823) (lf 1564823)) (node (lf 16711950549) (lf 9298059835337991585850) (lf 16711950549) (lf 16711950549)) (node (lf 68726792429613) (lf 8707601881097975398432) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143888236565) (lf 3440961) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341855) (lf 1080987068958376032) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034775) (lf 1112519960179884058) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303419363565) (lf 990906273405468714) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 106113677910169) (lf 3260781) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490512069) (lf 9372080980121890029592) (lf 13490512069) (lf 13490512069)) (node (lf 15772475619) (lf 9445399576558056931342) (lf 15772475619) (lf 15772475619)) (node (lf 2089207) (lf 8191345275000580702288) (lf 2089207) (lf 2089207)))) (node (node (node (lf 335877) (lf 70927023808609) (lf 335877) (lf 335877)) (node (lf 15906218149) (lf 878307491057238046) (lf 15906218149) (lf 15906218149)) (node (lf 46734814781461) (lf 9150485872852442087464) (lf 46734814781461) (lf 46734814781461)) (node (lf 108807751488355205353373736) (lf 8117459186528457113620) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 878307492936286266) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 9372026958916594040896) (lf 6376104027) (lf 6376104027)) (node (lf 1135039063399416036) (lf 8707745996286051516448) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 121506840682645) (lf 3244363) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624272032) (lf 1135039055815114819) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612319) (lf 135803645329450) (lf 140202699612319) (lf 140202699612319)) (node (lf 958547) (lf 120959567364166) (lf 958547) (lf 958547))) (node (node (lf 11208532131) (lf 3539315) (lf 11208532131) (lf 11208532131)) (node (lf 647179) (lf 7379508363183486566428) (lf 647179) (lf 647179)) (node (lf 107598678058756990325784612) (lf 7231862345302922264590) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 16712016057))) (node (node (node (lf 3154370575) (lf 141304359002361) (lf 3154370575) (lf 3154370575)) (node (lf 417827) (lf 900812289282998283) (lf 417827) (lf 417827)) (node (lf 14832803989) (lf 9298275998224501112872) (lf 14832803989) (lf 14832803989)) (node (lf 128108474212521) (lf 7231862351899992031258) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429642887) (lf 3326245) (lf 14429642887) (lf 14429642887)) (node (lf 137451504287898) (lf 1035935129564659776) (lf 137451504287898) (lf 137451504287898)) (node (lf 14698569883) (lf 9372026963314640552008) (lf 14698569883) (lf 14698569883)) (node (lf 140203907735787) (lf 114360215797796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 105014166282383) (lf 3490135) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 6641584554839210524696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555735073) (lf 15570722920) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056403) (lf 140752253354076) (lf 2056403) (lf 2056403))) (node (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (node (lf 7315497029) (lf 9298167905236374257692) (lf 7315497029) (lf 7315497029)) (node (lf 134705543946405) (lf 7305793436785970806798) (lf 134705543946405) (lf 134705543946405)) (lf 16846119099))))))
set_option maxRecDepth 524288 in
private def p41033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234e4f988d2a2a30f2c8a85161857e0d7a8aec37122ba14ca8afc48708ee452a8aec48708ee45328adc745088123564f088d4a2b3279c4ce515791ca45564f8894492fb27a44be5153895615928a8c74f0881453e3a187d91145432627890c8a29b0fd48a5c6a90d4e1e228a4c18121e1442e88582f7121a23ac0935147a1d60b243ed88ac9f7710242038fbaa1fb05ec87e5145820a00ac8a1c0a10185446e0b0911aa28316a4221513f89fa04da878c59f21e144f64238568a2771dc43be8824a2731c041fa51378f42209289ac7f505f544ce1fa913186ee1e22897c15500e944b61e78752926727cc499512b85d20d7a894c5730a39449e1738360a2170f7c1ee910aa24b0d4413851238522038a890d0eb03a5447e2d990d0a23b16cc223511b80ea01e401c8260a23302340098074a22f166c2234935939624d288ac47f0a69444e3a188370e31261e4f98986a22343ec009808ca21f26fc886d01b0a39442e17b8250a21313c42b4510789e220f42c88568a20b1eac40f5103829e1472880c371007617dc1c750ff815243f627e8134a1f7058403a50f98f861efc2b650f78f861efc2b150f585721e1431547d58faa1e22879c28b042923ae4e588eaa1e320f42b450ef8d8e43b62b5898ca1d70d6c1ae82c8a1d30a241438026a1cf187c1e083a0a1cb200c36350e3915a1c2445350e1802a01ea86fc03f09120e3286ec17d02fe0b224e0c21f1fb115ae4cb89c0872301041c845678ad60fac2b350db87da0fcc2b247078e0e1bfc1fa50618f7e0d34830484d8f7e213286cc7f5103d435e1778246a1ab1f943db88570de220c2869c28301a20b8c14d42f9850a0be2868c747088d433e3a78446a19b169429b50cb85660abc0cc50c98b2614da4b2c96507cd431e4a3896885f30d2c17c48c593c22312842c74d088d27de84289f6a18b27cc4dd50c38d0642e2860c347111a0d9a85fc2b3055e063a85ec93d217727e44fb50b98f7a0bbc3f050b789d205c409250b5838e0d924a3c9f3128d24764f4891ca16719e4762466d8cda42ba858cf6f1ec60ea47aa50af845218b2854c343215142b62f08788892f03bc2258496a0b71ef4177905aa1571efc2a9884d057e129a854c22504dd429e3de867d0fc142963de905aa14711c43c450a18f521b5c40e509f8226037284ec3510e1209e61128278a1371ef417787a10d061f8284cc68313ad425e3bf8820a12b0d4438b50718f5241c2849c2e721230d1c1b0508f86c2423615e823ea117035c29a49798f6a1e447f787cd124742144bc48bd917a248a844c7bf0fde21224b8c9f512e1421e14182df0f5a0a6a492c2ab0f9a2494842c9f913c524164ea89049fcf0a147f3508385be0852840c6db104541fe49f89e793d2279a83ec7a91041245603f8914a0f722ec4f6429f85060a7a83cc70904e541de48289d513d541d614182df053541ce36d881ea0e31b5c40f506f923627920cac353031d06460c882bf03293b163d486d70c021df440e4e7b9cf60bdc762506d8f5a20824a0c8bd128141ae2d08534a0d302cc08449b193aa26c2833c7bd0f46418c15887e093af1ef43d382e50fc122fe45f89d70ed5419648d88dea0c716ec316491b93ea246a830c7fb1099417e45f89250555240e49f89e9120526ae4fc89aa9ff30aac7fc88dca0bb08bc382862ea0b71e843f049d393aa274a82cc7810591415e3f78788a0ab1fbc4105053879e1112470c101059122ee45d88e0a0a30a143df87fb0f110a661418298853b0a0c14e504f93f225e213ac7ef109509ce13982bd04e941360ef8232a097252c46bc9cb11ad209e27b8134852f0a0c14b4823904e1dbc4114c41979230e41858c40a0930a143fa82fea08f0a1417c50458f562092821c33106b234861558ff91279182e3e0822d0b8218aa302c6050ee2182a1b4cdcf013637c21b2c369055e0d9266dccdb1a42216c691504182c240fe01d8074a07b1ebc300503b911e0d1c426503985da091a81bc15d206540d60699033806e01d24dac49f073d22de45b89b4a063097c817c03900ed40b64de894993c22522815c2bd06c112663dd8498a05300dc0b18074925300ec1c7491584d20aac48a89e912510e861b983a0a04f00ec03b502585ce0bb40e9491793aa245a124c2290c5d090e12182b10491408e11785bb0c55155620c837300a20e7c013844300ea3fc404680f702560d3c2aa81bd0325093e037824ea04327c4483501f86da0ffc2e7802f0701407616f8362a037272c4c5501986da175c1c0501786da0ffc2eb8035070140563d48788921f22dc48750138d420fd2808c03506da0e040fd900f929a23f64cb88fca01b13e43c4500b869e0b22804c7410d421b82484c9f3121123364668908a00f107c222500589fa0fd2801c41d0e8a1112800c2e906cd3ffe4fa89d89ffb23d44a8c9f112a13fee47b89f311853fe64fc89249fef1d047fac41d08893fb61a987ef1fd9232e4f888ca9fe727c447248cd93e6233247cc9e111f13fc620f808e933f26844cf4fef889612527f6c7bf0ab2220c4264feb8f8208a41644fe9869a3f9e3fd82fc9fcb10ac0494fe3866606a41ac4fe18f7e1c3c7efc22f0c61099e377822104cd3f76114862a8bbb18d42db85dc9a0f1ee43dd8d069fb7014c1d24fd98b6e18523e3c7b50f8d2e6e16682d71735) (ReplayFast.packedGroup 6 0x11cc2408788a40b137c28c5203873248041bf51fd8ba60eac8fe520192a225128ffc5d307720e028fec3810c2225144a8839aa3f71eac41048c192a223028fcc26100e5039601b80e4a3af00cc8eb51f7907a453a4efc74313be20f48e651f5907a158a8f9c1131dcb16c477251f18142051c09240fb8bae02841ff836d00da1a640ed83e712ca257447588ff129204940fd80c1070903de07b80fb004d4336050812482f305e409c89b72199233604288cd049d1ad60b080788d67118c01984010d6a1acc28f898b238547be0ed824ea3db187c1ce51eb928a138c49551e9827a40fa802c4272009479e3d78602a3cb00c40fe80cb0b8e116c1c951e3893e0e728f0c69903b622e44b251df81be1ec410582e3053144462159110a3bb00e403a51db875a0dfa8e9d1d3049d47664c28518a3af1b1481691c2a3ab236c4e151d3922225928e8c13d00f1473e1e383a0a39b0fcc38945e583c217928e5c5b109b14726132824ea38f138c09350f182a643c28e2c5eb0bfe1e228e1c463070946fe01e91c2a31b3fcc271918d024946b67f984e302524636006892aa30f138c8c2c0a102514596308839aa2a70e6c8a4c6f9227b27344ab51398c1a20a437b5135815204d288fc03f09120e4a088c61f0e2d042e08581110591444e211839e8bcb179430d85c4a20f10940288092a1e302a406f50e78c3e0e82867c051128542de212805101193fbe21591849fb310a48a94fbb836e461a4fcc42b227127d620e911e93e7109c8b249f18b5a433a4f0c6a92225277e21390f093bb10ac8a449db884e44f224bc7bb092d276603690b693831ee44e049b5884226d2126c06f0499094e037825293ab1ee47ec46178f72185a30cc7b90c3118563dc861486ff0db41bf425180de09421c1c36d07050e161b6838486fb0db41be438186da0e02249c7bb092512563dd8494938b1eec7f747cb8f6a1f2a3e7c7b50f9d1f263da87c88f9b1ed43e648338f6e20ca41ac7b7106920be3db882e90631edc418412380da048a094c06d0251049e036812687370dbc1cd412580da0492147c27b051d0216035808487330dbc1cc49b7850a44d24d4c429231926862028fba9287108c873493b884e441a48cc943123123ce4a188f291c7250c47148b9927622e249cc93b1271244649d891091ff24ec47f48ef927623ba46dc93b11b5256e4f9895a91ef27cc47b44ef934213ba4bfc9a112fd25d64d089748d3f275434f49a793aa26a24cbc9f513b126464fa89a6922727e448948f193f223c249bc997126d22c64f088b092ab27844aa492b93e224aa457c9f1115d260e4f889c492c727c44c8476b93be1daa4b0c9dd0ed5257e4ed876a8d3f26dc34f44ef930613ba1f3c96107cd25764af83e692b725741f3492d92c60f9a495c95b07cd0aae49682aa916724ac15540119166004245cc8b9002122d645a8010916322c400848af915e00428d4c36d0772173c01783ff2359435619e90d4a15f1f04857466d8f8219b213ac7bf04e9429e17790a687230dc41c8505d8f824172833c66320cd418e3e09062a1272234849503b8f7e40ea811c7c1204509263e08248a03f0ee480f43a586e60e921cec37307393f6e1b98fda90931efc4244b9b85b22e6a17fc28505fd21463df885090971efc425445986ea11623f0c7bd0fc1213e3df884e81630a24058429b85060a6a316c7c10c593f7e3e08fde8c631f0431846298f8218a27eec7c11fb918ae3e0862a8c5f1f0431743a386e60e8a1cfc373073d17161bb85c487170dc41c5439386e20e4a1c7c371071d079614381e4894f1f0c25350f586e246fa86fc42b2351426e3bd90f49a0f0dc486f49cb9122426a4e4c7b51a0d24a61b889288df71bec2a689c9132b272c4ca51c3859204448e0c29101b946fe02084870bfe0e4a8dec42307e9468627a91a0a3770fac29a49cd932e27328dcc5e30be61e228dbc82b0df546d60f480c2a36700f410951b18d2e1bea8d7c80309ba14ca8d6c381235740b436248c992762322885c7a9103d169e2d384469fff203428e492785561dac7ff892687bf0f7c1ed910a843308f416442118432005c10851a9809e09ac04751a78f5220928d2c4510a05468e0c282c8a34313cc3c4519f830244428ced0ed0d91466e48788ec925f0aac4a1892ea26f22a489b88aa9dcb1f6426d48e793e6239a73ccee50292053c73c4ee59dca0504753519985ce0d7a8cbc6930d2216ec318438d86e20e328c6c4fd031246328cac2050485464e1ba83f4a3230dc4020838e9fd30a147f443d995f62c1c42f8b0287a700cc1ed83d907a6118c28f837f1317262c4e5894aa31f13c429a518da2e204d28c5c7f91099455640686c698ff31fc636885f1901241e8aa8906a3130ba48b0d16102310bf6142834b05f9443e1ee83db07a62034887518783662eac42f8ba6a30b02443848568a307160428e5139811a024400f9138a3030a1417e517f8b02335a17dc28505f5239647280c513e223428bec15d022607324f4c13d00e926be4f489aea2f7113c3c451158b1a44528bcc1b70a39443e88786c6a2ef165c8a749d993b21daa8bac03702b202a40724eb19d620bdc7a45173827645c600d808ca2df308c0cf8ba8a2db05040a58e2ca2d7007c1fa51698a32459e4c38968937726ec4f98968a2cb166c86851639186)) (q (ReplayFast.packedGroup 6 0x11f48d0476b917a1daa9c1c54113890e2685d899a841b08341c48604a7030874821537f809210440424fdb8c463f6a678c3b907663e5265fc321061632fa325c64b19e14aa63c992a899f3279c4e846598cae190467c463f8c7e195432c8c7aa5a7102c6f74d1b8f821efc3894cf3828a2f3a639c03d01c2037c14192d28c9731cc67986590c9631d2679cc7318fa194c68d4c738caa196c3278c7299e34dfc6798cf10ca233f2679c64d0cae33ca9bfcc5d18be192462c537d883a1d1c220537b8d2e1024495537980a226d29bbc94724494dd626f840712b54ade03792b6a6e71fd417e5371a03614829b7c4f702b601d429b8015261704e49858134a6db107c221536b905615329b4c8ed121e09429b3c13926cb005403a536382ae209a9b0c04907314d7e2d78448a6bb13f40bd8564a6b7461c065830d0a3d4d66406851ea6af0f248f8c03b07190f7e27191f08107262c28f4081810602041ef49399272263a8bcc8ed1fe624dc4c29179064d4d560c181d2a6a70dfc4c58518a6a3107c0bb808c82f305e409a534f87ee0dfa9a6c69904a54d2e0238398a693006c27b815b0272209c9858536a68f083c109867513ad40ee3c787c6a0171fbc2a9903a9207240c1ac47f38f021ddc117900a8fe31fc43f983f4a68b181c946c03f25194d0e19e8830a68318dc4ea533f84da05fc048533d89be0fe4496533b82c214d299cc5a9088d4cde3c987cca66b0d048c05333838e0d8a918c05124614cc63f28830a65f22041a8870904e94cb6383884aa65703ac994c0bf02110bf609682fc99df33bc62f8c5b0c6e3162677d3290ca21914677532999f218ec67953278fb216c426a53258d421b8a991c7ef10994c863a58440a253137c894531f89e2109c1fa52e386de4b8a98ec57108754c6e32e88b712ad4c661a98850a62f15f4395843aa5bf168c96f53158876142436052f782aa4bda989c9ab0c294c4601c90faa61f14d429d84dd100624ac94bc9b90d8d093e86d856306a6212a0eec1dd0442093a89ad29722694c3609c853926170d2c4db52db89e24b6a984c3f30dc14c1e0ab930589ee14d2981c3f30a694c0601b816300f54bfe0ac9134a5fb123c8fa52fb89ee04e297cc117021e0b2297bc17b039947d621391f4a5eb0f9c80d851682a7054c0bd9134a5e71ef434552498dce1b843f89248a5e310a40c0808ca5df20642d5853707e61b7a976c7830d554bae1318090a5d324ac4b352e78142138c8f052e584b20fec39786990ba21b140fb88ff91fe270a971d1650d2e4af2970c83d0acd4b7e40c853283ef076c0fb52dd92aa25aa96dc4290ac94b66271895aa41716642b25209814248228a6c181241540661b9914c920f00d448383ff203149ee93d83f4a5af1a8438c52d588b60dfa87fc18921fd45d601d9174a5731ec495c52d3814e0b22968d20f0251484e01b9212a59f1fd48c052cd89060f341c652cba01e07da91fc40f247d4b269008380a58f062c04652c589f613e42f352c388520232960c4fb07e90e1601a85d7070927ee4cb89fb10614afe34c892aa57b25544ae52bb89460e7a8efc03702b201d288ac4f102c644528bac0a922ea477c03d52b984160a6295bc69912b54ad641e8712a567056481f528d89064a328a6c42322994ac634c824ea55f056c03a52ad87fa118c912898b24094aae40385810a414aa616987c8a54f0b0c13852a58b7e0e92951c3ff06fd4a8629b85350f561fc43c4529f878e439a94ec7fd24fd4a6e1b983c7136949d60509274a5331fec1a6884aa52f0d2c09c52258066489294ac26511994a4e28084ff0bcf179c2fc8788a523406c1f348cf939a233a947c47b251b0efc1c6528b8bee0852008c8eb00214a262c68532a26713c42c685350a6e11f42388813249644ca943c4e324ea15d47f991d8a50b1ea43015283882624aa940c2e30535236e46d898ea4ff0d2417d527d8316063416452058aea481293dc1390ffa0bea93cc4f10a65178e1c6838f0bc6481a93bc2af032549d60b5927389d20492938c5a30a6546d68da88aea2470454891526f8d3a093a936c42b011945962079164a347061c8d14973934e25ca935c44b092a11ac4b8897aa4d30d343fd82faa4cf120c1c65265803a0852927c373249d498e02a82c8a4c30284062525f8936116292ec6a12009496e1128270a1cf108c87352598ae6145a92bc5ef1251495648788b4a4a7187c346525184be00e403d524f8d4246f21d1c621074549362d58536a4971a94924c6a30f11491e06e80df248b1ecc14c52438f620a7a8e4c69d03b64722920d1a10f121a941fa523f8d3a256a91ec95b132548ee1b883f4a3fb103c8fe5239919201a2088c6a108461cf408851b38bfa4642073d1b305350386073801501c11b4608b81d4870f179c2fc8387234214e436883f4a46f13fc3c452358dbe464e40d88132342464c3c45233869226da912c3fd244948c6212808ea45f118c062522d8756489a915c8150f1148a640c86dea44f174c1c0522588c60dfa911c0410bfa0e4a910c8ad1156487e3f78850a43b0d343fd8850a15b17b4856521b8b7618aa90cc87f1041485e1f686e0a42b023402682c8a427120c1c952119296235c065520f91d60f9a906c5c70dc122e61b68047075a22e44a7837ea41710a42b4520989d225944778124a40f) (q (ReplayFast.packedGroup 6 0xd48fe528782864a1a4efc42713bd1ace1f286b2a6c310449b0540189c65002a1bc59f286d4efe434946687c3003c1f046598f1e4efa31fc63f0cb14cce16f9332a45b00d491651ff805a47fa8e1c03323851c6e1a2871aa8f318d4a3c544d867251329fcc79327f14e2621193889fb7108c7ed52cd807e4b321c2c3ff07094cde1699336a67f10ac99f525f89f2497a8c3c147230d270631d89c0a3570ffc8d58380a9bf1eb486945e58d4e1792853c7a3214d537634e825281cf039c10854db89ee46f2a6cc3ab22c9535e1e2841927e5535627b81570a6d534e26f854aa9a315cc9b554cf8f6218024dac3731369425684a87129fbb16ec3338fdca99b00ec03d54cb880a0ec49f354c98b424db2944c4f12511531e863843aa55b053495654c58b1e111aa61c48f0ac953061a78270a97f10841fa54bd826a0fac04654bb91f2242aa5cc3cf27e5148e29183f4a96f127c1e391eca96b014494f54b389be1472a58c051253552be1fa913186ea44c28adc41d22b51556350825f0e821b821f1c41f078601441f18555216e11141d0822b069e1c1413854ad802a0064413818724f54bfe0b180a909ee4c3497f5275827e49d2a55c25f0dc943fe0ac90fea5cb0414930c13f24c1478e01692e4a273108424f91e32272159aa54c05127a9529e1e59100a94b0dbc26f840d1255528e1e59002a9431564426549f879224a2a4ec3b325c5526e2e3838aa5cb08dc972415389fa054aa4cc74107923fd2a4bc3cb0bde0e3aa4ac5af2641524e36c8928a9230ef4a47c41908894b2e9658380a6c30eb49b0548d807611ec1c6548b893e134aa44c41b088d521e1e48444a90b137c9415483875e4592a40c3b322c951fe34b87210d8951f60ed9294a84f106ca13471b837e400238ac71b07da1c52968c06d05ee1a74968547b815204ca388c4a10ac91c36386871107e94a062a193d081af1ecc06b9280a8f3088437789d4a8ef1e3c328947585b61f22a39c2dd275551c616d86570f9d51be3748830a8970ce4a25546d8b5e111aa35c0ed021151563c99454a8d323f445a54678f1a195c3e4546585be518e3d682989b83373417b8dc0a79f1e4c9e754618de221943f69342a8bf0d44427545d8fca20caa2dc349230151661108766a8af0d2438c5455a0fe4f3a973c03125cd514e8108ff304a209341f2800b0251514616b8a03289f25041ac544d8fda20ca14ec2e10f62081c14e544b8fda151c4195449868a0d8a481c2d5120608e2a23c2e50535511617287a70531510e0ed81f4a8831ecc06c9074a87f076c808543d92922572a1dc2eb111242428b0c2e903864582a1cc3c3089150de42081830ad1413611d8621209950b640b942ca86713c420d9432814b02940758124a86b014401354338b1e15a2a18c4e305ee500400593eca85f0fc438e537986e64de28d7c0a111a6239c49980c502520c9c22d91aea85b20443c4542b884a014485b839f02ce123c2a55429883e501aa13c59d0885467e214919ea84b22640ea5423837601d2a10c2e3052d507e21091e2a83b127c9e4537587f24dd2a0dc48f074950660249164a35b01b417b869d2359505e09181a1064950568b3851ca82719dc30252e9a5d210eaa08c7a721a5503e0e28074a81b007430583a0a817103c9f35149881e45249f349cf8df224444e754098b7618a2a03c5af08854f6620c93d8a2c701a48b180c29183230403443e380a23fc21f0c3e1001a0f8ca0082f7280b23b4a01c90f04a5500617b814902514ffe1708296a1cf014487353cd8d3a4f322fdc5fb0bd21e2237dc08d011e059c13186faa7fb06f485b53fb8812101c7d553f985a60a3a98bc40907ee48948639316a7ef09f419b892e8c2f16dc30b53f58856014431183a0a7e71d2c22253f18d424c7c8c583f4a7df01b434c825b05ee0f9c49688eb121e04a4005934ca76b16549da4fff829e15d426f84011ffd4fb67f99021024e0934975c16725d54d3e01783b7269d07760ee89d4a7d7168422053e9883216849ec53e7808e0e6a9f2c58f08854f8e1bf898b0a2d4f8604681d3009a013c87553df8b5a11229eec4a90885408e3309022a7b70ef41c653d98786110a9ebc181216d4f561b983bf13694f4e12a80768ebf13c496f446f87824642234c46f0ebe11a2994c2d126514f4607789c4a79f0b4c3e543a380aa0e8a8e5c7d92395498e0299262a60b056c98253cd90561bda9e5c9ef0f994f2627884210ac54f1e01d8392a78b103c1cc53c384724f0683b87cca77f193c3e653bd86ae3b4a235c44b08d546f61b991bc96e304141468b70924f16dc49353bb80a210941cf51ed884647b29dcc7cd276f26444f25265802649929dac41b08854ece837828ea763008410a53af828a276605089d8a75b107c04653ab8f221f2a9d4c559274f0d4c42753a5a38a01041c946598cb2317c31e8c5aa747187c38b826f00a2473a9d0cd31051a35429cfc54324d54e7607789788d97005c03a40f181ea03c401346c38d860f5c365539b812e34aa9ccc70507410396141828901c933c61dd8cf0a64b1cfc99253978fa222b29cac8fd03e94e4e47c88e8a7230e04807d00f03f94e3e2f091a0a71b1f0c3de84d4a71703e401353898c460e929c3d1a1102e11f429d5385812e37b25f1c14517c51d9e85d87b7067a4d0c3b3905e917b) (ReplayFast.packedGroup 6 0x1396ac081dd005e139404d8ed51d6e1c9434b85d72356096476044e5ab0207741fb836d09d6026c7678ed50e4a1394766857109be10ec4b492b71d81139601c83f706da01d42728ec092c33ddca7d8e8e8b233924a7d8e2889d70fdc1b684eb01363b5476687250d2e258421d856f1a8226e44a2934f0a1e16426a0c42912a21f6c73b818909fa42dc2b28ec9135b123c9a5496186da25a44b389470fb6489497e44eb81363b5434b87251a82351428284290a7a00e401783f706da445471889ad12d210ec957807700ea39dc12a813d01423b048d592d105ee17542e584eb09da25844cf858710121b1c97589b8935b163427883f7218a251c9a7845b0a66200c2c8cec104b61b1a0eed5810b22077404d80511d8226b494f8ed0935b1a64017872f0b9e096c8d541dd88560fdcaa6809b1d923b3c0ee8eb7202e25344a28949121e25444b1896b2aca4f9c30689ad1d9a137c2b8843b01221c7c0b394f30e2926b675b9017129a243cab2894508560fdc1b6808f00264abca1694fb1ced077601786e907ee00e4760806f0d3207744d68ecd09be52942b88945130a10ec1c086b713d214724d6c03907ee0db403a84e5827a056cab58e7683bb1a646a08d45005e0fdc1b6896912ce24244a392b712a2407c1c084e509ce4f9c2ea85cb12be26c412d81dc8b2356042c889ad01363adc80b894d121e559491849ad805e10ac1fb836d01363b2475b8405008e405c4a68945121e25449a5848f2aca02440c48e7700da50b449584e3135a3b32a16c6991d8126b6215858d09e244542b28e31031239dc03680a1115e076c7604591ab02164404d89ad1d8147360a49430935b1a64a5b8ed10e5e096c8d44591ab0210ac1fb809b1d923b04202806f0d321644766942d12a625a49a593e7091e18344d6843b0e3e1cc476b883d0b2e47348fa49ad880a0fdc1b6856f0afa3b5c41e89ad23ea25141f9901f0e261d0c768542d86da251c95b922509c64bf671890ff1ced26b64a892fd1255164676084051a86351c01c83f70b1a13c488a8e3121be01d409e815b1cee02842c8872f2859164617b836d27de13b4275825b0d3235046a28d43005e1ba48d491ab1da217542e589970b2226b476b88090d8e26e4810895103ba4f9aa16ced10e621794a168ed6a5fb137497e934aa6e34894231814d26e2252a975cff328a64bac09155838ffa0bfaac0c09b1da555fe31383a4aafb050492fc2f729e902ae055925eaaf71f74179556983c21712941c06f2505439601281e107ea1fc4355493b893647d23edc06d2ad116463a184f1107a24ec2c891f502ce0634a7081230fb623b4451856b21c955e64019176aaef014424f83a4aaeb1a5c363557387ca251c4c3837d0d62145aa16c83d23ea453c24d942caae3265c4d689c0aadf22fc4f1556d84c654d4793556b89d24fba483c9072a69152e03684e9247a152aab4c4e326f5559e73b8e3102ce0432ab2c2632a6a3b02a8cd51908754a9e15f92a6aac725342b586c2a41301b490455618f06180275ec5d70b9e3af2aafc4e925a15576a7d8e82aab7175c8d555598bae54caaabd3690245555614182870429554e8ab9274aaa31a6471e554f89961314299554d880a101c7b0554b8d321a5c798554985120a0c0718d308aff15fc7bb551389d2544aaa3c5cf16994ffe10193fea0df41bc9fc554591aa030aaa1c035244d550614182870eea1e143008214aa771834a9d553f8d3253eaa9ec5c704aa46aaa9dc68d0d1e1f643ab553981e60b22a9bc829236154d634c825923dd54ce34b91aaaa63138c0a493eeaa5f1cbc3928f8aaa5b0d24138552b8ac2229aa94c3510686229a250c425094148be0a1802f020a02849175173885206248b950cd827e4332873d0e72a4f0edca9055258d3207dc47f86c8aa1b13f42c6950d2a4749a42b45521875a3d72a8fc47f25fd547641e85970ad1546ea5289851ffd54669bd8966a2ef20f48bb421984760862056c0ad0275545e0ad84f70a7123960829275027e0284472454b82d613a42a5551580da13a49079274a1df3ffc40690eeaa2705049f7550f829a543aa88c0a902b2037aa87c463240954360ad813789ee04daa84c5a3117953ee03694faa1cf542421283a700a20e8431090e7298342dca609230aa170d141af4fb1876e0ee41d68fb0a8f70564a3d5509876e541e1dc8f6e917b14dc45e853aaa0b0fac29c84bd0a6d4b1e2ae83a49deb013496344a18f821f0c02883a4821b48948ab83de820315642b084d4814f01340c584a1014e04340804ef19dea15dc77855038ba6076c965526f83b649baa80c4090e5210eaa7fc40f269553f620394fb89d224aa941c4df0d3a4a0aa7cc04729b153de27184df1d5153d6274816b024d244e144828502712406480891304d153ce414854ca9e310a40c4808ca2e3055c0bb9171104d53be2d08536a9db16542b452378a0248daa75c3f30dc953a620c83c30889539e2148181012153963089148a9c70064012820ea42b1dbc3be8606a1bb437490a54e18f8603f416452f38f824bca8dbc413236d347e30887271056347aa33c7a90c0d4b2e01a92caa35b05248d6538185aa4e022f1c3cd0bc522e601788b8a3af10048eb518d80da46329e6c41327994dee1fd937aa6570b449955175a2ea4f1a99ec407267948fe037923ea3fb)))) (q (q (ReplayFast.packedGroup 6 0x356c03692bf08c640dc69942918e624be41488e831e6616c4875912103aa059c0ae810d1c790a4639883f706da01bc34c92bf1256116c2318945130a0e0435b851d027a037c1488e5093c343fc10c89df0e621cbc38f84070a7a1184028804d21f644bc86f933f08560fdc1bc836d1aea35cc7478f29237e3d7c7bf8f7925f213a495b82630b62451c4f08953208a35aa4efc46100a2437c99f842b080e43ec89783f706da277c2b892db239e24c40b3869912d23a0c6ad8d59130e4be486e93671c7a2e7e0ae942c93bf101c29e83f706da35d46b98e8f1e523d7c97c84e90d324adc4b0895312d225149a5843b269e407c247857708b63de49938f7e8433118402690df267e10ac4ef8d7d1af24be45cf87311f0e44840b38218973f1184028954d009a437c99f842b21f63ddc8978e9109c635f46bc92f907ee0db47958219256e059c4b49121087615f47c349df88c2014402690fb225e437c99f842b07ee0db40c08599173e46bc4ef872f0e6247dc97c91211ed23ccc2029178a3ef16643ba87811afe363441291f6a2f31cc497c9121039a3a6409e846493bf06042cc91af08564cfc86f912f21f611840268b9f13be356497c90dd22424094799857d100e208c63680611771277e0c08599235e10ac99f90df225e43ec230804d173e014400e802f0d32277c8bc8c4d84c201da4efc3f706da359c69c840509c6313495b8d7f12a625a4a65843b0c1a15f44ef8d8ca2f316640c090df267e10ac97c90dd03a640948bc82152a7a083a626c69900de0fdc1b6901f0b9e25344a289490ad624ac4b59314973f35d46b98e8f1e524be486e9121204a3dfc823882305ee20244fdcc4d0b9701845cf4461a25e437c99f842b0dd200bc978808d011e059c0be8263043246fc96d873108ba3a0c6ad8d591e66043497c85b121d638f40ae81d488bb1cc426f8571080e0fdc1b6806f0d324afc95b933d1256118422e8993121e25142a683810f6e172c35c91d304a209fc19c87ed13f54b6e2b8840707ee0db48e7843b0d3225a47418d5b1ab2251cab9810d25f2437480b845b1c7a4b6c77b51bf880e43ec89783f706da3a3c794806d09d21a644b2891105ee096c1284219a1f644bc6be8d791eee3a4479592f921ba043434c8e4902ba01cc12a82190e623e1c148c5b121d6075210ccd791afa00bc8d491ab1f02171c2eb8f03237e0a4410c93b0a1ff10ac87f8013006e02340b381771d2a3934086911b1ef543fe86f933f08560fdc89790fb1b0e360c7bd8e9525f243fc7c18571263a25144a58ff320364d9c726815d00e609548e68f2ea85b023400d80dd05be072a9b3c4e308c6051c28c51218b62448298ed0df0856360c99f8d8721ba43ec7bd934f244a116c726815d01c201cc1488260a1ff437c2158d83267e361c86e92f91d2a3dec0c0859903a60d747978f911046411c87f52db82ba0a4407052bf87ee0db434c92b712564bd44b4894508761adc1be49bb937610ea92fcf791ebe18447be51cf89be24c44b48967256e55728d7c7c30f7e159a8bcd0df267e10ac14182df21b9420e8129082a287051405081cd03aa059c1aa812511da23a449b88d50656032c401845b0a7543fe2be880b05ee3312873c95b138d439603792bea107420c0e9504ba87a405a3eac2c904321f543454d6f901a052428e4d6b872a011c9a5839b091e183426984d507a21a043ec93230e29350621291ce9263101c98e44ed910a09d2232c4e327dd117e1a1836083bb0d0c1384101a1ce07747b88ecb07fe040477f90170bae25342b5845f1ed6097440686c90d323c9a22fcf711dfe117c7b6846509da3a32479c02f020a0a340a588f3202113b60ad84f7202e25344878f270d3209640ed825305ea4d9a232d017128a3fcc93a846488bf3dc477f9017129a243c214845f1d1a06240ad8827003655b4049445f9ee23bfc80b894b11ae00bc232832782820414146914282033dc41ff8ecb06da04047b683271ed63ffc4c289891292407c7b78f2700de1a6494194a51ee652d47ae43279eda00e4765845f07fe0db40a08f272a26497c209840d11d23dcc7ae8949296a407c7b741019d9604047b58f7107fe10a42768e4521fe3a34793880d0286138c12d82f722f250c40938931034a0c9a276c42907fe3514912814d1d1a25140c484fd12a242dc7ae880d26e20f4c2b794c3269511968148e4488bf4abc746410189e210a401c8ecb1ee200bc2c691151a823914746810502960284793869904b60bdc03a91af1186254c232845b0a66200c87985c70b9e3dbca588f5d008e01a411a845f0dd253fc872848f042a4b6c2b187ad29be0a6c172810088cb4a8c825942c88bf02842c684f11ad635bc22d846508be14cc40190f30b9e13b47b794b11eb943ce1ff8381205a1b22276c23500da0db42e385cb09da04a447688e9126e22c419481d721e513b61ed84ed2ae20e6a8d7c0a10296239c8d781a50245543634b9484a9e70ba408c48f38016030a052d2251296406c46b89451fe6118c1ff81470142138c0869187018a146428f80a5066e201c0ba858911e6268aa16c14b018935062148d40a5fb1a5c207892aa5d71a5c207895a9a8b4894825922e9a830624a86493991420d92275c5a30a6d11d61a3884e815711d405544e592720caa0eed0e703ba1394204809b1da9) (q (ReplayFast.packedGroup 6 0x202436151f98bae173c78251f7878a494a8e7c3cf26bd47062eb9563202d46fe1e39252a3071c8caba4cc990b62154664517d8bae1c8ca9951799fe60f7a8a3c7bd0f7e22aa8a1c6970e4246a2891c6970e4a1b1a454c9b724d222a2890c49f08421592851cc730f521a4a639c6930d2216ec304410b821631ca825c5d70d913f4e050955e9fa30fa42234fc388fa428a7a4c807230536963a793de9afb163c93c4d758aea52ca6b5c2f728a5357e0ab8136980b118c26f9358807b00f48914b9f881a53ea4fdc37703c2009a34dc59725c1139e34d84e71255277e3288c04935b08bc31749618d321b22483c7a90c111c3e4fb88308a8b0b7c16442198ba64b2a07dc7df09b1022604483a701f60864a90829180a210941d09231045e530210cc08901f65484a5a950682030a4489740a5882653ea044c0fb0202022405282911d190296044810101f644bc7464089820226b404480fb014a004c01c92f1011a10ac10c40a5814a04044d690b701120ffc07d836d0e1e138c0a48f731eba3c9c20793ee814b040487d89ad216e022407d819b00fa10ac0468043120e3dac0528e4502ba47e2052c3ff06da00cc052810d13c248942a18545128a2544a7d83990d323cea483c101135a10ac046804d0036437c99f90fb00da02241ff80fb00fa3dac271880d120e1a644ef89611ae2391497c8b9f0591241e1ff819b1abe357497c82c9005e44844838f491c7e02942b989e0935b040407d8177135a3a324efc36d244a05441e9943c935b059c07d89df006e26b44fd421987fe0db410c49fb81f6040488d8f6a84333db477f8f73082608624efc167020203ec387810d206e39124b0c28912c126b60868e4492c30a0c69a80dd8226057406e490782ba4702387d0fb1ed5022608080fb0112004c01c82911d5a25840b3808d08563f4438789071f85258607d810101120a4475680371cd6043488d8fc2824b02840a2828d024a450c47481032a89022607d8da51b46040489790fb1d5a3f0c4b090b71f6626b44ef8fd10e1e013c04489fb1cd6044c0ae942d03960d0c86e49fb881e0ff4271806d06da48944a289fb12551c3e85b8fb307fa4bc47e490370e1d27ee34e8f4493bf44bc75690fb1f8626b41fe8da51b4610ac13690df011a4be486e8f45009a44847e989df0ade27845cf8e6a93bf4094823882305ee202c4fd49ada16e3ecc1fe94e701223f2421590371fa21c3e73589e1021a48942a1870e92c3040407d912f1d5a43ec7e18167021a40dc735470fa40253fa2c8c7090e1e1a2a07dc3b701f5117687686c281f703ec080421980da13a434b904a81f700bc1fb836d01f6117410c8013007200dc14892f1135a101c4b0857113be1c9434b843b12d2259c4a392250b21277e74b8f091c9e277c80b4961aa9600bc4d6840707ee0db46ba87251afa25846b58f009afb101c01783f706da1ad42d2816104aa46ac2eb8e7d00da53ec987894508b64d3a6bac36d1d2e3c24a7d8d6b928a405a4d6c36d1e063e1474890170bae1c9434b894523561f6c12a86b51eed086622e80fb1ad6101c89783f706da552c6ba857109be473c39887252a5e3e4c798806f257e4adc22d846312a6264c727821902263d9c4d693269aeb552c203853d21f644bc1fb836d1efa3ca474789610e4a01bc274894512ce25744b2934f203e10ec4aa88ef08b63de42b785771efe35f485b8f5f2696123c2a193271aea044c7234d7d8fb244bc87d8e8f02ce05f46ba8e470226057499384db01be11541e384a69aeb02840a281249ad744bc22e80fb07ee0db46b58d750e4a10246be843b0ade451c7488f2b0fb6138c4a2934f0a224fba8a3d54b005e10a40c093d725e2539c021804f04c609c41a883430ace15a40e881d3091e13740ae8103097201dc12a91ab2352171c8a388c312a6271c03494ff0df208d4a9d8f62a28f0db44a392b721ff489471e4d7d86da25a44b389470fb648947488e29030216648be4d759e623a5c7c284e303024f5c2cc92f129ce3d9c027840504e24adc1a88953135a159a6b5d0fb225e3ddc7be8f291d1e10a40c0859925e2539c204804f04e20d441a1856903a2137409e93ee88bb03ec22e49e1a44a277e4c5936688c3059c85b445d9f1e10241fb836d1e5e01bc34e845d1f061184394872b1f123e444ef85b107ee0db489790fb1d2a3deca7e857126ea25144c9934f244a116c726811302ba4c9c0e6848f02ce534a230cf2f00de0fdc1b6846113bf00e401b82911c9a3a54a7e8945244a241c7bd4461a25e43ec74a8f7b29fa259c498445d9f1e3cbc34e806f0302467c9eb859925e2539c7bd8f650026013c89782711d2a0d44271856712ba123c4aa94fe8523004c00a817702aa52f210cc051084a42dc91894c102ce08bca0d94d281f700bc21590ff0432004c01c803725e20234047816702ee098c148846101f63a0c71e911b021a3ca207dc4070dd2117407d890784c21ad2230cf03120e3caa148d0df267e10ac017829125b6118488d8f2888c3101c01783f706da01bc34c80fb0d6a16940b0825523564c3c2eb845b1cfa4d3ca7e894481f73a3c7808e4709d2096407d42919e063cac2eb82590d3246aa10cd0ff0432277c2038461009a006c89790df267e00bc4f0857109be35ac1488d5900de4afc22d84632a92044c6984d6b9a76) (ReplayFast.packedGroup 6 0x4d5ab13c41f2c1d499e01f9266ac4b10743a29338ac47116c98743c5878a456ab10c3cf299156961e4948ca0471c1481152858dae4a12a0cc4a9073945c620f917092b7173c34b83ff06da43144a3895b2b4a49e289ecf571eaa1cb47ad46f9a83244f439086110d2e103c37c561f9d123d4c0b88decac3b1c241a8884aac37349466d96179a4a585ab0ad61b19b63494b0a561b90ba219442b8ce0ac330d3c13b561790e2349a692c87710c23492b0ac85d10aa3372692c86d1a4953861a794e0ac27215442f8cd6ac230b9c22f52678792499aa87c3fd2a1d16fe1b9815b09ee168405783f526924a842df83a0ac1f0f24a03524d90324932275c81909d5583625384d4ac17171c9e35609a78e533436e8538ac0f179c49454bf89fa0dcca5f56058026015490d838eac071b642225601a9e206248b9804f2a5a02429f2c41b27c957fe0bd9362abfb4f54009928eabf706242b4515fa2be56229ccc59721693fd69cc8ff4abf31d0422355f7845a170431653cb81d64fdc9e555f5913e19d43f055f385a202fc14755718f7216dcab840f581e603d404655f18d461712ae6c4ad09860e7aac4c371263d5476047834f0119155e2ab854f07e94c9640c9324a38f109ca8e40f988aa03e40584d618b42355e20f8446922323bc48895889a9f0d044004d3787d2023a697c051084a0e82652d1c712892f6e04b87870eea5724ae695f11a5e2f6c2468d63005e0edc6ab8d31206232946a78d371ac24846050828d028a118c9089224994b329469c4d57ab9204049cd4ca5a06202846528d57244a455ca004ca5850a0a0c14682f7194a118c6b94bdbab9240c4ae381611ab2354414282831a6234e414682f7028a2f6a697d5cd1ac610b40448d2eabe300dc0ae909eab9b573469890372b9157366c195c92b9e5734820903f204e010c6a88d5902aa09540ed8031002301bc6b98d3905ee0042af7c06d0142076c45888e92801471e7f991c728a557b60ed82f70062004605083e10022461a84fc2830512427aaeec4fd050a0a24aee4691878e187c34855eb828a2f1aaf4c2651ab150d6143828906e650d2af3c6a1263d57960509400abc70ae41568247050e0a0c2fe8214abc30f3488055df8bde0f041c755dd82f604ea002c0070009576e42888a2abb317bc36f55d795ae57561808aecaba71b7430455cd8076097cae640e589120392ae8d011129a243c186934cab9f0dc401d90e8ab53076c01895a8ab9b0a1c14185fd042d495e1e69256a5170a1c141928aab97138c20293eeab93026c6a155c782b6244a072c16301c945ce27e9172922713dc48955c58bda4902acacff30802096caca91acab67053cad955c385ee3cd2315c5bf0c5557063d88788815f1274057487d90160d5c43e55bf89c64b429c7c5ed271d092612494090c16084aadec6ef299547be12b91ee8def1bdc4ab559b900649c2a7ac2f7241f13a490794f4a6eb0fe49ba8969126133f62e98cfca82f076c0379416ab3311ec1e691f0a67b4cf41bf40af815e5662127c3ed0b1a126c1275481808e5202a7cc16b24ea13a4acd53cd879a17bc1c549cd939a4f32a0bc0a105ee22c448594dc926b095cade40c3851a028417b94dd1216243446a88eb126a505c061531b875a174c3088237263653e2adec2f729b95276023840f29394d7e200935eab77407c90094f8ab73201c96d54ada55e13dc0ad94ac91e70eb447955b78c221c841d982370ba2502e98d940a91830ecc023823711824592973c40100de4b9aadac2db047156ce406852091e7405c4a588d70bae0ffc12e88f2ab634a0c4c28d74ab5f1eb414f55ad874e50aa5d9ccd103622eca4ccc8ef1331273e34e89cf24dd56ae54a81f1153d030e018814b051a030aa6ec1db29b95016274814505ee076c34e8257280a4612ad4c28d03f5569e12c81f6ab4b142c1be55a384b653eaad0d19b02453bd62148ef4814b1a74052559f81420514aaf559d86ee0fc437194670dc1566e47389930a9954562099514a87f1b8c37386a30c0d403eaa185d3201d491e0799246a12f1ccca1650598ee6425a37bc9cd0ded33f6146943e99ef002c0fd47778eee416262ec63f19fa33dc3228c5c824f048c093800b07ca094a8e3c07f238d2eb60308bacab3311c422c559789e24482835c47f20d501764aa890a800b07d4002805d0185565617b958aab270c5c5ef55918fde563e3d08820ab1b0f1ca45558b87b60f74ac4c1290016094aac3c3cf08361654990558591c60422a45c5992915463e2c7918eaaeb08bc3455573901e1e229b5c41709d205c49b5556d868e1c62ab5c7c10f7a1a42ab2c45b1af9548620c9520aabb08dc0fb55498b42111aa9ec41f20a536961e78da4a91f0f14a47553b879e16542245533879e400aa90c3c327d5544e2b784488a8b0a0c2a254fd8b2e47d2a7dc2f7269a002c0914fb7876e0eb47db54c38d2e173c39091aaa97b140c1fa4903866a240a8c1c809230552ce10f93c385b64f0aa18c5d721e550b62bb843aa83705ec89051d78bae475a9d8c41512554d7e4039182a6b3275c10a51bf8c3e4a7c21191ed237e1a4424e85f50fbe452c84a9262a67b252c46b80cca63b0f9c80d851ea62b060c2b251eba3d64892252d263094a0e92970c803257d4b6e34b87230d814afe2d48536a4f31a5c39086c0a4a7))) (q (ReplayFast.packedGroup 6 0xf3c1928f8c8aab3dd40fdc09b03f63b5a192c3a71eb600bc1c085c70c66407c8ff83d11f22155478541fb824a40dc728416f868a0d82092c1fb024a3d6c0b790411efd05be0fd83250b5e05bc9ec8f6882df07ec1928d610b5e4db46fe804506de07ec0928f5b26da37f40cd8d8f1b1600ec8f8807700ea44bc22d84430892524c12a813d1d3210747c8875309c61004a53880d1e1605bc28f44618b3213f4a0d432592c20c9408081fa864b3a647ba8d61064a3da404b8dfd26f24eec7c3848f080e15c4230882787be2664a6943259d323dd441381fb1eea10141b783f9064935860fd81251eb635847ba80971bfa41040808f7f1d320fe41df8f6906de1014192c3252a463c2a6b0c12507923d6a46cc3c9276907ee90881251eb656947bf83c9276a3e1c76b85751252171c8f8845b207e04f4813825511b23c2c08281fa91b340c47c88f33080256cc4068699233907ee12a8031051a033446c88fd1ac207eaaacc03b2c76109c7f25211acc63dd2900d14b2b111bce12c91c883fb106c220412583fa3dfc3798f75024a0eb49f48f68824b1bcc7ba81fd1efe04946fe8033012a3b5c0b085a900ea1ad401c82551e164fa47b492010e3e48447c695a7263657e47c95201a7d23da42d49339239e10748dd8f8d1f26116c2e98383a90248041c152118e3e58943a58f932ab23e426b0c1db1e651bce41381258de63b5c0fe8f7f0b4a049420f962127d24ce47c68f690e3e569cafc8f93263640c478541258de63b5c0fe8f7f0b4a00cc1b68f7501120fdc8cf8f87080e058408092511d3201e478580a109d209540928f33028a059caaf91111f251bce08281fd1efe026c7ba85a12c4235849f48f8d1ed2569c81895f91e1623047c941fda4223e1c3798ed703fa3dd42b883b713c259c2379d2111f0e59b423183fd00660db40a6950f255a026c082898513120eb41dc8f7511aa3da47c680c5083200249f990032cce3e420fed2111f0e59b426f83fd06da59bc91289451296406c37993671d3207f47c690031e664a0c7c946f392a2232c2b7936d088637f4201841d083201ac022892b1f263da41cc839b0de6150c042566f875a3da4b35c5af27b14846b3792111eea59aca135211876e59bc1fe836d2ce6025c2178dfd0202548c9088e98ace748944a5901b2cde4d9cb38ce990202209ab37ced72cd6026c9da8f74acdb054426f83a7244a25144a8846307fa00cc9a985711eea0f3c1e18f8d1ed207f4023840d07323a642a1810cacd70e9cb358f7501363b5c04b8dfd0202022474c903124234844785566bacd61654b349488acd716541d39225128a2544a4495f90e963e4c7c6948107863da2b34d5a7079e3e32b33d50d1f2559963a591cea58311f49444fe586e24b042f14d2184da3f920ecc50109fe46e20b7c28d014200c4036898d130a262447e89371fe622bc46a832906560f7c0ec91e5066e0b541ac816f1a410c96192966381363b5a192c3251eb60ea4908c035206e484472843258336138c036836f1b1e362c81f9027206e04f412a8e511e660a3417b80310142076c8c288ed11d223f44878937116207d4126832500964e02b30c261204d59764dc9122aa47040474c84e320623e440a493ef1e654c3604a8dfc83fb4c347c8903103fa08dc785530d87720ffc80f81fd129608dc80d8f0b00724abc7bf91dd02b205547288ed7255a02542318f871bfa56cc21484fd031245cc2b7952292c33dd4413c0971bf907f60fe8f0b206200e47c88077255e0ffc80f85cf04aa3dfc4a68f33101a15ac4b041fda3be394401783b92cba01e403a801504aa174c14681fd201e23f41fe894d1efe0e0c27b882708b64c32b2ec02f027a056c0aa8f7f1dae0ff4231828d020a4cf2ad3d66104aa3e4480f894d11fa173c017871f2cba40bc78595a71e65598638f8f9123521a64799565fa0523942b2ec2371e1640c48178f911e66095434c91a8acb715942b384fb2c3959663d7848d0f0640f2b2bc9af13a133e667c8738a9c30b84a31521b844a5382331c6632435595614182e10591487e1a8921e9a4b080ca224cdf910e587266dd61519b6349466f51178e9a445a368c5b10da158564149614ac272184b0955e38082578aafcc41d2bf156e620095b8ab3b0dc4ace51f78e8a47da5cfc36f173d4d9e1fe9366a2470fec89149e187fa2782498c3f91261594e0dd950a91cb00ac472517582b245d291fc36f247d590e2c99642abeb0bacafa5135815244d2945c041251557ce3cf95f2815f13fc05754c5883653126a0c0511a814efe16d93bea3870ff48e14d49ab9235226d1cbdb1b454e8e21193a28df7104c37d51b5806246d21c3c371070d478603791e0a3a701bc8e951638056458a971c40f25c54a861f992a0aca31a7495e9480939b520430889cd12ad593e3fb83f4ac9b4ea4a2f8090a6fb16b49be564b916e231a460c02d1181476622d91d8ac9320dc3895647896a15b2b22c4fd0312471ab21c4f1267543c6089803721e159062ce9488ac7f10ac86f933f21b91b461ae86d0a5fb0dbc97e563d87864de2ae2c5e12b89577e01d95deac771aa42f1563982aa40fab1bc25f0dc1434620e90d0a927524c22456358e2642548c556338076525ab18c3ed0dbd58be3a685ad088158b63a291ceac5717ac9034ffb80d23fecaae562988b6) (q (ReplayFast.packedGroup 6 0x1d1c39f8da31ada57241fd939b011204046ac8d631a72573c81f904100a204f46b98d6707c2572ab4bc41d2c1d3fd6b4b87850eea0ae415696991fea35fc1238d6d1a5610743a080951b06350c81b8d312d36583c300569bad3a35442e8969aad3b00e4aaa569b850608dc1468c3e9feb5a6421596970e3e35fc6b68d590e8201bc6c186992352358c7fa960f1a86569446c8d731af210046b3836f1b060494206857b2b4a0f246b991f1100e137c22d92f49feb0ef47fa5699ad2e10b45ed86ad0eb55a5e39e87451ada5a569cd80891ac65a4e81395e104c15a460a3851ead1f15841a980fd109a1dfc253568d9286004c1e091ed0d520e341c7844f23714d3619d80eb20bd0486090934cad171c5c42556899d9e59bc7665687900244c2b42c7590be21d5ab41c3710dc61822b40c34306cd59fe1c68606acfb0d1c426567b88523c7a678ccf1216159e604b8df2acef04fc747515993ca1f323b4d03b22b2162a233c9eb13ca269c4b885df0ed2119ab39c5d11ea9598e0448f56a8bb0fbc01353178b8a22f2790c27101211b961f886e49e3f013c0464f1b9e423c7c78d8f111c764c5c78b4c099ea23dac04b80891be5035617180d5057a0d7c08982e301aa0af41af81c32cc50cfe2a3833f28b929265248026980729040134bd197a230246034bd198062f3c31b8bd0980719143288c02a85f0fa4a1756718de24d0ab33c2f71e51346642f966681ab346406a90292cc554ee16d93aa981f195ca3a40d581aa0d940e181132cc515164358859181d03561418545058243acb39953b01aa59c403a5675811259b2b39c2e30506151416090eb023159c60688164aa773464a9d566f8aea15c4765566d9da237dc04c8f6eacd31944ac44939839224e2b33c7c713ee51325fecbfd17f619445e6553baa7615141a293650265598e8ee9420a4db05440a48e2c8edb3a3404b8dc28a8b0b8c1af876d0a89182e137926d04e117062e0860b078e18c2b2fc3a50d160f42608c85f182130065fe8bff10aa3002abfc055084655fab04c9af0c294f061f78534a0ef08749e14fa9843a56d416d8791278131f62a493d098f3202c4048fa898bb41dcada463f98fa317431f86430cb631e2ad3c8010f11347636b860098fb317431f8d1d0c8e31f268cc2e3038633be06881188edb1db4089829a98f7171cb0495a698eb21546374c7199de31c431c86530c9e31ea638cc710c86191c63a4c7198e2196c68c4c09981218ec5ea56098ca2192454655a7951e2d743268b4eab1b14542898b1eaa770d04171953b06bd5626ada878d20ee1f1aab9c597114554ee089953aa75b013c9d6555d8fea4cd2a9dc2e306820a6c3b782fa97f33d643928f4e844f20340a8846317f1088e1138222aa330feca8c546983b651a40fb52ab88024aaa7facff50521548e3848270a9f71aa41fa51518b364542894c807225144862e9823725950e8e24f89b52242060c1d154f588c64d4aa69c3c327693fd602884191fea48c2a5ec25f042552be20f9338a8fb1a74a3e51d18b5e57e2359c25523a21acaa35c5a12bf150c684a932287470e8c93180fba5f203eaa0dc92d25d224ac2b589450d82143c1be53d98406538298ac2ed0d0a091a111c223004d4c363c786490f914b163fb8848a52b1d34a1c528386da0ff494152118e8a54ea2f0c7490bc133de67b80caa02710ac80951ff903214ea0cac58d09e2127c4da91212792014c0ca46e790820d3c2b445e18bc2492c40a85ed0dcd178637086e30bda1784ab9516f9e0208dc7bc516b8b5a4f6288fc8e7121253ea886c69d25293e4e2ca84468df3099437c4f91879624a277cc40109c601b4a4e4e7f9cfe0bdc77c4c299f22335c0d28c289f2306dc0d38c228917122c9e34cb7996e0c0466b4ef38f061df42814edf805a557275ec3791d7a3b7c7794f8d85ba51aa7c3c3ff202e3dfc4a583e522193dfe01a94309eeb1dbc3be860896f32de48b745c3804a07943c1877d0b8652f25bcc1a503622de27b4c06519953d6e20f916b1fe13cce1b98f5a99f333e43e44edf9e663afc2e98ede9eb710641fa4f338b9e174475c4e7b8a8e39ea785c671215d39467288ed78dd23f7a74cc6f11ca320c439c89d313fd37f680d890c9b23194c6c7c1f11e0936362cd948892c30af4157823e864b24444e14125824a39440fd8f75064a2582244c911131d0c962448f7f024a39440fd8f75206e3b5c1fe8d8d261a0c947c395871f1a16540928e51006e0f8c7b490312bf2011c78591fd1f2536360fd8f75064a3e1c2ca841b088659a422346d3a58a1b4c91d4d8b846e540a3efc49f0842044c2cc80ab078e4a6cac6941f09b2121430e87df0f12498c27d93148d9b204c366881b295d155638c8713045e18b2192c555024a394419290371dad0c960928e51064a3da404a8d071bf9358601f85e7071d341e01b83e289130494b2f43258912049472890371dae0c947c98037081a0dbc03a91df027a3a640368f330d3a53d2244c1251ca235842aa4325824a394419284df20523dfa192c1251ca236346c883251b163dd41fb83fb07f23d6c7c88f7f070f341c244911f02c658241f583869b170c940928e511ac340a47bf83fd12c3499c7ad4325824a39442aa90371dae00dc206836f072a01d48ef813d1d323ccc9f7957d24ce3e444748ff71292) (ReplayFast.packedGroup 6 0x2ac23bdc2871aa2244c325c255205d180e6c48697050e354401c82111ac60ffc356836d00221e143c094351a5601ac20b86ab1e6613744ae8949203e523c6bf4211850e354400882b9055a0aeca5380412bc6091c10882550c06426cae7891300ae10641de93db073a12a42204603883a0044a4342878c0635fc1438d6d17b61ab4b4a463fa86a4e6a143c6031afe0ae40f382ad047e0a1c00887850c7e192c3bd85ef19064f3434984bf2872456c318477b8022358ca478781056e561c7fb88511b1235e4008878505720ab43bd8d670c62465c1d6868d0fb21b74092882b1a0a33fc438886f199a33b42d783668c9700443018d7f0c9610748294c31ac2a586c672464b8c7e180c6bf81e70022401c15c82ad047e00443c287750576192c31880570d1a573c304464b8022523a31fc603079e35fa301c1e7050e1e143ba8633046e192c30186070dba1ab45ed8d6d079218cc3ba87850c061ab45ed8d6d05720ab411f80110c7e10642208c310eea1e1430186ad17b635b415c82ad047e00443c082b705764d142d685950b5e34c4092884d1a860d9c08c81052c2a2e4a618c775055a58bc3f0463f8c6600443c2877505720ab43168d670c7e0ecc3f08c5b26fa3252325c6330572079c156823f00221dd461885d30ba2358c5ed8d6d0792192c9ef87e09863356411b82b903ce0ab411f8283187e0a1462381e705ee4e841858d3902b22f3a143c1e70f0a1dd415c82ad050e35fc1208c371b06180c2e8823718e230c261bc6ad17b635b46ac81e7050e35fc00887850eea08dc03c9027287e181c6b19217186e111c2978d72986f076c15681e70572090400887850eea0adc14283790ba60ee41fe8607188e4b2c370824b0d4209c461b42879ab2095c1434c83879617bc3464287850e1ab45ed8d6d2c66358ca6b8d67075a320c642c3cf1fed320e03b801305720adc1388ff119120f3c6414287a04e0a1c6b68d8303ce1e143ba86091ac6356400885d704b2324c1418c8b050a323421b869904b20c347bf42879b06079c00887850eea409c304953d1ab209646b185d70572079c156823f056e09bc6428c8923ee359c1d683cf191d00461438d830022096c6ac4c7184b23562143cc9d0022095c6ac42118f0a1dd41438283041e0844020860097cb10a42c9818122111e1e31d8d8e844f09c4a7340cb90aa2c1a008c0cb00223fd438f82b90f0e089c3a590311afe53046a882371931089e7fa80cb002232843c3871f1b06244c6a8802d17ca358c8d583a7075a359c68394c9044e34c25f2cff50196004465089131aa2360c6c4841f0e3e1e1415c95cf207e014409e8631190e35fc3a783cb024a47c4221845b0ade14b46b98401100e4d7c87685209227360c6c4841f0f0a1e0415c82b7007209c43558d59298201d40488f5b1ace04f40b384dd025e0dbc2078d39223e4fbc4a983ff2902358ca538d7e8f0f107c3c2878105720adc3c385c718e2360c48989290886358c2eb8d51007209c4355807501223d6c2a88525025e140a489cbe50b8e1a141e5969d122531c63ba82b9055a1d2c3a69031213635fc12387e118e23542650cd890d3a356264fc3c31a5d32666c48d67192a0ecca054c87a35256dc6b18d67077a34ba638c5c718e2174c1e48d6297cb171c15c82ad1afe17442e78d511ac6091caaa401181963fd438f8be51b12321c6c186970022171c6c1969d1aa232642eb8f911ac500466ac871f1a56321c6c18ff51b121a5c0228417019602546a190371a6200ac64f874f193200e48ee912f21f604f469c80111ae6028400784012b7d327e69580951a861c7c6438d831fea362434b8125193e26e49af86c51ae60ffc8208d62993f321c7fa8753024a34ac04a8d431ab23224065871f1b06362434b8be52042260c93791b71aa235e4b4e8677284d32666c187850eea0ae415d8d7f2352358cae780570c065a6a643cd2b1fea362420b82b9056e09dc065871f0eea0ab43a5874d213635fc3f08c891ab2321c64c8c9da062354264ccd89139e49bc64a890b077a23e46b18c978ba63b7a5f2c2b9055a2f941234c959b1218446b34c899b1257a46954c87990e32246418c990db218dc64a4c898c72190c64486d9193d321e64b8c8719421b643278c9c97cb3fd46c480cb0d0a1d2c5f294a71a56358c6c18417012a0db41ff8d43007201d481b912f284e356409e8d311a723f4c6bc4be585720ab411f40cb819635b251cc6db10aa2c12065cbdb0d5a032c6b180892735032e15c80cb055a3fd45ed86ad0eaa1a14880823e844f35446b191d71ae5032e6b695c9019634c40ae8226922735442eb8d62844f35b4ae48037213d032e38f8ff51ada2f6c35687570eaa36243c087750f0e0a0c05996a1019635cc412880d02a22f949d0928b1ac6123411340cb81662f6c34b83fb2b92102414189130b5634e403680a1028a00ac9bd9123137a2354b5193a11472588c06556a397b64a2cb4e8d630b8e0edc879537b8056244c69c8145014202cc5ed869707f60a0c401853b0a6e116c26e937b1372234436280cb0b8e5a749d0537b828a01b47f9937b230a0c3451c56a19fea35b46c495c92d4205846b956a1827a2f6cae4880d224626e481081551a7256546ac569f927e279c3e7569b877a24a2aaac0412aa95a663218b4eab974fbc6ac4ff59fea))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec5d740db9a06333406780d71a0a14bc0ff80db29be32d41808cc124661fd49b98c9b184e0cc40d08cf5041233fc0d2907e8413225c84041a18dba469a06dcd03199a033c06b8d05175e036c6608301196a4f640308c6281b7035c682852f03fe48cc9b98c9b184e068465a93d901b6318a0ffc85310ee208c36d8cfe83434f3c0d0833105b205cea2789ee81af0b64436831d062e0c1c5fb8cb51982035c5d780db18c60b849ff820301b20a64673876f28e60bf44f68c27117605ca06dc2d901b633d43d8820b053e0364673947313da27bc45d894103fe326c1118c2702e703ac0d0906881b70b64a3b89e313de23c44a080db05620abc0ff8c9b0446309c823833301d6068408d817300fa09ba0ffc33106b206846468c2681b751dc4f7894113da22ec4f589050ca20b6406d8c9b066248341ac81e703420a64613876f05f9036e16c82230692309c17d80eb03421dbc06d40d79636071417180d124de08240ff80f10231033e6818ccd05b25abc65a80cf13d6241406b82e3048a324495c8cf519f6341418e830717ee330406890d327fe49bc3b78c6303ce1944906927f193533ee17192b919ea0b64a6f93d928c62fdc63181e7060a1944b4a424581ae5abc65a8ccd06360c6468294df17ed035e06b969c844748cc6468d05063a2fda06bcced199a2ebc0da8d032d5e32d406789ed11760b8406b820319220b6418d96a71a0a309c3d680eb01b741a414d40d7ad5e32d417082990f66136a067cccd19da21e416c8b1b2756339c06b8baf036a1f2c3e7878f0c6633d467d8c63053a0b8410380cf01b6088c1224cfb85b21f2c3c78cf50f1a34143e786330ec21ecc14187b528e2191467f8cfb0f82408c2dd8c9b250a4e0410580ed192233a422783032d521e2206bcccd05b233b443c93ab01ae339ab57cd03199a33b443c82d9062a0c5c1808bf71a0a330491993731936309c0d493cf13de2504b5256ad8a624112b53c31b2d4e3412a8cc4092a315aae0768c94ad531fd466056a786060c64660937317ed5a961988358ad3b5a7463156a3838644aab50c2df06bd5a760308baea0df041483787ccad370d0c1af507f85b20d6483f930cad2b483466092331935595e37794792cae1ce2afac7a32be958be2788536ac57498c1d256238f760aac4bf8498a65b593c9964d07818202f450b454f8a9e341a9a6c7b904424d32b0dc0eb27ed41ee99b907b0211582e16f8360abef1f0411782c8aa1742fca8555e98e2608bc38c55e3abee18b41bb8026aba31a8439e8712ab970f249b655bf8e92203c36f5555806a07da9e5c2dd2795550624684daaa7b143c92f553987d6110aa7ac4e30292097422e851ca9df511c8094d0f812a39da64ec2251939343627a87f10a71334e6868d0f10da334a977d24d0e924bbaa63c851114d4bbe9c792eea9831d2c224549b8c5e41741188ff09a2f20ac20986f78c221bdca404d158f861f041ce43a38b4a13c41d14cd99a2a345c4368cd888ef010487a85f70bca0e4c8d08477229648eaa47c2b3055e065a677c2e319dd34663c885411a313fae07983531fd5521e17682ef09b1511e27983eb2b8950fe16f82e70429169e3a685a6a8371a6412c86c4a817097c9c553cd80324f4a9d8c3ad15e94e86407881522614e6e2648af48197097ca22926901962c0a9c5c01900ed4dee4a5901b129a15ac0a8880d0a3e0f94360525989be201c92c535b92c246629a2c7ad05354b9e05084e308c648944a2894b1fe6235c80d935aa20b1fc488252c5857a0abc12341f78ba607da94dc21d2b694a2e11086f513a949be0689420a41b087411c51f789be104c97a41958b1a06549a4929aa3af118c1b68519130a262449589490d2a48348e14d3989be34e28b4c36d07f2506a8abc3f90ae2137c974511f82b613dc9578015261653ba884c401100e11748945101808e4b9a84fc45b2935426e229855b0a054196444884a9feb0b9c112823e9fa717dc1e683909f23461c8ab91c29eb7106c27c83f49e6754741384d8f879246ca6c4c9292c5647c26c1c7470b4d35fea8e81928c4f015431383a09af30fe48b4843a9ae710ac2934d6d8d32096c8aa45278a5a149c298915c9acf0ff4a7a4d5187960e3a6a1c72f298e407a69cc06b276134c683d93ce92471e4463e89230f9534ae17587e09a0f0d1c8c54ca18f22112c4cb4c9d869e54e264cc2e50f4e039ca22446d889602fc2364c95abe641949944c9389f6158a500c97f1401323e3d39446991b04b417c40ff81fe4e2a48fc1f30f3657cc2ef89a7123d322e96290890dc5322612b94dc990f116cb054c83802a04d2638c3ad27cd30fe037869d081e259261bc5952911273639389cc92271a5c20b89648f03096c3c043d3828a0ffc1b6880d07a647aa3c0c1db0bae1a641ff90172ba23dfa3bdc83d226d18fe91f89528c070f2480342878b5e0f242244211850e35441088d6d2b922f6c1fd86ad0c06359c1b784050c7e34ac0448d630082040487d90371a7235cc69884e3028e572a31fc211012e35b2301c2111ada0a1c6a880390c7d08461438d51042240c46c14211850e354410886ad00721dec301900304220a1c6a886ad00720f3c3bdc2b9055a091caa04603850e354401c86ad0422358c15c82b7057636243018d672b760eb46bf877b04ee322402b90e9079e) (ReplayFast.packedGroup 6 0x38c5918b11017e0ecc7294e5784962d643198e5728762bfa72bc9d7062e2b526ccc24b0c6604941f8837706e20fa41b98d991cae1c9c6b18f59250a5c0c15882eb0fae18b4898871315fe1fbc4388b58a50b0dc40928e571ac618cc6cc824b06ee0dcc94296f12dc25bfcb4590af18f6567457e568b96ae19245a552858c660dc40928e570e4e3d64924824b06ee0dcc1b082b105ce18b4b688b56a4930fc41bb83e906e64a1272bc63304960ddc1b98b55215e18b415882bd2e0631ecace83611601191e0308a288497395c32392492dae395c323924929c618341f883e9049618f4b858b03212a449a125c1250c66395c6cc86472492538c3068b4d16ba2c04173968b04965b4e15c8246ad1704941f8837107d21b8c5b0820510aa48541208b67057a0894b454d9987e20fa468d8d9884971b7455187a907e20dc41f4837322625bfcb0887f528e62d9c55e824b15d9538eb6994e316b9492631997032e3e0bac580864114f9191e72b8633024a5c843de89d72e025c0cb8f87d724925c8c323864110e22a2436e8a908c8f5c8c5a68a8d0dba191c5b08b1310e6132459f57238c6a18ec54657219cae5674b6bc6370c6a2d72acec355024a5674b6b571f85de5c0ab6bc63306e20dd45ae96f1169e5b8436e8d631aca5b5aacec3550c661ab4092837106ea1f1443b887910c25bc45a68b3f16ce1b743df87ef2b3a17ec15b8bdb1b2a1654426571d8f7e5c6e3f79130ae332c0c31b8afc9caf4e2c12f8e56ae230c5c5655705ac22424ca17568196a218e458b4cfb87e20fa467d82e72d021c72b4cd7052d322c3ab82c6392e09395e31982432e2218cc1b883732e321b6c72b863b0c8e2c3c1e887412e15395e319802500322a2431c863715022a3c26189d7042a29e45418a9107de0dc400c80230992133c2998a87247a284428780bf1cad5c66b888633004a006437282132e325c6c5448637151e275c8528a7905d60c4c53e571b8c660dc431d8645169e275c56981eb1df55c6654f863b14e95c5e05f8e36ae2b19143238b14ae270f44b8757118db24e2ab87cb15162e215458d570d99d22abab85c37106e63d643088f4cadf75bec548534786ee0dc40128019268e5c263d18606ae0f0f4454057058c6e2c526ccc37306ee18a41b88d931b2e3664308872716a93ce65ab885d16b5092e12586f51e71538e3228a8ca4930ddc1b8837529c6181c924570387e242943f087a30dbd5c0615687750fc15bfe1f8837707d2464c3f7907cadf35be45ac56fd86e20dcc67856fb94fa21b454756f996ae21b457f4f97872e3e5ab7bcaf5162a21b458b56f5824a41b4a2287ef2dc15bce1f883750dc25b9c3f790acade35b745b08b5d10da2c02b77d6ef16822d144348b3eaddf5bbc5b0887516d15bbe437886b16b95bb65868b1710de2c4ab75d6e116ce21845ae56e995a2219c56e56e795522a8c42e8aa4adc35b84432887716d55b9642e8ac2adc75b8c432887116d95b8e5b3885b16c15b86583885d16055b7e0338a2cadbb5b74582886916055b7643b887116d15b6e43b8b40adb35b64434887114a2071c58156d994a62da40e3887716095b5eace87ef0bf54d9e47389092b454986173968083474d9c93081a307bd591e1f783e92c8e15a2b6aca4b072e2912b69c63d0c822a3ab68c65715155b3e1148630ad9b1eb410a56cb95be28fcb58830b27b22b22b64c01918995b1e56496c5861a2b7ab61cb4d1512195c5a756c1ad820c0c1838aa6ad832a641878b0486132a5454c830915912a56181830115295afe3e082c1058a1efc137871cad7b0fc42f89636a97b009400c85f129795aee3c887c6ad731a5cb5bd1f923555ad60a283fd00664b9ab59c7a90c015ac651f8adf06222c12a7dc42909f653eaa92c2592a495abe12d8f26ad531cc43958f8e818b0414062513f82f644fab53c74d0b66355ab4ec04929b14f8e1fe84df0ae64f8aa16c4072859425e203909683f71ccc0fd569587fa4f8a9b8c3fd26e157ee20e9473abd2418c389546387fa020c8e1544f912a34aa9cfcbdb1b414e0643f90a5055e09d2942c2bd0c5a425291ed44501c5483620091f11252116c2e3845d0a3d47ee1e091ec92cb0db41fb8964a34f1b6c4488822a2a7103c8a94c9d85da3272839c7ef0f4221fc40f4e99867a3a62811c53123f5340e169930c99f70b9c8604cf58fea2092674cac110da2afa673c88104e9318e27e84292bf5309e33294088a9b0d141a1809085331e443e642458f1a21ac3e54223913e430a104c1a700fe374a0ffd23d0a9906ae076932881b71e8c67a87a7196a1e9467387a11a0a1dbc3e887d703fe2ebc0d58ccd061a0c846608bf706820bf41b19127184e066c63180db03e232520ffc7a7196a1e8468281ff062e33320ffc7a519ce1e9c65a81ff184e1e8468287d1099a33b428784bb19d21e2c06d939f01822fdc0e1836483ff1f440d5871b199906ae3d08d050f4e0c5c65a40db81d603bc5d784bb19d1035e2978208819f033c6668d0301ae341406d8bf7060a0c546608cb50fea1eb40ff852b19ce1e440d58cff112e41ca0d5c305198248cc64d8315196a4f64631833105b221dc60789eb13de24144a08cfb06b206ac5d741ff81ae34141828cc12466326c18a8cb506621fd416c81ff0412068467f8cf5261a41fc4f581ab120a)) (q (ReplayFast.packedGroup 6 0x219454649919a4a5b5a366c7bd0f420dc41f486cd0d061a1c33892331ac644c43f795d106e20fa484694951e9e3d6439595d6923f0c04b8d8ae115d60e5c57246cd86e200640118a790bb62a1c2668a110c2f038c05f8e408bb721ec4338a8d265e2a4a165c2a314720c246cc80db0d5a04941f8837706e6185c165932f1fc20d44370868b0d124c8c9ec853d0bb60b6443c8877167e3fb42a98a6d166603bc4bc84bd1649176e29e8b4f16ba2d5c56c887b0b6e1e745a085db1fda154c4d28a6f166a413c25e93d1164d0b2e30b82a314720c241658d9901b61ab409283ef06ee0fa41b996e11322004439e86db1fbe3e6c5478b4f154a2d5c5b586850b6e219c58a8b411b261b34b8d8397166a12d42548a2b164e247c56c906d0fea0c0c5774d9386e20dcc3e18d93072e2cd27cdc2d910c22d4c5ad878f0b6e4ee42ed499187e21b84b658b5c8c2f0a8c51c82cb024a1b5cb758a391b320c24356837106ea1efc1a887ef26464a1485642a394720c241658d9901b604941f8837106ea29f47cd96d705461efc99787ef0dc2358c85642a396061ab41bb83732dc22c1c580885f0dae1a143368afb15fa2bd457f878f0b6e176c4d28991135627943c787cd05460b7430b8a1b072e12d457c4f9b859629f451c8d99024a0dc41f483730db62c04b6e96e1160e1a1c338886315ea574457f8afb0dd612cc7cd839715f15b761658a3914fa4f6456486dd15fa1e741848d9901b61ab41bb837106e61efc7f083510fde2bfc99185b70bb626444f2933716061e848989285ab0e5c9a51cc3090596366406d86ad024a0ddc1b992852e46502cb78873d0cf21a1433696f72df25b745818a3915fa2c14a70945f0f2a16dc4358a5f0a7a176c57d89a50aa6413c57c839701de1262b6ec12505963664942940b2dba5c8cb9696cb2e632dac42d8b68ae5b0c249428d99024a0b2ca0596f10e7a5bfab8dc37106e63d32942c3090596366406d86ad024a0ddc1b98a7d15225bec942887110e63f845468a8715161cf434086752752517c5408a8914ae14f42a987950b6e2a142ed839701de2694827849886130b2c6cc812506e2007c1f4830914fa29dcb8d8a91250a21c44398a8d150e1cf49d4972cae3704946cc82cb061229f4b9887bd06e21e84b998a8d10ca2a4c6b1971aae6704946cc82cb061229f4b9880250db61b5c53a8c99062629e2b98ca7714fa0dc400f83e92df62a3c43c886110ee2a1c5498a8d1fda1cf4b96c09325ad563e3de83f106ee0fa43fa91932b1d28e658196e1160e28e458056cb90da21845b686db16cd09d61a98274a9c304945828b0310aa21ac58393a915f50c261658d99024a0dc4184972528165c3469b92d6a8170fc4341867d0dbd4b5e7ac8ded04ca3c8a4dbc3ef0046056c09a4309a8160c244b089b68613502c0928d9905960064184807729c204941b886db2d96423477d92d710f6575a96bc371003201d481b81bd25ae3902b65c37115922b7cb658f231df60bdc1468e8902b23902184d4e106121b6c1f4802307de04ec1f883712e625cb47918e890ce20bdc38b8aeb155a2bb43778f58ae63007c1f4809306e22abc52f972f80fe37b2b96c3711e463a2417b8aef10ee2bb2184d72d06122b7c1898ac6ae5b0c2454b572b9e465ca66f68f591d12099417b8aaca11b0d5c76342cb9b320fc41f7837505960b9c846836105820adc1a38341100242b4a558960ae4b0fc41f4873d0e2e199c36f572387e21b8c33c86e4a11b0b2c1738d99211a0d82b6bc3f10d0619f4370508dadae5af4173908ca5af0a3456842cb86e2009400c82cb25ae1b6c36b8a751512084ca328a7903e63bea96bd72515265c8c1b883e9151a0d841a192d714ee1bc47ac572797b63652b92d0912e470b2c09282af05d62a3c1b296d7151a217443a8a93150e166499142cb9b32036c092837706e62a44b91873d2e4a2a3c42a886b15262a1c1a3884b27521fec52b8a7b04fa424415882cb05d20b7c3188a1114f22a2c99b89e3269a09c453b57259b320494b91873d06e219a41758a8b08be50ec53b8a930dea3d62b91ca91151a21a442b8a8f28762a4ab90c86d10e62d02b8fc99113ca4cda69bc01f1a6d5c4e6788b0cae0733c457a56ff86a2496a6ccc0db06e23d5206dcd9901b65b5e36d938aab3b1c0c314502b856240aa329c37706e62d6c8578a9284970ddc1b98aff215e29f206dcd9906e618cc1bb824b01b6194cace86290e820dc4b6b8f4d1e9e0ebcb688b14adaf0dcc31983770496366406d86532b3a18a43a08703024a0dc432d9712ada30dc41b983d0ab3b18cc092837106e62d5c5ac865b10d62c4459e90a5887e0f42329c0db1b32092c31981250ca62d5cb7c8b59151621548498b5a8ca70ddc1b986530c512a861bb8373169642bc544465386ee0dcc8578703151e2a4442a8a9281b73664319812506ee0dcc5508629215e18b4381906705620af485287e101b60d845828a7d15fa2c1c329885915ea132457d40db8c66275c00c8025042a04941b8928501b62d4477d81f115b5036e092887310b62d245a984c90ca6036a942ca9110b62a4a72bc371062e3bec5a881f115212a8631989d71b32092c56a8e570db61e84550944f06262bfa72bc63313ae092c56a812506e20064011837316b2395c5ad8859167a133425f84c9144e) (q (ReplayFast.packedGroup 6 0x12ec8578b17166e2d6431c8f9692432b6c065861716a20dc454881f11e1e248409283ef06e20fa42668b45097615cc2c08f111d7206e42b249218f3a130c4c8479d945a0dc400c8023165248f4b8b461786ee0dc4ac7446d819604941bb837108da429c3d18a910c0219d433d8b6110f62d14266899088db079c012801916a2504456d82150f3a185c5a284bf1652133451695f3124225d4259846d166d185e092837706e20dcc43d8b610d06430c33687a516b2185c26784bb162e5a047cb8b368c2f2ca456d83710032008c30b8a2ca82304944eb820328222a44ace8b4510f62d843408990ab3b13244c8558f8f461822ab6c0cb104552f62668023003212fca4ac0df191d50ee0d2807f1b9d4fce50c806114f531ee1b28d9318f536465ae8b6710aa2d8263dd3f318f650ec6c880cb024a0dc44118c7916c22d144318b6c98f70fa46c883651f5a111c0e181bb033631ec31980cb024a5bbc411815f0a62421ca70949516822b445118a67297a2c7aaa0c0eb295552561b8887515b228aca4a8b26a9c329b45148b5d164a2b5ca5ec0eb05a652ae05f907aa92b10e405f8e54a85f018454653f386ca006487d53d1804a00643d496cca7730184516506d87e20fa4815c3432ad92a7e35b8a9e9f5b006403a4d919b220d927d0c43f1eea1a3a6c8cc7b019600641f48d9105d61a0433480752876117c85a942f08861d5a6c8d38b019600646c890fb1045395e0758c949b2331ec065812506e2009400c83751b261b841a3909306c2582c174903721f6098410a86770bea55026b1c2e92181353e2ac90609a4b0ddc1b9959c98f7032c63d87531a4a1c2422f82eb1a6f0d94092801900ea43ec85a88230dc13496065836506e23d5c0928019003e0fa40478ded101201d487d81bb104629c403f8ac098f7032c1b8913d06ca032c0928371003243ec4118c7916c12a6e54d872d0e623e8254dcfad0e663e8a54cca91162e2d446c88ada8d7f2d3435f8b60936f31ecb6146e5868640ac13846e18dc21b945a4885516891b9642f886b16d91b865b48b6b10b22d022f6c2eb07e20fbca1d8d4f06c10c2642e8b4e85472b5c56c885d15b907b61bb83730e0a3f7a06ec4cd00ce286a06dd5c31d35032e18482a301b604941f883711eaa17b406e86e50dbe1cf40f681e70dc22c1457e81f11592511440594e11ea2032c4db8f231a4a2b7a370c37101b63d541f885ed01ba1b7c39e83ef00463c8c3708343068a0d0469b813b2e511b862f680dd06e2036c7aa83f10dbe07b4151873d2c160d8415882711a6e4b5c55c81f1155507b61b885ed01ba0fc4a558efa81bb17b41b88d651ac6036c7aa8309054608d41f8837707d2464c06e8afd03da1b6c58086e1297a3bea499c06114351b860f381f12dea2b220f6cafd046a0dc4012801904262a640f68efa81bb17b4151823506e2009400c80dd0db6084c77d9465065756ac0f581ed15a503761b88d631aca0d941f4837707e2464c2f680db1eaa0c2415182350dc2095406e8361068e0d0454d40dd86e23d4440183731e9a009400c82eb05be50fc34586931df6183406e83cf1c823d3ca658151051a254c499832a95370dc41f883ef003e0fa4011836108be0d1438c809302765caa2f6c3711aca358c06d8f55024a17c477d85ed0dae1b7479182572de619ec72b8a9a8bdb41b42f6528595f60e5c2598af8a0db0dc406d8e571ea93e6e1d88f4e8bdb0dc406d8f550bda0c24092837706ea26948368b171f3619d436c970f153641441878ae09f37049418480db06e23d544d2906d1f365bb2836c37101b63d54092867b0cee5bbc7cdc3651b270064554c1c700e9269657a8aa90cf65bc2184c0db024a0dc41aa83091eaa269472b8aa91b265bc4438867b162d395e1b883e9074e395c9f98f4e9caf0dc41b98d9987623d326c9caa92de219ec5894aa98cee19d4b7b49a586120fc4a558371024a0c2437283f10dbe1c7c06d8f550e7a0a8c11a83ef0046395c4d28aa9288a32645b48b452d964ea4791926915e204ec692c2f71d113266092886d060e5cc49348aee9553049456d885b060e28e656e9269158d269643986cd288a2b6a4c8d6df162d247e48f8b6d10ce2d1248fc87310b62d22366c87310f22da22edd72116d221e45a2430981b60dc47aa812506e20c242ed82830f5a359489887ef0fea1b341818aef10c22bca366c3552dc21b3455286db16b91b3643096cb1551176e15182350d9a0c240928371211a3bec06e8e41051a2b6443c886110ee2b4456e8ad70b321cf484440dd8032008c06e4309854608d418494bd28890c263d087bd054608d4356812506e2006401185db0d9a0c2426484cf079e038cb9391310fde5ba4720828d1df50c2615182350d9a176c092971b0032008c18484cd01c60dc41f4908d292a3d3c7208efb07620a3456546cd804a00642f8821486131e843de86ad024a0dc41f483088bb71e843de86ad024a0dc41f484bf09860c2699097272262563c3f796e90596219c1808af285970c0457342a38d5a04941b883e91b320c2451c82a305961ef43d089910d9a12fc25684c326425c9c898958f0fde5ba448f85db150d247e338891e8d9b2644b8d86cd15061a0c3438671164a2c24591887b072e2c7c2598b1c93231e843de8025050644c4a2287ef0be2264464c8a930db6) (ReplayFast.packedGroup 6 0x2d4406581b5168a247e2648b1706f612fc59441b586362d4406581b50d061a045488b1706f6247c59441b586362db44938b590f72275c56d827b059a2a6458b84c316521e1c86184b7099e1dbc59b8a2d19be03b40da8ac126520cc41108ff88f0f2b6c5a8802500322a4410a87869533275c5a880cb004a00641d3837b16521e9486182151531249e3348d24923f131cb6f47978f4a249a18dc12510e6326418d8797123e2a6cb0e876f218648f2493c2e501b20a6a3cbc31b1932032c25f8d4f294213240f695c309660d44384961d2752213c3b787e30ff614f426690c30f2e533c199958f15062c8c50f8b1d124e2b8aac7c37b15122d2c5128b2f15d2249e16a821f01da0e5c13e96228f2f2a045848b0f143a2c2c5708b1105aa087c3cb80ed0f76112c13e832f124d52866a7812510e2032c9accf9726b1353e092887106ee0dd43d193472b1e5b8a18dcc99024a21c4065831b294212fcaeb8d4f2dc613249a395c29a9f049443880cb07e20fa41b984b31a9e4ea494287e3099a1324ad59067268e1c5aad5c6e92b562c4c5408b09161e2c2c57087030f2e112c13e9571162156aeb61837b2b562a22b61ca832d03019c50f55d78196429c26495c3250a1dbc86190b91f422c4aae1cb1b16a60dec59554a1824a21cca50431b99320494439831b2943247c54d94a1247b2a1c91e95c316764d1eab69346a47b049454d8681161a48f426380671445570e2e38a87004a00644eb8d25042a2b443c38b3ca9430494439909914830c5c568431ba9420c6c52055ab80ce28929a3d0a70cea4d1aa50cc99024a21c41bb83752dc612fc59294a1169a1e8cac7d051060e2bb2a50c12510e2032c1bd935989922c4a520c9731932032c0128019003e008c2649359146a2904ab68a4906f612fc5215359993213249ac94a0aadb1b6436654a181261334a5054cf94d20dec5314093803e0fa40498ab128762982a50c01f07d2024ca67943b2941533e0318a14a943018c5075359993213240e29359282328bc0318b1aa6b313240e29269060e4d629f5c37706e62c443368a80a6b32b840318a18a50b0d4ca50523d8196049454d8b1f0cea42361bd8b3a9f43032c85386831f2f2d341bd8b249e270dc41ba8f118f661232787cad101822c7a683cd07159a02ec50f4eb9923e2c1c582885915f539fe2348b0710c62c0263dca2d162e31e60338a9095372a6c5b0887b16892a6e4388873167d14be3d6971c87b314bc1ec486dae6221b44308b6c92e704f47d647d386ee0dc4a6746cd86ee0dc43d186750c0111a6234887b10ca2d22338c067151911b623696db167d11b643d887916b9032e09280cb1f5a11b41b88161211914be2978b4910c22d02297c87910ce2daa234cb6710ce2cfa233c31715ad032e63d80cb024a0ddc1b8846908ce182430286170f522694b78867900ca29f2233c46908da3eb463d812506ee0dcc57e86710fa62c142978afb08ce29f433689cb15fe2c0cb8c885f160e4cbc55786cd04422b2499b89e313562754374896119cd119e63d8afd18f63eb423687d3160a14c457b879b0a5e2bec23485050d9a2b240f8897316061944233497388d231ec3e98b051f5a11b42978afb0d9a2b240f880cb0f42207c3fa8adf06e200649578e7e8d9b31ec06581250f5a511440f8b030fde217c583467188d211b47d68c7b019604941b8837316021b3458296f10d6e3e64789867114fa07c4a228ac88ce331ec0928b0110de2bec065837107d219c426493eb15351b36297897315f511a663d80cb024a0dc423486cd160911a663c846d0a0a3eb463d80cb024a14bc2988afb15ee11a4580897390c621d45839073160511a663d8afd03ce009400c846912e62c0c82d935892e71e6c63d80cb024a217c58387ef1a4a207c57f87ad0c6e2b24233c467266d11a663d8afd0f36079c06581250c6611a4581885f160e119c3f79337103e1eb456444698c662bf43cd81e7004a00644e58669042a2bfc64785b70166177c4b9846898f311b47d68c7b019604941bb837118f214bc3d4881f15f618043f78b0710c6217c5808675160531e663d8b050fa7032c09283710d9b20247ab446d88da31ec366956d160919c634186710d0e2c0457f8af510de4a12236c46d0d9b0dc409280cb18f111b6ab6846d1f5a31ec09287d31d723c3c366837121191b363668b45038a1e72787c1e716d25bc41bb8373040608143368adb16a25be43c986370b6e5c7c2ef4eb981960dc47ab8aa704b63c8a72dc3510e12496a72cd6c115e1394e9d48a7099d31ec430447d3824a2da44308b6d0d9a2d1463d96f1003e0fa43e98ce906a21c2411293a9011a09da674c12518f65bc45b4886116da1b345a28371003e0fa46748e53037a023cb978a709ca70dc44908ded12eb025476347d3824a2da44308b6d0d9a2d1463d96f101961f4c51681c5124225d4674943b14e20d4c4c8c0f30ab2065a4bac37103da1c24b0e87571f421d4a490c01f07d20234047870927511f4e0308a908f3b4ee4548446d9f5a55b49c5846d288a11b409283710032008c1b98adb12421e7485c90c30ce21a1c5b08b59162e21ec5a284cd097e12cc516923d16522cdc05f83971ca51e76065861716a20dc400c80230f4a2ca44ba8a2d0f3a48f405f8e5b0ba21f4c72c497586ee0dc41b987d3099e)))) (q (q (ReplayFast.packedGroup 6 0x21ac0da829d15f607b40de96b083db06d414e8adf04fa04942ed886b15f61ed40cd8a5f066e19c40e28a1b05ba03ac18696c115921a3c46e905f043607b453e82e10ed7080c11f468f8d1e02cc9ff80612df51a3e16e81088ce306d4b58429d824a176c43583ef003e0fa40118973053a364c37096ef148e06ec533808d027641e45738ab700fe370c17b8de28cd30814302429d84460fbc01186690382071c09a829d14a919a609292690dc119665178061152518e6a178a288c33018454745db836a2c0c1118b6b068e04946c996ef21260d8454782e90adb0184515429d868e3f9a111c1b5024a006441482230dc20a7442a8b0315520d922a4ca8f00c228ac03284cb16290a76092822310521b840da8019160a2aa4092822310521b840da8b05216a04941118829092e36440da8b050a920b7c370829d087e176c1f783e90a7216d425894490ad90a762ed8b29036a2c142a482df024a088c41484971b22004437080cb2e1e0dec5a887b10b924ccc14e81c906c50a7600c802301be0a7463d45db9052049411186e1097a5c3c2608063145917261f883ef05820d04b43454984462da40da8b05024a20a424b8d9106ee0dcc56d82d30b9219b45ac85490c6619e43428b512e1e19644f189ab25165844560454984462da40928829092e36441bb83730b9219b45ac86e10a922ca425e970f0c8606d458282e715b61e4c169827b0bb6086c12345c98a922ca4111812510521b8425e85c91521176e3db84c109521f345168b3713c603b41cb89ab20be20b430c454984462b6c0928829092e364437085db0a9218e454886690cee1722334ca9116d20b4c3c986330f9a279448d8b510d1e07c426595f3145918e609282231052125c6c880cb0cf21a145a8837b2e1d15262ed8adb036a2c1409282231052125c6c886e10a9218e433445498bb62d6456d822316d2049441484971b221b841b88a910f0e19142a481e703d6181436c8aa68a932b6c16987930f9a279448d854927f119a60da8b05024a088c41486e105ce09040f38365033607040e48a711cae28b231cc3f107d20ac415e8639044a0d9c38e85af0eb118e61588025003e117c11945db84462da40928829092e364437080cb06ee0dc41b9866d0bb62a443308065214a2c5a2edc37706e619b45488adb004a00645a8821506f619440f88b170cd63c122e4c0652e1d15260da8b05018202fc5298a2d038a0d9224bc85d10ae2da2111c1250446125c25f85490b92032c26484cd162e28b41bd8b51214e31e22e4c12510ae088c24b84bf019613242668b1314523e5c85386708a932ca442b8b24892f125c42b8859167d125e5b088631689088e414812507de00641f480230446125c26784c90d02130c51684b7168a275c5948533166e158c56d80e30a8203b405f82d1138a39bc4c085812b09125e9a3822316a2032c58b837b15322ca434184c718f5088e9a38011092e20a4092885904462cec25f8801099a4d1c56984c9161e12fc00c8023144a038c2a4868300ce2a222a4c4bf1642289405f8b0f01960dcc2598b2f00ce2a841cb83b91cc1088e3f2812510b2125c17588290f6e032c1f7801907d2008c3ca8223099e132434084c3144612dc4eb8b1f0a662cb42b18ad101c6112c05f85c91ce639c42a4958d14ce594c5234223824a216424b85db0c9e18e458f84c70f4a288c1118067150d18e60088497105212fc40084cd097e12cc58e80190046038c1bb83732d022a0c341866d164618e41cb8e611a0e42d4521464f961a12fc58445db824a2164008849705d620a4065845b06f62c3432786330cd22c444008acb0bb612cc58545db824a2164065837b161a1dac2ed8939143920063de83f107de006401184cd0f4e44c44008341266652523b5c9b32516117c558464f81960dec3ca8125099a275c2598a1d15962c2c05f85db12ee202c23545db91c606ac0cd83648b9309ec2e985c90ed657ca24bc829036a032c0928b051d72215c25f8b0115ee0d569a384c915fa0c6e1bd8af4836b032c0928355036a20a442d8eb910da5b8c26484bf268e2c5c594837b16a106d61aa812506362db40da96f116d2125c5a885db0c6618dc69296f88bb70c6c5b68125036a0d545b482d9092e2d443c785db123e26ac4f187cc8bb70c6c5b68125036a176c1aa8b6905b2125c5a8864f2dee12c459b96f1087e1e3c3da93a9253229c4578833304fa03bc49281252de207b4b7d86850eb1193e5b480cb024a193c1bd8b290cb2278c4f789ab209e247c9d48a7125322bc449384a9166d249e3da80ef27ee04941bb8373043618c4b7c8221072e5c3424c853d28bd247eb7886e90e121c0cb8696f90442275224bc12506aa06d418d8b6d0bb62da416c891f092e5bec03296f683db5bc410f821d2df207b4b864497824a5bc41bb83730cda5be424b82211cb65c3224bcb69024a5bdcb78837706e619b4b7c8a9b092e249c59444978c861e443e689e31356413c25a8b37072e186424b86e91ca52a6e5b481252dee5bc41bb83730cda5be432187b5145a249c594829913de135c1b985532d1e4184538961b15e1249e33c837706e20dd43d7903d20a21b6472c491f836a04942ed83552de20dc41b98677214906d618d8125036a429c9a38a9115361334ace41b58636032c0928b51036a247c54d41b58636) (q (ReplayFast.packedGroup 6 0x1d243a788530d061a142ef8b1521df0dc41b98eff1dfa0ea477d45df8d06426431982d90f9227bc4a089eb134e0c5c33c868506ee0dcc33690ef04e62aac55d8ab915620b842db85df06f649145595129947206d43a187490e9e214c33c86830c660ddc1b9866d16b22da45a885b705b21e3c3e489eb13de269c4a085df011243bc1398ac0a1df5a9477f80991bb928e60da874310a619e4341863306ee0dcc336823b2716080c86190ef225228e45ac8b6915b64aa418089e304e62bc44d58ac124d24a2c5b64a398f2a0c5c56a8ad905b21f2413989e315560c1c4d5928b147144a60da8853160a2c0c57f8ac925520c344f1827315be26ac557926925162c1a877c01f07d2434e799808ea1872d4457e831715a506d60da80dd16093d2606e822316d93c2e1f48373074e11147d84a9f87e20ddc1b88f0b0f46081454f4aa788722cf254fc6e30c011afe1b883731e911af621b8cf88d731ae45538a9f15451ae635f86bd0d722d422d9c5b31fa1119e2338b00a1330ddc1b8878b0f2a1e343048b4e815b49a408c816501e602b283cca5d061a296a832ca151fbe289a826c6ef16b5403e0f386ad0c1140060308a249ff30c5c1838ac69fd729e418b8a7c9fcf3c447adc37106e633c4b834f4987a23c462d68fd09e170ddc1b897089d732a440308065145a132c58b424f89e6093a51ac1491469129615d84a4934b05444d24e7f86a2548a2e4c3470b9139ce2b78e7e9243222c4904e718d4a56fa737c2ed1fd539863c8846a9cbf100492c4e5986ea3d6a6b6c4011ad9395e32b929a987f0dbc61f4e53880244a249cc8651271364e20d9150867f216419f429985ba0a62237c5f708dd36461a390648b8308b42e04d4f844a4c52683c58d2b2d337e01b9510994301548264c998f42513a2a7c88f0a9d189e211862689db0d1c27640dd900603722dfc3c30b7d31ee037965098f30faca36400580020012602c257282d030e09f80c2955301b49074aa187fa47aa54dd56b237d2a66209955e952f3fcc8e6424f8efe093a53ac033267928d6810959493ab00d480749b187fa4d4a252c2b3094926962008c0492ff10048774977aad6465a49cc71f2c2d249ea499026924b1004ad944e78826139a48fc4011e910c9e016832691670dbc975486d83924002416c1c114e120061bb83731e151fee0328b168c3318645154797950e0184511478783e22d4a0f6c061099628aa06ec0dd03da0d92347c06100ca28722acc4c92b850c6e1958a8914f207cc53a42ab843a087c55d40dd836a032c09282ab01ba2bec4378b01268e215c57e8a1b06360dec57b87a521861a3a18dc1b50556049406e8afb10de2c0442b8a1b06360fbc57a84c30a6606cc40040dd855606d49cd81b5097e2bdc065837b15fa429c06e8a7c86ab12fc57b835501950aae0da831b1592088c58382ab20c25b122a9c06314350c8e0b88e76855706d40928b0310d62bec18d8ac905a609ec1118b070a7a154c2ac8af914be5b1407781b516061ed409296f104462c1c1bb83750ff6414494c961d0dd21c0cb8696f90676088445982ab136225fc9a089c515fa1ebc57b431b844606d4583812506ee0dd418d8b030f1a21ac57d83230f0e4144b584787836a07b418d8b030f1a04944358afb064628fcb788223160e032c1f7876f0f661ec49428af70a722bf452f851506f65bdc21f84b10b6a2be429e84cb01de49ac05e8a1a864706d458181252de2088c58385db15ee0c8cb7b84b115f21e1c3b787b1250a2bf452f80ef105a3494b7c84cb2e32286c16e8797053120b60da8b03024a5bc41118b070c661a14b7d82db0f9a1e5e4bc89e30a7a26ac48f88488f0f2c0cb7b84b115f21ed4b7882830f7e0ddc1ba913120a21f8c56f827d0f0e18cc4d286850cd62bf4b7d96f90b6e0b6c65091588f0f5bc421f96d0864706d42ed8af716060494b788223160e032c1bb8019074e0dec1918afd1a4a1ec4b3f96f903ce081c32196fb20ee2abc1a88709109e1654b4245db86e20dd406c852d1e210c8e0da80cb06f62bf43d8832321a6286a191c1252de219e403396fa863706d4065812506460c6c580886f15f612fc26684c915ee286c57a837b15fa429c347431b93ae032c9a386810f2e0c6c57e4323836a275c09294bd15f621bc580868115ea06d442b90990d1e286a0f6c1b5024a0fbc0cd81ed0646176c57d886f1602215c50d882d0a6e20044eb90990d021e1a416c1b5064607b409285db15f621bc580934715fa032c41689d70f2e1a0418dc31b15ed20b60da81ed064604942ed8afb10de2c0442b819b105a200242bd34715fa032c2638af706f6133c57a4801959204944378b01268e2bf406580190046286c4008af701c6143c1bd80bf15ea1a0425b8e7115f2174cb5548018f4a130c400482d836a0c8c0f681250bb62bec4378b0107de14cc26387a50986286c400d0c30f0f2bd4347c06714f9176e0da832303da176c0e28a1b099219c60318af48bb70c8c0da81ed097e2bdc06583ef147e14e428a84cd147e2bdc00c802306e6286c06f80bd1cbe13249d8432383da088c19182b7068e0d042e48af30f4e0c3456e433786e20dd43d2848c864707b4187c2eb06c10a7614e8a3506222a5a14ec323061e28f20f6c1250bb621ac11181b5053a2c1c57d81ed0b3241820f6c1250bb6) (ReplayFast.packedGroup 6 0x37442989c512fa26742c4819994822bea096c277096a0fa409682e707de03744468d290ad220bc3a3835b003e023413c874d113e0ddc1b9866d00220dc49e681990eee19a454e41998eca0374173819b085a214c289833f071206643f28b6a905f0dd41b9882e9a5304b41738b0b8032594c03a4a6586ea0dcc07e84a693930fbc011813b2ca604e2417c4a70f1b0b0c123477796622ce45968b35156a2cbc53286f50c6e151c7eb476586ee0dc43c5878d0f2a18045a7438981ba214c19f819916ae2dac5a08abf0b120e2432945138a2628bc2a08a228a271d9406e88530c86278c4f690bb133e144c59e8b49156e1f94329451381ba214c2a085430b1629cc289965314a91d965b5854116810cfe5138a2f14460cfc515419981da0664321c2dd0f9506664f189ed2176413c4cf84950b121d9459e8b490ca62ada096c19b01ba12d43a3842d06ee0dcc336801106ea007c0e9812d114e43bc3df8353139206643bb853d25e220e40bd82790f121e2c8c080dd10a6190c0768b0b105e1f2c4f689ef133e25042c48afb2d4a2ada3bbc4b501ba1d1c0cd812d114e074c87781990e9a09dc1bb83730cda0dc490e93190ede180472d864316161ddc3c68795169d2c2e16e82d716051dde0cd864301da074c87789c901ba214c3bb87cb105f2d5c5818aef157e09f411090428eef03b40e990ef03360dc400c837513da22ec08480b309aa43ec246464394360c1c50c434b8f321e3456c419981ba214c5108b3515f20b5c3c687cb13de2504b528e5b156904b625a80dd04ee00441f883ef06ee0dd43de88872132074c0ea834b025a460417783e908860fbc25b82470ac60b0c0cc44b584ee0dcc1b883d10969066600f83e90eee0664112808e896b190c41782772dfa2bd441484b505c25c4251ec1b900e920be13b864310520b9c25a471d80325a8c03a44b586ee0dcc33683f107d2090c12382250e3a40c43aa433f8f1a0374429837706e20cfc4fe89e70f8e4f3c31b8a17144a081c3d88606867f1f9406e8853067e283c3298a15096a486c3748a210a8220ba329c6f52685190e06e827706e20dcc321888d1615190e51e80dd04ee0dcc11a83711a52066c329888711165b4432181b72e25190e1258b0315ea190cb364653833608d41b88373160e194c0db966d169222745b5864307a22c6a694ca3d04ee34a477250998fa2569a772c37106e62c2eb688b0a9a5309dc1b8837307a2427406e888710a609dc11a837100320dcc67893eb15ea2ac458a807706624654b4c9196947b09dc00f83e9011e089451e8e7f06e20dcc585ccf1163528f613b96d0947328e40d881b315f528e650d81b7144509de13b8a3d14721a14173834106be03741b8801906ea01d481b90fb02aa070c99a876f091a3b9251ec277147219e4341863306ee0dcc3368b5916d22d4458588530e8622345b6903b13c626ac9458ac1044a54b251cc27706ee0dcc3368a390e865c1251cc68504ee0b9c51c86790d0618cc1bb83730cda00445858853114222346948a3d16b22da45a88af1168a40ec4f189ab21764a2ca26944b15821504538921b166d28f631986850d0619e413b82e714724e2c58588a1111a34a44299099033644c45708ae915de2b9c21a903b0ed2278c28990bb147a0cfcb298a5ca2631edc1ad837706e619b4173801f07d20c347d696530386023413c903727fe41e45558ad915aa285c110878d2795426613b88a10e924e2c34282e71472007c1f4835f068a0d0ca8e8261040641e4898830d15962aac84c8ad0a2632b845738aad213310d41044d2996da2dac58d8af316a62d2421a8d291e67466400f83e9068a0d0ca8e8a7304122b0a694c85303361da4289850f061a2954595944115b92c2e13b80dd0446424c5b64a398e9e400c06e822316da43041a39427109d09de00c827700ed22fe799827284ef06d43a1801f07d209dc2efc08f2a3a496a25ac2252c3109de2ef9131147206d43a187490e9e214c33c86830d0a18cc11a837104ee4fac58b8b15161e1ee484c82d90b6e1f244f189ef128212d40db81a503622c345308a1d1116130489490ef019e2c2404c8b0b0fca112c69488bea2533d3c2eb8f70896b0b648cb96a5065a09e45584277836a1d3c1b8837304ee3d341db8f5c84ef177c8988a39036a1d0c3a4874f10a61a0c319837706e619b41b8912904ee2d645ab909905b21f244f78941096a09cc55d44b596ae0b645ac81b510a601fcb528a6b063a0c5c0d890ef2daa2b549378a2684ef0dc40da874f22520e5c0da88530cf21a0c31982770662456403f90ef14de12d48cbc2d906b224fc4f387c90f1a1e3c5a844b5836e06940d88a67096a283a8acc33110a62cd459b8b2f0f1a0b643e489e313de26ac4a0928b06b22ce40db888b165909de0da874322b22cdc55a822504ee0d241838ae4a2b328e40da874310a61a0c31990ef12c209e455f8ac114b21e3416c8333034a05cc3e45131947206d43a187490e9e19e4341868506ee0dcc3368afd15fe2bd47cd915122622abc112896104ed45461b883731e9a175c7b2513186e20e5c57c90ef14be01fc894cded075237c2877c1b506ea0dcc8774f9b86e20dcc0448f9b1e9943be07e84a70b2e54aa2efca39036a1d243a786852252177c8778af4a2530dc40448efa8bbf44a451c81b50e86))) (q (ReplayFast.packedGroup 6 0x1fc6fd42678fca1bd432989ff122e099c576830d15ad099e17389c90752099c74b82f715dd19a655e8ac3157e2aec55586eb266218f44fb92a88c870b9c2d8835e87530fa4377863d1f1637ec33f807f088a3dcc21b809914c2070476a423b8cfa2a7a111c223068e06d411d856f108220fc1a6802307de0d4c09d83e9003e023c096864307522abc560830715590ea61b989a1053a008c1f7813b06e20dac96b83f70cd201fc6fa8dfb1bc637bc6e1806f0d3a0ea427492e90dde2d6457f830715d519a65388a5f060e2972321c3e9003e023c78882779d1a3dcc6f88f6d02e212d452c423b8f7e088c15b837706ea0d1c0da883b0f1204b49cb42238f7e04b41f8837707d20dcc11180dd04ee223c4448fd104761ba438b8837107a08a431686330ce6199cb9285130c860374429837706ea084439c8f710f12274435b878b13ce1f1c5a7464384520ddc1b9862d0ce6144c7e883e9003e023c55e8b130c8601fc5368a6500fe29b4114837706e618b433982111cde1362321c37106e6382c1d68e008a27144c59f84351625144e21b8439161908ee096822301ba09dc447823b0c86144c55e8439156d144e096829d1fa20fa400f808f0032144c59f85150cd2026403f826514da508c7604669803237d42b885791be643ec6e74643825a3f44321423b825a088c06e8277111e3f443df883904762af455b84390c870b9c1b8801906e63d747a7835f075a01d487d903702aa3dac722858bad6a3a3211dc29d025a3f4417383e9003e023c2898515047601fc5858a6c847704b459f82e71fa22d542c5843516260fa400f808f07e20fbc1bb837100320dd41b982111bde37b43088df70cfe1b7c5a68df90bae377411d87d500ea594c388458b87d2007c04784b48a2b3dcc6fd8019013201fc76a942314d9144e1f4801f011e00642898b3d0dde3dcc6fd809900fe3b54a118a668a2710e4288cf73096b12d46f8429d86ee0dccb674277825a09dc11180dd1e220a741f4801f011e026c04a8df0896b0994793429d87d2007c047829d1b9d0d9e11483378ce618b213bc22301ba16c409683e9003e023c11180dd0b6609dc1f88373115a200438b8337067f025c6f74337825a0374456880106ce0fc419f8a9f0dbe0cda1b3caa716a90cde19b86112e163e3c3979546866f00641b98f8921f640dca97925f066e2c942878b3e867f0dc400c8687270a01dc81b83a927fe0c76565831715e909de06e83f107d20dcc7ae8df104ee22b440087171ee63c9c1328abd157618447b7867d28162ae435b8f7084ef16c406e422387d2007c047812d16c22b0411181b504ee0c742d981b515822d841f883e90b6222b4400871716b21bbc7b9431d887216c45a24277960a06d4096943b14e209dc6e78f11053b025c7654277836206dc51689911689088e560812d16c20fa400f808f05ce088c4478fd1168a10e46f8807f14e20d7c00c942284470b9c560812d16c20fa41f8812506ce088c5b48801214e1c5c5ac86df109e5aa437796411ee5088e0928b610f8a5bbc4b996d8825b0fbc00f83e904ee04b414e831d166e088c19f8b69096a28b41768d4f09961314aa7808f15824b145a28b290a2606d41b381bf038629c42b28a530a8601fc2888e168a27214c4468b0505b20cc40db8173275512d6096831d166e088c19f8b6906ee0dcc3368b5901da12d40da8b0510a6144c560870901da144cb7f8ac08a2706c416e87b904425a94821893f0ec2279c32144b5a126088a19fc887212606d2111c12d063a2cdc14e827700220ddc1ba8b6d0446214c19f8b05066a12d45b487bd0992130c26787d1168a2ca451687890a8203b43f189c5140220ca25acb6d04460dc41b987c5214a229a19fc12d16da088c18e8b37053a0ddc1b9866d16b209dc17388a1113e2d145b4833f145a4b1438e433f8a82088c429837106e606cc07682dd07a2091c216821b044a1624560899b0dea1d9a18ec12d053a12dc5b484ab16521e442588b45097228b40d9827706e6090c0f3831d15b602fc64a838901d6214c370968f14e10c7613b82430032080c03b429d825a2c5c1b9827706e20fa414e844319e10a760968b1706e609dc1b88cf106ee0dcc33685ad0b5e165411181b519f611d45b6412d81ba12d42d6812c835f0acc3c6412d835e04b413b829d14720b9c962835e853b04b425a80dd0e8e1d3413b837106e63b447648ed31daa56ec76341af825a12d41f4844301ba1d34216885304ee0bb42678d4f0eca4b14121903903ce1314161811901660a740d781b7063a0e245a0431d835a06dc5688cef148d06be06e88530a260e2419f80d519de2bec0d78a3e853b0bb481c82c3023202cc12181e7258a0374429831d053a0cfc1c485138e3a2c0a14ec2ed20720b0c08c824301ba0ddc1ba80d519de0a5410188a720a20a721c4c2d327664f3a19fc71d15910c7606e8853063a33bc0cc82d90f9627bc4a083172d4a2aaa0ccc31715b104b625a83e9088603743a3874d085a09dc09682ed099e1d9496284b9098a044c38e88a70336006451e8198863b0cfc18e8a50867f037442982d90f9627b44f7899f12825a9406e8853156e2acc51b85150b1506661f783e90aca4874428876f053641e40cc8af9062e2b3a0ccc0dd10a603bc0cc85430b120cfc4ce8b2715ee279c16c87ca867f) (q (ReplayFast.packedGroup 6 0x19a431985ed040601943b3876b069651d44f589d313da049416d854903ce0ddc1b8836b06e63f4445688a3068e1c7450b8a29140e287451181e903de199421c8a271e9e1cec67c8f5d00b61ab435786bb202e1ba437686ef0c123dd404489450f5e21446f888cb12a222bc4958a1f0a7a4dfca7f844d023e1fa428584ee8ed717b40328767024a2c5c0308a2d099622b445183470e391d9e42996f12dde03747a4834710da4ee22a4c12d0bda19a4101876b0ece25cc4298549115a228c1a3871d0f3a04b4186926927e51dae3198a7915ae2b6c56c8065277e2b2c4f58665120a2b5410f95b48a93152431992a913d62794482891b27f202cc75c83170ed61d845199161142202fc0318a83097a2a023b5c63300c20194ada821f0ed628743328a268ed7009400c801f0046132c601916115e91d9e2f6812d024a03740da8f492dde2a441a38061145a072489547659df639f478089e11c6919a609686690bda26dc0128019042a3c1418d83f10dbe09823b0cfeb15211c3e55f8b03287629ba35cd4e315162d5432b8b568d0f04b433fc6bf0d1e3f9a334c5ed003201d433f86350ede19a233fc125036a42d4b77466986e20fa41b986bf088a33c458b8acb062e0c3457a8ae106820bea31ac37706e218d22f6c37706e2080c3d185ed0c6b181c81886008bdb080c3d187bd06ee0dd410887890fb217b40da446784460a9e1338061145a1adc514426795221adc5464223a0022a22101c12d004a006410a83f10dbe5b220ccc3f10032007c1f4802306e657a4af18712825b04b4111822504ce066410184670c6a0d0c9c58205003e0a9c35b8ad706420c34527866915d90a9e00f8ad306420c341538ae90cd332343054337a15e0cda31ac12d04ce119c0cc801900ee081431a4643803e0fa445f446783321ab4b6442038332088c112812d05c21dac10142a7804a006400f802314921adc527423b86ee0dc4674420387e20ddc35c82070f625a0a0ccc267025a0fc40cc86df0476080c153822301ba22941a886e30dc20dd492d883708cd0a9e1418285054d17761bb837505065702233d0ad232906660cc96c8854f3fe4b63420383323fd41114199833208149c54199825a099c33f864307e21b7c0f385dd044608941f486872716080c0cc8801212a19a4137419981ba0ddc1b988a51fc2119c15381988dc31ef43df88a48d0f0dc49c5820304e6125c233467f87e204b436f85dd044642a4334c3712cc5190e11186430ca70d0c38e464384ce037432187d907d2007c2ee83f1025a1b7c6d182230c861ef464e808d044a09bc92482728c8717741f8812d0dbe368c13380dd0446089400f88a50f7e0d4464e860a8bbb099c06e812d1e210666861879501ba214c0cc8aff16062b242ee93b71a0506665cd81990f2a037442987c9062e27ac56a89a70bb918d635c820308ce1adc86145b7854e2d7419bc2a716aa18dc5a642a7ad1618d431e8b4e84cf099c0968b61044608941f8837107d20dcc32182a70e260cdc2db42a78c860dc40968b6106e60a9c2dbcb17086e0ea67ae83ad1e9d0a9e1b9837704463f845ac864306e2084409683e907e2099c68d86e916c2194c319867f0d0e1b7c5a88b690f1e16dc42982a7160a223c5a284391ee244a467c86b91dfe0b4c1d442a785b24c344f189ab26820a9c83f81b1034a28b464e8a708b6f0d4409296ef096216da329c37306ee088c7f08b5906a2190c108812d07d20fc41338d1b16c2089432981b524c20b9c86e826e8ca70dc410886e906ee0dd442988370f121e2c3e88b690c7a1f1c7aa8f6f13d610e44e98b450e6e16c435696748c87084409683e907e2099c68d8223044a3f442228337212a12c478885b6866f0ddc1b983368b6f089400f8023036a498417381c90382238224bc08917f23d5a133c22306ee0dcc7ef8b59025a2d8413386eb2dfe2db2133c22306ee0dcc7ef8b59025a2d841f4826704762da431e8f8b0cfe111458b84371ee50ea61018ada84cf088c1bb83731fbe2d640968b6116a218d41f886df044a0dc47b38f591f1e3e2c35c85d72a5a3c24578820315b60eb458b868716d2099c8928b6c84cf125c19c87ed0e1e4aa2111c12d07e20fa41118719053a3d24429826704760ea45b08ac116b22d445b686f10c6a595c7c584370d0e2c5a1d4c3f1025a099c11d86df07d2088c38c829d0cd204b411183e907e21c6414e826704761b7c7a4885306e21f9437083a916aa2d3411086f50ca616dc7ac8f8f13fa173cb0443a9825a0fa41f882230e320a74133823b0dbe1b847a486f11f1e1adc1d48f111ee50ea621b952f0d0e2c3a133c2231e9204b41f483f10e320a7400f808f114a228c13386df0752190c334cb6716b62b0c5a986ef0cd1190e42983e9003e023c32186e1957a2aec55c86eb0cd1190e3f2864316aa2d2c37886698d6e3e3a321c2210dea194c4fe89af0c862d749a08b4c8c87194c4fe89af0dea51e46fd8b4f00fe18f45348e990382026476a43a99e92214c1f483f10e322d845608b5916a22db437586352cae37ec04c807f105a3b52133c12d07d20fc41118719053a007c04788a304ce2d845608b5907522da2133c223025a228c42983e907e21c6414e801f011e190c15b832d0b920d041a287b10cd2099c5b38b5b07522daa133c29d04ce2d5453586f10cfb) (ReplayFast.packedGroup 6 0x18ec7c485d71ea9067e02d805f03ce06e45a883710032007c1f484ef2252175c9c28061013602340cf8a2c83730dc40dc41e980be079c02d812d06e203740da8f4915220d1cb058adb03e22d440dcd4130ff5017e02d812d00be03747a48a91037218cc6928b590c7619145a8934716d106e6096805f01ba2a4402d81b91e9206d402d812d03d21d141e793b508e907a60da8f49068e1efc06e8a910022009400f87531a4a01843848233145a4be46b141b99e9203743ad80650eae2c5c38486770d022b045a88b690f1e41da02fc05b025a0dc402f8a910562091427782a70e8606e45408f9b101a09cc53b81e9150e10d428841e98b62168c0688f6a8373016c1b8805f056204b412282a70e8613bc42986770d0206e45448a8f011240ec4f7894103d2228444584cb14fa2a4c50881b105b20c7619a835883d304b41d38a9107de2a1c18e85331506143c0f48f6a863b04b454483a71522131450881b303d220343b4424594122a44429837706e20dac1b9842d0e9e1d1c7c48f631eaa3e2c1ff83ad005e103c34b8a81087e2a1c122845b098a130c81e92a31422088c547894503661da4284892a8563016c09683e90c663d6c3a382b10b5a110a158c37306ee18cc3148a8b1eb60dc421f8245098640f4547863715110916543837306ee18a45458a9107de14cca9e8a8280bf016c1bb837300be18cc05687470c520ac421f82450d9a133c261831d00c2289a18ec3ef0a6618cc1b9863b24be2c845a8850f167509161b983770c6618a41f78371048a18ec3228b69169e2d0481e8b270a6654f2122c63306ee0dc45ab8b59167a0b6c3288245169627943e9903d12362b5459193f92be60c8418b80b3144e292c8b08afe85630dcc1bb86330e8e18a41f48443113a5c54588865b16ad02b6319805b06ee0dc400c837309de01941e88b170556173c58780772ada1f4c300971515961dbc588830d0c5a2b8415e82fa80bf016c1b880ad09de0a9c3a1805f00ca0aac04482b100ca07a2158cf7304e612d455842ab86e2006400f83e91e9e4e14347809b011a067e51e8ec680bf02b41b884ef054e067c10f805b0e860e9c33b86810372022400c807704aa016c38f805f03d23dcc34b91ab04e612d42ea93c3157d07a600c8075012e026c6fd8dcf0d2e43ec81b81551bc637cc6d78dc300de0f4a0dcc12d06e2009400c801f07d23d3c9c28efb0136023410a8ec700ea16c487d903725e206e47898a6509a9067e0cf81e8854f3d547b780890407025c6fb41e990a6016c1bb83730e861f640f486310436019458b9589162907a60328b10833f214c02d837106e60f4433587430fb22d645ab9589043607a2056c85300b61c7c1bb837106e61d3c3a38f891ec63d543148f8b0d2e0eb403080ad16b2289c5889149043a133cac48b56815b016c3a780610e8e214c1f4821f015a228444f8443033e2da416d8202815b16b410f805b0e9e01843a3885307d2110c056819f160a2da416a820398ba1f3a0cfc21f07de0dccac48a2b1682553c262925f0a1e2c9a056c853110e133c5178a391206286a02dc19f036a04b4056805b115a1f6433f405b815a0d2c0cf81b500b604b41b8801906e601dc15388a505ca1f6426492b9040633c40cc8b13055654bc27742a78696067c0da85b108ce477c02d801900ee165c2d180ad0dc204b41f88371003e0fa47f482a709de1b7c10185dd05660ac415788370326190c046827727e6025c04d8dc0854f1ab418e82ab01a220341538b5088cf016c00c834b00ee02b40968371098e13bc18e8466898f0fc436f825f2485034604d8ecc815b0d2c0cf81b500b60fbc00c82e3098e13342d885a3114a01d406880ac898f06d41f7837106e622b43ec84cf098e33c42898b0d24e22c5c584850f1ed513be7ab8f710112113604b8df88697067c78881b4863b082c11d429b95ee06b452141ed943e06c457b419f825a016c0f682df053616cc0cf8a8d06b61c74323429ba1223d220f6c05b05be0a0c096837706e60d941af82bf057a172483680d50f621e9c318868b0d0d067e02d938b033e3d241a3960a833f0d6c02d82df257204b402d819f05be080c00c80750e3a40dc0e38297191e0a6c0f681e7136e1e2c17e843905550bf65a09077156d0aae2338f7084cf4e147a7419f803201d40cf807684070fc436f92b90dc5067e02d82df06865a8c22f819f0d0d07b61f886df025a2a24543826708723dc20cfc05b05be4ae41a1835f025a006400f8075206e594c64795750c15016e2a481e7040619a431985ed025a016c5488a8d14f22a3c1a5886905a61f244f589ed13a622ec0f68321061a0a345198a7b06825a8c50882ab033e323452b42ab86ee0dc47c68a8505561cec35686091eea1ebc17e8a832656295a155c43708722a042588a8683db04b43b0805b8bda019402d8b69162a037415581ed11590aae2f6805b00ca2c545b480dd055607b445142ab8bda016c1a380610e3a28aa02dc06100b507a632182aa80b707a402d86690c6617b403287670ed60d2ca3a89e32176049418e888f09962c4c58d90d50ca62ac218ec4cb063907a602d86690c6617b410180650ece1dac1a5947513d6274c0928a17143a19940f4888f062e286a0f4ca2714520fc41b883e9145e1c4c3758f590e721cdc21680970d5a047e0448dfa80b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7045a08b6b10c6016c11a843903d21f041bb83750c6619945a782050f121eb49e8824595b207c477f420586ee0dcc3f187f51d322bbc55f83391ca107a65b5871f07e20fa43898b570dd63dca0e0c12d0422016c44a87a1024a5c740e0886303d22c6c2678061145d07a6032812c83831c7c10887a12e3a225464c81c10f7a0ddc1ba87890fea1f8c5a48b3d15ce1bac13e81e90cf6019458641e9967a326411a868d167612dc3cd957108962cb20e0c0cb024a116c1b990670cde570c431908d161904b60968853038207a4102906d224d081642982050f8a016c276801900ee34dc893825f12c10906b728abc847708a48268b6684531bc437a8b54840b0a7402d84ed05ce006400f83e908be0d841b2808f068a081482d896121f65af4411420596ba2d5c5b58abf14de1bac33e41e983820ddc1b9866d025a214cb82805b025a070442981e90cf21b5c3a941e9825a0704114845b0022016cb8e89cb05ce214c1f7802500320dd41f4802306e60d840f482bf068a081410b80d520ea037c85a85692c190816102805a8453016c4e58853004a00643d487ad212607a410b82058db634da0f4c85305ce423a0e0c12d00b60ddc1ba81c115261efc3f784ed03d208a40088703040a1e2454589ab0f521e843d689e315122a3c53c8637266d08a6543834710a62a3443a830f151d081637487ef0f7e0ddc1ba8011265e1c0c3c48a7715161ea43d0822115124d0454741e980b607045498347025a214c991859500b607045498fed14ae402c54280ef068e04b442993230a7a07a47ad8633099613245088a8f05ba25e20f4c05b03822a4c1a3812d10a64c8c3f780cb15020dec2c6907d15110706096805b03d22a1c0e08a8d10ba2a3c2668a110992018c54041c180b604b40f48a8710a607047ad80cb00b60dc421f8a8106f616847628a88838304b4429805b03d22a1c0da8a8f08b60064011863306ca066c0e481c1038e284406f8a5714660b7405e80eb210e41ec53c41b581964d1c26481b5151107a642980cb10be218c5478a8d268e32645448681036b0dec54040dd81ba151c52b412d80b6049444d812d036a2a1c44a8a8f0c665aec4f589d311322a3421c888515263f440f48a8b0dd61ce20f4c12511322a3444d8a8708722214549837706e607a47ef8a770de23dca0f4c12511362a1c44a8a8f2d7627ac4e98899151a10e40dfc6e90e7106d602d81251132226c44a888507e20fa417381b504520a74339906d0e320d7c00f83e904de023497881bf14ca13620dac12505ce18cc02d889911362254442845b07e20fbc00c83e90e2606d40cd835b03d209e403a80770e3a594c9ec94e10ad2081411f8261058a0ae49d0420588b618cc1ba837303ce081426a84a701d208ec56c8c95145508eeb5d89e3135608ec5698ad528f22aaa11dc2d3192a28545178a270de251620f4c3e9003e023497881bf14ca4c9a0dac05b024a22141f483f111321c4c0f481b484674e8413041e9803e0fa42ef41b580b6049444283e907e2226438982e70c66226c44a845b07de00641ba837300ea01dcb29969b23324f649ad8569057e0d040f38205094e272426a9161016606d40cf8b6716ba2bb468c8b32836b2cec5a08ad10f1e0e220cfc05b110a0fbc1f4889b0ad222647e8843904ed04b602d81251132226c44a8885025a0d741ad8fe706e60ddc0cc86291fa204941b883e9033e16dc0da96d303d22d9c5ae8b55169a5aec4f189ab25162af413c822521ba02246cb41e99ede54bc7c441b580b61ab40da939f274106d616290310481067e0cf805a825b0dcc1bb805b113222140cc8629112a04b42db819f8f5218d2096c05b1132226c7e8801f07d259b4a8e835f05ce3f9a06ec53d0a82299454240ad80ca2bd202fc37106e60f44b81405b80b604b41f783e900be02b43a6874101ba06d47a48475152201940308b17145a10fc17484b9218206fc2b240ad80be016c096837106e602b40cf81e901ba06d47a48b17068e0f4433586770d0218cc5ac8b5116d2087cb05878f15b607c49e141e9825a016c02f819f015a0ddc1b883730e921cfc1e88629162207a4111cf6f1eba18447b941e98d1e0dcc1bb86291622007c1f4809b012e07a40468223003228f4768422386e60ddc3148b110c765c5458787a30c6907a66fb8def0c2237ea0cfca911eb61d2406e40ad86e20dcc67880650e920374548405f80b604b41b8837300be079c0f480ad056209140cf8a8928262a047cd8267075a07be6f780971eb9067e1b8812d00b607a405682b1048a13bc5048a9100be1c7c1b58019003e454489486b10bae10149c2809b07623b1c87d92f11ea2455c7a940ad80be016c38f837106d6006400f819f046613bc03280ad22a244a435885d7080a4e1404d8ec721f64bc40808f511ea63a240369156815b0dc411980ad054e0194277819f03d2214c02f81e700b61c7c09682232826185c11d866115960aac5888b1503d64aa40f7821f2356278c2dc86972625088e1b8806507de2c3c11184cb2a9e131459d8b210a1e3022119c1e900be079c02d871f06ee0dc400c83730e9e1d1c302862904662d2c1a58035046e3e247c5806527a65ae21a5c3712e163d52119c1b92ce63d5a0dcc5d30bae3e220cfc1e900be079c02d837706e20dcc0dc8b51033e1d3c3a3862916b2) (ReplayFast.packedGroup 6 0x274430c819914f60374a2641998872218c1bb83730cae1ce437486eb0de23b2c0d9906482bf279c30c93cf28e229e2096c56f01d6016c06a812d06ca214c44c88951fa22c94593843903320d140af919913fa2a0c4f39470833320a42b783ef07d206620ddc56f01d6035402d83ef07d2421c0858acd025a20a41b28853113222547e88b25164e10e49e789e32176057c0ccca630ad2069c2a38ee682bf4dcc571944d0a7a15045328b1c825b03ac02d80d5165622141b240eb80b6035400c81c7038606ec03b903721f605540858b1f143e04b459580eb110a4202096ca63163e0fbc1b883e9105215a42a3812d113244740318b2508723e7c7df8ea92d6a399a096c1252102218c592410b8f5603a2075c0d500b603ac14194410f5a5c7459540eb80b606ec0e1819b01aa042c4298885112a2b740758d3116d5042e02d80d502162b340968adc8217016c06a810b164a2d9c096c7ef2045042e09281c70376070c0cd805b01aa0fbc1f4843910ea042c47180eb0fde0d1c99190230aca287c59384b700c62c22075cb2b14e628bc3d580e901d60b44834410b819606ec0e1819b01aa016c4c089a302162cac5b58a73145e12b426180eb16722c6c2a183ad0931042e3f783472646408c29e8b270b0a1e84282882081d30dc41ba85310919039e0308a8281ab016c012812d046a035407487ad210e519416f8fad29be042c0af86471132420441186d701cd042e7d680e90506016c3d6971d05be5194843810b01aa0fbc00c83e900ee40a48ef825f06ca594c67a88990ad229b45768b3f16ce069c73d40e9803201d406a812d00b607240e088531132221444a819915ae2d9c5ae827b059e02fc3db953b145227bc17481c32d362af410e833d125e03a408c41c186ca070402d801900ee43ec84041c181aa04b432382e903861c6c1b183470381072602d80d5025a116c00c80230166038c0e1819906c90706b2381c083330ddc1b888531132225456b8b5d0f3e0e240f3819903e207a45a641c1868e0d0c15e83e9003e023408580d506ee0dcc55e8a6d20da2d9c59f8fd1034e18c41148ef10411042e0858fac833308d40128019041e0ddc1b8831b0f52182436b8ad703d62a8a06ac12d0382035426684c90d1d042e02d889b21690356096810b00c228ac096805b0382226c0cc8633042209dc08580d515b21c7c167886d06ee0dcc15e832d068641b41a28347157e18c4537821d047601fc480823881ab042c096805b0382116c0e482bf01aa15b20e4d087113600640119333203a072406f410b80b604b40e0889b042206643198277024a1c7c22d82db0f222174151827d0f5a421ca3282df2e3a3ea49e182410436087c1a18f39266640743e0810a84fb226c56e834726463fb4805853d04f90a8e02d81c11136049442e812d0422066431982770e3e0aac3d48633113608d4151834709da4c8c80585910a7a1e4499b8fa92786278c55a82a9209e2712151c2a302490aae44d812510ba084413b871f2e3a0a8e99b8fa913ca090448d83432be621b451742779136049438f837706e2079ca32828f04ee1ea4304971d0dba0a8c0f596e6851f079c1bb837115b207c40f58b4f154a07a63d495d2833304b402d81c111360844092871f046a3264122819903ce51940f487a904ee2b640f88b4e84ef079ca32889b024a1c7c16d885d04ee0d1c9918fed201614f413e81f114d24e74597427d94b64e7456742778f0e0a8a0f4c1e70e3e0ddc1b8971d0c0e0a8c0f8830916a5066602d812d046a1c7c0e0889b04223264122812503d20662122c37706ea1ae44db87c104f21ea482b41998e3e016c44d8c990422049478293d12e3a2dac0cc82791e721bac7c541e98e3e08d432b87911e0a4f44b8e827929663ce20e0c12d0e3e016c10881c103d2195c3c8824504ee049460789eb120a09f413c828f2b6a019410f82a78d7e2c42147c05b025a0dc410881c103d2091413e827706ee079ca329467024a1c7c03286bf161e07c4565427d825a07a43c8805b06e208440e0824504ee303c4f589d30cae0ddc13e84390e761ab414781e7120e0dc40e0805b0e3e04b40f486571fa2084412282770f22303c4f589d304fa10e439d86ad046a0a3c0f390a3074e519416d8cf90d2e1ba4401832b04aa3dfc5fc428f8cae1e4416d843919f21ba460789eb120a278c827871f046a0ddc1b995b500c2086c154821f0c6225dc5ad8a27270612e4598427d825a07a43c8805b06e208440e0824504ee303c4f589d3120a278c85d82db0cae08d41bb8b4904fa0a3c15382ab167a087c3758239201e1cda155c71f06ee0dd41b987c1184e3f7c3c48513156e1f8c74c42a78e3e0fc41f486e90e261ce43328512851f1c7c1bb837506e64bcc34587890fc61fd4b388ae7156e0ce4a378fde84fb04b40f4879100b608440e0824504ee303c4f2891b13d6241416d845b0f521eb459d8ad103e257cc1478e5714463c3c55b8a4706865a8a13bc85d10ea2d22122c7910cae08d444284ed2e3a04943d487ad27a221d459d8ad103e23c142c882fc83d30704096871f1fa2084411a805b168210e40f4971d0f521eb49e88245169d07a60e08b41087204b438f8fd1042208d402d837706ea2dac43181e90f8209e43198277040a4054349427986ee0dcc0cc862884ef04b438f8fd10422)) (q (ReplayFast.packedGroup 6 0x4b3c9b18d4a82e705cc073c0e7271905ce07380d51472016c0258811102e0fbc1bb83750f124cec0cc40e78096016c00c80d98a6201d2069c05b0096204440b837706ea0a0c3c482b5268a034c23f938c81a70fbca6f908a8097016c00c807500ee012c14187ad29be4f64b8e86590096016c00c807700ea537c9ec879700b6006403b807500961eb40dd812501a605cc141971d19ea03a4a6f80d514724f6406c81c3037e039a0e1ca1914220b541ac893d2176512ca268a0f0a7a15045328a20837f016c00c8075009606ec06994df01aa28e416b81eb275601840dd812500b6012c00c807727b22a3c8d387d91fcd034e02d804b003201d4a6f80d500ee4f640e3404b80b6006403b80d501a6070c58387bf043e012c36d81e9024a08449d0404b837e14f406a80d300b6006403b807503862c1c10f8b030fde06843df8ac915f6208cb56882510a6220457b8775279e3f4458089e313d627b421c89ab209e274c4cf85890b0628e40d3850d0a0e297c2b08af908962714249804b09a22c0457e8b030c921cec52f8a0b06e2007c1f483a70e72103c459895307361834a3c8aaf193a597a0dfc0d501a6006403b805b00ea070c58387ef03422bf410f8b030452208c4408b010c922bec21c96ad15ee214c56482ab13c627ac82789d3037e08e2114c0d501a62b2402d801900ee070c583821f16060b4c3f781a115fa2bec35686db160210e40f481250c924c3411489eb056e274c42886e90e69087e3f787a12431070e06a80d3003201dc02d8829043e1b6c0e18125056222aa10fc0d501a6087c56f8ac915f6016c4118853033e27f44f382a90563016c00c8077234e3f4406a87d900bd0aae02d882310a6035441287a105534f3c581419f8fda0ce4414944b1066067c52f421f81aa2bec02d801900ea007c1f487f526e648cc0468a5f155e069c03f8dcf02aa0bfa069c05b003201dc03a80d315a20b340dd821f234e2d043c987cb13de25041808ae726e648cc5338ab7034a5a9210fc2cb037604940b9805b01aa1fd410f91368377016c00c807710a6420406ec21101b9034e02d801900ee034c429886710f221ec8408b672b222d72069c1b700b6006403a812502e6034c3f78881104a06ec166821f0602016c00c807700ea04940b987ef104a1e2c0d096ad110221fc0db8aef15da2b8c57484392756192483f89ed19f20cc44cf86e9155a162429e921e843f016c44080d5069a22a20ddc05b043e0ccc1978a5b26e62b1a069c05b01a60aac3b787e30fea03a41548b9b05460b3c4f190bb03760c0456e8833289614f42a08a5b14ca2b3a0ddcaf3106614f42a3854103762972154c2b100b6034c15587f501d21f8c0db801900ee469c16882cd00b6006403b91a701d206dc1bb837306b20c0449e8aed15e642ec154883085a3285ca2882408563016c06982ab0fea03a43f181b7003201dc16891a70562285c555824105ae42f4b5242b1859a0c0415890bd15da2bccb388aac8483090456b42d180b60aac3fa876f01a606dc5cd82a3056224fc4f382cf8f964f3c3e7878f0c6618d456942b1ad4a2aac1808aac8557034c092817300b6006403b80752d5a0684412878b0f422e6c0db82ab246603a41ac893f13ce1f2c15142ab9736006401180e306e20aac49f891d13ce1f2c5938ad9169e28ac05f95f31c82175c72642ab86b25a9419a8ac285472b6413bc30115dd034e092817301a609da0b9c05b003201dc36d82110451034e02d801900ea034c09281b701aa0ddc1b987e30fea03a40b988ab05460b341808aed15e60d6449e90bb2ce220c455682a98dd21bac7ef8aea854706dc56b8acd15ba08ec4fe8a0312fa25041ac82a5270612ec567417380b6006403b8075234e0a8c0b9830115b105ce3fa80e9036e0b640b9820e8547016c00c8077234e1fd40db8aef158e2bcc16c81eb279d09de02d801900ea035400f83e9104a1e8413b8ad906022bbc9b99233011a1c3c0aa904884ef1e2c0db82d90f9627bc4a0827704fb03a41ac427785b206dc02d801900ea1f2c4f789412d4a4dcc9198fe314b1090656e823b86ee0dccb38883115561ba43758fdf15a908e61ba837310a24c6415f8a5f094e4a0457c40dd81aa016c0e180dd03d108a606a805b228e4e8210fc05b0f521e843d68ad315b241fc56b421b9d1a0bdc793420f81a64f3c3e582098f222b32074c335065e2bca06cc0d901d107ae19a817283d311b457d8b0310ea2c020e4c857038f24cc53e41c39ce611a457d41c18dd21bac7ef8afe83772994572419f8a7a2994075419980223f446a4412d8f7a1efc1ec410b8e9e1d2c41140eb95f2150458340d58032035403a40dd8f425c7206ac0dd01d6016c06a836510a6226c44a8b1f168251043d580e901a62b440598a230f260e240f3806126b62a1a069c0d302150376075805b037640a48ef812d288240d43d58199038255740cf80dd0cb1067e02d80eb037640a409687ab038215bc0cc8fd106ee007c1f4837305ce46640cf969b057a54748368abd0c6208ec28a419f8386218c09280eb037606648ef801f07d20b9c8cc969b2ca65474836819e8387016c07581bb205204b43d581c10ade06647e890350cb210e479941c1910a415206ec0dd0c71066602d815f91320d9206ec56f00b61c7c4318fd1024a2254431815f13fa) (q (ReplayFast.packedGroup 6 0x293c9b98a6c833f03cc069833505b2036442980190dd618f441892a90ec6278c4f789ab128218541ac82210362069403a80d301e6214c06c863d0096016c0df819f099628620dfd373246629620ddc0d301e60b6406c804b00b6220c44b885315ae2b1c31e81bb04821d743e489ef12820d640d681a514764dcc52d41bb85b227f450189e712821f241ac879103622b342608a16825b034c19a80f301b2012c02d889710a61fb41808ad704760b644fe8a0313ce2504180835915ae06c431e8a170f92130410440f381a6012c02d889301e62b6413b80d30096016c44980f315b20b344418b6b066a036444b8b5d0dd61834429837706ea0a143fa9233157e088409687890f5216dc5a7965728f226cc4a0891906b2026413440f38096016c441889316d6036444b8b5d0dd6034c429837706ea0a0c3d680f315de1fd43c4812d85820bea079c3350fda20c4501894103760b5454793d906062a9206cc0d30096016c4418893112e214c1bb837301b22d745b58b57066a09e4319812d0fc61fd41028aef086e0c0458a8ad90ce62a3c16a80f303770d6418281b114a2537c515412d8096016c44980d916ae1f041bb8375025a2b6414187ad0f1104b6025805b112603645ab87c101a60ddc1ba830115de0a143c4923301b2012c02d88930f522d3c44b8b5d16ae220c5b583f107d21c6455f829d0de24f4454781f11e1103ce49e90bb28c220c476b8abe81b3034c025805b1106225c429837706e603645aa8b6704f20cd431980f315ae4aa44f190bb025a06ec14282b915da18c43f6946e8377016c025889715ae220c3e080d307e20ddc1ba83e90f121ea41898aa306022bb49198719053a06fa096c0d30096016c44b87f52ba903ce02d804b112e220c13c863301a62d9c19a87c105b2214c1bb837505061eb43c487f515da1f3c4f7894101bb0d6418281b1149e537c51440d981a6012c02d8883112e214c06c812d01ba03cc0dd81c115ba29e419a81c315a651dc83f89e3035a069485d8a3b14b609049b987ed158d070e53c866500ca2b2a0e0c7c10376034c02d837706ea0c040e087a90cca08443c487f515c2019453d41c1837603cc00c8077037f009400c82150f82016c1088232837703cc025805b1106225c1f883e9053a19cc33386e90e32034c16c885300b648cc0cf8ad315961e3c35e419f85b21e4c1808cf9086e2b82079c04b00b6220c06987c10f5a0ddc1ba82830f121fd407482d910a603ac4f189ef217625041ac87c10f5a0ddc1ba82830f121fd407487e306e606b40d881a501e6537c517967110623b5c50a40f38fc629545068a312ce20b8c07987f3146d06662ed84c1141905ce06a805b0536537c0f640eb81a6039e16c80e681bb036406982d90096016c441885316b60cd406e8ad501d65a7c1ac412d81b2034c16c804b00b6220c44b885304f22d6c19a80dd15aa039c4f7894106b203ae0d681b11496537c51340e790a61f3a06ec2d9255227bc18a83011282292c575835926e6069453540d98096016c44188970c66195413c82a681a7012c02d8893112e03545808b0301a618cc31e86570495034e06a885300b6012c44b8b0111062c1c0698893160603741bb837501ce1e243fa8adf01b227f44f3801925522b24b5d8af70bb601d2073c0d50096016c4418b0711262c0c44b8b0110a61ea43d68afd1592340c4f189ab2176036456f80e715fe51e49198aae81cf214c06a804b00b6224c581889716021eb456487a915fa340c4f2891b0f562bdc0698883160e03749d0837104f2039c9e88a7d214607c4af984cb1435039e02d804b112e220c06a885316022c1c4498b030f5a2b243d48afd1a06278c85d80d915be0fc41f4829d24661c6206ec283050a2b2456f82d30f2603644fe89e7181e1f24319863d049503663f6833906ee0dccb38883103822aba069c0d50096016c4418b07112e2c041f883e90f82346c57f86eb0b6216b46a6809b1b51012e06a805b01b20374092804b1122034c581404b80b6012c06e81251022205c06a837706ea451c108878881a7035406c80dd024a034c564879305a6016c0258811102e2bec28283ef06ee0dd41f48373002222043c48b070f861f0487b8af901d62bfc6ce80e70f960e5c4f189ed15ea42ec4cf84c5033e161c9e08adf034e4dcc52f40dd81aa036402d885301ba00440b983d916061fbcb8e932f20e21eac3d68aaf15fa2bdc564812d14fa19440f88fa8825b036406a88530196016c06e801102e60f64b8e87ab15ee0ddc02587ef20e22bf41bd8af50f5a2b24581932f155e04b457d850506e619b43428aff2e32088499b89e313da26ac4cf93410dd209d4844875114be14f421681a70b0905ce06e885301aa036402d89cb039104b602580d500b60fc41bb83e91032049409682112325036600c807506ee0fc402580d501b204b41f4805b0422464c00c90fb02b60d5c73b8ec120920bdc573886710f22bcc8398aee81b3012c02d837700320dd40928817102208443c480d900964f0409280d300b61f0c3de87bf02e62b4458f8b49165a2d04166892314ce4dcc1654173824a1efc3e1817301a6012c282805b036e066416c820f13da27bc4cf89410b0e06ec18e8b38837706dc2a0854314e64dcc13e419987de0fa487b87bf0f7a0b043e1802316d62cd4151854126e6) (ReplayFast.packedGroup 6 0x641bd94cf15720426a07943a81db0364008805b0f525c7407680e981d22c6a076c0d900b61ea431a867900be034c09280e790c22c540328a8e817b02b402f80d3024a012c07384b301e602f407680c19456218451740bd88b6017c06980cb024a02f406095c306f6218458a40f381a6012c02d837506e61fbc85540ed80be036400880d3024a016c3d4971d00c603ae58a8861163503a606c805b0f5218d433c80112e3a019454940c180be0b5c22d80d90022034c06581250096016c1b88373169e2c3c0d8886119e2570c3198fed2e3a29a4aa080c081cf02b422d80d901a6012c02d84d701bb272c34781b4817b28741bd8a24815b017c02584c90962132c05682d705b228aa056c05f01b2034c092804b00b602b405e87a901822d3c5128b2f04f606c443080ed03562d4ca5588dd1fda4cbc3198a69157234949a68b4a817b017c06c80d3024a016c1bb8371017a21845a786d70cee180205ec0d90022016cb8e80bd0cee2d4a060c7a90f5a2b4a05ec0d90022016cb8e863516a502b61b88373015a18cc1e840ad80be0364025805b015a02f406080bf141a035c1898a12817b02b405985c701b2012c02d80250032037456c8a2b0f5a02f452880d7268a0a7c170821281bb017c069812510c2039c069812500be218406e40e781b2004402d8a170a5e28ba06ec0d906e20dcc1e8868500c20364008805b14f214bc54940ad8f36017c06c801100b602b406e87cd13da22ec074971d0f5a2b3c0738a1681d3034c092805f10c22ce451780e783623e3206ec05f01b20044069804b00b62b6459a8a2b0f5a06c4076971d02122dac46e88df209e25c44e28c7d08d614f453785050b6a06f4528908106322a92056c05f01b2034c02d828b015a2cd451581b101da32540f9828f154a2a3c36d86850eb502b63cd805f01b2034c092804b00b61f344f289ed12e222ec1898357062a02b452280d7153902b606c80d300b639840d585052102284a02fc0d901a6032c02580d500b60d5458180dd00be1e2c3d587a90f5a2bdc57e8ac906f60b4c57a843f0962132c3e68af91436279407680bf12e225e4a558e610a7a066c28285b480bf035406c80d300960d54581805f015a19dc57e878f0d0a29f416d866b15fe004402d971d160e037409284bd0962132c3e68af715f2286c4f180ed135625e441589c0815b017c06a80d901a6012c0658af5015a29f433c80e715f902b606a80ac80bf03a406a80d9009610fc02f40e981aa18d457e80d30196012c57a80e786f62bdc260855281bb036406a80d300960d5402d837706e218cc06e87a91a3903763198b032e322bf4328824a81b303540738b0100b6036406e80e716ba03a4069812510c203ac5b340e98c660ddc1b987750f520cdc12240e781ba036431980d3024a035402d837706e65b84108971d048a1ea485785b681bb036431980d30196012c02d83e90f421324b8090b9088a5c747858f5b04f22c4c3208b1081b3034c065804b01aa03a40798afd01b212fc57b837b2735036606a80d901e62b2413d80e915fa037406980cb024a012c02d83f107d25b8458187ef1fda1ed416980e714be2bdc1bd8af509622be407789790a7a4cdc844884d13c60cb41a89249212a417c5578673043a29f2079c0e901ba036406980cb024a012c02d8877042203cc3f78fed2e3a039c3d08b2715b22d3c537837b04f60b341998b1509622cd43dd80ef025a05cc5ab8199157e48cc13b419984421bbc48a417386ee0dcc1b3412d81ba034c092887700b6012c06c80e901e63fb4108971d0f4229bc5a78ad907d2007c046837706e64f4454781f11e0a1a2c7f08abf00fe3772079c0d3024a2194065804b01aa5b8425f855881d3037406981250096035402d87a904225c74b7084cd214e071c432865881bb034c09280d500b62c0406e8b5d10c22d9c07487a901d70844b8e40e981aa2c0402d804b01a6049406e8b5d10c22d9c7f68a6d0fde036456b82cd0196039c5928f97162612c459980ef12f214f483095d481cf034c025805b0f5614ac41040dd81a6032c02584bf26b2012c2668a2901a6429ca1740d981a6049402580d500b60a0c3d6971d01b22c045b3886116ba12fc26689d7099228a45898fa1285d036602d87ad05065c74069812500960354b7084cd09920364432941081b3012c26680d50ce2286a069c05b0096225c44980d9025a1eb4075828301a603cc16c83e907e2220c306871310a60ddc1b5801906ea03a419a80e706b206b40d8819902e61e443e489e313d642ec4e980dd0dd620c441a8cf90e6e1f8c3f687eb086210cc3c48aa90d5a20949578d3e81bb0d6406e81be81d718341bb83710c66538c2db82070c0d039e49f89e701a6039c07940e9825a034c07982d90096016c441885301d203ac4f7894106b206b40d88a5529be28ba075c0f301b2012c02d8883112e2d9c31e80ea81d3016c069804b1106006419980e914e64dcc03a412d81e60364069804b00b6220c44b8853025a2d9c56e863d06022bcc0cf833314e64dcc18a8a54833f4aa44f7894106022bcc16c8359062a069452a937314e504b6069833501e60b6406c805b0096225c429812d0376067c4fe8a0313ce250495483590c7a06fe0df8aec833f034c19a80f305b2012c02d889710a6067c57681bf28aa0d620dfc1ad034a)))) (q (q (ReplayFast.packedGroup 6 0x1a8c13c42dd86ae049216dc4f1085208ca16cc03118090b5e40d92c085ab203401d91f1071e116c2e3919d12490b464069102848302a489a8240859f109c12582cd884e346c80682328597053c2728d74856b042411942b180da4b62155c3b5244d08a602482288553051473b42a78496140a00cc01929f50a8e00c8d0c853b0064996429b80324412147c0190a4503de00c80f681ff006407f40f1803203c2142c01920250a0e00c925c850300642ab427f8032579a13ec0192b8909e600c924084ef0064386426980324fc2129c01921d1092e00c87f0848b006498f4241803249ea11dc019200908e600c8706846700641fa40278032009a118c353045b157c060422984ca1a748a9422184ae472206ec03501b9083e406825d041d087e26f8d78841f3e1c21c91c0841324444b24207aa124e1c4088fc30a690816231851883f3203490641ed85ee07b20f8d3951319065e00c901309e613d42f3819683db0284aab41eb8ffe0bfa0f4c4df0ae214720e5c3e12a61071626f85711acd070e47a902104a506fe46988f723c902d604b80b51b9d06d64c488d5000502d605a86ad085a0224763902704c2070c21580b50d5a10b40448ec7207e04f481382550076351c1fd8ec9080a0ec41b795c91d821a640df8ed10e5e06d40cb92af0a4e43d42e385eb1cee468436282f727de48ec4dc945309d2452c1318ecf0936116400d808e836b1a64215842d01a204b46b696890afa26e40928a97036906fe0df80b4838702d40e186ad085a0224b308ec6838702d476a87250d5a10b40448ec7204e09541fd8ec9008e3b040df8ed12906254c862947f1ada171c0cb8ecc837f1ab421680892bc23b1a05ac0971b9e06fc0e180b5003240a42158ed3037a3b447189013005a08dca568ec109ba095c1468e7703b607d417b814527da23d205ac019038610ac0df8ec9008e0ec41b795c9085a351c76981bd1da20344818823707f2404c1218ec1016a3b1c01d9027207e09540e2968903964acc27f85011c62179c14681ad072630f4240829e839739dc0b281c7952e484c47a85c71dbd071600c95c924ba1b4c9098164816b01bc11b802d2a8625344a2894f11fa232403485d303b655540fc88af04aa02d403b80371c61070e0e181bf1d92011c1d88ed5037a3b4411b861129061ca44ab931b116e3b1c32e85c7032d070e0df8ec9008e0ec42168ed5037a3b4406881c329060fe4763895312aa409c81f890912d6095409e95011d8253740e0968905ea45cc73b41bf812e373c0de802d1d920ec40e395c91a8e3b4c0b981bf24ae3b1a0b9c0190d42404c39e842b2bce05cca23861b0dbe48a4a1895d0837f00641fb901309ba1a8439e842b085a03440df9689038a095476081c91cee477c71881511acd07260a48a97128a26141c0851d0b8e200c36f41bf80320fdc80984dd0d421cf46a3842b2b924974a7d81bf09f239dc03b8075215a3b0412a813d0dbe2a5c40189850a3a15f40848124838f06f47648ed324ae3b54016804707620dbc76383f7038607240e38ecf205238c41468ec71d82076c60290111cee171c0ad84f7295a4abc03c83ed002a4c2c97d86df0a6e14e49348749024a0d94a8284bf1056033a0e4c2571d81071e8148e3108523b04a568c051ced070e1fb8ed5005a10141d8836f085a03440e196891d9e137c0e282551d8201bc0ed869d247e474c8ab89532b79071603b8079006e04f46b38e3083873b5421481bf00ee01d47608255027a0704b008e7683831a7427182f7122230fa0dfc013006e4b0ca789566837b3b4c8188eb68377095cad441b5ac8a39da0d6c929097a4f1a0d5c347110a4c8a0d2c83d28e5067e1f991c6832f11ec9e3417380321a8421594ef246904b640683fb0d8e443c4dd41218ee6140a084c4f9107a042430d95d0821345dc407922a81e7136c07384d881db09fc14088ae81d7306460f837b183503a6280901881cf1ebc8bd40dd87fe1a640ed9017129a2514487892b024222ba06cc80d29e903360a392e6818f3d4c0448df48007033400180c681ab523c923819681a7006494c95e720c1032e00c822d0462009a060c0192316593c42640bd87924df2056c419077a0e7cb02839c8127011c1d984df25c5017e7c0805b846e3c0a025c3cf1931009626f8e3a80470edc1d68fae803f0ff4ad8401980be036400880d3024a012c06a805b003e006426484bd09962c9c4308b2b1fda4cbc490971d14c62acc3d6943b0b32072c83080d7152a2b8a00cc01f009615bc00c84bf099a193c0318a1e8033007c02f80d901a60494025805b0032008c593886116563fb4997892101e6298c559810909ad008e06c80110096016c3d584c12e3a008c031805f01a603ac092402380be034c0608124803f017c06c80d3024a012c02d8371003e10fc2d785a100464d1c85980e701b2004402d87a92e3a03a2011c04b01b210fc22d805f01a6032c02d80232b863fb4997892101260deca67943b1571008e06980cb0096036421f805f024a016c4308023099a037200fc45b00be034c0658125009602b405e84cd01da007cae1886100472c541bd8b4e803f02b402d804b017a017c06c8011004a006400f80231fda4cbcb8e87ad025a024c56581c5062a300a096c04b01b2248402d932f1fda116c06980cb015a02f426680ed00be) (q (ReplayFast.packedGroup 6 0x124e81b81010d5a124c71a8efb1dee39f40a296b505ee0d040b08be6892740dc080849304aa095c35a8e3d0a2a3a0a249c4931c7a3cb4791828d07ee08dc4ea449386de01bc0ed849907ee448472584931d251266037836f1c823a24249c047066d02de81b83af06de040405b848d808e0ce6793806f091502de813825520820ebc080810921be090c99f842b0d5a10145ed83b1016e3c141a08ef71cfa354c1fc8a972c7e259c15982cf25f2049439f90eb0fba16c417988ad102a0a7a05bc047075e0404084836f016e08dc0dfce931c9601b424c40b7805a0ec43568bdb080a409c12a903f027a0ebc08090410076042486f842b0d4248ec26e848d051a02dc7968d5b1d063ca405083f9037e254c4b494cb059e183409283730e7e0cbc3fc883d0e2e021c22b40b7851a00b402383b10d5a2f6c202810121be10ac1b786a100de076c19b8499067207d469d83f911ea23ec47e963f12a222bc80d88c712de0acca658069059e183405b81250a3e1cfc87587dd0b62200c8718716891b1ab45ed8405075e0404084824321be4cfc2158e3d1a66391c7148e4b03b658fc1fc8a97056623d44b381f5059e4be4145812521d655ea1d7c109072a124c67884c71be2042481b8493072a33c426383d307a2090c3568eff1e4e123472282571ed605445e58155075d131e9c283f7012e37dc6ee81791bc5124e81b836f207e05542498df100d601242454493a07e055481b86e9012e124a0bcc23704ae540a0abc15702f112667828e93066e3cb219cce47067200c41a0448b9dfe391474683371e4d11ae2848dec875f0dbc1ca806b009211ac24583f909320ebc26385191cfa3a2467e8e82898f39047148e3d1c6a0bdc652922c8933392c85885191d25122e723833900663d42235c36f09323dbc7228e8d0756144a1f4c3f910165054167c57d0e6610ea084d031021105ce016828d098d0426084839502e60ad604d80b482e704242358395056a477c1088df11dfe3b2c6b88e4502e6052c1468f6b1e4e495c0ed825709a23d3a15ac10908d61cf41b783950d4208446f88eff1d1a3c9c7658d7102e610ac142802d03b6095c023806d05ee0cdc0a08f6b09ba4fb47228945130a00dc15a8f4f0bde57641f48393091611e473882cf0a050ad6a9383fd0702171c15a4109a06e11ac35081090202055411d8075207e005401481791be24e141d88daf1be637d40e2c15103890426235873d06de1a8435686e9092610ac68d851117b605cc92b81090762011c01585191cfa3a247478e83051a076c12b83f7098f054423184c68a3301b428a833706825ad477d45159e525ad479141098d421cf4142842b1a361ab45ed817324ae13747238e291c7a390471a83b1005e0fe412b81c90afa15c409281091c911446374846b09260dbc1ca851124ae3d3c7468e452a4e011c289c06d2d6a3cfc19b8f148a230dbc1738d551ab234f469a80470a1b01bc19b449386de124c6ee8de31b5e37cc6e180470a0d124e1b790fb005237746f18daf1b86124c1aa450b89ee0a12284cdc31be65ad46d7446ba062025c23543378062076c17b82570636028419b4507806257ba19cce8f06820ce4794446b88d6139604a8eca88d711ac92b8f4e893339547868031093111ae2468f6b1dfe40dc7228151072a0a34235815500f2095479381db09a3118c1fe80332a4e131e9128a75129a01849ca448da06e01241b786a1048a058487d8015005239140bc848d1dfd05e627b8178891b3db4793848d1d1912667ce8f0d1caa3a6caf78f348927011c246c4e9063511fe14f87b3103614e2238c3d118850c8e8b68e77028a38ca0b6c16d06450ad639e8d7104221a8436f88031aea14747b68581084e0ad4092446d8306276a166c2c7059911ae1d6858a88d33cd474296b51c7d0e5e0d792c5072d117e90a845e88cf3d0479f8f351d864ab471f44578a06170c22b802688bf3bcc28187730c0d10d638b909504dd10ce36f81218496048441041a3a44a252c80d88d7128a3fcc2318033255a068c70882831b8910c6949823287eb08dc78343f187fa08621f7c2dd1d950fb65e98bcf0c922f521f4d3c70dbe1eac125882087b3170c0138457016104ce141884d030e348400d813287a73dbc11b8efe872f595410b4389857a418c84a432b86563e221bdcf55011237da065c0cb0c610dde239838c86eb11c43af43738d421cfc3894371a40e210c64942ff8e7e0bfa1b5c599108645321b3c4e31add0d8e9bb895286131a9418443618d4655a21aec14309c6247a1adc5a323fd0d6604e936286ab37d413f8dfa821310ac350873d1a3604244ee434d82b613dc29b86d521c24c2a1a5c5771ea50d16b318df885fb126c17e4343a29608ca1a0cf7b20623c0219ec2c70ef50ce605082f703b60c6c19bc8b507ca500a19ac8e728010cceaf08f2c866357847c4432f8b6210ac86f933f065b4be49f0432b8e5e1ca47c7431d851a479218dc145014201b40ed82f7116223a48c243198d2a091218ac15521f90c3e4a29224834b109c0d242cf884e0b1c16788210c364ad2163c427058d0c2627d8232838305240e0430389fa53f2163c4fb0d5208ca160c2c70582063c87c430188b6000a093c8e71212049a17fc6a124510bf6278858d251247d488542e78d421cf40b9842b1a350b860a08bec84f3) (ReplayFast.packedGroup 6 0xf4c12181bd27ae03840b28e79034506f6028803b249e0efc17c40a780a2065c08a83d3249e108c3508211011e023405381bd074e4eec697855d08a61c1422f850304961b7a0decf6b08d2076c12b83f0814f108c028808d21be54742508243249e1a8429395770a5e157431180a70599068e1f783651791065e08a81a3032e40fc0aa8368832f068c08a819702aa01e412a8f4f035b541c7b583fd1e4e076c8908f6e832f04548ef84e5032d068e92784ff0a02045402884a10346573c1df96068347040402884fd07a6108c8ef8f6d011a04bc03c8255035a068c7a741ad88ce076c1f841a3805a0ee47e08f431dd239a4a8781db04ae0a340f84197822a384c7008e0f1b6a374c1dc81a2822b04540cb86ad17b60b9c0d680b7067d065e0d680b71dfa02dc0d6833f03c608dc1dd8285022a142c0f58243035a1ab45ed80b71ad23a2c79281970379078e05b81ad1ec506f617b8470835b045413f86ad17b61a84211924f09e606f439e81ad1a3609f417f41bd83c60e5492786a1022a536c0f584a100a2078c3568bdb0486108c0de90292a3a437c73e8ef702c238d417b8145178e018497c8b72874b05045e3437380764a3a126c4ab0749078e08a81e3049a0eec04d80971b9e4104263424d8406078e01686ad17b60454121924f09e613d435094db0846014425081eb013640a4047808d04c6059c0f1823707760dcc12684d10076179c81f8d73072513467918e891d8e390417b81612bd509362e9824c86e7095412b86b51d8109361fb939125960a340ed8e3c83c73a4c7968e4b03b6095c17b824d01420514ad04115816e04540f18efc83ef1ffc17d41e383c604541ca41e383c64f5c35681150379078e3568bdb03ee04ce09981e3022104ce9278051026610ca0fbc115072a0dcc01d81150d5a2f6c0fb81bd813606f20fbc10103ed0f6622d83bf23e10dce08a8f01022a0dcc1cac0971bb90dce08a8f0507761ab404d8f03037a15c481b81010ec906b621186a10e7a187cb1a4115816e06b408a833e85273d7c7928e8b038e390a08ac0b7035a0e542158115007640fc09e809b016a40dc08092571ebe3c947458f631c862a5c11b80a1051a234447a91e4822b06b405b851901363d7c7a68e8b016a549c81b96b51c85038639f8372814f121405382c90fae0a4c08a84d505e64e640704111a49e108c35081110e7a187c219909500aa09ba0f1d24f09fe140421186a10e7a187c68d9635215a078c36f4337a4d2515c17d41e3902a078c91b41f7894201449278423206e58fc86f82b307b104ce92784ff0a02128421186a102221cf430f90ad04da4c2436f95d105f61344099924f09a21cfc35086dd102a14420d6c1f7035a0cda22bc183108e159a19bc0970136370c6f98dcf00da052481b8daf0392378c050825728020f8447688e9066e10e647e88d500090e2e1c58c4e85f3108c22b41c9851a36ba0d6c1f7249e01442198243013642dc17c81ad27ae14bc2a88e771da23b0411b82f7189610e462241ada16e437c02881f7249e108c2e18527035a00ec07b83d8835b07dc293842321be170c85b81672462026c92780510866090c016845f035a1cfc38287090242049469783a529d60e9c25884b701f21454a2e8c7f00e2202c7bc8e471d1e05145e841ada49e0144219845f0942137421186ad17b61a840d686df261201c4125812104aa140c22993bb074e0724368963e8393034473b8ec11d8e5a241fc81c88a4f40dc01b85268a2b45bc11b8e930a2a0434725452f80a2108c91890b70e0a4b1a293c0510846437c85b848b0b8603da219c4230c3e57441d287f921350dce21186a1107a0dcc31182cd102a1b7c3d19572835b014492784230d42117c0d6843283ef07dc39e80970136149c6e78df702aa0eec81f84c68a4f493c28c90b7025e40fa291c03702b201ea0fbd24f09fa13743568bdb03ee025c8ef8519270a37d46f98daf076e15c41d7c151075d14668ef809b020203447638ec11c620fe41db81db04ae05ca28ac2371ea9078e21186230b8a078c21a45118846346c91b86230d961712268c12f216d07a61fc81e8871731b442d8c6e83ef0efc21186a11a3610c491d86df071e0e2c00987ab0742188c91b41c3806a076c0fb82f703851236350873d1a3608cc134938f05fd0fa6271814907d1122e6bf808c88af444c31384a307b10e5677e82571e49071e03795ec835b1cfc35091bd0846117c36f880f08ae140c229957e8213118ca3140b7a062144405b810906de0e54268824307a606b467883d114fe071c2859029008e122a0e3cecb072a33c41e98eff1ede3c9c7b58f4f005a076c1fe804707e248b412a894f00ee232401b8069020a39120d6c51109a20dbc0d6850b205212320d6c4d1016e1444142810908561a848138255207e0f4c1218ecb1dfe3dbc7938f6b035a05940e38e8c835b35c4108803b23be13f42188e451eda06b49e3838f020a15d42628b8687e33bfc7b78f6b07e23d3a289c23703b6095c1f844d1816e1342288c0b709a20da6272836889a30e5415a40b7a06202da24cc57309be0eba249d0c7212d0ebe2318033136102de05b83af267e04241b78395048633c41e88101206e411c24983d31886036c02384d109323a02268c2f71c7e05142898161179512667558e2d0ba60a3462c92431875))) (q (ReplayFast.packedGroup 6 0x82694782b483cb214c688847521120792102c02d0635079615781e482ff050c10288db245d038604b8dce81170954645405981c20404045807102fe3d4c1b68f851d2240dc81890fb1c923c0c0148f2b0142051449a850d051a242c02c954482ff0384080808b00e205fc7cf8fcb1f7e3aa41fe94f71016052481b90311cce3c5c7a08463126a37f428f417f81163ddc038808b02fe214c795807105321024037869d206e40c41da82571d22052427182f704110a6681b849282ff4fec7d584c71f4e3a741fc880b09c6052479b80a58a3a46b44c2408b811603840528f4f06da05fa052c08b06b203847a78f6b06da02920bfc101206e40c487d8e8d1c8a3bfc014831b1e4d0296080903707fa3a34722926d09a23c9a045c0a506b21cac2bb882b01c2214c038802d053202941ac872b10560384429807108720aac427945f02fe022c00990fa855703841ac882b0e560aac052443980e23d441fc84df0556213ca2f817f220e3d341d8893112d248fc79142ab805a2d9408090371e463a2418d8e4085330db41fb83b7055650b44b48967128e4d3c1c085c70bb2173421c8d1116c633fc27384cb099212c45de8d231a1201643da8299089603b4ab740a586b21cac07090311df60db41fb83b7020250b473e8967014a3bda21cc84f2112517c0bf963101210d66070807106b23d641b68035020240dc74b8e4f1e620c6e146825709d20c6c17b8145230a23b421c88e886b301c48188f0881c3135c7b6850309ae3d3c6f8903106da3bfc01a850b008a37c40358413096a3c9c07081db0d3a0884466890b02ce05c445883591d19142e8188eff06da37c47b583fd09be1294793450389ae01c47b944d789ae13fe04b8df489af214c818850302c213fc415872b080e15dc03880971bda37741b683f7076e50b44b48909128e4d3c22d8de300de1a7449a8c8925d2370c17a84dd09ae4bfc6af847f03924ea465c450389fe15dc04b8ded1be60db41fb880b206e378c6d7806f0d3a118c8fb44ff80e2025c6fd44d79a224224a6a44d181422a62249c3f71faa39d475983b701990ed61db8f1a85570ed424982aa894b105c0ed869d04ca095c8e941fb83f612947b74121824208ca1cec49d0739131e2be85771f4d12963938f7283f707ec3958f8a83ef07dc11942af909e2124157876f0fc112362cb893a860f126c18341f1ab0607c2116c3eb0459121e1f59634865754bc195420587fa0812167c3f9059d11c62c0887c85a3100416841cb8802072a234c4012a61119e20786f6819b00cc06641078f26041a1c3c3f7070d06561e38194869f103c1a7434b80da0d2a183c429060d0be600a82f886d713ec1b5436788020d9a155c3f70555039e3e180e688ab108425244538b5a4a521b0c5e906c108c611c874708561c24118809088a30ff48eb443380de51a21f8c4190b7d0fb601a9390820f041c83743a3878e0e8a06cc40101b10e96200937a870f0ee46a14195a6f206521adc7252a310d3e1b78c7a8187095c061434b86da2a8219cc3c715350c8e0358912862f0ee48904311882e4432185c7710efa2082183c18124150c1605a8ee085ff1efc3fc878908a6114426b42f988aa03fe07f84a681ef40ac07b42e7ad1215e42bf42cdaa0e3d3a13ed26325760b22038d03100e109a607c8026849b2fcc5f8885517dd06f60de8cbf19460c4465941f1a4d2515c82341e599a60794689887719ad0796438886f10d233520f1cbf52b262fa20decbf517ce0c345ef416f839a05bc0ea41ad98fe31d463541a386a603020cbcc010a8a3044606413399b2584c689885b19a904a61a58124822b045465b8cc4822b045418b830d19750456653830719550446028824d1a5d03deaf4826f0e31036e1a9834f0e3102de1f680b70cae277a05bcc0b0c9a301a053d6151862336c49c886919c501c608a80b71eba1a8421180a700e21cf430f95d1212a065c246407180e2036c08a83692082029a072c0e5070d036e01d8115014e0f4c121924f09e613d435094db09424104a1a83870bce07ac17f93c707de0d946b98487053e3102038c115014e1a84a6d924f00e207ac06d902901f9036e1e9824306d2058410d8bc680e3045477f924f0d42029ca6d81eb022a0f4c1218071264a038461680db060a0c2c1888c2f1856519461940db978a05841f78365185d01c6016924f0d42029ca6d81eb022a0f4c12184dd04aa036c03887750f0a368469e8d5d0c0e174c17b8c4681b73a6c79a80db03b603dc72a828d014205140fa9393025103de81b8163074a3b6a038c1150222541c92786a1014e536c0f5811500e203dc07ece45028a3a3207bd0df014e44440bf8161094258fc08a83d304861a84a6d842302662f1c2d292f9035a2f340ea8eb104d20bac5eb885f17a901c608a86a1014e536c19180a704fe1a84a6d8071022a0f4c12181a3026501c6028842300e2437c046848b01ee03f47ed81e48347045405383d30486068c0d6c4a100a22064a84835b09564e22099c0510c4e4fd49dd8bcb03ca03e40388026822340a4053c0a7249e04cc2198051022104ce39e84230d42187c84a924f09fa04cc0cbc2b92745029e08a8eff022a065c05381ad1ed60da4813903704aa37c40228f2706720f8474641ad822a3d3c0d680e184ae3c9a053c197014e4a3402895cf022a) (q (ReplayFast.packedGroup 6 0x23ac247896d05f24eea1f0c4e30d3a01bc49a8257121e0f84496448d884a0144251849f091512261e38d14890b0bdc244447584b6072a234d48125ba54021a2c3bb0e5e0d1203ac8530e8601d2041c3fd01060e1210fc571043d11760938952889b095490644379df63c8c16c8e4087db1014969429385263bf21d4c80910163dea1cfc14502e202849b5899924e50e6e2048dfa85bf175c9294297853e511414b82df0ede531a1c3c89728490dee2eb83ec86b31d6c0388758868b0fec096910f07ca505421d43398d32378a19ac5cf02110c062e7869722d10bfe37c8f28859b393c15dd6b51d2d09a61cf940d04d10abe246914a855b138c26f8ea0847b0db4286420f87fa0702087c57101e7137c1d740e7898e576a04ccdf102e23a32005c00b06b2039c092407586b204940058f7100ea026476940e79ee201d4ac0409981320d1203ac075208213ba03acf71080e08447bd857109de01d47b2803b077e24a48f887af01e6113203ac03b07f2361c02383b1012e01d481390371bf2055412a8e4d1d2a02842d8966106623cbc0e082f7066a3e3c4a98969085658fc1cd843b03e21f7431e8cc28017043c010800b024a0ad407380e0821f008481382550076002c09283591d96043c95790291d1a3914274816b219a23a44aa88d5118a23b42b58d7100760844947847b2b3252347ae93c71ede0e9c20693e7008e00ac08283270b8e01a477f864121ea17ac36191a12b35043e0058021024a0d641b48f6b1d96409c12a903f027a039c7ae820f1c8a00ac082810f1ede3ffcaf083cd13123bfc8f888d5051a0c02087c3b3008e103408788c312a601a49f3880d1ffe18ec320845c841f10341b7840109be40fc09e92b306723a32073c0e7077e0bfc249410f881a0dbc20084df256e3c9a010c00b0042043c04481cf81363b1a089c07d0e5e125ca5a837a821f002c01080e181360382010cf4f01120da2005c12506b2008401d800b021e044c1df892923e2120407980de822700ec1fd840702260dbc06f9041207e040409e8e8f09d24fbc7944113a0823d7a087c03b0016084426f8571021e0efc49491f1090203cc0898097040640fc81382af027a09546fd880d08e9044e39783bb0961043e005857109be0fec0878101207e409c406813d04aa14744c2901b12da044c498872f2cc257847b18f2d1d261a645cf4113874e10dc906410f8016101c04b903f204e03f60aa82551b86072c6f1402186b2049401080fd22363d4207ec00b01120edc06f8039021d00861ac81250042002c2b880fd270a040485b8e8902ce05241b3898d130a243c7f995a31e4503f6406857109be101c0928089076e139c04b8daf005e0e1cb4a820308b60ab2010c00b01fa00e4010811321f63d42089c0390112037e87d9678804303f400580c9080e00847a6836f270a040474484691e450086005857109be101c04484e7101a00e404b8daf005e0e1c0ae81132d2a080c22d93270042037a07ec00b0192084407e81cf1aca3d4477d8161270a40cc36881011c820a5cb1f8e89051a125c5f141cf8112043e1ca8781012e378a07ec40701fa3bec12e938502023a240e58f2281fb15c426f80c90112139c1ca880d006a083cb4a814908b6025c6d790f11b850326a938d988017002c820903f206e3dac09e81551c8a137c2008e8d01920efc7ae836f081a0ce2064ce8d101a100426f91f108b6147c4c28ff304364612005d11b00163d3c0448df1082a00bc1ff836d1ed6137c0e7810f1c8a269415d8984801716c47a780891be20114035802f07fe0db41d481cf1ed6058481486b523ba391412a8eff22520a3480b901107da25144a5800b00c2235c06491b508b64c1407e41cf9be210541ff836d09be139c722815d006e044c03982551e4e072c8728e8d128a4b5466f410f859a043c3ec85b11e9e02246b8821102ba044c242823d039e09cc65090ea890b0b341d391f3090a1f647b5880d1e9e00bc1ff8eff18e644a411a95251e4d140e872894489ff0efc1484339a7de3c9a15dd0e51e4d081e2d182068573116c4018253aac60e1202bc2bb0572015c12942f9874e24c211ec61f084617941e3810f0fb20ce41ce86270d1208f42fa82f889cf26944c5922489af054408444d1a2765aca263c8ad068e228a0e7c8ab24420d4c0e744b1877e16c46754067895e31a40338bb483d324c48b381e885ff0efc020838f071a17fc079c4a1286a109402893bb1a5e573425484af0b760bfc07940e7807650d4073442f8a5a40fa1dac91112b10be62d88d150f1209f4875883b1155008601082f886b33db41ac8097018d0e9623183a524490d667b683b506b241047c18f8106b20eec3978f77207e409c09e815504aa3a447958699039610bc0964493925247c4697844b8b76479a1dacf6d076a13fc7c1807d0202112c0638e912a9a3d84820836f1eee11a479544758e4a4832225c07d00a2031c4a1843987820a42156c3c723e5043e1e3810f0946472a11fc47308de0f0430f842323f6189c68a84ad0d2208fc15682af20325a3424343b59eda0d6604d8ece81cf10941e091f1125201441d0861d2776039c25785f30c42433c33182ff849612a445187f705fe08ca157c3cd0fb2250c8f6861f0846004c3e1849d0d1258ecb2491b88557209482285ff07250a664de8949203d) (ReplayFast.packedGroup 6 0x847a8919f039d082601080df1ea2082401c90fb039d082606f8efb032a3d640108f5101363b1c8cf8f53020240dc7448e41280a3c8a0cac0df270905f61d1819481bf00ec10480df02fa10ac2168071007600847bd83fb056a3ca41608f5f06de1014068903f267e040409e81f71d1e0bdc9f784dd09d208cc7bb86a90302277415589f9024a1cc41d48cc6858310b40be807100423dec06f8f290d320344813903f246242dc81b810127ae095409e826302ce391c7478f7701420bdc9b49272856b10b40be80712cc105f601d817d041343ec104427d86ca0b745d2417d81be00847be840901a2409c81f90370202095409e8e471d1e02840be81e706823ca41fd84ff1ebe0dbc9688a9909ba3ddc21492f129ce013c13182711ad650dc4dc9183024905f681b8e4702023a3c780817d1ebe0dbc02382d91e5105f678081011d1e40dc72393d71eee501479440df8076008406f80e0815f02bc0be423f80d6076c12c91c90062495210fc69d086107a612282c70b1a1a9c7e193048397025475f41bf8076108c1df8183125234541b840af82b613dc0578421093e1634a5f934921ee4a94950417d8842127c27882c11a0e03f40ca8233217e0d4cb15818f058618aa0bbd1d5000504b6016802b1c6d03a611b80e88227109427882d71a0e03f41848233249606341ba884a81fb1634a0e40e981420514033c28d22c501960c4917301220d240fb4021885a0084032806700e203a47a68f57080a026c05a81011d1211d479140e9885610b403883f9042203a41b784050762026c813903f016a095409e81552cc203f40c094e704c6044c406817709c64fbc6ad8333065e04b20bbd03f101a10b4038966102aa04f48138255042234ecaf0832f1d2604b6092857d0689044e81f842d00e259840aa813d204e09541088d87047e259c198832f059e049207ed03f027a0fe407e880d02263a442328f2a81fb409c12a842d1d2a3cbc7c18a970ae20cc44b383e9090a24c2074c2b5085a01c47b2842b07f20404b3090271d1609544068f250d322a5caf089b91ec61cbc36340c980824e948e284ab071d019e032802107f210b403380c91e9a3d641b78405013602d40808e8900da138c07484971eae1a5c459835b26ea254c4e3856f1ea653fca738181091e098ca9b856681d33d3404d80b502023a24023836f206240dc21b406780ca008404d9027016a09540808067080a03a407e8f8f1d2e072c79841138a7a128c0f440fda04e09541b780e907f203f40e081131e5d03f68138255020240fc1b7813d01fa04b4a73826307623a5434b872522921844b498e92825b3e0c0898e9081fb0ec4202842d0a7a03f41e691f108b6087c38f872b0015044e40687db2cb903f61fc83b10ae211a40968f8881d3011c1b78101206e40c40748e4f1d2e3c242838f3081d340dc080836f008e40c492b81bf0762409c12a83f9042211a42b7857d0ae204940748429030246bc36993e1125213149e340e99d22070479540678202409c12a83f91ece3a2c20480671eca072c792406782023a2c81b8e43014240fc09e902704aa00ec92b903100ce3d8c77e88d111ea08dc18e4067a35a3c92032c021085a0fb49c2806500e2038404b9027207e03f46fc406580420fe40708097067e409c81f8dfb04aa05546e181c11bc5008603280670042044c0748f52822752d47aa83bb085a01c47ab8113126225a44c381cf0ae210b40388f5702020d9c74440f98286138c12d82d08043019c032802101d34f5c0e74021839e3d4c26f85711eb21024212805107f210b41088101246242dca8e8e8902fa03a424b8f5704fa1a5c72086fb02ba20ac09280210da21d54afb8d4081d3040474490311df60f847914067a70a0196216821100ca12840338071219e0efc9dd849d01f224a424991c50bfe03a424640f980ce4a341df93bb085a01c402890b702ee03e401d96611252009c100902684fb101c17c423f9d2a35ac7974067887208fc1bb805129e208fc282842d05ce09f419587550016214c2da83bf1a5e4eec49491f119d63f74033427d807610942508211077e060c134c27d125108fe2128051007640dc08080d9877e09a2032c0d901c210b403880971bf234b4211803b042258e46e184e3096237dc1e091fb2d1a24a48f884a9095a015496685e3237a17cc22d8df5094636bc12587f9047e101c2b88147229e19e46bc812500ca06b2258c21107761cbc0a4880d03d212c2251c42d0e3e1cc400540d981c20e6c10880971bf6128cb1c8dc300aa0362237d0371b5d03660368dfb1bf21c946fa8571098e0f0423789291bba171c06c44c79bea37ec6fc87250d2e10b43aa8df700160eec429880710564dd45b2908916bd128e10896391b86128c258c0551be9128e0a495df1bee1ca41dd83d9043d121638f800a8737102c1cd443184ca46da1bbc3bf09450dc68e285ff01d101561b88054855b345413ec5f9086107de17d87fd03ed015602a80fa83070efc1bb40fb877e4f54b02941e80ab0f0421093d5093e166468a8055090a060c07d827c825b0ec439286970ae204b20fcc2ad03f110c69258430890b10842cc93d5093e004c86d8fe486e3109c1b883bf1a290dc61df86270846166424f941f08ae188c97c837129150b4624282d0894712349dd42f98ae242dc0b383df104e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6017812c860f13e418342bf857e11522b8d00900e115b6afc80708ac33fdc038455f8e8201c20b9c3fd02e5037603680dc83331ee40cc455d8802546a2acc24b1039155e84488490ff214ca2a9c4010645146e1b6841700d61a5c28d4549a1da56e2225c419077a4f6c221838f089650622a3c0490a430ff48fe451ba87a0e121eac52107aa146a2a2c41d00e114e614f87ad0f66545a186cc17061a30521d0c4190742506400993da86fb173c1ff90c5128e49e41be853790065592217c58f2c5d025e7a88f7b02ba025a14dc58f231e0a6cb17427584aa01e2110c42f23e107461108564813316a495f827509da0742010c0210131086e010821a86d300841b443d380420f4a272c02109c90fbe01083ee8a6b0084a7b42238042088a25ac021096914be01096ae8a4f00849364519804239e228ac0211b4114460108d9a8a17008477645098042369a283c0211cd113fe010858889df00847e644c780423c62258c0211f65128e0108f44893b00847e4449780423baa246c0211cd512260108f7088df00847a7446b80423dca234c0211ed511960108d70887700846cf443980423f1221bc0211dcd10c60108fa2885b00847ca442180423e72205c0211db510260108e00880f008472a4405804236521fdc0211c7d0fe60108e6687ef008473643ed804239921f4c0211c890f760108fa4878300847e543bb80423db21dbc0211d950ec60108eaa8753008477743a380423a6a1cdc0211c590e560108e8486ef0084756437580423aba1b8c0211a790d9e0108ea886b70084753435580423a7a1a2c0211d190d060108f6e867f00847e3433980423ba2199c0211f9d0cc60108f26865f008479d432b80423cd218ec0211e810c6e0108f42863300847614301804237a217cc0211e8d0b9e0108fb485bf008472e42d980423d72168c0211dfd0b3e0108eba859b008471c42c5804236d215ac0211c290abe0108e10852f00847094293804237c2129c537211233b2117c5cf06da1a5c1ff901f129a25142b5892b24f2137497041c387fe070a110c2750ac5080e3a6924d07d64ce20e2c2370ba201a4b25865e80bb017411040f38ba603ca0dec59926a905761d48124823f13dc08f4135a0424ac208fc15b0a6d044e6b589448223097416f410f91fe506a081cefd0ba23d8a079c221297606ea070c5690ace13e427d80c881a31d0c00540cda54e122a063c15b09ee320c95740b5919e46c204dd283130a543a04bc25d238101ce12e85d704a501662148309031245cc93f80908043008421680730136031c02c80e1016a02242128051216e48c4038951d254e52b40c9405980e6031c04b8021005e0edc1bc842d02c21ad48ee825500b2022427783950946175c19c91aa80b301cc87d801502c2477481480c7012e10b4038815700b236bc6fa83951bf6378ca028dc280b3031c216807100e643ec00a802106f21ad48148157002605848ee83b70422033409280590db21b3c36d85a521f6005c00981610a6e0faca8e808f04e208bc1629316819b01c440c85ab249a14ec1f581eb2a3a023c14b8271045e06f416292ef02220f42063c09b00e600842168211018e038405a8d47011201c408940c780e614f404b842d00420edc1bc919f02c2590c87d86b52192477422d801504aa200c1ca934f2bfe25346e1856b121e031c27791231efe0c6408f40c786aa24d46f1407380420edc1fb842d00e6026c07080d1016a022485b80711daa10240638e770312477c1738ecf01e638c2063d0311d6e0f847604073804200bc1b6842d00e6031c7bb80971be60224080903720623a3c7238f0106363ca2063c07300420db421680971be60224080903720624bc47478e471e02010c2868f2880e7008401783b707ee0de41b6842d00e6025c0668089056a13bc06384a309be24c44b492b71bc5033681b80cd020237d40878dae819b033471481c51d2103362168071055e40c41fb80cd1c9e38d41f08e3c80e700841db8379085a025c081808909de166409a833f07da01cc08f8427206e36bc912894512a24d2c247935d08d501ce01783b70d2e01cc6d7834b00ea370a039c7250d2e0fdc1b6803702ba054c0398dc304aa01b427187db25d226e44a291230a1e0dfa09ac42d0112025c1db83f708c2127c6e18293296e080c80f85cf129a25242b5896b026a049434d8167021a11ba149c097085a02242308dc309c601b41db8211023e0e6c34b872506960c046d782c10405040e04b8021076e0fdc81890370b320b3c1498395039236bc284846302a229d408192f6852740dc818842d00e20edc1fb81810202539c978967b0026010c03b825504e20a4c1a88405059a45342b384dd091e4d2c4a98947247e43fa167d3d708c21422160c42109121f7a15ac42d0816101c06342af8812101c7c242aba3f21b0a104c2f704b6562a0e7c1612192590c3d5859309e2109c12290f7055e0a6a0e1c23704ba0a341bd4195846e095c0e140f98d3203e209ac72f100e0b3c1ee86c08253138c87240df8b9e0e9203ac15502f613f49b281348043008421680df1ea208240388f5707f6065421581cf1ea6128c203809b1d8e058487d81010d6a47740098e8904aa3bec04784e91e46098c34c91e303b654d47aa91d3121a243c03a836f132a25bc0948f4d2b5a10ea0e7c19501be) (ReplayFast.packedGroup 6 0xbc1b680450dd201acb358275057e3dec23183fd244a0aac4a6894511fa25440768d391f123d946c281251d2a4d8463893e3225e0554248860f0fce201401c807912be3c1c12a8c970d3d0afe0228f890d6a095420e85af088e4c44008802f06da361c78385b9037208dc74a80a108663cba13ac3b9075a3ef20f4d533025105ee04a8ed28253014c24440dd83b6095c0b94053825203740bd805303d20ffcb2089f50022392c09281cf203e173c723894d0ad655442a841e98b8604a20bdc053041904a602983e882130ffc2cd837e80a704242dd80dd00a604a4b35859502f6173c1dc96410e3e0e920bdc42701fa48944a2894b12a2406c4f9846307fe3d8c0929361100e123c9ae85b51d2504a6017812907720844b208747039e1722094d6410022073c7bc40fd874e509a029c0dd021216ec03e80fd02520f0c4da8053283e188c2138d15093e1654a1c82c700221c0c37e8567297e396485f87890232134c3d284d882530ffc0bd9225129a15ac09485cf13e604940e1c8070e5a154435986c282f70ee41d680951dc503f60bd80fd06f505ee2ca84270252407c4a28951012a3b3476484f126c2123c2c494c48253025476841098b76037421382750252127cabf817b0b32118422b810903860d142718147021a0cd40b388070d3604920e1d2251296406c23183ff0762138c0a3810d0a3e059c403869b066504262308599093e14141d383b91a2a26d428a83b125f2498c271814709a61364a4396590fba0b941999265100e47e4084417b893e070c04a833903d239dc2718147021a0cd40b388070d360ea2094c0dd0b7609d467881290b320afc0bd96b506a905ee21384fd02f605542368569227e210c17d42bf884e0afa094d225128a254404a83ff06da0c1419c841126c2123c09481e987fe48944a6856b0b9e0c0c1d485510d320c620c7c4270b1a13c487b849f048a07a40c7427584ea13922ddc5bb0b87484406e45bb81ba139421394b70b3209d416c82bf87fe0db420883ad244a25144a89361091e4d741a284e321ca0cc213ac211039e11a2041c807010503762dd8e490b760afc06e85c31c8e083420e8e4b0b5e407c2e785b7088e25344a581250e3e15ac80d88071ca61b0c09e82748b7716ec15f80dd0b9a3ddc0e2841d0b5e434422183a7244a25342b583ff1f0204942e785510d323caa2e6c2bf2c5a07142ddc2bf01ba170c2e68463083a16ec4fa85af08860e9c912894b2036397c09245bb812a137c20a83ff06da3b4480f85bb1289173620e802f06f627d42d78443074e17267bc81251e5217162e783c48b8754cc15f4597a29617d4344437b812a3b3215fc3e90776037415f84690682165c19842bf81ba10541ff836d00d611a4068846309be0494403857325ea1a6419842ab82e20432081c2bf1289037606e82ab0206390cb35820d812a38c20e2c0951d9d040e20e80452a6616842e1966b02c2450487d933921a21ad48ee8f63074e083438f812504aa3bf41218103046e0dec8e08bcf18ce02ec43581c48b874fa42dfc0951d910aae1f480dd05b213942d2816126de0d1487d801300724a7c1e982430c0a47e467941c38772025419c40dd87fe0db420880dd03863924a9985a11c964dbc80f8e29128a13a48728e3c83870eb415595331f020254767816123ba070c78142ab883a0eb4208821107fe00bc03e85bf0b520584b12914121f64ce435a91dd002e083438f825523f246ac1c08695129a2514119856b12a213d41558c711006183429d85c52d7e3f0a2dfc09508220ffc1b695330b423b449b7901f1cee251427485bba1ca3b022dcc5a1083a53549838525049616e206ec095076e05842d283ad082201149b791dd01b916e63538fc28b6f16b486845b589c65a422d9c985123d16ae1b2882317e1161e34c90e513721b02094c319025239da1e2c6990b0d09be1e1862726fa108c3a2861f23da52dc1e284b30d22258413780c10e290aa60a582a881fb548407e84f10471166e4c592aa8b2f1a641fe836d0b9e470c4a28d39077515561858554871351cc1c480c0838f409c12a81c70945164eb338e8e8b23560c0f582328103020423a40d190a6034206ec36d068a0cc406e82d08873202440684388883201c9f143a1879610743a284410c3e0e822c5c72d221109662e8823704b23fea2b2c41108e91546403872d0d810afe8728318831f13c421390f727921594423870b057e063a292c4f704650af6038841d0d42154411942a78d4201c420e82330a4a15b2141c2a70465036e36f80d5a8e6213422a82bd20c502a63508071083a08cc28082830abe02a40ac833728f6036c06a433d8e8e166c19e45898472158a2c3c25b101243ca2c2c5d104b23b7a2c1d0ed2555090621384fd02b209022bfc745298915f639683408a8f3b2475b8ed10a8e3b1a2bcc385129a243c37983308aef4f6c9ee80ac82ef100412e880d02a20a340bb86c88a373ad4a408ea4853f490c14f87b3278d07ce8e291908007053434b8723100e4aac4c689890ad623549af86c103e6000a0b7d0cb02dd0cee2e8802d046e549218dc31b08ea0ec214dc41b0535071601681c481931f0c06440dd84b203720ccc33b033113e61ff851a890f00d48be41e9ab8e07a21bdc3ff06f505fe271817e87e3571c1f843a1877a0e8222ac3f3090d)) (q (ReplayFast.packedGroup 6 0x1ac1fe92bd2d39054e941830e826b1a5c17d400f901a096c6b681f31372003c09a40df882e01ac34e90e7043d035626f83fd06da1a5c06a40b58b9e49e2010c021016a40dc1db40b583361392010c4e500fa02d4244880d038e1a5c200841700d60fa404081510776137c0108155207e11bc1b680d5a5222692010c4df068a0084904918d06da0dbc4c2846f05b20f6428f40b5838e40c416883e901020eec26f80b502aa0d14a028330816b071c81f846f06da0ff42528330813b175c8e1408181be02d41fe836d00d60aec20b8081206e0fa4231809d068a138c050814725a20cc204ec46102aa0c5416c9251013a22e416881db0661020606f82bb016a01f42448697010200e406a834502a611840aa913f07d2549c17a9225129a01ec48784b504a20cc206ac2bb01be122434b8417016a0ff41b6859900d6138c158855312ba24ac4e388ef1292261406a83e908c6051c8e1834b07be147c1d3952702ce1adc89c40d581be122405a806b05761a5c1fe836d082e138c4ae8949203e0d0408d821105820352040c2bb01be122434b80b5008a105c10883fd06da01ac1688363068a138c27c895d08c625241f4901f0102405a1b1c2d106da054c18a83e9013a08fe11f8330867b097482542bb81be071a128c25504a1037e05a8057284e59ac1e78075284e0e9c06f82bb206e393a06fc04500ea509c1d3903701be0cf481883632d6a38d472585211c850d8e73e8e930a423a2a19ed0371c9a48944a289512d6a146a06fc417284e0e9c81b83fd06da01ac34b80df09c60d2c4ae8949203e392a06fc075206e037c71595bb1c5d037e03a9427074e590438f80df2b763a4a06fc0df1d4502d619e88d9016a0cf202ac21105a20154adb82d8816b02d40e383630e4218cc02b821100aa0b6411183b304520cc21b1c3632bc20d021b1c0b5038e0b4434b803b005a0d0496683cd07d224a41c681e98b8e116c20081e9101a054414686c9137a235447c8cf6838f015c23540b580ae11ac0e383631b4613bc02a95e1259a02d21b1d2570681071e1088055206e0b641f4948112a6239c03a83450436461a05ad639038d021620b80b501090cf6237805700fa5904a13966b0e3e0f3c03a833d20623bec7ac8f4d1eaa3c8c96b84170c22095c4e7433d9eae3a242718f59080201ac7a6949d1ea90206a9382c1068100fe1de803f0102358219dce3124ce3b1a19cc4df29a10cd66d2812486671604099430587924f92181c75500150bee39191b685cb1a5c3908d16857f184441585731a150a8ea6c83ab06c5071e1bb848d0962131c02381c68507127418e847506cd07660a68282810311e41c6405780a60764b4b80710912076481b805700a607640688469057e149c29782a301020cc2068c47b2c85015e0ec903700fa014c0ec80d100ae0afc03884690a4e0bec429800b0e3e0b9217dc359039e0b9640685350a5e48341df80d4854701f43b64057807601c42d2847b02c24a3c1c991bb2676533498182a300ae13cc13096bf23890346029803b057e01c403e83cd01a256641c6845b08720d1423485350802149c28f898507760fa40109178857f014cb1c81d883e71a64872929683b3076402988d909c9076602991e9012a3b3c02984e5017a049402984e524ce076473b83c92b4a3b340b681f3130a47c422d857310160f520f9cff307be38c20eccecf09ca014c05e812500a613941e481d90ac23b4a0ecc053079256948f8847309023b3426f8807125210741088d47229608cc28081d903e63b4475b872d04ba4832141c143073509d62af8f568483247c1f28550839f15f4005419f87663b7206ac34505b21594198405380a640dc06a40f7990a073a06ac97501aa109c07b80710abe3e4a07bc0d509ca01f402982412422165488a84270b2203dc13a8ed302ba08240cf4275805e04940ae819f04123b4476085cf07720f120cfc15d06ca208c766859305ba32f207bc4270e8e20f419e80f72a16067a104c82306ca049416e917e83d309741684103841211d206ac05300fa035405481032052073e81886a100e21074119855f08be1b7c14185b720b1040e642807081ab02540e780d51da63b3c0298037205201dc2db90331da23b3412a8125027a173c2c540d581aa39dc1b68437092e0ce420a84e907fe040c80f41cfaa661392094c809184502a601b852304be02a206ad1df00a7014c03891d112ea014c09480d500a601c404a856d0b5e38c206ac05300e2474402981cf01aa02542b0856d1cee0e9c2b789e11d9903560e7802f00a601c420e855f0d4208cc26e8501012a15842b685b729d20e9c1e7856f01aa1b7c766880308c65a520e7c0ed00a504a603880fd8b2a15b2076d46b00e1014e0298f5700a603b44ba8211039e04a4b35921113ea3d347aa8f51024a10444038f231ea2100419d8efb23ba055413a40ed80a63d4c07e812901da014c0f4966b0b6e44f47aa8f231e9a04947a8869906de201c2008d39067626e477d864b0d8d09d67918e8908ea3d420f4d11b01f904a6029846e81fb014c4ba40ed81da014cb16846e81db014ca9980950815014e0298e4d01da04a402981e901fa167420e82752cd63dec7b29225128a25449b0848f26ba0aaeb5a8e9484eb590400881ce83d3014c0bd40ed80a639340f4812900a605ec7c1841513ea) (q (ReplayFast.packedGroup 6 0x116c401807323ba0b42079c00f08d1039e429802d0d5a121204cc3ff0066026206fc02d07fe0db420a806b24064a8c29f943c813353642e783ab2591022e04c808b26220832045c3e90132015c71a8e4f2b4a022c7204099801e391a045c02d07fe4fa4721804923fa392c6d2812504ba04d2029c34d0a4900c604595a510321d346c693df088e0facb1892df242a130c073402d812a0264016803100fa037c37485a100a6042c0b086b526de080c079811d098a1124a9c86db257d047635a8161267614ec36d8c7881e705bc0e640c7917a204c36a91931f8646ea029c11d018e0264018805301be1684016902901163b440798e30823b026401895a512ea037c06382650d3a014c0ed8099006201f42d095a5082e1ba408586b526de0954022961f1199031e7608099005a00c402980df0b42569404593e902c2080c0928f2d1e46031c79240df81be015c79840df813200c42d095a500ae014c814936f1d2e393c022823d1eb1026604a800f0132015c7be4099801e3b34016803100a6003c2d790371c8e037c0458f291ea203cc7bc402d801e3dec01693e9006100b67b28053005a011401885a12b4a015c2088f8f1eae0eb40bc8f8302f60fac04a8ed32676116c04c8f8903720e0a04cc0310b424cec23e86b504aa43ec00a8161257e015c7c78053079e3694092809921b220ac09c8cc117ee3a5408e947d1e5d05ee01895a51eae015c7c785a100a605eca3684430e3e0f3c98d8f8883e7058c83541798062015c085817a818f1c9c98d403180a61224007846900ae11ac0f3902907d20cc4018828d008a076c12b91c90622242c0b388f903ea0f4c92b80c708de08f41a2405380a640c40bc41d1849e39620e5c36103c217a41248625072e084a0e3c3f108320f0c68a417982f2003c7bd4179a62205ea049cfc30a65014e02982d1001e024c78e80570396042e27885950836509cb2081612c8610bc25584c5070e0742049c41b001e1654049964100223c04278816121ee44ca049c0951d6d014e1688f0700a656940078f0080a7003c78080531e12025475b8f032cd659940b08efd1e0a080c77b89cd0249022e1e794c0803f0db400f40818b2a4ed4896948880ff390472185211c6901762a492aa804b0574104400f812a003a010c7830d563962007c02100fe020481b966b001e009402e808b0126042c7dc8e631f320ee4912894525063cf2085c045206e39341518f5681270084b3582870e3e3d941d9861104523cba045c05d004259ac04084010d2e1c84045803b07920e3c813903f225e171c12a813d0d8a26e44a8948103f1022e200808b101a02d2045c06b08023d4c0498f4c80bb009402e8021206e020402b8f851f1e393c7ac84df101a0544045405da06e020402b83b91f0a3e3c2738e4e804b0084b3590370b5e020402b903101be00947ac83fd07723c240bc8f30804b01140128f231e9a3bec02e9480804b009479282a31c7900961fe869d0216071c15191fd0049042e72180f31df9037e1e4892681170f2414390270e3e1132007c07f008a022c085800f08020084b3590370102015c0358f631c963e2c7c0836f08221a5ca42898509be1004406815101aa147cb148f54801f0114045810b0042369409285af079e110c20191cf0e3e59ac040805701be3e147b08f2b04ca003c2718e91225e055401d803900f23d4c7818255026b0eb4243400f8802003a06fc02100ae369409288070b5e0f3c2218403239e1c7c200966b206e020426f80df1ece3cc41b7825b03e5037e092857309be552c403840100d620ac15d8d3925ea037c1608e3d08c63c8a085c0210b5e020402b8f89239e36947c78f83024a15cc01090371c9a1414085815d02a20e7c5ff81551d29022e010966b206e020402b90312cca3c147b18e4b1f163e041b78f2d0a1a137c74984a5225e0ff401d8f5480ff015c010807f026a087c20c808b007615da045c2731d8e008410f82fb0116100405a880722d6049214ccec72b763b2210fc21f04e60ecc764427380fe3b4210fc07f1da20bec0458ec90df23b0209ac08b00fe0bec01083a707920f0c7638ed1082e01ac4ad89532d3a3b22045ced300fe0bec02b802100fa022c1e18ed1026a0ee4760827304ca40c41218eb7046e30d209ac02108a610641e18125042201fc17d841700ae3b1c19d803b071e0e3423980fb015a0ab4767848f1cee05b42b9882681173b2403f82fb00ae008476883b30c22022c818854681173b4401d83c9071e363ca0482431d6e08dc62d407f861e04d401083cf00fe171c494808b1d6e175c763408b81163b4a03fc08b1da60bec0108da5024a201c20b840125b626e44b1898300fd022e09a8021079e0bec20b805700fa58ccac3874b1d8209946d294d705321a747638ecf1d6e09cc0928ec907fa137c0ed882b075a474c0458c9a826b04d48188e7705f6105c76984751d8104d610f830f09be0084a5382fb082e3b1c7698ec106da0ff413292b7138e04d210fc30f09be0084a5382fb082e01ac12f92510e96148c10f813d0ade3b1c2288e30861f00841e793b51d9d0bee02b8ed485330db41b78ed8816b0a6405a4135826a0cd217ac49f01590b064c289b92b72427c72f42bb968e42245a142518802138c948835c80ff0ce403f8134843f0f3c3a593210be2485a0e3c36f082e) (ReplayFast.packedGroup 6 0xb41fe846301424a1c0bf8d4505be0e9c062417f88c60ff4050928709c648bc6a2817f11aa0eb47d880230b0226241738fb72af2147a19dc76d06ea0b7e0388088859b0d14237833b059a0fa4472922f1a8a23441d382df065e09cc9bc831c85bf3fccaf2410b82164de419f42cd88de118c1b683fd008a0cec16f83fb0d3a0d0c2838349032a0b321a4c46f008a14140b2925101110d0ea5883c707f24eec2ba8413091e152a19dc3ad1a8a0fa2192d19b230d0c8e27e8189085208cc8b9929d0121072634c8d6d09c60c92007c00f03910c560078dc08623003c70d430f801e371a0bac00f02e90c060078e0685ff003c6fc42fb801e3762162c00f1be50b060078d2c8577003c6df42b9801e36ea15ac00f1b6d0abe0078daa855b003c6d74299801e370a14bc00f1bed0a4e0078de484e7003c1804265801e36ca129c00f1bb9093e0078dde8493003c6ed423f801e374211ec00f1b9108be0078e188453003c6d8421f801e36e2109c00f1b79083600782c48413003c6fd4203801e389a0fdc00f1c3907e600782b483eb003c6ea41d9801e373a0e3c00f1c1107160078dec837b003c6f141b9801e37320bec00f1bcd05ee0078dac82f3003c7064171801e37d20b7c00f1bad05b600782ae82d3003c70f4145801e381209cc00f1c4104d60078e228253003c6f74111801e37fa085c00f052d03ce0078dea81d7003c6e540e7801e389206fc00f1c0503660078de081a3003c14940c5a6f20f0204bc5ff068502563ff945a811707ec0388341010b1cb4244407d9056104c2bd94f880d70d24048403d803600f202bc02b01890126028842501b1011600782c508c61022016c1d906b604fc1f64029883e0604b20859d284e539c78f965b04e2077425c81bc801f00a40078049005a1ad40e2402d809200a41dd8085079e003cad28f53005a095402280951d9e4c448e78f030e3e04e2022c045010a012401483bb001e00b403e816102b614c476781911d2236940b4812506ca0b74094404584aa012401483bb010a0f3c00795a51ea6168402b807d260a3a4402281611d9e06446d2844902d204942ab836505ba30940758c1d10be19d46104045810a00b40248029001e01141dd95a51ea60ffc1b685a10d2e105c03591bb261e1c7c8294085805201247c0800f008a0eecad28f53005a0254add8ecf2cd63d82039c15b0a722f62024c00f005a015c04b810b0116012402280d100e602547688097079e0212068c00f012e015c08595a512e9025e007809708de03442724097812e0b44007858d005a011406f8345260a116c2bc40df805a025c168800f222a0fa4045804906de0114050823e812f003c01c809521f60eda045c00f008a00b402b807d0422022c23282d9015e05f4afe8161068211bc86483ff100602d2045c21100fa015c007810b015e16fa042d3e5001d01ce1d5916506fa254a022c00f0052015c2358f850216025476a400f80ae003c7be8095001e11a4014802d001e3b347bb94272cd6106cb0783cf1ebe3d44add8f78805300a48148029206e04d2014c0970052447c039402980e6025cad28029082a00b402b806b008a02140b08da51d123a5c1178e92810b343c022c4e900e6025cad28029011600b402b809527d2369406f9311028a276447488ef1292011401680851df63d34adb8f5481bf00b402b8ed505323b42042c02d06da0ffc19140459eb2407c7c540298116021401683ff06da00a420a80f30d2e0254022816d01cd01160798125105601cc04b80950b4200b434b808b010a00cc1bc80290a7a015c0ad84f7038e4c140228ec90532116c1d680df1da20f3c12940f3812a00a417d408580e6025cad289750053025c02b904100523d640428097262200a402b8f08810b00a404b80730d6a09540b085a9082a00b402b80850e3e03cc34c8139074e405c4a6856b02223d2a09cc5d70b524504a9c91bb05724afa042c09700e61ad412a90fb002a05842d4802d0d5a111c22483eb23760e9c95f901710061eac86c89451efe4bec7f986990052022c02b93af1d0d00a604b80730d6a09540b085a9082a00b434b8085005203cc38f8447089254141d388031efd03ce01685d707fe0db403580f3261d00a6039806b012e05840168415010a08bc1ff836d2cd61a5c02286b504aa43ec01493110b5214f402b8f05239e0f3c0928efd0e3e54e441583ad261e094c22d80de810b01cc03e966b008a025c87d801502c241042d4853d005a015c35681251e9a20ac39182e51eaa0f3c8a0953923764afc23e90d925f6587c96b808481e7116c362902d0709025e0398135001e00b402b8f7d01e60494391882b2cd63d7c022809702aa3a3c0b8808504ca3ca204bc02d00ae003c7be81250e461ab48ee903f1e023d441d68096826b02540078ecc81e701cc0798da5001e3de2079c057001e3df404a8073005a003c09a8ecd2cd60bfc079413580e60ecc8b580f3801e3d7a073ce7705524822039c4e501e601cc29e802d00ae11bc23580e70076566434b882b0e464a3c1a0846705b101ce079804500e6022c016805706da11ac1a290fb014200e411f82d080e701cc01681550d5a003c23485a5260e535423e90d925f6005487d40738a7a214c03980e7805a015c356800f08de0c0cacc846880e714f40738155005a16c40799305023e)))) (q (q (ReplayFast.packedGroup 6 0x3347f840f9a632214407bc351012103ae0d68d2b07150376869804d03263c82062c2dd0b02313a054ce771d8e0434718407f808e01fc151810511823bea039cf7d1ebe3c047a8931b1ef100fe2db830b0c5a1152007c00f018a00fca4c80dc801f02a4075814b018a151435080730a4a08ec059903104a6003c0b882c5038a0414a878463036903ae06280f903b101ce062855f007e0374039964103b20a64054814b018a15142af803f01ba01ccb2080b30d4209140b2823324a2094c26e832711a23fcc8c282f7037901ce05480b3007e0374039819b01ee03ac928924304a6066c0c880b302960a345e08b71033646245ee82dd035216b45f040f7818a02a405982a702c903ae06286a10abe1b7c01f80dd0a8a1a842b685b7051e0482039c0c50a8a1a84119855f015202cc01f80dd00e615c4b1b80f703d651b40754073818a151435082330abe02a40598073054e13d49289243066e03e4075ce7702de03ac0dc8315040a0a3456240738b8e03142a286a10466157c01f80dd01f61fe4039803b292e5244a394073818a02a4059807281f7171c06285450d4208cc05480b3234a03ec039c0f903ea0c54039823e81f700fc9ab80dc81ef157c350825f2b5e490c36f40a9815205c4062803f01fa0372062c03f041102a605482ad038a00fc93380dc8153031407b80a901f20abc81481f481f3157c2a2803f28da0372054c0c501ee0ab407c819b01520504814830e81f3157c2a2819b015207c429e8191053206f4162816b05ee0a9c5e140f7807e07ec8148212818b00fc06280dd80e207e2062c50506f214f401f82ad041202b68ef80f6813b314c42c8c5080e70abc7c88e76807f00fc8188252807f03140ec81bd03ce02b40688257007e04a407c82972c6607141d6809d055a003c061814b0532037403982c4813b02b42919301013903e6460810500ee00dc156403f837a095c06281d903ce02b401f82990a460ab4007810501f2090c14b8237185650845bd40f9a9ae034201fc0d1083203140ec81bd0d3a0b0410880c3126a0ab448688eb2afa05c4184803f038a0654ac38296818b06f434e80ad01a201e481380c502aa07140948299032a535c14b40d9864a24d2056c25f04a603440568287018b40dc15681bd06de011c2868299225e01d400a803b02e2055c0e282c5075a054a056c25f04a6097c12a80d1015a090c14b80c5038a40fc933823703b2097c06882ad001e0a7c0828b7f118245840948c3908a60b72062c297037a076c34e80d1032a0c5c14c83fd223e0b12056c1bd03b6097c12a80d12c66535c0e2812906da0eb402380ad055a143414c8da503b20ab4082800f05ba0d940628b9902e614e416240c5a8420f3c65440ada052477c04ec2c5041e0a62012c4131551007e0688003803e079c0a480350d5a1ba401281050006090c14b85d12b6e08dc094809d00764f6c05682f5095e12a40b88575170d027614b81c50c0a07ca001c149004a041401a814d003e066c20080c5038a118c04e80031296049480d874f1b1a063a062c149004a041401a814d003e066c20083cb23e2116c00181251b2605c40c789851312002446a8056804b0ab401280b5a4ce0712012c0b502e2007c0a480350836066c28286ad04ba450c14b859513e2009205ac01f029200d42008697016a07144068fff21da0cf205ac035029215d400f84010d2e09744bf82d50e420f2c14b401f829203640e28035016a0a640a182df101a0f3c0de825b01f20bdc00f856f039205c438f81fc816b094c01a80d9038a203420080b5052e052401a814f23be40bc6d282ad04aa031409240d9829200d434b80fb029e2034813825511b2036426f897f03be1c8478240fb837a529c14b8721029200d434b86e904b635b44bf89b902e22544a4080fb025105260a4833f007644bc0ec433f83b2052481b82ad038a44bc01c8075006a10041b681710826137c129809d128a05f687281bc829300d42008697053201b4271817d03b240dc4068149055a07141b696b508c64c741d38403280d0a1eb35812882fb0a640ec8035101a100434b902704aa05f4363871f050d05f601a8149101a00ec271806d080226e44df8a3525fa406c28f845b27b605f20efd02704aa00ec1e58d51067e47c42e3871f08b6544c0ef433f87964832186c36f081e440201ac2c50d2e569401a815b02c2058c18683cf038a0a640ec82ad06da0ffca8a93b502e10cee1e793b4861b569416fc697038a0a5c39091a904b606f201ac03523ba094a01ac03505be0b12173c2550d6a076216fc63303ce1ab4ad286050486174411b95b7038a04a40f9c3b90786316201ac035058a56940e24035858a0a5c2d083cf088610640f980350d2e04a40ec83ad0d6a473c12a871f2ab507ce16f83eb083207cc09488f305590b7e1e785a10885031623180c4859b344c21f8d00801b1dccab0400988020034004950c83bf10048ce8516831f0764902817082ff095ca21410b83be434a062c58326bd02be08a81a7036e0c34614409b831e02ba016c369018a11bc1f4802d09be15d4209809b2a1e4ab44c283a7075a258ca15832e805b11bc016808900b20eea062c46b08de01c40448368805b1414237802d059a0cec062820d008a07e40bf88e51a8a05b41d383b9296e042a062c0c505be0fda062c33b0a0a) (q (ReplayFast.packedGroup 6 0x34a002c01d17ca06042cc8567093e45341f98c63235e0c1c04a842908d211ac06480cb08de00142448055068200ec7f240cb800a0222064c48f09f6032423783fd01dd01060208095856e0162020c10d0302167c8d784290196043424f80950082167c4298181033614f408b812101c20f4c12183d119e2317c6098c5718aa13fc4ce899b13ce23c49d582a1054a05d2070c10d0302167c8d78429023e0484086849f012a010400e91f301c213f42788005011210c41ee842d0842101c77d83a3061a0caa070c1170b3e136c0c091af085250dc0704121821a06042cf91af0852047c8f84117821a06042cf91af085212ec9f0410d8302167c8d7842927c206042cf8567108210a48d780e19e3e4be204ac1810b3e46bc21494e727c202543738351021a159a04ac59f030246bc9d68429065901060c0859f235e10a404a804104224f84086943701c1043625c953881c306049d692f880830104818811701121012065c4af27c10106086847b0082043404a801d093e12b425580e10bee045c14487850022032c34441178302167c214810d012a12bc8d793e081c3043404a801d095646cc24f844f0302167c8d78429022e038441c80c8821b02540c0859f235e0074214810d24460c1c24f8fd3233e045c0708839238a0e4408fc4b927c1045eaee850906e210ec2888da31df21452086d031021903be1a2846b05b20cc4a9384e30c7e53fa02cc05925e10256978859f0302159c4208059809e089c00ec01d009203ba00ec01d00e2043200ec11709fa13748cf92f1003a004c0c0842913e616746ab936d29ce15b48d7871f00221c24b2d84b9096e0e9c13180952c7e07340e99025027a40dc03b825504c250fc2e380591eae044e7a88f23004a3a2202cc823024a057463f815d005e01641fe84d7070238a40898e3c822f060408b859d1fde355a08bc285021b022423740ef84220dac0c08599235e0c1c01d963f25e2598408b801d238a420a06fc42909e211ec900915d0f520e4a060c00f0622053c0a882fb206e0ae2025c04b170e10fc5c680df172221a406040df80962e1c21f8b8d01be2e4c4298fed16ee13245c78877170206ac276900b0a9e0d1c2ce8281170a09dc80e870b01de2df45bf8b8b04f60b4c0cc40df90ba03062648b8e809703045c9885910be219c5c88b8f00962e02060c3cf0ade214c06087ef021a047c20e8b8d265e037c0d180912cfa2ddc0d381d303b1047e43a887b171e32645c0410da70213b45c788791701037e20d86ff0ada08e412285590ab61eac3d084d481830f242b78853172221ac439886f171e2e045c684c32bea34ac1a3843d053a2e0c5c4876f018208b4287961d1b224a24048856d01be08bc2e7831081fb1b64a0940db8772351204ec09d10e6219c640403f850a107c22290df0a020f3c350803f0b6e036a07bc41f228103967dd8bb281b345cc94c8c6280cb107c03240d5806e3132069c84b031a03da061c41f2c9901161d68128805b00b420f800f005a107420f82ff00060822016c0ab0186034c055802d02da122413984010d3201bc00f81f9084607bca528945003e07e421181ef0802100c81b820d00560354133804523b5035681f815508ea1db2016c0d30156100c0728489005a0404141402d805a10ac2019037020201bc23a839b06ea03541d1402d884a100c016810108ea0d52016c6990802137c037842b08060dbca5283e711d6036481b8101005a0fda06cc4010d320d3c4c289b90802100c080903f204e04f412a880d06360f3406c40e5884a10ac06980ab08060c7425182f9065e40dc08084df08021a5c1b7804707f60e541588147173e254c90489b9130a150c9e283a7075a0cac8138255101a036628f909f0d91034e00280ab018759bc1dd4005a06e0012055c42908360342052c1bd04b6003c17f4059904605742c985ca804b0bdc0e44023881a104c7b34015800a40dc1db8331000a40a41088049001e001481b846f06da00dc00a80710a3211a4232846b068a086c1fe84e30d3a00941dd8429061202ac01182d104be17ec02c834103960d3c3c482d9052a55dc9bc85c1042d0166271807108d6119410894b10bc20b64092840f1016160405240238d3a0ff412b819503820d04a5882d8800b40c400a80710092008c1f4805908de142c73b82cf06320aa41b68935051a095c286890b11aa23e4002405985a20cc41f4801500e2003c02c919f077611aca02834480b30fa400a807108d60d1410d80d908d100b6af28374804701c400a846b05a20cc41a280c307d100568ef8049001e040400a8469005a0eda00ac15b09ee008c9858015255d008e007810100b240a40ad925109ee11fc024846f2a2e008c08f405980b2003a011c4c109ee01c427584bd097e12a41f783652776008c06993a7026d008e0728023195232bc6588cad10aa3eda011c321199633945d48fb7004602ec41583f681cb078c1268fb68093003c024841f293e0f24b0190268093495c01d800f00e203940c1842509420efc946943504d20122072c0fd090645d492b9031206e01c423280e50a3211ac1a082d905a20cc41a2821b08d2520412b869d09c60ed207ec0fd00e211aa07ed25720620f4c1f4834105b20b44198802b29020a347fe817e804f4a9c043848b21a604ac115802681f70d4406040cd883e) (ReplayFast.packedGroup 6 0xeb40cf40e19dc60ee476c40db859a218466540d38e4201ea068c0030126107c29984d504964bb425340c1a992000a05fc80d08021a6417b89111386263c3648c870a3d02f61599276817742dc00140b9a462000a05ac40107aa43b436040a99ed23142052c2ed05de135204dc10100050256001859501b1023e30180028107000c07c921d0ff204ea035c06b000501ee1d994e480cb000c0268185011900d6200810e8043000c01988d90b2a58f477a8429000a00844d4807b01060cec1218035242a181404a9117276a111c09290a101a61c7c0cb80732bea019201ac083011e00d404d80a5015202d471a80db1cf902d62e98237179d02a677d8e41046e04145e584cf16dd02961dc83b31e9900d67258f551d2600d47b1409b80062f445fe80b7293616043a38124811f3c047a88f790ba62fec0d981b716ea53cc5f54083810659dc723408382860534714407b8006001401089a91cee2364b1e80331d6e38c47668ec71d92118c0a384e300f63b44ac38da51da6020c092407b8006001476389a908520eac0548167223101d602a8ed080cb160419984cf07160184022cbbb1772216c5d04035875a3512019d1dd0043000c002806502c9007e0328002803b000c16d86a308520c24278858f21ee084400e400f801e001476040198efe0082007c0051cee001c00782a90006028401782f70b1e13c400293e5074e00646be845b1fb2059c09188e9129200ca00cc00309e2020407093e5074e163c6ab842901de0844050800500320bdc16d869521ee200c6738891113250cc2b18167097207b4091826311da023c49b8043009e0ca401a82c9051608d4179401984b63b4a007c005205238c2003c007001e000c0028e77003e163c21584f121ee0914353801904fe360ca6293e521be00447f782390e020e9c93e81670ac6023c14d8365097212ac25b849b00ea006c0098043027a452c40187ad01c60bcc11a807704aa38c47608035805e0bdc09388c300d20bdc050812311da23a449b8949065202fc019d2a31da5007e001827f0111003e007911b1d9d003e00180710abe52bc76740079eee0014766400381a200d41e7800f000e007c07380032006080a003c035014a00cc00380d124ce01ec02281c480f7001c81b885306ca003c282882305f604e406093bd101616ac0ac807b0479011600380d1206e214c1b2800f006614144118035079e084440380030412076416e809b008a332a01ac035052d01ee0c8816b184500d601a800f003e049417f8007006e40dc01983fd100e173c396901f129a252c2b5901b0d86095403d813d0482076201ac007016a034200fc0d10b5a434400f4033858a40a4003c007006a034461b8032806b02e4019801f0abe03443a38035000a0ab40ec814d0056071417f8297024a118c1dc8108817300cc46c80d0806b034401a8032814b034401ad211003d00ce01a8033028a0294088840d06de001c26f8229003e034400783010b6e10040e38573100e00ac02380bb0a2e147409e80b923ba093c8f08292817700d40038033028a0294088836f081a003c180840109be2614872829280670294003801f00660ad40bc80bb02d20eac912894d0ad6003c09c85cf01a20ff42db81c3026902eea9980d08067137c0198265081a003c15c80d107fa16dc15d8807017654cc10f40bb801e0ae41b685cf0e5a161c0bd403382521034231803301a2003c1fe83ad23b625144a5901b017616dc08f40bb81a2003c4fa82ff08c6137c1fe836d21ca397c07940a5803e03441e185610176029406883c3000e007c9be80bd005e0ee41568171023f118c956824908820bea05ec035038902eeb3580d0814b007c1088297013703441e18627083a34543a2861f23da09bc8ad839d086a12cc2cb4007800e0b1201ac171003e026c108803501a2001c007803b074240fc22581bf02c900d601a81288137026c00f4035800e0b14068801f017a00d422d840d06de137c04d800f03b20bfc09282ad029a4aac200817d1309026eb4b80d0805b15bc0168442806b4d5c0684007800e56940684007838a00d4068800f05ce076415682ff0b5200cc1ff81612622000c12982090bae1074b128443052e181412183a7203e08dc18b89d5129e2f3c00380bb247100d6156800f038a034404d80352a660bfc0b88297223e407caa98298806b082406885050069026e04d81c5060a034204dc0d1003e15fc27880d1083608cc00f86a7058e026c34a829701a213c420d858f001e43dc108807510060bfc1d6802f0b9e0294879409b800a084404d8128821f17440878584806b00d417f401f8412003c00f82fe822f107c0468ff1234609ac013410d8c5e26b40278ff081df062c38840e18836063442094ec8197163ca62841b0312318c9d68e7f012103260368250818b104c19c40958d42157c2b682bd050242dcafd4093883e08ca00ec01d103201d62d0809280d707dc0c3806a80b316b4ae54055846e3ada014c015001e1654b1e8633000a355c818874d04860d9402080291d91010611b8efc805303140924005800a0104143800500ea0a6402a81c500520eb481b96b50559015646c8041800a0342014c029000a003c88d4029800a0b1200ec2d70422106c278823303a209e2002c005008200740144005800a0154422805880ab007400280410852))) (q (ReplayFast.packedGroup 6 0x40c40f380110256000caa4911f0182168438f83a700c6009c125852902be00cc11981570d2a00343a980190d56220405889fb0ac653b4021848f02ce013c02c91a91e9a3c8c7448f59009a520202ccf571eca3a547978f8f29b20bdc22e404f9f123d8c7498f8b1e5a4f14026d36712a50036008812b0466003412585b7030a1bf440f82dd0ac61eb43d084b9024a03947dd8cab1742333c66a8637020d009e031812b0006447c2c885a10182552401385b7030a0d9409280e7191e133c02c402780c6000c060812b223e164401c814b2a921c7c2d0902f2062079c3a9804d10a6009c027818909e24a2400c86952a9e04e425580b10ac620a43fb888d0d5616f44fd808700ca4ffc035808303620184627408397622e1c5dc8b97176e0874b34406b836606dc0888b9502122ea45d38b81043a119cac44065822a06cc0804027a06200e40a5812b000655243a9810d00c6447c2c885a1018247746478083110e133c2618d7d022a02bc0d981b7004e2e540848ba30dea2eaa031c003018204ac00895490b4240bc12a903100c6038c0a085b7030a0d94092804581ce435c267804500c202741c5404f82561d4c066811f009e0372031c003223e00442829031006614f40078ec6806704ac12591dd20625ab429485a1223e00e40a595490066323ca6f9345056602f409d80d080670044818812b23ba14a4119800d04965ab42d0911f2a9200cc355814102761c0405e8133048e4992019c03902961e0c0f080ff042a03ec0528246801b16f4b594003807240c481791dd002200cc001806309a204ac0b280650296004400684a72cb24654070825500d61e8c30085bd012604bc04880db026a038e7638ed31da2450c76a40db8256020c048816d00221e8c30085bd0f7a038410882c904e20bc43ee83890e12049405f843f008a018404e80ea817f0574053cbad18c1020e0bc82eb06bd01ae035918901060d92031c0390296004400180e1025647740b28065006640bc0a98063258a466407d90d7017e03cc09280a701ce038c21f808f819e332406d4063806604ac8ee816500ca054c01c814b0022000c0709031205e018c0358c8f021649940468133025e08cc380817d099205d2035c12b017e03cc09280a701ce038c21f80cf02ba036a031c039025605e41b296a10b6e042a001d02f23ba04ac0b28065006640c400181530262018c64793ff00d605e4b50406b825602fc07980a900d610fc06b406b81ce0492031c12b00ca054c035903101f2023c962919901f6435c09580bf01e60b74092815d00b2038c5d48ce5087e018c06d408fa06203e401c812b021616dc047413182560594032811923120bc4176813082a700e40a590310256092c8228823104a16b42db87d10ee61eb4253810b09aa03ec81c4003a05e4774095816500ca00cc01c814b206200448ca82010416596400680ff01f2000c08c918905e21344098c12b025202fe2d685b7017e229a094c0f30152049426580e681f304ac0be81750b5a132407983651046035e053812480074654095806b0022000c30096b30f46023c041c5ad09a9000e095806b0ef216f489d8093011e04bc09885b702da024404181dd0b5a084445387dd0006013c0a980ae817f04ac07c87f70a02024a047c12b01e60d94054843f00b3049408a81b300890046a4f8011033604a40249027207e46541e4948d02f6023c02c80d7017d045e93a8e928007045c00140c38186000a06ec0dd0005009e0138002819b033400140f981f2000a06cc0d90005032e0658002831f0c8c001405980b2000a0c6d0d30005062e64f800281bf037c00140938126000a07bc0f7000500fe01f800283130b6c00141878926000a0c2c2310005060e245800283035a9c001417fa19e000a0becd57000505eeae5800282f315340014175a00e000a0b9d351000505c6a54800282df50a4001416da75a000a0b4d4af0005056eb10800282b345c400140f581ea000a0abcef5000505561488002811302240014153a346000a0a5c3e3000505269b68002828b4ff40014141a1be000a09dc9f9000504e67ec8002809f013c00141378856000a09ac26d0005021e043800281230244001408d811a000a099cff1000504ae20f800280a3014400141298006527c2f785f3079600440cd841f207e47c4803936d0a5a04a43a78679017f0d94054c2dd02ba02a2008c0032c4e004205ac4e3017d0046001801107964db41108ecd0006004420f83cb088a1d3ca4f94a30bde171c38f936d0ade47c422d903f027a3b4c76a8697016a201c0924011879200ec6a38003083e1114a4f838d0f5e00440998233025611cc8a5412b8006107c222949f02564db42fe85ad0ea504ce001841f088a527c095936d071a1ebc81f82210bd6004491b926702c904ae813804904c104a644b852b0ab1049e06d8d04808b01140938bbf10e62eaa093c85910ce2ea2086c10d0005048e6328c770a82319a090c3f51f11047e001854d2a52229c1a980908217000c10a92650215013600182c3009a434a080c115021204442338ed11e5a040474941119e4a3b240808e8a82133cc474b8ed502030bdc0db8b9c81f7000c02782251fe103ce00181a301f60242077c00320ba3fc2073c13301c7038c435885f10f23392071c0e310ce21cc69340e399c2216467140e181c2) (q (ReplayFast.packedGroup 6 0x44005809b076d002e00f80150022002c23480710912100400c83e9029a1194108833100de1a6400d817f05b255641e683bb23e2137c2ba94a523b1006e008834103360cc4005846900e21224200813708ca084400d892923e21ebc239914b046600a41688187021e1c7c0138085034a0492014d03f002200646c4850102c9006e34c806f207e004400584690032066c1df82d902ca15740c783ba802b007c008800b08d211ac813801504aa1224200869700360d043908029077e0b64a408953218a4552014c0110682002c234801509121004235801907d2053449491f10b8e116c02e947f060626e40b8895129020b6200dc011002a122434b83cd2bc247c4168845b0022002c234801907d2041449485c702ed002e0088029077600641f4803b0016116c47292af0689002e01d801100520eec00c83e9020a00ac0cd8465042247c49e383a706e60b641b78047081a002c26584b9260a56641a2806d014249d447488c512aa22c403493e703ae0f4c11180f121ea17ac09b81832342006c22c8096801700441b982d9278e47c400a8029006a11ac00586770ea9002e00884890776002c17283cd068100d60088015005200641f4810508ca084401a96610022002c4298137033611dc019827c806b004401483bb06e60b64206804723e20e9c9e3801907d204140158465042219dc1ac85a326de0d1493a88e9118a2554034934b07a6123c87a85eb09aa46844489270805311ec0088015005206249e385bd01561aac125928880530844008846522be4f1c01d82c7002201c42c682fd01bd007e237803f2a66010c01e8f57006a3d34237801f1ea23d5406083a7008e00a4814800d1e463bec09682588053007c7a880431d8e0414014403f808600f47ab80351e9a11bc7ac8045007e3d52022c01f1ea2056c2374043803e3d4488d803d806a3d34237801f1ea204ac01e8f530b4252e47aa85a70ada04947ac89cd1e4500f6237801f1ea2007613f801c806b11bc00f93e91ea100a68148e40803f11bc01a801f29a63d3200fc035000a3b1c01490211fe611bc2ca803d0ada3d5c791801f1d12050c081401f88de007c01a403d806a11bc2ca836f000a3b1c014895102563d64a40840f1eaa52e46d28f57024a036434b80c91d1100d601a8ec700523fcc81b809b1c823a248c382f71e4500d67a9803500523fcc8ef8e892afa3c8a01ac46f006a04948b5803c806b3904082804308de066c0148963018a3d6479195331eaa00341218efb046e00d40be81750996012a01ac71f006a09d2021c46f09be00a4095816702d602ec048808d1d123d34131801323be0dbc20680771c82095401e812505ba202c0218efb20623c8c7ab840121c9010e0149021051a0b2c1eb91ef1e4500f67a6846f033636942db8f55001a01fc7ac402988de04ac01481250b5a00f48428f56807b11bc01481251b4a3d5401e8f59008645ac7a6803f800256dc77d4029807a010c763898508de214c0148f5706ba3a2404a8fff1ea500a60218ec70b02214c01e8f5908de04aca5c8f55007e3d4c2ca94d300520434308835706ca334201fc03d1eb211bc09594b91eaa1c9c0218ec7140a20ac238403d80863b1c282846f025616dc7918125007e3d5c13a94b90ada1a842b0903129d23d5426485950712053c12180ad016e00f40b2403f80863b1c4c2846f06ba00fc744801f1ea5010e0028f53008601140288f4d000a3d4c26f846f1eb201347ab8401009e04946d28f55069e3c8a027c04500a201347ab8013000a3d4c4c289e91ca501367ac8f4d000a3d4c23785af0256013a022c0051ea611bc2d7812b011a05cc0b380431d123d6403680451e9a01347ab804fa97206047aa810d024a03cc15f404d800a3d4c26f846f080222cca4e89931eaa031419a4045acd611ba021c53d0a0a11bc09585b701e63c8c092803f1eae09d435094b929d251cc2aa86de807f11bc4c289b90256100434c8e53100e04f403c903304aa3904363814d0e3e51b4763403d8abe00fa01cc015011100ce38f81cf09de009e38f80850015006681b83b7002a0224237801908d2053c01392b30689009e00a848908d20224012846e8033006400a808908de484c232821102c64c0410385eb04c1006681b83b7003200542448359024a0fbc1b2808b10123374411951f02c60b841a24019802a022400c4025866214bc05a4019a59a11ba000c011205e40c401c814b001a40a48ef8019000205042db8365004a0614092815d006615bc21f8595004e06bc96290d72072064c5bc80e1024d00ce0228148804f003481480010b2a009421f856f030a40bc2db8365206200e400c812b0296004401384cd025203840478124804f02a407080be804b40bc00085b706ca40c401c800d20520064095817d02ea165426480f301ad000681790310072003481480190256000404080f306ca1d4c0be81750992035a000d02f206200e4006902923be052c12a91dd027a00442d6817d02920e9c0128001008e3d8c7b28f6729863d32012c71f004e3e247498f2d004a3de2013c71f002204ac019802704c602440b380592352044a019c3d72a963d947978f8f07ca0d3a013c0271eca01ec7c74027a3523d340698f58803304ac12590451046068441285b70f5a042c07d8247007a0632006c039029640bc12a91dd027a) (ReplayFast.packedGroup 6 0x1002202e4001818b07861c140ba4003800200441e181548003002400380110006477c81b800500160004007800d1d263e2c7bc8f05081e0ff41f08f2c801b00240088003206e000400482430022001c086800323be00140958591001a497c8b78593189100360078047001a001c001803700ee09548ef800b07fa004c7988d8b1e11004e00583fd0a4239f40e08ef6801f00340048003006e01dc12a800500163d7c7b18efd07fa010410c81db1e490036004800b075a0ee47b14009800e0044001803700ee0954819813d23be40dc002812b00160db46d294b9079e04941b2808102ba208c0ba814901861c7c2b78009075a3d7c7648f651ece3a2c34b910f019100262b783cf024e133434180a6800f0044a998011000640dc002800700020352003c01100160de42b685950159001681480038022000c0058e43075a04ac1b68005024a001c725815b29720f3ca9980131c8e3934040802d1c9e38c41fe86971c9203cc207882b09be2c640ff892b033a16ca003c0030016390c1d6802f000e393c71e80090b8a3932004c0031c7a002c72183ad01da40c472385131c69001e00595bb0e4e4c6c72690311c69001600880031c86002c6d285ad0b6e392c0be8e4f0e9a56ec72640038006002400280b3002200847bb4005801a00240018005002a002c08d8007002204ac2d0815b088e1c7c0078ecf1f0a3e0498d93111e05003e008800b003a003a00ac009001a00140508011008e002c1d6819b020a04fc00a8017003a056c7c4800101d23c1a00bc009001600341d68047000a02840cd8105027e005400881890d2a531438f800b075a00440ad800b07fe04fc0cd802f000247e4b5b8381129a252c2b588d70d820c7c8a240158022056c7c0800100b6019c781400580160eb4002819b002e0044005802f298a032c0c4871f0d2a00740ad80011d2a5adc12e8e7c800b004400a8005019639da00bc011223e3a4200ac0111d9e0564748400d80063d7c00880091ec2032c74594c50e3e13c40498695000a3b24005802f003a056c7b28f6307fe407c2e7894d129615ac46b86c10a6e4b92004c00300123d7c008815b0012000c7af80110b42004400180091ebe04ac005800d07fe3d9402990310ada3a2c7928efd280a3d9a006c011000600247af812b2a921c7c7b1800d004615b47928f652236043c0008efc801b002400580031ebe3d8c1b6800d1eca407c9b789451e4a54fc745400d802204ac005836d00a615b47458f252b3e3d9a004c00b075a000c004853d01660044095815b079e3694a9980131d9a052409280f31efa04144158baf01ea133408c82e905c633340678cb506263242004c011008e002c1d68003016600bc00480151d9a3de4082800d1e0245bc2e98069118623dc0dd8f28802b002c1bc8011025655241d680b3001216840068243002a005c2db855f024a181400c901f02423b4c783857b0ba6319a00cc00b1e0a405c7c44017802a0044059800d0b421c7c00583ad223e005c7688f051f163a4c80b807d1f1200c409240178016006400b8e7d26363a5a00cc00b1d6e4c6c76a4017808e002c1d6802f020a49d447488c512aa01a4a4082371e11005600889451fe6254400a911f002e520476a92751d2d005e08b8ed0802b25147f98011016600342d0800b0abe061400b8075002a49d49b78e92802f0de430283ad008e10344a289510732123c4a788c9048600bc0348123020a3af200ac0110b42015411b927526de39f2009c3cf02dd0026008800300160de410880091b023de407b85a902d21ad487d8161262203f4009801701de446caf880c68013103402380030012005488d800b1ef602647be40158022043429e812b00160de40c09031024a03cc00a871f00e603dc2d490fb02c2047400984c502661b940ea4015802205a468f8f7c801300448e8809b00160db488d8f7b1d1e3ca41ff901f09d2140a001c0110016000c1d383ad001205bc76440098016118c28280110166008400183ad1ec20ee47b18da5024a04aca5c8f651cbe262446a8985074e053402b800920063d9a001c505002202cc010800b08c600bc912894f1192005400c8ecf1ec204140a6804700d2000c4d883db002a141400880b300420064767814d00160ff4231810514ea48944a7802f11923d84023806900064dc43cc89b109c2252c46b8057013e028c4a2895126964f9c6bd8d77002212544bd89970c1e184c7c095331f09000e0088505004200b41e7800300bd006600592251296406c4a283fd00220db4a8784df1d92011c206801b0ade15cc0928da51da20a8c76a856d0031006e1d7800a80333b048728ed2802b002c28280110166008404d80152d6a3a4200ac0110016026c0a88499024a060400592251296406c4d282aa802300e4005c01f0022002c1db801501360d1200ac01f00220054235800b076e00141dd801907d201b4274801b08d2051c01284890802009c1a0875500660c0ca4e85731056394c16c81e5130a0514526950c804f007c008801508d600942448697003611a400c83e900560f34af0892923e207a416840258092007a00dc01f0022002c82083b6802b007c008800b076e00548208468802b007c008801907d200541a2814700e200942444015803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41033 : (runProg 6 (evenMask 217) (s41033,get4 s41033 0) p41033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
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
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h8 h24 h30 h68 h70 h85 h88 h94 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s41033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3155,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z916,Z3885,Z916,Z916⟩,⟨(R u37 Z1913 37),Z5177,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2588,Z7129,Z2588,Z2588⟩⟩,⟨⟨(R u8 Z309 8),Z3292,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),Z5417,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2690,Z7312,Z2690,Z2690⟩⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,⟨(R u30 Z1501 30),Z4540,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u101 Z2322 101),Z5786,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2836,(R (R Z7506 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨Z759,Z3724,Z759,Z759⟩,⟨Z1735,Z4941,Z1735,Z1735⟩,⟨Z2451,(R (R Z6480 u24 24) u88 88),Z2451,Z2451⟩,⟨(R u121 Z2941 121),(R (R Z7678 u24 24) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3207 u94 94),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4092,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1995 101),Z5265,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2630,Z7164,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z411 1),Z3310,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),Z4352,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2203 108),Z5578,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u101 Z2729 101),Z7365,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z637,Z3569,Z637,Z637⟩,⟨(R u30 Z1519 30),Z4600,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2355,Z5869,Z2355,Z2355⟩,⟨Z2860,Z7560,Z2860,Z2860⟩⟩,⟨⟨Z783,Z3763,Z783,Z783⟩,⟨Z1814,Z5005,Z1814,Z1814⟩,⟨(R u108 Z2472 108),Z6614,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u121 Z2973 121),Z7744,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),Z4152,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2058 u102 102),Z5352,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2654,(R (R Z7228 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z478,Z3351,Z478,Z478⟩,⟨(R u91 Z1389 91),Z4416,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),Z5671,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2774,(R (R (R Z7411 u24 24) u85 85) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u30 Z674 30),Z3619,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1580 91),Z4664,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2388,(R (R Z6301 u24 24) u88 88),Z2388,Z2388⟩,⟨Z2888,(R Z7607 u85 85),Z2888,Z2888⟩⟩,⟨⟨Z813,Z3816,Z813,Z813⟩,⟨Z1847,Z5060,Z1847,Z1847⟩,⟨(R u121 Z2529 121),Z7053,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7804,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3271,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z4216,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2134,Z5380,Z2134,Z2134⟩,⟨Z2674,Z7261,Z2674,Z2674⟩⟩,⟨⟨Z508,Z3437,Z508,Z508⟩,⟨(R u91 Z1422 91),Z4476,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),Z5750,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2802 u102 102),Z7453,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u70 Z712 70),Z3666,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1654 u88 88) u94 94),Z4716,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2427,(R Z6426 u85 85),Z2427,Z2427⟩,⟨(R u57 Z2918 57),(R (R Z7655 u24 24) u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z866 65),Z3854,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1882 37),Z5120,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2568,Z7090,Z2568,Z2568⟩,Z3100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u30 Z3173 30),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z3910,Z926,Z926⟩,⟨(R u37 Z1961 37),Z5184,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2592,Z7136,Z2592,Z2592⟩⟩,⟨⟨Z345,Z3297,Z345,Z345⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4292,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2161,Z5428,Z2161,Z2161⟩,⟨Z2694,(R (R Z7333 u24 24) u88 88),Z2694,Z2694⟩⟩,⟨⟨(R Z588 u44 44),Z3519,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1505 30),Z4556,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2332,Z5834,Z2332,Z2332⟩,⟨Z2841,(R (R Z7510 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z765,Z3745,Z765,Z765⟩,⟨Z1754,Z4946,Z1754,Z1754⟩,⟨(R Z2460 u44 44),(R (R Z6486 u24 24) u88 88),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7682 u24 24) u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z35,Z35⟩,⟨(R u91 Z971 91),Z4108,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1999 101),Z5296,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2641,(R (R Z7176 u24 24) u88 88),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z437 65),Z3314,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z4368,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2250 108),Z5598,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u101 Z2740 101),Z7372,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z643,Z3575,Z643,Z643⟩,⟨(R u30 Z1525 30),Z4616,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2365,(R (R Z6121 u24 24) u88 88),Z2365,Z2365⟩,⟨Z2865,(R (R (R Z7572 u24 24) u85 85) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z787,Z3780,Z787,Z787⟩,⟨Z1819,Z5010,Z1819,Z1819⟩,⟨Z2476,Z6624,Z2476,Z2476⟩,⟨(R u121 Z2977 121),Z7756,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3258,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4168,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5358,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2658,(R (R Z7233 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨Z483,Z3359,Z483,Z483⟩,⟨(R u91 Z1393 91),Z4428,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2266 108),Z5714,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2778,(R (R Z7425 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u30 Z681 30),Z3635,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1590 91),Z4672,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z2896,(R Z7611 u85 85),Z2896,Z2896⟩⟩,⟨⟨Z822,Z3822,Z822,Z822⟩,⟨(R u108 Z1855 108),Z5077,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2544,Z7065,Z2544,Z2544⟩,⟨Z3074,Z7809,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3275,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R Z1173 u24 24),Z4232,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2139 u44 44),Z5399,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2678,Z7268,Z2678,Z2678⟩⟩,⟨⟨Z512,Z3445,Z512,Z512⟩,⟨(R u91 Z1426 91),Z4492,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z5767,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2806,Z7464,Z2806,Z2806⟩⟩,⟨⟨Z726,Z3690,Z726,Z726⟩,⟨(R (R Z1658 u88 88) u94 94),Z4724,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2432,(R (R Z6460 u24 24) u88 88),Z2432,Z2432⟩,⟨(R u57 Z2926 57),(R (R Z7659 u24 24) u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z885,Z3861,Z885,Z885⟩,⟨(R u101 Z1894 101),Z5138,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2574,(R Z7099 u85 85),Z2574,Z2574⟩,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3187,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,Z4060,Z931,Z931⟩,⟨(R u37 Z1971 37),Z5192,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2600,Z7147,Z2600,Z2600⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3301,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1347,Z4308,Z1347,Z1347⟩,⟨Z2181,Z5472,Z2181,Z2181⟩,⟨Z2698,(R (R Z7338 u24 24) u88 88),Z2698,Z2698⟩⟩,⟨⟨Z603,Z3525,Z603,Z603⟩,⟨(R u30 Z1510 30),Z4572,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2342,Z5849,Z2342,Z2342⟩,⟨Z2852,Z7526,Z2852,Z2852⟩⟩,⟨⟨Z772,Z3750,Z772,Z772⟩,⟨Z1762,Z4950,Z1762,Z1762⟩,⟨Z2464,(R (R Z6492 u24 24) u88 88),Z2464,Z2464⟩,⟨(R u57 Z2949 57),(R (R Z7686 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3233,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4124,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u8 Z2021 8),Z5321,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2646,(R (R Z7190 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z455,Z3321,Z455,Z455⟩,⟨(R u91 Z1380 91),Z4384,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2254 108),Z5607,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2758,Z7376,Z2758,Z2758⟩⟩,⟨⟨Z651,Z3598,Z651,Z651⟩,⟨(R u27 Z1558 27),Z4632,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2374,(R (R Z6186 u24 24) u88 88),Z2374,Z2374⟩,⟨Z2873,(R (R (R Z7576 u24 24) u85 85) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z794 8),Z3789,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u4 Z1825 4),Z5036,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u108 Z2480 108),Z7043,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R u121 Z2981 121),Z7772,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3263,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1066,Z4180,Z1066,Z1066⟩,⟨(R u121 Z2096 121),Z5371,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2662,(R (R Z7237 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨Z497,Z3412,Z497,Z497⟩,⟨(R u27 Z1397 27),Z4444,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2270 108),Z5733,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2784,(R (R Z7430 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u30 Z690 30),Z3642,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1597 91),Z4688,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2412,(R (R Z6354 u24 24) u88 88),Z2412,Z2412⟩,⟨Z2906,(R (R Z7646 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z827 u72 72),Z3828,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1867 u68 68),Z5083,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2554,Z7072,Z2554,Z2554⟩,⟨(R u108 Z3090 108),Z7815,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3279,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4248,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2144 108),Z5403,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2682,Z7279,Z2682,Z2682⟩⟩,⟨⟨(R u91 Z541 91),Z3460,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),Z4508,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2304 101),Z5775,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2815,Z7481,Z2815,Z2815⟩⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4908,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2437,(R (R Z6464 u24 24) u88 88),Z2437,Z2437⟩,⟨(R u121 Z2932 121),(R (R Z7664 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z898,Z3866,Z898,Z898⟩,⟨(R u101 Z1899 101),Z5146,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2580,(R (R Z7110 u24 24) u88 88),Z2580,Z2580⟩,(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4076,Z935,Z935⟩,⟨(R u101 Z1985 101),Z5258,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2619,Z7159,Z2619,Z2619⟩⟩,⟨⟨(R u8 Z362 8),Z3305,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1355 u94 94),Z4328,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2195 u44 44),Z5548,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u37 Z2710 37),(R (R Z7342 u24 24) u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z612 u68 68),Z3543,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u30 Z1514 30),Z4585,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2351,Z5854,Z2351,Z2351⟩,⟨Z2856,Z7543,Z2856,Z2856⟩⟩,⟨⟨Z776,Z3757,Z776,Z776⟩,⟨Z1787,Z4980,Z1787,Z1787⟩,⟨(R u108 Z2468 108),Z6564,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u57 Z2953 57),Z7738,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3240,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1011 u24 24),Z4139,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u8 Z2031 8),Z5341,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2650,Z7207,Z2650,Z2650⟩⟩,⟨⟨Z466,Z3327,Z466,Z466⟩,⟨(R u91 Z1384 91),Z4400,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2258 108),Z5649,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2766,Z7401,Z2766,Z2766⟩⟩,⟨⟨(R Z669 u69 69),Z3604,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1566 27),Z4648,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2380 u102 102),(R (R Z6246 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z2884 u24 24),(R Z7595 u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z804,Z3810,Z804,Z804⟩,⟨(R u4 Z1834 4),Z5040,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2499 57),Z7049,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7788,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3267,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1102,Z4200,Z1102,Z1102⟩,⟨Z2112,Z5376,Z2112,Z2112⟩,⟨Z2666,Z7253,Z2666,Z2666⟩⟩,⟨⟨Z504,Z3418,Z504,Z504⟩,⟨(R u27 Z1401 27),Z4460,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2274 108),Z5737,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2792,Z7444,Z2792,Z2792⟩⟩,⟨⟨(R u70 Z702 70),Z3651,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1631 u24 24),Z4704,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2418,(R (R (R Z6402 u24 24) u85 85) u88 88),Z2418,Z2418⟩,⟨(R Z2910 u88 88),(R (R Z7650 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z833 1),Z3835,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 Z1878 37),Z5089,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2561,Z7079,Z2561,Z2561⟩,(R u108 Z3095 108)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3283,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1200 u85 85),Z4264,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2152,Z5408,Z2152,Z2152⟩,⟨Z2686,Z7299,Z2686,Z2686⟩⟩,⟨⟨(R u91 Z554 91),Z3491,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1494 u85 85) u94 94),Z4524,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u101 Z2313 101),Z5780,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2829,(R Z7491 u85 85),Z2829,Z2829⟩⟩,⟨⟨Z753,Z3716,Z753,Z753⟩,⟨Z1712,Z4935,Z1712,Z1712⟩,⟨Z2444,(R (R Z6474 u24 24) u88 88),Z2444,Z2444⟩,⟨(R u121 Z2936 121),(R (R Z7674 u24 24) u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z907,Z3881,Z907,Z907⟩,⟨(R u37 Z1907 37),Z5163,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2584,(R (R Z7115 u24 24) u88 88),Z2584,Z2584⟩,(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,Z3886,Z920,Z920⟩,⟨Z1958,Z5178,Z1958,Z1958⟩,⟨Z2589,Z7131,Z2589,Z2589⟩⟩,⟨⟨(R u8 Z310 8),Z3293,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4280,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2158 108),Z5421,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2691,(R (R (R Z7320 u24 24) u85 85) u88 88),Z2691,Z2691⟩⟩,⟨⟨Z565,Z3510,Z565,Z565⟩,⟨(R u30 Z1502 30),Z4544,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2325,Z5787,Z2325,Z2325⟩,⟨Z2837,(R (R Z7507 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z760,Z3739,Z760,Z760⟩,⟨Z1736,Z4943,Z1736,Z1736⟩,⟨(R Z2456 u44 44),(R (R Z6482 u24 24) u88 88),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u121 Z2942 121),(R (R Z7679 u24 24) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3208 u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4096,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1996 101),Z5266,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2632,Z7166,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z415 1),Z3311,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1364 27),Z4356,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2205 108),Z5588,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u101 Z2732 101),Z7366,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z639,Z3570,Z639,Z639⟩,⟨(R u30 Z1520 30),Z4604,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2358,Z5870,Z2358,Z2358⟩,⟨Z2861,(R (R (R Z7568 u24 24) u85 85) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z784,Z3764,Z784,Z784⟩,⟨Z1815,Z5007,Z1815,Z1815⟩,⟨(R u108 Z2473 108),Z6618,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u121 Z2974 121),Z7745,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z88,Z3251,Z88,Z88⟩,⟨(R (R Z1038 u68 68) u88 88),Z4156,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2059 u72 72) u102 102),Z5353,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2655,(R (R Z7229 u24 24) u88 88),Z2655,Z2655⟩⟩,⟨⟨Z480,Z3352,Z480,Z480⟩,⟨(R u91 Z1390 91),Z4420,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2263 108),Z5690,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2775,(R Z7415 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z675,Z3620,Z675,Z675⟩,⟨(R u91 Z1584 91),Z4667,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2389,(R (R Z6302 u24 24) u88 88),Z2389,Z2389⟩,⟨Z2890,(R Z7608 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z815,Z3817,Z815,Z815⟩,⟨(R u108 Z1849 108),Z5061,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2532 121),(R (R Z7056 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7805,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3272,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1148,Z4220,Z1148,Z1148⟩,⟨Z2135,Z5381,Z2135,Z2135⟩,⟨Z2675,Z7262,Z2675,Z2675⟩⟩,⟨⟨Z509,Z3439,Z509,Z509⟩,⟨(R u91 Z1423 91),Z4480,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),Z5751,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2803 u102 102),Z7457,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u70 Z715 70),Z3668,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1655 u94 94),Z4717,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2429,(R (R Z6454 u24 24) u88 88),Z2429,Z2429⟩,⟨(R u57 Z2923 57),(R (R Z7656 u24 24) u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z872 65),Z3858,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1883 37),Z5123,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2570,(R (R (R Z7095 u24 24) u85 85) u88 88),Z2570,Z2570⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u30 Z3174 30),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z927,Z3930,Z927,Z927⟩,⟨(R u37 Z1962 37),Z5187,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2593,Z7137,Z2593,Z2593⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3298,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1307,Z4296,Z1307,Z1307⟩,⟨Z2163,Z5437,Z2163,Z2163⟩,⟨Z2695,(R (R Z7334 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨Z592,Z3521,Z592,Z592⟩,⟨(R u30 Z1506 30),Z4560,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2335,Z5846,Z2335,Z2335⟩,⟨Z2843,(R (R Z7511 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z768,Z3746,Z768,Z768⟩,⟨(R Z1759 u102 102),Z4947,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2461 u44 44),(R (R Z6489 u24 24) u88 88),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z2946,(R (R Z7683 u24 24) u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3219,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z973 91),Z4112,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2000 101),Z5314,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2642,Z7179,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z441 65),Z3315,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),Z4372,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),Z5601,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2748 u85 85),Z7373,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z645,Z3577,Z645,Z645⟩,⟨(R u30 Z1526 30),Z4620,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2367,(R (R Z6122 u24 24) u88 88),Z2367,Z2367⟩,⟨Z2867,(R (R (R Z7573 u24 24) u85 85) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z789,Z3784,Z789,Z789⟩,⟨Z1821,Z5011,Z1821,Z1821⟩,⟨Z2477,Z7038,Z2477,Z2477⟩,⟨(R u121 Z2978 121),Z7761,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3259,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1044,Z4172,Z1044,Z1044⟩,⟨(R u57 Z2067 57),Z5359,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2659,(R (R Z7234 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨Z1394,Z4432,Z1394,Z1394⟩,⟨(R u108 Z2267 108),Z5715,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2779,(R (R Z7426 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u30 Z683 30),Z3637,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1591 91),Z4676,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,Z6332,Z2404,Z2404⟩,⟨Z2897,(R Z7632 u85 85),Z2897,Z2897⟩⟩,⟨⟨(R Z824 u72 72),Z3823,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1856,Z5078,Z1856,Z1856⟩,⟨Z2547,Z7068,Z2547,Z2547⟩,⟨(R Z3075 u44 44),Z7810,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3276,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,Z4236,Z1193,Z1193⟩,⟨(R Z2140 u44 44),Z5400,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2679,Z7269,Z2679,Z2679⟩⟩,⟨⟨(R u27 Z518 27),Z3446,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z4496,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2294 37),Z5770,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2811,Z7465,Z2811,Z2811⟩⟩,⟨⟨Z728,Z3691,Z728,Z728⟩,⟨Z1659,Z4728,Z1659,Z1659⟩,⟨Z2433,(R (R Z6461 u24 24) u88 88),Z2433,Z2433⟩,⟨(R u57 Z2929 57),(R (R Z7661 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z894,Z3862,Z894,Z894⟩,⟨(R u101 Z1895 101),Z5142,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2577,(R Z7106 u85 85),Z2577,Z2577⟩,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3192,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4064,Z932,Z932⟩,⟨(R u37 Z1972 37),Z5198,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2606,Z7148,Z2606,Z2606⟩⟩,⟨⟨(R Z352 u69 69),Z3302,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1349,Z4312,Z1349,Z1349⟩,⟨(R Z2191 u44 44),Z5495,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2699,(R (R Z7339 u24 24) u88 88),Z2699,Z2699⟩⟩,⟨⟨(R u108 Z604 108),Z3536,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1511 30),Z4576,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2345,Z5850,Z2345,Z2345⟩,⟨Z2853,Z7528,Z2853,Z2853⟩⟩,⟨⟨Z773,Z3752,Z773,Z773⟩,⟨(R Z1763 u102 102),Z4951,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2465,Z6536,Z2465,Z2465⟩,⟨(R u57 Z2950 57),(R (R Z7687 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z4128,Z985,Z985⟩,⟨(R u8 Z2027 8),Z5325,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2647,Z7194,Z2647,Z2647⟩⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨(R u91 Z1381 91),Z4388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),Z5615,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2760,Z7390,Z2760,Z2760⟩⟩,⟨⟨(R Z665 u69 69),Z3599,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1559 27),Z4636,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2376 u102 102),(R (R Z6188 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z2876,(R (R (R Z7577 u24 24) u85 85) u88 88),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z795 8),Z3792,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u4 Z1828 4),Z5037,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2481,Z7044,Z2481,Z2481⟩,⟨(R u121 Z2982 121),Z7773,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3264,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1067,Z4184,Z1067,Z1067⟩,⟨(R u121 Z2102 121),Z5372,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2663,Z7248,Z2663,Z2663⟩⟩,⟨⟨Z498,Z3413,Z498,Z498⟩,⟨(R u27 Z1398 27),Z4448,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2271 108),Z5734,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2786,(R (R Z7431 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨Z698,Z3644,Z698,Z698⟩,⟨(R u91 Z1598 91),Z4692,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2414,(R (R Z6356 u24 24) u88 88),Z2414,Z2414⟩,⟨(R Z2907 u88 88),(R (R Z7647 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z828 u72 72),Z3829,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1873 37),Z5084,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2557,Z7074,Z2557,Z2557⟩,⟨(R u108 Z3092 108),Z7816,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3280,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4252,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),Z5404,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2683,Z7283,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z544 91),Z3467,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,Z4512,Z1446,Z1446⟩,⟨(R u101 Z2307 101),Z5776,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2819,Z7483,Z2819,Z2819⟩⟩,⟨⟨Z745,Z3712,Z745,Z745⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4909,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2438,(R (R Z6470 u24 24) u88 88),Z2438,Z2438⟩,⟨(R u121 Z2933 121),(R (R Z7665 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z901,Z3868,Z901,Z901⟩,⟨(R u101 Z1901 101),Z5147,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2581,(R (R Z7112 u24 24) u88 88),Z2581,Z2581⟩,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3201,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4080,Z936,Z936⟩,⟨(R u101 Z1986 101),Z5259,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2621,Z7160,Z2621,Z2621⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3306,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R Z1356 u94 94),Z4332,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2197 108),Z5550,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u37 Z2714 37),Z7354,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z618,Z3564,Z618,Z618⟩,⟨(R u30 Z1515 30),Z4588,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2352,Z5857,Z2352,Z2352⟩,⟨Z2857,Z7552,Z2857,Z2857⟩⟩,⟨⟨Z777,Z3758,Z777,Z777⟩,⟨Z1788,Z4988,Z1788,Z1788⟩,⟨Z2469,Z6570,Z2469,Z2469⟩,⟨(R u57 Z2954 57),Z7739,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3241,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1019,Z4140,Z1019,Z1019⟩,⟨Z2032,Z5342,Z2032,Z2032⟩,⟨Z2651,Z7210,Z2651,Z2651⟩⟩,⟨⟨Z471,Z3337,Z471,Z471⟩,⟨(R u91 Z1385 91),Z4404,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),Z5656,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2767,Z7403,Z2767,Z2767⟩⟩,⟨⟨(R Z670 u69 69),Z3613,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1570 27),Z4652,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2381 u102 102),(R (R Z6248 u24 24) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z2885 u24 24),(R Z7597 u85 85),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z806,Z3811,Z806,Z806⟩,⟨(R u4 Z1837 4),Z5041,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2516 121),Z7050,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7789,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3268,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u30 Z1104 30),Z4204,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2117,Z5377,Z2117,Z2117⟩,⟨Z2667,Z7254,Z2667,Z2667⟩⟩,⟨⟨Z505,Z3420,Z505,Z505⟩,⟨(R u27 Z1403 27),Z4464,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),Z5747,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2794,Z7445,Z2794,Z2794⟩⟩,⟨⟨(R u70 Z706 70),Z3661,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1642,Z4708,Z1642,Z1642⟩,⟨Z2420,(R (R (R Z6404 u24 24) u85 85) u88 88),Z2420,Z2420⟩,⟨(R Z2911 u88 88),(R (R Z7651 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z836 1),Z3839,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1879 37),Z5115,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2562,Z7081,Z2562,Z2562⟩,Z3096⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3284,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4268,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2154 108),Z5409,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2687,Z7302,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z555 91),Z3493,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1495 u85 85) u94 94),Z4528,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u101 Z2316 101),Z5782,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2830,(R (R Z7502 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z754,Z3718,Z754,Z754⟩,⟨Z1726,Z4937,Z1726,Z1726⟩,⟨Z2445,(R (R Z6475 u24 24) u88 88),Z2445,Z2445⟩,⟨(R u121 Z2938 121),(R (R Z7675 u24 24) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z908,Z3882,Z908,Z908⟩,⟨(R u37 Z1908 37),Z5172,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2585,(R (R Z7116 u24 24) u88 88),Z2585,Z2585⟩,(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3170,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z3887,Z922,Z922⟩,⟨(R u37 Z1959 37),Z5179,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2590,Z7132,Z2590,Z2590⟩⟩,⟨⟨Z326,Z3294,Z326,Z326⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4284,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2159 108),Z5425,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2692,(R Z7324 u85 85),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z576 4),Z3512,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u30 Z1503 30),Z4548,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2329,Z5788,Z2329,Z2329⟩,⟨Z2839,(R (R Z7508 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨Z761,Z3742,Z761,Z761⟩,⟨Z1737,Z4944,Z1737,Z1737⟩,⟨(R Z2457 u44 44),(R (R Z6483 u24 24) u88 88),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u121 Z2943 121),(R (R Z7680 u24 24) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3209 u94 94),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4100,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1997 101),Z5267,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2636,Z7171,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z417 1),Z3312,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1365 27),Z4360,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,Z5589,Z2214,Z2214⟩,⟨(R u101 Z2734 101),Z7367,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z640,Z3572,Z640,Z640⟩,⟨(R u30 Z1521 30),Z4608,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2359,Z5871,Z2359,Z2359⟩,⟨Z2862,(R (R (R Z7569 u24 24) u85 85) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u8 Z785 8),Z3775,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1817,Z5008,Z1817,Z1817⟩,⟨(R u108 Z2474 108),Z6620,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u121 Z2975 121),Z7746,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3253,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1039 u68 68),Z4160,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z2060 u72 72) u102 102),Z5356,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2656,(R (R Z7230 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨Z481,Z3353,Z481,Z481⟩,⟨(R u91 Z1391 91),Z4423,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2264 108),Z5691,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2776,(R Z7418 u85 85),Z2776,Z2776⟩⟩,⟨⟨(R u30 Z677 30),Z3632,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1585 91),Z4668,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2391,(R (R Z6303 u24 24) u88 88),Z2391,Z2391⟩,⟨Z2891,(R Z7609 u85 85),Z2891,Z2891⟩⟩,⟨⟨Z816,Z3818,Z816,Z816⟩,⟨Z1850,Z5073,Z1850,Z1850⟩,⟨Z2537,Z7060,Z2537,Z2537⟩,⟨Z3052,Z7807,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3273,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1164,Z4224,Z1164,Z1164⟩,⟨Z2137,Z5391,Z2137,Z2137⟩,⟨Z2676,Z7266,Z2676,Z2676⟩⟩,⟨⟨Z510,Z3441,Z510,Z510⟩,⟨(R u91 Z1424 91),Z4484,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2287 37),Z5752,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z2804 u102 102),Z7462,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z720 u94 94),Z3670,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1656 u88 88) u94 94),Z4719,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2430,(R (R Z6456 u24 24) u88 88),Z2430,Z2430⟩,⟨(R u57 Z2924 57),(R (R Z7657 u24 24) u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z878 u85 85),Z3859,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),Z5125,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2571,(R Z7097 u85 85),Z2571,Z2571⟩,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u30 Z3178 30),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4052,Z928,Z928⟩,⟨(R u37 Z1969 37),Z5190,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2594,Z7140,Z2594,Z2594⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3299,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u30 Z1324 30),Z4300,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2168,Z5448,Z2168,Z2168⟩,⟨Z2696,(R (R Z7335 u24 24) u88 88),Z2696,Z2696⟩⟩,⟨⟨(R u108 Z595 108),Z3522,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1507 30),Z4564,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2340,Z5847,Z2340,Z2340⟩,⟨Z2847,Z7523,Z2847,Z2847⟩⟩,⟨⟨Z770,Z3747,Z770,Z770⟩,⟨(R Z1760 u102 102),Z4948,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u108 Z2462 108),(R (R Z6490 u24 24) u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u57 Z2947 57),(R (R Z7684 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3220,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z977 91),Z4116,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2011,Z5315,Z2011,Z2011⟩,⟨Z2644,Z7180,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z443 65),Z3316,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z4376,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z5605,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2753,Z7374,Z2753,Z2753⟩⟩,⟨⟨Z647,Z3578,Z647,Z647⟩,⟨Z1553,Z4624,Z1553,Z1553⟩,⟨Z2368,(R (R Z6124 u24 24) u88 88),Z2368,Z2368⟩,⟨Z2870,(R (R (R Z7574 u24 24) u85 85) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z791 8),Z3786,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u4 Z1822 4),Z5019,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u108 Z2478 108),(R Z7040 u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u121 Z2979 121),Z7763,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3260,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1063,Z4175,Z1063,Z1063⟩,⟨(R u57 Z2080 57),Z5361,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2660,(R (R Z7235 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z485,Z3384,Z485,Z485⟩,⟨(R u27 Z1395 27),Z4436,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2268 108),Z5716,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2781,(R (R Z7428 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z684,Z3639,Z684,Z684⟩,⟨(R u91 Z1592 91),Z4680,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,Z6344,Z2406,Z2406⟩,⟨Z2899,(R (R Z7643 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R Z825 u72 72),Z3824,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u108 Z1858 108),Z5081,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2551,(R Z7069 u85 85),Z2551,Z2551⟩,⟨(R Z3076 u44 44),Z7812,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3277,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1194,Z4240,Z1194,Z1194⟩,⟨(R Z2141 u44 44),Z5401,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2680,Z7270,Z2680,Z2680⟩⟩,⟨⟨(R u27 Z522 27),Z3447,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z4500,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),Z5773,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2812,Z7466,Z2812,Z2812⟩⟩,⟨⟨Z733,Z3692,Z733,Z733⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4732,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2434,(R (R Z6462 u24 24) u88 88),Z2434,Z2434⟩,⟨(R u121 Z2930 121),(R (R Z7662 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z896,Z3863,Z896,Z896⟩,⟨(R u101 Z1896 101),Z5144,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2578,(R (R Z7108 u24 24) u88 88),Z2578,Z2578⟩,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4068,Z933,Z933⟩,⟨(R u37 Z1973 37),Z5236,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2616,Z7150,Z2616,Z2616⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3303,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1353,Z4320,Z1353,Z1353⟩,⟨(R Z2193 u44 44),Z5545,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2700,(R (R Z7340 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u108 Z607 108),Z3539,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1512 30),Z4580,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2348,Z5851,Z2348,Z2348⟩,⟨Z2854,Z7540,Z2854,Z2854⟩⟩,⟨⟨Z774,Z3754,Z774,Z774⟩,⟨Z1765,Z4968,Z1765,Z1765⟩,⟨(R u108 Z2466 108),Z6538,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R u57 Z2951 57),Z7733,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z4132,Z989,Z989⟩,⟨(R u8 Z2029 8),Z5330,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2648,(R (R Z7203 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z462,Z3325,Z462,Z462⟩,⟨(R u91 Z1382 91),Z4392,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2256 108),Z5616,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2762,Z7392,Z2762,Z2762⟩⟩,⟨⟨(R Z666 u69 69),Z3602,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1560 27),Z4640,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2377 u102 102),Z6202,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z2880,(R Z7589 u85 85),Z2880,Z2880⟩⟩,⟨⟨Z796,Z3799,Z796,Z796⟩,⟨Z1830,Z5038,Z1830,Z1830⟩,⟨Z2485,Z7045,Z2485,Z2485⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7774,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3265,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z4188,Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z5373,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2664,Z7249,Z2664,Z2664⟩⟩,⟨⟨Z499,Z3415,Z499,Z499⟩,⟨(R u27 Z1399 27),Z4452,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2272 108),Z5735,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2788,(R (R Z7432 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u70 Z699 70),Z3645,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1606,Z4696,Z1606,Z1606⟩,⟨Z2415,Z6370,Z2415,Z2415⟩,⟨(R Z2908 u88 88),(R (R Z7648 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z829 u72 72),Z3830,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1875 37),Z5085,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2558,Z7076,Z2558,Z2558⟩,⟨Z3093,Z7835,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3281,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4256,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2147 108),Z5405,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2684,Z7285,Z2684,Z2684⟩⟩,⟨⟨(R u91 Z546 91),Z3488,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,Z4516,Z1447,Z1447⟩,⟨(R u101 Z2310 101),Z5778,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2824,Z7488,Z2824,Z2824⟩⟩,⟨⟨Z749,Z3713,Z749,Z749⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4915,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2439,(R (R Z6472 u24 24) u88 88),Z2439,Z2439⟩,⟨(R u121 Z2934 121),(R (R Z7666 u24 24) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z904,Z3875,Z904,Z904⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5155,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2582,(R (R Z7113 u24 24) u88 88),Z2582,Z2582⟩,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3205,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z4084,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1987 101),Z5261,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2623,Z7161,Z2623,Z2623⟩⟩,⟨⟨Z406,Z3307,Z406,Z406⟩,⟨Z1357,Z4340,Z1357,Z1357⟩,⟨(R u108 Z2198 108),Z5572,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u37 Z2716 37),Z7357,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z621,Z3566,Z621,Z621⟩,⟨(R u30 Z1516 30),Z4592,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2353,Z5863,Z2353,Z2353⟩,⟨Z2858,Z7554,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z779 8),Z3760,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1812,Z4991,Z1812,Z1812⟩,⟨Z2470,Z6584,Z2470,Z2470⟩,⟨(R u57 Z2955 57),Z7742,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3245,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z4144,Z1030,Z1030⟩,⟨Z2043,Z5345,Z2043,Z2043⟩,⟨Z2652,(R (R (R Z7215 u24 24) u85 85) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z472,Z3339,Z472,Z472⟩,⟨(R u91 Z1387 91),Z4408,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2260 108),Z5661,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2768,Z7407,Z2768,Z2768⟩⟩,⟨⟨Z671,Z3614,Z671,Z671⟩,⟨(R u27 Z1571 27),Z4656,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,Z6262,Z2382,Z2382⟩,⟨Z2886,(R Z7602 u85 85),Z2886,Z2886⟩⟩,⟨⟨Z807,Z3813,Z807,Z807⟩,⟨Z1845,Z5053,Z1845,Z1845⟩,⟨(R u121 Z2519 121),Z7051,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7791,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3269,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u30 Z1113 30),Z4208,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2122,Z5378,Z2122,Z2122⟩,⟨Z2670,Z7257,Z2670,Z2670⟩⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨(R u27 Z1404 27),Z4468,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5748,Z2276,Z2276⟩,⟨Z2797,Z7449,Z2797,Z2797⟩⟩,⟨⟨(R u70 Z708 70),Z3663,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1651,Z4712,Z1651,Z1651⟩,⟨Z2421,(R Z6418 u85 85),Z2421,Z2421⟩,⟨(R u57 Z2915 57),(R (R Z7652 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u1 Z842 1),Z3840,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1880 37),Z5116,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2563,(R (R Z7083 u24 24) u88 88),Z2563,Z2563⟩,(R u108 Z3097 108)⟩⟩,⟨⟨⟨Z300,Z3288,Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4272,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2155 108),Z5412,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2688,(R (R Z7308 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z557 91),Z3495,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1496 u94 94),Z4532,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z2317 101),Z5783,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2833,(R (R Z7503 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z755,Z3719,Z755,Z755⟩,⟨Z1733,Z4938,Z1733,Z1733⟩,⟨Z2449,(R (R Z6476 u24 24) u88 88),Z2449,Z2449⟩,⟨(R u121 Z2939 121),(R (R Z7676 u24 24) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z909,Z3883,Z909,Z909⟩,⟨(R u37 Z1910 37),Z5175,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2586,(R (R Z7117 u24 24) u88 88),Z2586,Z2586⟩,(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3172,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z3898,Z924,Z924⟩,⟨(R u37 Z1960 37),Z5180,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2591,Z7134,Z2591,Z2591⟩⟩,⟨⟨Z343,Z3295,Z343,Z343⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4288,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2160,Z5426,Z2160,Z2160⟩,⟨Z2693,(R Z7330 u85 85),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z582 4),Z3517,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u30 Z1504 30),Z4552,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2330,Z5829,Z2330,Z2330⟩,⟨Z2840,(R (R Z7509 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z764,Z3743,Z764,Z764⟩,⟨Z1752,Z4945,Z1752,Z1752⟩,⟨(R Z2458 u44 44),(R (R Z6484 u24 24) u88 88),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u121 Z2944 121),(R (R Z7681 u24 24) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3210 u94 94),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z970 91),Z4104,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1998 101),Z5276,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2639,Z7172,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3313,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1371 27),Z4364,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2222,Z5591,Z2222,Z2222⟩,⟨(R u101 Z2738 101),Z7371,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z642,Z3574,Z642,Z642⟩,⟨(R u30 Z1524 30),Z4612,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2362,Z5872,Z2362,Z2362⟩,⟨Z2864,(R (R (R Z7570 u24 24) u85 85) u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u8 Z786 8),Z3776,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1818,Z5009,Z1818,Z1818⟩,⟨Z2475,Z6622,Z2475,Z2475⟩,⟨(R u121 Z2976 121),Z7754,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3257,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4164,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5357,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2657,(R (R Z7232 u24 24) u88 88),Z2657,Z2657⟩⟩,⟨⟨Z482,Z3357,Z482,Z482⟩,⟨(R u91 Z1392 91),Z4424,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2265 108),Z5703,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2777,(R (R Z7424 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z678,Z3633,Z678,Z678⟩,⟨(R u91 Z1586 91),Z4671,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2392,(R (R Z6304 u24 24) u88 88),Z2392,Z2392⟩,⟨Z2893,(R Z7610 u85 85),Z2893,Z2893⟩⟩,⟨⟨Z819,Z3820,Z819,Z819⟩,⟨(R u108 Z1852 108),Z5076,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2541,Z7062,Z2541,Z2541⟩,⟨(R Z3073 u44 44),Z7808,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3274,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1170 u24 24),Z4228,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2138 u44 44),Z5397,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2677,Z7267,Z2677,Z2677⟩⟩,⟨⟨Z511,Z3443,Z511,Z511⟩,⟨(R u91 Z1425 91),Z4488,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2290 37),Z5760,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z2805 u102 102),Z7463,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z724,Z3689,Z724,Z724⟩,⟨(R Z1657 u88 88),Z4720,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2431,(R (R Z6458 u24 24) u88 88),Z2431,Z2431⟩,⟨(R u57 Z2925 57),(R (R Z7658 u24 24) u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z883,Z3860,Z883,Z883⟩,⟨(R u37 Z1888 37),Z5128,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2573,(R Z7098 u85 85),Z2573,Z2573⟩,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3186,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z930,Z4056,Z930,Z930⟩,⟨(R u37 Z1970 37),Z5191,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2597,Z7146,Z2597,Z2597⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3300,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1331,Z4304,Z1331,Z1331⟩,⟨Z2170,Z5467,Z2170,Z2170⟩,⟨Z2697,(R (R Z7337 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨(R u108 Z598 108),Z3524,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1509 30),Z4568,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2341,Z5848,Z2341,Z2341⟩,⟨Z2850,Z7525,Z2850,Z2850⟩⟩,⟨⟨Z771,Z3749,Z771,Z771⟩,⟨(R Z1761 u102 102),Z4949,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2463,(R (R Z6491 u24 24) u88 88),Z2463,Z2463⟩,⟨(R u57 Z2948 57),(R (R Z7685 u24 24) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3232,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z980 91),Z4120,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u8 Z2020 8),Z5316,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2645,Z7184,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z450 65),Z3317,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z4380,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),Z5606,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2755,Z7375,Z2755,Z2755⟩⟩,⟨⟨Z648,Z3579,Z648,Z648⟩,⟨(R u27 Z1554 27),Z4628,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2371,Z6158,Z2371,Z2371⟩,⟨Z2871,(R (R (R Z7575 u24 24) u85 85) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u8 Z792 8),Z3787,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1824,Z5020,Z1824,Z1824⟩,⟨(R u108 Z2479 108),(R (R Z7041 u24 24) u88 88),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨(R u121 Z2980 121),Z7771,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3262,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z4176,Z1065,Z1065⟩,⟨(R u121 Z2093 121),Z5366,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2661,(R (R Z7236 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z495,Z3388,Z495,Z495⟩,⟨(R u27 Z1396 27),Z4440,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2269 108),Z5732,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2783,(R (R Z7429 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u30 Z687 30),Z3641,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1596 91),Z4684,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2411,(R Z6350 u85 85),Z2411,Z2411⟩,⟨Z2902,(R (R Z7644 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z826,Z3825,Z826,Z826⟩,⟨(R u108 Z1861 108),Z5082,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2553,(R (R Z7070 u24 24) u88 88),Z2553,Z2553⟩,⟨(R Z3077 u44 44),Z7814,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3278,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4244,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2143 u44 44),Z5402,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2681,Z7278,Z2681,Z2681⟩⟩,⟨⟨(R u27 Z531 27),Z3449,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z4504,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2299,Z5774,Z2299,Z2299⟩,⟨Z2813,Z7467,Z2813,Z2813⟩⟩,⟨⟨Z735,Z3694,Z735,Z735⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4905,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2435,(R (R Z6463 u24 24) u88 88),Z2435,Z2435⟩,⟨(R u121 Z2931 121),(R (R Z7663 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z897,Z3864,Z897,Z897⟩,⟨(R u101 Z1898 101),Z5145,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2579,(R (R Z7109 u24 24) u88 88),Z2579,Z2579⟩,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z4072,Z934,Z934⟩,⟨(R u37 Z1974 37),Z5247,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2618,Z7158,Z2618,Z2618⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3304,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1354 u94 94),Z4324,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2194 u44 44),Z5546,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u37 Z2703 37),(R (R Z7341 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 Z610 108),Z3540,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1513 30),Z4584,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2350,Z5852,Z2350,Z2350⟩,⟨Z2855,Z7541,Z2855,Z2855⟩⟩,⟨⟨Z775,Z3756,Z775,Z775⟩,⟨Z1773,Z4972,Z1773,Z1773⟩,⟨(R u108 Z2467 108),Z6556,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u57 Z2952 57),Z7737,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3239,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u4 Z1005 4),Z4136,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u8 Z2030 8),Z5334,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2649,Z7205,Z2649,Z2649⟩⟩,⟨⟨Z463,Z3326,Z463,Z463⟩,⟨(R u91 Z1383 91),Z4396,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2257 108),Z5636,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2764,(R (R Z7399 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z668 u69 69),Z3603,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1565 27),Z4644,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2379 u102 102),(R Z6242 u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z2881 u24 24),(R Z7592 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u8 Z797 8),Z3806,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u4 Z1831 4),Z5039,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2490 57),Z7048,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7775,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3266,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u30 Z1100 30),Z4192,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u121 Z2109 121),Z5375,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2665,Z7251,Z2665,Z2665⟩⟩,⟨⟨Z501,Z3417,Z501,Z501⟩,⟨(R u27 Z1400 27),Z4456,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2273 108),Z5736,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2790,(R (R Z7433 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z701,Z3649,Z701,Z701⟩,⟨(R u30 Z1622 30),Z4700,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2416,Z6378,Z2416,Z2416⟩,⟨(R Z2909 u88 88),(R (R Z7649 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z830,Z3833,Z830,Z830⟩,⟨(R u37 Z1876 37),Z5087,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,⟨(R u108 Z3094 108),Z7844,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3282,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1199 u88 88),Z4260,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2148,Z5407,Z2148,Z2148⟩,⟨Z2685,(R (R Z7295 u24 24) u88 88),Z2685,Z2685⟩⟩,⟨⟨(R u91 Z550 91),Z3489,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1455 30),Z4520,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u101 Z2311 101),Z5779,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2827,(R (R (R Z7489 u24 24) u85 85) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z752,Z3715,Z752,Z752⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4921,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2443,(R (R Z6473 u24 24) u88 88),Z2443,Z2443⟩,⟨(R u121 Z2935 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z906,Z3880,Z906,Z906⟩,⟨(R u37 Z1906 37),Z5156,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2583,(R (R Z7114 u24 24) u88 88),Z2583,Z2583⟩,(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3206 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z4088,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1988 101),Z5262,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2626,Z7163,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z3308,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1358 u94 94),Z4348,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2201 108),Z5574,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2722,Z7362,Z2722,Z2722⟩⟩,⟨⟨Z631,Z3568,Z631,Z631⟩,⟨(R u30 Z1518 30),Z4596,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2354,Z5865,Z2354,Z2354⟩,⟨Z2859,Z7559,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z782 8),Z3762,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1813,Z5000,Z1813,Z1813⟩,⟨Z2471,Z6606,Z2471,Z2471⟩,⟨(R u57 Z2956 57),Z7743,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4148,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2054,Z5346,Z2054,Z2054⟩,⟨Z2653,(R Z7219 u85 85),Z2653,Z2653⟩⟩,⟨⟨Z475,Z3341,Z475,Z475⟩,⟨(R u91 Z1388 91),Z4412,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2261 108),Z5670,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2771,Z7408,Z2771,Z2771⟩⟩,⟨⟨Z672,Z3616,Z672,Z672⟩,⟨(R u27 Z1572 27),Z4660,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2383,Z6288,Z2383,Z2383⟩,⟨Z2887,(R Z7606 u85 85),Z2887,Z2887⟩⟩,⟨⟨Z809,Z3814,Z809,Z809⟩,⟨(R u108 Z1846 108),Z5056,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2525 121),Z7052,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7803,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3270,(R u8 (R u4 Z153 4) 8),(R u8 (R u4 Z153 4) 8)⟩,⟨(R u70 Z1140 70),Z4212,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2126,Z5379,Z2126,Z2126⟩,⟨Z2673,Z7259,Z2673,Z2673⟩⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨(R u91 Z1421 91),Z4472,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z5749,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2800 u102 102),Z7450,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z710,Z3665,Z710,Z710⟩,⟨(R (R Z1653 u88 88) u94 94),Z4715,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2424,(R Z6420 u85 85),Z2424,Z2424⟩,⟨(R u57 Z2917 57),(R (R Z7654 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z859 65),Z3841,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1881 37),Z5117,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2565,Z7085,Z2565,Z2565⟩,(R u108 Z3098 108)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3291,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4273,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2156 108),Z5415,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2689,Z7310,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z558 91),Z3496,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1498 u85 85) u94 94),Z4536,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u101 Z2320 101),Z5785,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2834,(R (R Z7504 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z758,Z3722,Z758,Z758⟩,⟨Z1734,Z4939,Z1734,Z1734⟩,⟨Z2450,(R (R Z6478 u24 24) u88 88),Z2450,Z2450⟩,⟨(R u121 Z2940 121),(R (R Z7677 u24 24) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z914,Z3884,Z914,Z914⟩,⟨(R u37 Z1911 37),Z5176,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2587,Z7128,Z2587,Z2587⟩,(R u121 Z3150 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41033 ok41033)
